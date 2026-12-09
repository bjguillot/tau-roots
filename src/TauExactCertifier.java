import java.io.*;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.util.*;

/**
 * TauExactCertifier — Deterministic Exact-Integer & Symbolic-Leaf Verifier,
 * Serialized Witness-File Auditor, and 12-Point Benchmark for Constant-Free Ring SLPs.
 *
 * Certification Theorem (proven deterministically for every exported witness):
 *   1. Full SLP syntax & DAG legality: verifies r0 = 1, r1 = x, every gate i in [0..G-1]
 *      uses opcode in {ADD, SUB, MUL} with operand indices 0 <= a, b <= i + 1, and outReg = G + 1.
 *   2. Strict product-tree check: verifies that traversing backwards from outReg to factorRegs
 *      visits ONLY MUL internal nodes (T_int), never reaches r0 or r1 outside L (nor r0 in L),
 *      and visits every internal node and leaf EXACTLY ONCE (ruling out shared MUL nodes / DAG inflation).
 *   3. Exact symbolic leaf expansion: starting strictly from r0 = [1], r1 = [0, 1], executes
 *      all gates outside T_int in Z[x] using exact ascending-degree BigInteger[] coefficients,
 *      proving every leaf F_k(x) has deg(F_k) >= 1 and leading coefficient != 0.
 *   4. Exact root evaluation & equality: verifies every r in claimedRoots (parsed directly as
 *      arbitrary-precision BigInteger) is pairwise distinct and satisfies F_k(r) = 0 in Z for
 *      at least one leaf F_k, and asserts |claimedRoots| == deg(f). Over the integral domain Z,
 *      this proves exact equality z(f) = deg(f) = |claimedRoots|.
 *   5. Fresh serialization/reparse pass: after writing each witness file to disk, validates
 *      the 3-section layout and parsed gate/leaf/root contents via verifyWitnessFile()
 *      (treating optional parenthetical header suffixes as unvalidated informational annotations),
 *      re-runs Checks 1-4 from scratch, and prints its SHA-256 checksum.
 *
 * Compile & run:
 *   javac src/TauExactCertifier.java
 *   java -Xmx2g -cp src TauExactCertifier
 */
public final class TauExactCertifier {

    static final int[] BUDGETS = {8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024};

    // =========================================================================
    // Constant-Free {1, x}-Initialized Ring SLP Representation (Standard tau(f))
    // =========================================================================
    enum Op { ADD, SUB, MUL }

    static final class Gate {
        final Op op;
        final int a, b;
        Gate(Op op, int a, int b) { this.op = op; this.a = a; this.b = b; }
    }

    static final class Slp {
        final List<Gate> gates;
        final int outReg;
        final List<Integer> factorRegs;
        final BigInteger[] claimedRoots;
        final String meta;
        final String details;

        Slp(List<Gate> gates, int outReg, List<Integer> factorRegs, BigInteger[] claimedRoots, String meta, String details) {
            this.gates = gates;
            this.outReg = outReg;
            this.factorRegs = factorRegs;
            this.claimedRoots = claimedRoots;
            this.meta = meta;
            this.details = details;
        }

        int gateCount() { return gates.size(); }

        /** Verifies full syntactic & topological legality of every gate in the SLP. */
        void verifySyntax() {
            int G = gates.size();
            if (G > 0 && outReg != G + 1) {
                throw new IllegalStateException("Output register r" + outReg + " is not final register r" + (G + 1));
            }
            if (G == 0 && outReg != 1) {
                throw new IllegalStateException("Empty SLP must output r1");
            }
            for (int i = 0; i < G; i++) {
                Gate g = gates.get(i);
                if (g == null || g.op == null) {
                    throw new IllegalStateException("Null gate or opcode at index " + i);
                }
                int maxSrc = i + 1; // Register index of this gate is i + 2
                if (g.a < 0 || g.a > maxSrc || g.b < 0 || g.b > maxSrc) {
                    throw new IllegalStateException("Illegal operand index at gate r" + (i + 2)
                            + ": (" + g.a + ", " + g.b + "), max allowed " + maxSrc);
                }
            }
        }

        /** Exact BigInteger evaluation of ALL registers at arbitrary-precision x. */
        BigInteger[] evalAllExact(BigInteger xVal) {
            BigInteger[] reg = new BigInteger[gates.size() + 2];
            reg[0] = BigInteger.ONE;
            reg[1] = xVal;
            for (int i = 0; i < gates.size(); i++) {
                Gate g = gates.get(i);
                BigInteger va = reg[g.a], vb = reg[g.b];
                if (g.op == Op.ADD) reg[i + 2] = va.add(vb);
                else if (g.op == Op.SUB) reg[i + 2] = va.subtract(vb);
                else reg[i + 2] = (va.signum() == 0 || vb.signum() == 0) ? BigInteger.ZERO : va.multiply(vb);
            }
            return reg;
        }

        /**
         * Structurally verifies that outReg is a STRICT MUL-only product TREE (no shared
         * internal MUL nodes, no stray r0/r1 outside L, no r0 in L, and no repeated leaf visits)
         * whose leaves are exactly factorRegs. Returns the boolean mask of internal product gates T_int.
         */
        boolean[] verifyStrictProductTree() {
            int n = gates.size() + 2;
            boolean[] isProd = new boolean[n];
            boolean[] visited = new boolean[n];
            Set<Integer> factorSet = new HashSet<>(factorRegs);
            if (factorSet.size() != factorRegs.size()) {
                throw new IllegalStateException("Duplicate leaf factor register in factorRegs!");
            }
            Set<Integer> covered = new HashSet<>();
            Deque<Integer> stack = new ArrayDeque<>();
            stack.push(outReg);
            while (!stack.isEmpty()) {
                int r = stack.pop();
                if (r < 0 || r >= n) {
                    throw new IllegalStateException("Out-of-range register in product tree: r" + r);
                }
                if (visited[r]) {
                    throw new IllegalStateException("Non-tree shared node detected in product tree at r" + r);
                }
                visited[r] = true;
                if (factorSet.contains(r)) {
                    if (r == 0) {
                        throw new IllegalStateException("Constant input register r0 cannot be a positive-degree leaf factor");
                    }
                    covered.add(r);
                    continue;
                }
                if (r < 2) {
                    throw new IllegalStateException("Unexpected base register in product tree: r" + r);
                }
                Gate g = gates.get(r - 2);
                if (g.op != Op.MUL) {
                    throw new IllegalStateException("Non-MUL internal gate in product tree at r" + r);
                }
                isProd[r] = true;
                stack.push(g.a);
                stack.push(g.b);
            }
            if (!covered.equals(factorSet)) {
                throw new IllegalStateException("Factor set mismatch in product tree: covered="
                        + covered.size() + ", expected=" + factorSet.size());
            }
            return isProd;
        }

        /**
         * Symbolically expands all gates outside T_int in Z[x] starting strictly from
         * r0 = [1] and r1 = [0, 1] (executing the entire constant DAG from scratch),
         * returning exact ascending-degree BigInteger[] polynomials for each leaf factor.
         */
        BigInteger[][] expandLeavesExact(boolean[] isProd) {
            int n = gates.size() + 2;
            BigInteger[][] poly = new BigInteger[n][];
            poly[0] = new BigInteger[]{BigInteger.ONE};
            poly[1] = new BigInteger[]{BigInteger.ZERO, BigInteger.ONE};
            for (int i = 0; i < gates.size(); i++) {
                int rIdx = i + 2;
                if (isProd[rIdx]) continue;
                Gate g = gates.get(i);
                BigInteger[] pa = poly[g.a], pb = poly[g.b];
                if (pa == null || pb == null) {
                    throw new IllegalStateException("Gate outside T_int r" + rIdx + " depends on internal product register!");
                }
                if (g.op == Op.ADD) poly[rIdx] = polyAdd(pa, pb);
                else if (g.op == Op.SUB) poly[rIdx] = polySub(pa, pb);
                else poly[rIdx] = polyMul(pa, pb);
            }
            BigInteger[][] leaves = new BigInteger[factorRegs.size()][];
            for (int i = 0; i < factorRegs.size(); i++) {
                BigInteger[] p = trimPoly(poly[factorRegs.get(i)]);
                if (p.length < 2 || p[p.length - 1].signum() == 0) {
                    throw new IllegalStateException("Degenerate or zero leaf factor at r" + factorRegs.get(i));
                }
                leaves[i] = p;
            }
            return leaves;
        }
    }

    static BigInteger[] trimPoly(BigInteger[] p) {
        int hi = p.length - 1;
        while (hi > 0 && p[hi].signum() == 0) hi--;
        return (hi == p.length - 1) ? p : Arrays.copyOf(p, hi + 1);
    }

    static BigInteger[] polyAdd(BigInteger[] a, BigInteger[] b) {
        int len = Math.max(a.length, b.length);
        BigInteger[] c = new BigInteger[len];
        for (int i = 0; i < len; i++) {
            BigInteger va = (i < a.length) ? a[i] : BigInteger.ZERO;
            BigInteger vb = (i < b.length) ? b[i] : BigInteger.ZERO;
            c[i] = va.add(vb);
        }
        return trimPoly(c);
    }

    static BigInteger[] polySub(BigInteger[] a, BigInteger[] b) {
        int len = Math.max(a.length, b.length);
        BigInteger[] c = new BigInteger[len];
        for (int i = 0; i < len; i++) {
            BigInteger va = (i < a.length) ? a[i] : BigInteger.ZERO;
            BigInteger vb = (i < b.length) ? b[i] : BigInteger.ZERO;
            c[i] = va.subtract(vb);
        }
        return trimPoly(c);
    }

    static BigInteger[] polyMul(BigInteger[] a, BigInteger[] b) {
        BigInteger[] c = new BigInteger[a.length + b.length - 1];
        Arrays.fill(c, BigInteger.ZERO);
        for (int i = 0; i < a.length; i++) {
            if (a[i].signum() == 0) continue;
            for (int j = 0; j < b.length; j++) {
                if (b[j].signum() == 0) continue;
                c[i + j] = c[i + j].add(a[i].multiply(b[j]));
            }
        }
        return trimPoly(c);
    }

    static BigInteger evalPolyHorner(BigInteger[] p, BigInteger x) {
        BigInteger acc = p[p.length - 1];
        for (int i = p.length - 2; i >= 0; i--) {
            acc = acc.multiply(x).add(p[i]);
        }
        return acc;
    }

    static final class Builder {
        static final int ONE = 0;
        static final int X = 1;
        final List<Gate> gates = new ArrayList<>();
        final List<Integer> factorRegs = new ArrayList<>();

        int gateCount() { return gates.size(); }
        int add(int a, int b) { gates.add(new Gate(Op.ADD, a, b)); return gates.size() + 1; }
        int sub(int a, int b) { gates.add(new Gate(Op.SUB, a, b)); return gates.size() + 1; }
        int mul(int a, int b) { gates.add(new Gate(Op.MUL, a, b)); return gates.size() + 1; }
        int sq(int a) { return mul(a, a); }

        int mulFactor(int prod, int fac) {
            factorRegs.add(fac);
            return (prod < 0) ? fac : mul(prod, fac);
        }

        int buildInt(long val) {
            if (val == 1L) return ONE;
            if (val == 0L) return sub(ONE, ONE);
            if (val < 0L) return sub(sub(ONE, ONE), buildInt(-val));
            int highest = 63 - Long.numberOfLeadingZeros(val);
            int cur = ONE;
            for (int bit = highest - 1; bit >= 0; bit--) {
                cur = add(cur, cur);
                if (((val >>> bit) & 1L) != 0L) cur = add(cur, ONE);
            }
            return cur;
        }

        int buildPow(int baseReg, int exp) {
            if (exp == 0) return ONE;
            if (exp == 1) return baseReg;
            int highest = 31 - Integer.numberOfLeadingZeros(exp);
            int cur = baseReg;
            for (int bit = highest - 1; bit >= 0; bit--) {
                cur = sq(cur);
                if (((exp >>> bit) & 1) != 0) cur = mul(cur, baseReg);
            }
            return cur;
        }

        Slp build(int outReg, Set<Long> roots) { return build(outReg, roots, "", ""); }
        Slp build(int outReg, Set<Long> roots, String meta) { return build(outReg, roots, meta, ""); }

        Slp build(int outReg, Set<Long> roots, String meta, String details) {
            BigInteger[] arr = new BigInteger[roots.size()];
            int idx = 0;
            for (long r : roots) arr[idx++] = BigInteger.valueOf(r);
            Arrays.sort(arr);
            return new Slp(gates, outReg, factorRegs, arr, meta, details);
        }
    }

    // =========================================================================
    // Exact Symbolic + BigInteger Certification & Serialized File Audit
    // =========================================================================
    static int certifyExact(Slp slp, boolean fullEndToEnd) {
        slp.verifySyntax();
        boolean[] isProd = slp.verifyStrictProductTree();
        BigInteger[][] leaves = slp.expandLeavesExact(isProd);

        int totalDegree = 0;
        for (BigInteger[] leaf : leaves) totalDegree += (leaf.length - 1);

        Set<BigInteger> unique = new HashSet<>();
        for (BigInteger x : slp.claimedRoots) {
            if (!unique.add(x)) throw new IllegalStateException("Duplicate root: " + x);
            boolean hit = false;
            for (BigInteger[] leaf : leaves) {
                if (evalPolyHorner(leaf, x).signum() == 0) {
                    hit = true;
                    break;
                }
            }
            if (!hit) throw new IllegalStateException("EXACT LEAF VERIFICATION FAILED at x = " + x);
            if (fullEndToEnd) {
                BigInteger[] regs = slp.evalAllExact(x);
                if (regs[slp.outReg].signum() != 0) {
                    throw new IllegalStateException("END-TO-END VERIFICATION FAILED at x = " + x);
                }
            }
        }
        if (totalDegree != unique.size()) {
            throw new IllegalStateException("Degree mismatch: deg(f)=" + totalDegree + " vs |R|=" + unique.size());
        }
        return unique.size();
    }

    /** Enforces canonical register token syntax matching r(0|[1-9][0-9]*). */
    static int parseReg(String tok) {
        if (tok == null || !tok.matches("r(0|[1-9][0-9]*)")) {
            throw new IllegalStateException("Malformed register token (expected canonical r<idx>): " + tok);
        }
        return Integer.parseInt(tok.substring(1));
    }

    /**
     * Parses an exported witness file from disk, enforcing the 3-section order
     * ([GATES] -> [LEAF_FACTORS] -> [EXACT_VERIFIED_ROOTS]), canonical r-prefixed register tokens,
     * valid opcodes, and direct BigInteger root parsing (treating optional parenthetical header
     * suffixes as unvalidated informational annotations), then re-runs certifyExact from scratch.
     */
    static int verifyWitnessFile(String filename, boolean fullEndToEnd) throws IOException {
        List<Gate> gates = new ArrayList<>();
        List<Integer> factorRegs = new ArrayList<>();
        List<BigInteger> rootList = new ArrayList<>();
        int state = 0; // 0=preamble, 1=GATES, 2=LEAVES, 3=ROOTS

        try (BufferedReader br = new BufferedReader(new FileReader(filename, StandardCharsets.UTF_8))) {
            String line;
            while ((line = br.readLine()) != null) {
                line = line.trim();
                if (line.isEmpty() || line.startsWith("#")) continue;
                if ("[GATES]".equals(line)) {
                    if (state != 0) throw new IllegalStateException("Unexpected or duplicate [GATES] header");
                    state = 1;
                    continue;
                }
                if (line.equals("[LEAF_FACTORS]") || line.startsWith("[LEAF_FACTORS] (")) {
                    if (state != 1) throw new IllegalStateException("Unexpected or out-of-order [LEAF_FACTORS] header");
                    state = 2;
                    continue;
                }
                if (line.equals("[EXACT_VERIFIED_ROOTS]") || line.startsWith("[EXACT_VERIFIED_ROOTS] (")) {
                    if (state != 2) throw new IllegalStateException("Unexpected or out-of-order [EXACT_VERIFIED_ROOTS] header");
                    state = 3;
                    continue;
                }
                if (line.startsWith("[")) {
                    throw new IllegalStateException("Unknown section header: " + line);
                }

                if (state == 0) {
                    throw new IllegalStateException("Unexpected non-comment content before [GATES]: " + line);
                } else if (state == 1) {
                    String[] parts = line.split("\\s+");
                    if (parts.length != 5 || !"=".equals(parts[1])) {
                        throw new IllegalStateException("Malformed gate line: " + line);
                    }
                    int dest = parseReg(parts[0]);
                    int expectedDest = gates.size() + 2;
                    if (dest != expectedDest) {
                        throw new IllegalStateException("Non-sequential register r" + dest + " != r" + expectedDest);
                    }
                    int a = parseReg(parts[2]);
                    Op op = "+".equals(parts[3]) ? Op.ADD : ("-".equals(parts[3]) ? Op.SUB : ("*".equals(parts[3]) ? Op.MUL : null));
                    if (op == null) throw new IllegalStateException("Invalid opcode: " + parts[3]);
                    int b = parseReg(parts[4]);
                    gates.add(new Gate(op, a, b));
                } else if (state == 2) {
                    for (String tok : line.split("[,\\s]+")) {
                        if (!tok.isEmpty()) factorRegs.add(parseReg(tok));
                    }
                } else if (state == 3) {
                    for (String tok : line.split("[,\\s]+")) {
                        if (!tok.isEmpty()) rootList.add(new BigInteger(tok));
                    }
                }
            }
        }
        if (state != 3) {
            throw new IllegalStateException("Incomplete witness file (missing required sections): " + filename);
        }
        BigInteger[] roots = rootList.toArray(new BigInteger[0]);
        int outReg = gates.isEmpty() ? 1 : (gates.size() + 1);
        Slp parsed = new Slp(gates, outReg, factorRegs, roots, "", "");
        return certifyExact(parsed, fullEndToEnd);
    }

    static String sha256Hex(String filename) throws Exception {
        MessageDigest md = MessageDigest.getInstance("SHA-256");
        try (InputStream is = new FileInputStream(filename)) {
            byte[] buf = new byte[8192];
            int r;
            while ((r = is.read(buf)) != -1) md.update(buf, 0, r);
        }
        StringBuilder sb = new StringBuilder();
        for (byte b : md.digest()) sb.append(String.format("%02x", b));
        return sb.toString();
    }

    static void exportWitness(String filename, String title, Slp slp, boolean fullEndToEnd) throws Exception {
        int verified = certifyExact(slp, fullEndToEnd);
        try (PrintWriter pw = new PrintWriter(new OutputStreamWriter(new FileOutputStream(filename), StandardCharsets.UTF_8))) {
            pw.println("# " + title);
            pw.printf("# Gates: %d | Output Register: r%d | Exact Certified Roots z(f) = deg(f) = %d | Density: %.4f roots/gate%n",
                    slp.gateCount(), slp.outReg, verified, (double) verified / slp.gateCount());
            pw.println("# Verification Method: Syntax check + strict MUL-tree check + exact BigInteger[] symbolic leaf expansion from (r0=1, r1=x) + exact root evaluation"
                    + (fullEndToEnd ? " + end-to-end BigInteger SLP evaluation" : ""));
            if (slp.meta != null && !slp.meta.isEmpty()) pw.println("# Parameters: " + slp.meta);
            pw.println("# Convention: r0 = 1, r1 = x; gates r2..r" + (slp.gateCount() + 1) + " use {ADD, SUB, MUL}");
            pw.println();
            pw.println("[GATES]");
            for (int i = 0; i < slp.gates.size(); i++) {
                Gate g = slp.gates.get(i);
                String sym = (g.op == Op.ADD) ? "+" : (g.op == Op.SUB ? "-" : "*");
                pw.printf("r%d = r%d %s r%d%n", i + 2, g.a, sym, g.b);
            }
            pw.println();
            pw.println("[LEAF_FACTORS] (" + slp.factorRegs.size() + " factors)");
            for (int i = 0; i < slp.factorRegs.size(); i++) {
                pw.print("r" + slp.factorRegs.get(i));
                if (i + 1 < slp.factorRegs.size()) pw.print((i % 16 == 15) ? "\n" : ", ");
            }
            pw.println();
            pw.println();
            pw.println("[EXACT_VERIFIED_ROOTS] (" + verified + " distinct integers)");
            for (int i = 0; i < slp.claimedRoots.length; i++) {
                pw.print(slp.claimedRoots[i]);
                if (i + 1 < slp.claimedRoots.length) pw.print((i % 12 == 11) ? "\n" : ", ");
            }
            pw.println();
        }
        int reVerified = verifyWitnessFile(filename, fullEndToEnd);
        if (reVerified != verified) {
            throw new IllegalStateException("File re-audit mismatch on " + filename);
        }
        String hash = sha256Hex(filename);
        System.out.printf("EXPORTED %-26s | G=%4d | roots=%4d | r/G=%.4f | sha256=%s | %s%n",
                filename, slp.gateCount(), verified, (double) verified / slp.gateCount(),
                hash.substring(0, 16), slp.meta);
        if (slp.details != null && !slp.details.isEmpty()) {
            System.out.println(slp.details);
        }
    }

    // =========================================================================
    // Construction 1: Consecutive Squares Baseline
    // =========================================================================
    static Slp buildBaseline(int maxGates) {
        Builder b = new Builder();
        Set<Long> roots = new HashSet<>();
        if (maxGates <= 1) {
            int p = b.mulFactor(-1, Builder.X);
            roots.add(0L);
            return b.build(p, roots);
        }
        int x2 = b.sq(Builder.X);
        int prod = b.mulFactor(-1, b.sub(x2, Builder.ONE));
        roots.add(1L); roots.add(-1L);
        int jReg = Builder.ONE;
        long j = 1;
        while (b.gateCount() + 4 <= maxGates) {
            jReg = b.add(jReg, Builder.ONE);
            j++;
            int j2 = b.sq(jReg);
            prod = b.mulFactor(prod, b.sub(x2, j2));
            roots.add(j); roots.add(-j);
        }
        if (b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, Builder.X);
            roots.add(0L);
        }
        return b.build(prod, roots);
    }

    // =========================================================================
    // Construction 2: Finite-Difference Quadratics (d = 2, Q(x) = x(x - 1))
    // =========================================================================
    static Slp buildFiniteDiff(int maxGates) {
        Builder b = new Builder();
        Set<Long> roots = new HashSet<>();
        int x = Builder.X, one = Builder.ONE;
        if (maxGates <= 1) {
            roots.add(0L);
            return b.build(b.mulFactor(-1, x), roots);
        }
        if (maxGates == 2) {
            int p = b.mulFactor(-1, x);
            p = b.mulFactor(p, b.sub(x, one));
            roots.add(0L); roots.add(1L);
            return b.build(p, roots);
        }
        int two = b.add(one, one);
        int q = b.mul(x, b.sub(x, one));
        int prod = b.mulFactor(-1, q);
        roots.add(0L); roots.add(1L);

        int curFac = q;
        long k = 0;
        if (b.gateCount() + 2 <= maxGates) {
            curFac = b.sub(q, two);
            prod = b.mulFactor(prod, curFac);
            k = 1;
            roots.add(-1L); roots.add(2L);
        }
        int step = two;
        while (b.gateCount() + 3 <= maxGates) {
            step = b.add(step, two);
            curFac = b.sub(curFac, step);
            prod = b.mulFactor(prod, curFac);
            k++;
            roots.add(-k); roots.add(k + 1);
        }
        if (k >= 2 && b.gateCount() + 2 <= maxGates && !roots.contains(2 * k)) {
            prod = b.mulFactor(prod, b.sub(x, step));
            roots.add(2 * k);
        }
        return b.build(prod, roots, "Finite-Difference d=2, k=" + k);
    }

    // =========================================================================
    // Construction 3: Monic Gaussian Norm Fibers in Z[i] (d = 4, 2-norm baseline)
    // =========================================================================
    static Slp buildGaussianD4(int maxGates) {
        Slp best = buildFiniteDiff(maxGates);
        if (maxGates < 32) return best;
        long[] cands = {325L, 5525L};
        for (long a : cands) {
            Slp cand = buildGaussianForA(maxGates, a);
            if (cand != null && cand.claimedRoots.length > best.claimedRoots.length) best = cand;
        }
        return best;
    }

    static Slp buildGaussianForA(int maxGates, long a) {
        List<long[]> pairs = new ArrayList<>();
        for (long u = 1; u * u < a; u++) {
            long rem = a - u * u;
            long v = (long) Math.sqrt(rem);
            if (v > u && v * v == rem) pairs.add(new long[]{u, v});
        }
        List<long[]> compat = new ArrayList<>();
        Set<Long> odd = new HashSet<>();
        for (long[] p : pairs) {
            long r1 = p[0] + p[1], r2 = p[1] - p[0];
            long o1 = r1 >> Long.numberOfTrailingZeros(r1);
            long o2 = r2 >> Long.numberOfTrailingZeros(r2);
            if (o1 != o2 && !odd.contains(o1) && !odd.contains(o2)) {
                compat.add(p);
                odd.add(o1); odd.add(o2);
            }
        }
        if (compat.isEmpty()) return null;
        Builder b = new Builder();
        Set<Long> roots = new HashSet<>();
        int x2 = b.sq(Builder.X);
        int two = b.add(Builder.ONE, Builder.ONE);
        int four = b.sq(two);
        int sixteen = b.sq(four);

        int regA = b.buildInt(a);
        int M = compat.size();
        int[] regD2 = new int[M];
        for (int j = 0; j < M; j++) {
            long u = compat.get(j)[0], v = compat.get(j)[1];
            long u2 = u + v, v2 = v - u;
            long halfDiff = (u2 * u2 - v2 * v2) / 2;
            regD2[j] = b.sq(b.buildInt(halfDiff));
        }

        int prod = -1;
        long scale = 1L;
        boolean first = true;
        while (scale < (1L << 52)) {
            int need = first ? (1 + 2 * M) : (3 + 3 * M);
            if (b.gateCount() + need > maxGates) break;
            if (!first) {
                regA = b.mul(regA, four);
                for (int j = 0; j < M; j++) regD2[j] = b.mul(regD2[j], sixteen);
            }
            int Q = b.sq(b.sub(x2, regA));
            for (int j = 0; j < M; j++) {
                prod = b.mulFactor(prod, b.sub(Q, regD2[j]));
                long u = compat.get(j)[0], v = compat.get(j)[1];
                long r1 = (u + v) * scale, r2 = (v - u) * scale;
                roots.add(r1); roots.add(-r1);
                roots.add(r2); roots.add(-r2);
            }
            first = false;
            scale <<= 1;
        }
        if (prod < 0) return null;
        if (b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, Builder.X);
            roots.add(0L);
        }
        return b.build(prod, roots, "Gaussian a=" + a + ", M=" + M);
    }

    // =========================================================================
    // Construction 4: Complete 36-Gate Taxicab Witness (25 const + 11 poly)
    // =========================================================================
    static Slp buildTaxicab1729Complete() {
        Builder b = new Builder();
        int x = Builder.X, one = Builder.ONE;

        int two = b.add(one, one);           // 1  (r2  = 2)
        int four = b.sq(two);                // 2  (r3  = 4)
        int eight = b.mul(two, four);        // 3  (r4  = 8)
        int ten = b.add(eight, two);         // 4  (r5  = 10)
        int twelve = b.add(eight, four);     // 5  (r6  = 12)
        int eleven = b.sub(twelve, one);     // 6  (r7  = 11)
        int c44 = b.mul(four, eleven);       // 7  (r8  = 44)
        int k4 = b.sub(c44, one);            // 8  (r9  = 43)
        int c42 = b.sub(k4, one);            // 9  (r10 = 42)
        int c144 = b.sq(twelve);             // 10 (r11 = 144)
        int k2 = b.add(c144, c44);           // 11 (r12 = 188)
        int k3 = b.add(k2, c42);             // 12 (r13 = 230)
        int c120 = b.mul(twelve, ten);       // 13 (r14 = 120)
        int nine = b.add(eight, one);        // 14 (r15 = 9)
        int k1 = b.sub(c120, nine);          // 15 (r16 = 111)
        int v1 = b.mul(k1, c120);            // 16 (r17 = 13320)
        int v1_sq = b.sq(v1);                // 17 (r18 = 177422400)
        int v2 = b.mul(k2, c120);            // 18 (r19 = 22560)
        int v2_sq = b.sq(v2);                // 19 (r20 = 508953600)
        int v3 = b.mul(k3, c120);            // 20 (r21 = 27600)
        int v3_sq = b.sq(v3);                // 21 (r22 = 761760000)
        int v4 = b.mul(k4, c120);            // 22 (r23 = 5160)
        int v4_sq = b.sq(v4);                // 23 (r24 = 26625600)
        int c1728 = b.mul(twelve, c144);     // 24 (r25 = 1728)
        int a = b.add(c1728, one);           // 25 (r26 = 1729)

        int x2 = b.sq(x);                    // 26 (r27 = x^2)
        int t1 = b.sub(x2, a);               // 27 (r28 = x^2 - 1729)
        int q1 = b.sq(t1);                   // 28 (r29 = (x^2 - 1729)^2)
        int Q = b.mul(x2, q1);               // 29 (r30 = x^2*(x^2 - 1729)^2)

        int f1 = b.sub(Q, v1_sq);            // 30 (r31)
        int f2 = b.sub(Q, v2_sq);            // 31 (r32)
        int f3 = b.sub(Q, v3_sq);            // 32 (r33)
        int f4 = b.sub(Q, v4_sq);            // 33 (r34)
        b.factorRegs.add(f1); b.factorRegs.add(f2); b.factorRegs.add(f3); b.factorRegs.add(f4);
        int m1 = b.mul(f1, f2);              // 34 (r35)
        int m2 = b.mul(f3, f4);              // 35 (r36)
        int prod = b.mul(m1, m2);            // 36 (r37)

        Set<Long> roots = new HashSet<>();
        long[] base = {3, 8, 15, 23, 25, 32, 37, 40, 43, 45, 47, 48};
        for (long r : base) { roots.add(r); roots.add(-r); }
        return b.build(prod, roots, "a=1729, M=4, K=1, C_const=25, poly=11, total=36");
    }

    // =========================================================================
    // Shared Eisenstein Fiber / MIS / 6-Tier Constant-DAG Engine
    // =========================================================================
    static final class Fiber {
        final long Y;
        final long[] roots;
        Fiber(long Y, long[] roots) { this.Y = Y; this.roots = roots; }
    }

    static final class MisResult {
        final List<Fiber> selected;
        final int rawCount, validCount, edgeCount, nodesVisited;
        final boolean provenOptimal;
        MisResult(List<Fiber> selected, int rawCount, int validCount, int edgeCount, int nodesVisited, boolean provenOptimal) {
            this.selected = selected;
            this.rawCount = rawCount;
            this.validCount = validCount;
            this.edgeCount = edgeCount;
            this.nodesVisited = nodesVisited;
            this.provenOptimal = provenOptimal;
        }
    }

    static final long[] EISENSTEIN_CANDIDATES = {
        7L, 13L, 19L, 31L, 37L, 43L, 49L, 61L, 67L, 73L, 79L, 91L, 97L, 103L, 109L,
        133L, 139L, 151L, 163L, 169L, 181L, 193L, 199L, 211L, 217L, 247L, 301L,
        391L, 403L, 481L, 559L, 703L, 1183L, 1729L, 2821L, 3367L, 3913L,
        4123L, 4921L, 5551L, 6097L, 6643L, 7189L, 7657L, 8029L, 8281L,
        9139L, 9331L, 10621L, 12103L, 14911L, 22477L, 53599L, 63973L,
        74347L, 104377L, 105469L, 124303L, 152551L, 177289L, 283309L,
        329251L, 1983163L, 2304757L, 2750839L, 3267539L, 3856189L,
        85276009L, 120950509L, 132852709L, 144754909L, 5201836549L, 5713492603L
    };

    static List<Fiber> findEisensteinFibers(long a) {
        List<Fiber> fibers = new ArrayList<>();
        for (long u = 1; u * u < a; u++) {
            long disc = 4 * a - 3 * u * u;
            if (disc < 0) break;
            long s = (long) Math.sqrt(disc);
            if (s * s == disc) {
                long num = s - u;
                if (num > 0 && (num & 1) == 0) {
                    long v = num >> 1;
                    if (u > v && v > 0) {
                        long w = u + v;
                        fibers.add(new Fiber(u * v * w, new long[]{u, v, w}));
                    }
                }
            }
        }
        fibers.sort(Comparator.comparingLong(f -> f.roots[1]));
        return fibers;
    }

    static long oddPart(long n) { return n >> Long.numberOfTrailingZeros(n); }

    static long misBestMask;
    static int misBestCount, misStepCount;

    static MisResult findMaxCompatibleFibers(List<Fiber> rawFibers) {
        List<Fiber> valid = new ArrayList<>();
        List<long[]> oddList = new ArrayList<>();
        for (Fiber fib : rawFibers) {
            long o0 = oddPart(fib.roots[0]), o1 = oddPart(fib.roots[1]), o2 = oddPart(fib.roots[2]);
            if (o0 != o1 && o0 != o2 && o1 != o2) {
                valid.add(fib);
                oddList.add(new long[]{o0, o1, o2});
            }
        }
        int n = Math.min(valid.size(), 60);
        if (n <= 1) return new MisResult(valid, rawFibers.size(), valid.size(), 0, 1, true);
        long[] conflict = new long[n];
        int edges = 0;
        for (int i = 0; i < n; i++) {
            long[] oi = oddList.get(i);
            for (int j = i + 1; j < n; j++) {
                long[] oj = oddList.get(j);
                if (oi[0] == oj[0] || oi[0] == oj[1] || oi[0] == oj[2]
                 || oi[1] == oj[0] || oi[1] == oj[1] || oi[1] == oj[2]
                 || oi[2] == oj[0] || oi[2] == oj[1] || oi[2] == oj[2]) {
                    conflict[i] |= (1L << j);
                    conflict[j] |= (1L << i);
                    edges++;
                }
            }
        }
        misBestMask = 0; misBestCount = 0; misStepCount = 0;
        misSearch(0, 0L, 0L, conflict, n);
        List<Fiber> res = new ArrayList<>();
        for (int i = 0; i < n; i++) if ((misBestMask & (1L << i)) != 0) res.add(valid.get(i));
        boolean optimal = (valid.size() <= 60) && (misStepCount <= 25000);
        return new MisResult(res, rawFibers.size(), valid.size(), edges, misStepCount, optimal);
    }

    static void misSearch(int i, long curMask, long forbidden, long[] conflict, int n) {
        if (++misStepCount > 25000) return;
        if (Long.bitCount(curMask) + (n - i) <= misBestCount) return;
        if (i == n) {
            int cnt = Long.bitCount(curMask);
            if (cnt > misBestCount) { misBestCount = cnt; misBestMask = curMask; }
            return;
        }
        if ((forbidden & (1L << i)) == 0) misSearch(i + 1, curMask | (1L << i), forbidden | conflict[i], conflict, n);
        misSearch(i + 1, curMask, forbidden, conflict, n);
    }

    static String formatFiberDetails(long a, List<Fiber> fibers, MisResult mis, String ledger) {
        StringBuilder sb = new StringBuilder();
        sb.append("    Ledger: ").append(ledger).append("\n");
        sb.append(String.format("    MIS: raw=%d, valid=%d, |E_conf|=%d, selected=%d, nodes=%d, optimal=%b%n",
                mis.rawCount, mis.validCount, mis.edgeCount, fibers.size(), mis.nodesVisited, mis.provenOptimal));
        sb.append("    Fibers (u,v,w) -> Y [odd parts]:\n");
        for (int i = 0; i < fibers.size(); i++) {
            Fiber f = fibers.get(i);
            sb.append(String.format("      f%d: (%d, %d, %d) -> Y=%d [odd: %d, %d, %d]%n",
                    i + 1, f.roots[0], f.roots[1], f.roots[2], f.Y,
                    oddPart(f.roots[0]), oddPart(f.roots[1]), oddPart(f.roots[2])));
        }
        return sb.toString();
    }

    static int getOrCreate(long val, Map<Long, Integer> cache, Builder b) {
        Integer reg = cache.get(val);
        if (reg != null) return reg;
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            Integer r2 = cache.get(val - e1.getKey());
            if (r2 != null) { int res = b.add(e1.getValue(), r2); cache.put(val, res); return res; }
        }
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            Integer r2 = cache.get(e1.getKey() - val);
            if (r2 != null) { int res = b.sub(e1.getValue(), r2); cache.put(val, res); return res; }
        }
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long v1 = e1.getKey();
            if (v1 > 1 && val % v1 == 0) {
                long need = val / v1;
                Integer r2 = cache.get(need);
                if (r2 != null) {
                    int res = (v1 == need) ? b.sq(e1.getValue()) : b.mul(e1.getValue(), r2);
                    cache.put(val, res); return res;
                }
            }
        }
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long c = e1.getKey();
            if (c > 1 && val % c == 0) {
                int rq = getOrCreate(val / c, cache, b);
                int res = (c == val / c) ? b.sq(e1.getValue()) : b.mul(e1.getValue(), rq);
                cache.put(val, res); return res;
            }
        }
        long bestD = -1;
        for (long d = 2; d * d <= val; d++) if (val % d == 0) bestD = d;
        if (bestD > 1) {
            int rd = getOrCreate(bestD, cache, b);
            int rq = getOrCreate(val / bestD, cache, b);
            int res = (bestD == val / bestD) ? b.sq(rd) : b.mul(rd, rq);
            cache.put(val, res); return res;
        }
        for (Map.Entry<Long, Integer> e1 : new ArrayList<>(cache.entrySet())) {
            long diff = val - e1.getKey();
            if (diff > 0 && diff <= 8 && diff < val) {
                int res = b.add(e1.getValue(), getOrCreate(diff, cache, b));
                cache.put(val, res); return res;
            } else if (diff < 0 && diff >= -8 && -diff < val) {
                int res = b.sub(e1.getValue(), getOrCreate(-diff, cache, b));
                cache.put(val, res); return res;
            }
        }
        int r = b.buildInt(val);
        cache.put(val, r);
        return r;
    }

    // =========================================================================
    // Construction 5: Monic Eisenstein d=6 (Constant-Scaling, 3M + 4 gates/step)
    // =========================================================================
    static Slp buildMonicEisenstein(int maxGates) {
        Slp best = buildFiniteDiff(maxGates);
        if (maxGates < 12) return best;
        for (long a : EISENSTEIN_CANDIDATES) {
            if (maxGates <= 32 && a > 2000L) continue;
            if (maxGates <= 64 && a > 20000L) continue;
            if (maxGates <= 128 && a > 300000L) continue;
            if (maxGates <= 256 && a > 5000000L) continue;
            if (maxGates <= 512 && a > 200000000L) continue;

            List<Fiber> raw = findEisensteinFibers(a);
            if (raw.isEmpty()) continue;
            MisResult mis = findMaxCompatibleFibers(raw);
            if (mis.selected.isEmpty()) continue;

            int optM = mis.selected.size();
            int[] tryM = (optM <= 4) ? new int[]{optM}
                       : (optM <= 8) ? new int[]{optM, 7, 6, 5, 4}
                       : (optM <= 16) ? new int[]{optM, 14, 12, 10, 8, 6}
                       : new int[]{optM, 28, 24, 20, 16, 12, 8};
            for (int m : tryM) {
                if (m <= 0 || m > optM) continue;
                Slp cand = buildEisensteinMonicSlp(maxGates, a, mis.selected.subList(0, m), mis);
                if (cand != null && cand.claimedRoots.length > best.claimedRoots.length) best = cand;
            }
        }
        return best;
    }

    static Slp buildEisensteinMonicSlp(int maxGates, long a, List<Fiber> fibers, MisResult mis) {
        int M = fibers.size();
        Builder b = new Builder();
        int x = Builder.X, one = Builder.ONE;
        Set<Long> seen = new HashSet<>();

        int x2 = b.sq(x);
        int two = b.add(one, one);
        int four = b.sq(two);
        Map<Long, Integer> cache = new LinkedHashMap<>();
        cache.put(1L, one); cache.put(2L, two); cache.put(4L, four);

        int sixteen = (maxGates >= 20) ? b.sq(four) : -1;
        int c64 = (maxGates >= 20) ? b.mul(sixteen, four) : -1;
        if (sixteen >= 0) cache.put(16L, sixteen);
        if (c64 >= 0) cache.put(64L, c64);

        int regA = getOrCreate(a, cache, b);
        int[] regY = new int[M];
        for (int j = 0; j < M; j++) {
            Fiber fib = fibers.get(j);
            long v = fib.roots[1];
            int regYval;
            if (v == 1L) {
                regYval = b.sub(regA, one);
            } else {
                int rv = getOrCreate(v, cache, b);
                Integer rv2Reg = cache.get(v * v);
                int rv2 = (rv2Reg != null) ? rv2Reg : b.sq(rv);
                cache.put(v * v, rv2);
                regYval = b.mul(rv, b.sub(regA, rv2));
            }
            cache.put(fib.Y, regYval);
            regY[j] = b.sq(regYval);
            if (fib.Y <= 3_037_000_499L) {
                cache.put(fib.Y * fib.Y, regY[j]);
            }
        }
        if (b.gateCount() >= maxGates) return null;

        int regS2 = four;
        int regS6 = (c64 >= 0) ? c64 : getOrCreate(64L, cache, b);
        int initGates = b.gateCount(); // Includes x^2, scaling constants, a, and all Y_j^2
        int fullSteps = 0, partialFibs = 0;
        int step0Gates = 0, restStepGates = 0, partialGates = 0;
        long maxBaseRoot = 0;
        for (Fiber f : fibers) for (long r : f.roots) if (r > maxBaseRoot) maxBaseRoot = r;

        int prod = -1;
        long scale = 1L;
        boolean first = true;
        long maxSafeScale = (1L << 58) / maxBaseRoot;

        while (scale <= maxSafeScale) {
            int neededFull = first ? (2 + 2 * M) : (4 + 3 * M);
            if (b.gateCount() + neededFull > maxGates) {
                int remaining = maxGates - b.gateCount();
                if (!first && remaining >= 7) {
                    int kFib = Math.min(M, (remaining - 4) / 3);
                    if (kFib > 0) {
                        int before = b.gateCount();
                        partialFibs = kFib;
                        regA = b.mul(regA, regS2);
                        int Q = b.sq(b.mul(x, b.sub(x2, regA)));
                        for (int j = 0; j < kFib; j++) {
                            regY[j] = b.mul(regY[j], regS6);
                            prod = b.mulFactor(prod, b.sub(Q, regY[j]));
                            for (long br : fibers.get(j).roots) { seen.add(br * scale); seen.add(-br * scale); }
                        }
                        partialGates = b.gateCount() - before;
                    }
                }
                break;
            }
            int before = b.gateCount();
            if (!first) {
                regA = b.mul(regA, regS2);
                for (int j = 0; j < M; j++) regY[j] = b.mul(regY[j], regS6);
            }
            int Q = b.sq(b.mul(x, b.sub(x2, regA)));
            for (int j = 0; j < M; j++) {
                prod = b.mulFactor(prod, b.sub(Q, regY[j]));
                for (long br : fibers.get(j).roots) { seen.add(br * scale); seen.add(-br * scale); }
            }
            if (first) step0Gates = b.gateCount() - before;
            else restStepGates += (b.gateCount() - before);
            fullSteps++;
            first = false;
            scale <<= 1;
        }
        if (prod < 0) return null;

        int beforeSlack = b.gateCount();
        int rootsBeforeSlack = seen.size();
        for (Map.Entry<Long, Integer> e : new ArrayList<>(cache.entrySet())) {
            long val = e.getKey();
            if (val <= 0 || val > 1_000_000_000_000_000L) continue;
            long s = (long) Math.sqrt(val);
            if (s * s == val && s > 0 && !seen.contains(s) && !seen.contains(-s) && b.gateCount() + 2 <= maxGates) {
                prod = b.mulFactor(prod, b.sub(x2, e.getValue()));
                seen.add(s); seen.add(-s);
            }
        }
        if (!seen.contains(0L) && b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, x);
            seen.add(0L);
        }
        int slackGates = b.gateCount() - beforeSlack;
        int slackRoots = seen.size() - rootsBeforeSlack;

        String meta = String.format("a=%d, M=%d, K=%d (+%d partial), C_init=%d (incl x^2), slack=%dg/+%dr, misNodes=%d",
                a, M, fullSteps, partialFibs, initGates, slackGates, slackRoots, mis.nodesVisited);
        String ledger = String.format("C_init=%d + step0=%d + (K-1)*%d=%d + partial=%d + slack=%d = %d gates",
                initGates, step0Gates, 3 * M + 4, restStepGates, partialGates, slackGates, b.gateCount());
        return b.build(prod, seen, meta, formatFiberDetails(a, fibers, mis, ledger));
    }

    // =========================================================================
    // Construction 6: Dual x-Scaling Eisenstein d=6 (2M + 4 gates/step)
    // =========================================================================
    static Slp buildDualXScaling(int maxGates) {
        Slp best = buildMonicEisenstein(maxGates);
        if (maxGates < 32) return best;
        for (long a : EISENSTEIN_CANDIDATES) {
            if (maxGates <= 32 && a > 2000L) continue;
            if (maxGates <= 64 && a > 20000L) continue;
            if (maxGates <= 128 && a > 300000L) continue;
            if (maxGates <= 256 && a > 5000000L) continue;
            if (maxGates <= 512 && a > 200000000L) continue;

            List<Fiber> raw = findEisensteinFibers(a);
            if (raw.isEmpty()) continue;
            MisResult mis = findMaxCompatibleFibers(raw);
            if (mis.selected.isEmpty()) continue;

            int optM = mis.selected.size();
            int[] tryM = (optM <= 4) ? new int[]{optM}
                       : (optM <= 8) ? new int[]{optM, 7, 6, 5, 4}
                       : (optM <= 16) ? new int[]{optM, 14, 12, 10, 8, 6}
                       : new int[]{optM, 28, 24, 20, 16, 12, 8};
            for (int m : tryM) {
                if (m <= 0 || m > optM) continue;
                Slp cand = buildEisensteinDualSlp(maxGates, a, mis.selected.subList(0, m), mis);
                if (cand != null && cand.claimedRoots.length > best.claimedRoots.length) best = cand;
            }
        }
        return best;
    }

    static Slp buildEisensteinDualSlp(int maxGates, long a, List<Fiber> fibers, MisResult mis) {
        int M = fibers.size();
        long maxBaseRoot = 0;
        for (Fiber f : fibers) for (long r : f.roots) if (r > maxBaseRoot) maxBaseRoot = r;
        int maxSafeE = 0;
        while (maxSafeE < 54 && (maxBaseRoot << (maxSafeE + 1)) < (1L << 60)) maxSafeE++;

        Builder dry = new Builder();
        Map<Long, Integer> dryCache = new LinkedHashMap<>();
        int dOne = Builder.ONE;
        dry.sq(Builder.X);
        int dTwo = dry.add(dOne, dOne);
        int dFour = dry.sq(dTwo);
        dryCache.put(1L, dOne); dryCache.put(2L, dTwo); dryCache.put(4L, dFour);
        int dA = getOrCreate(a, dryCache, dry);
        for (int j = 0; j < M; j++) {
            long v = fibers.get(j).roots[1];
            int yv;
            if (v == 1L) yv = dry.sub(dA, dOne);
            else {
                int rv = getOrCreate(v, dryCache, dry);
                Integer rv2R = dryCache.get(v * v);
                int rv2 = (rv2R != null) ? rv2R : dry.sq(rv);
                dryCache.put(v * v, rv2);
                yv = dry.mul(rv, dry.sub(dA, rv2));
            }
            dryCache.put(fibers.get(j).Y, yv);
            int y2 = dry.sq(yv);
            if (fibers.get(j).Y <= 3_037_000_499L) {
                dryCache.put(fibers.get(j).Y * fibers.get(j).Y, y2);
            }
        }
        int baseSetup = dry.gateCount();
        if (baseSetup + 2 + 2 * M > maxGates) return null;

        int bestE = 0;
        for (int E = 1; E <= maxSafeE; E++) {
            int pow4Cost = (E == 1) ? 0 : (31 - Integer.numberOfLeadingZeros(E)) + (Integer.bitCount(E) - 1);
            int scaleUpfront = pow4Cost + 2 + 1 + M;
            int step0Cost = 2 + 2 * M;
            int restCost = E * (4 + 2 * M);
            if (baseSetup + scaleUpfront + step0Cost + restCost <= maxGates) bestE = E;
            else break;
        }
        if (bestE == 0) return null;

        int E = bestE;
        int partialFibs = 0;
        if (E + 1 <= maxSafeE) {
            int E2 = E + 1;
            int pow4Cost2 = (E2 == 1) ? 0 : (31 - Integer.numberOfLeadingZeros(E2)) + (Integer.bitCount(E2) - 1);
            int scaleUpfront2 = pow4Cost2 + 2 + 1 + M;
            int step0Cost = 2 + 2 * M;
            int fullRest = E * (4 + 2 * M);
            int rem = maxGates - (baseSetup + scaleUpfront2 + step0Cost + fullRest);
            if (rem >= 6) {
                int kPart = Math.min(M, (rem - 4) / 2);
                if (kPart > 0) { E = E2; partialFibs = kPart; }
            }
        }

        Builder b = new Builder();
        int x = Builder.X, one = Builder.ONE;
        Set<Long> seen = new HashSet<>();

        int x2 = b.sq(x);
        int two = b.add(one, one);
        int four = b.sq(two);
        Map<Long, Integer> cache = new LinkedHashMap<>();
        cache.put(1L, one); cache.put(2L, two); cache.put(4L, four);

        int regA = getOrCreate(a, cache, b);
        int[] regY2 = new int[M];
        for (int j = 0; j < M; j++) {
            Fiber fib = fibers.get(j);
            long v = fib.roots[1];
            int regYval;
            if (v == 1L) regYval = b.sub(regA, one);
            else {
                int rv = getOrCreate(v, cache, b);
                Integer rv2Reg = cache.get(v * v);
                int rv2 = (rv2Reg != null) ? rv2Reg : b.sq(rv);
                cache.put(v * v, rv2);
                regYval = b.mul(rv, b.sub(regA, rv2));
            }
            cache.put(fib.Y, regYval);
            regY2[j] = b.sq(regYval);
            if (fib.Y <= 3_037_000_499L) {
                cache.put(fib.Y * fib.Y, regY2[j]);
            }
        }

        int pow4E = b.buildPow(four, E);
        int pow16E = b.sq(pow4E);
        int pow64E = b.mul(pow16E, pow4E);
        int a0 = b.mul(regA, pow4E);
        int[] B = new int[M];
        for (int j = 0; j < M; j++) B[j] = b.mul(regY2[j], pow64E);
        int initGates = b.gateCount(); // Includes x^2, base DAG, 4^E, 64^E, a0, and all B_j

        int prod = -1;
        int z = x2;
        int fullSteps = (partialFibs > 0) ? E : (E + 1);
        int step0Gates = 0, restStepGates = 0, partialGates = 0;
        for (int k = 0; k < fullSteps; k++) {
            int before = b.gateCount();
            if (k > 0) z = b.mul(z, four);
            int t = b.sub(z, a0);
            int Q = b.mul(z, b.sq(t));
            long scale = 1L << (E - k);
            for (int j = 0; j < M; j++) {
                prod = b.mulFactor(prod, b.sub(Q, B[j]));
                for (long br : fibers.get(j).roots) { seen.add(br * scale); seen.add(-br * scale); }
            }
            if (k == 0) step0Gates = b.gateCount() - before;
            else restStepGates += (b.gateCount() - before);
        }
        if (partialFibs > 0) {
            int before = b.gateCount();
            z = b.mul(z, four);
            int t = b.sub(z, a0);
            int Q = b.mul(z, b.sq(t));
            long scale = 1L;
            for (int j = 0; j < partialFibs; j++) {
                prod = b.mulFactor(prod, b.sub(Q, B[j]));
                for (long br : fibers.get(j).roots) { seen.add(br * scale); seen.add(-br * scale); }
            }
            partialGates = b.gateCount() - before;
        }
        if (b.gateCount() > maxGates) return null;

        int beforeSlack = b.gateCount();
        int rootsBeforeSlack = seen.size();
        for (Map.Entry<Long, Integer> e : new ArrayList<>(cache.entrySet())) {
            long val = e.getKey();
            if (val <= 0 || val > 1_000_000_000_000_000L) continue;
            long s = (long) Math.sqrt(val);
            if (s * s == val && s > 0 && !seen.contains(s) && !seen.contains(-s) && b.gateCount() + 2 <= maxGates) {
                prod = b.mulFactor(prod, b.sub(x2, e.getValue()));
                seen.add(s); seen.add(-s);
            }
        }
        if (!seen.contains(0L) && b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, x);
            seen.add(0L);
        }
        int slackGates = b.gateCount() - beforeSlack;
        int slackRoots = seen.size() - rootsBeforeSlack;

        String meta = String.format("a=%d, M=%d, E=%d, K=%d (+%d partial), C_init=%d (incl x^2), slack=%dg/+%dr, misNodes=%d",
                a, M, E, fullSteps, partialFibs, initGates, slackGates, slackRoots, mis.nodesVisited);
        String ledger = String.format("C_init=%d + step0=%d + (K-1)*%d=%d + partial=%d + slack=%d = %d gates",
                initGates, step0Gates, 2 * M + 4, restStepGates, partialGates, slackGates, b.gateCount());
        return b.build(prod, seen, meta, formatFiberDetails(a, fibers, mis, ledger));
    }

    // =========================================================================
    // Benchmark Driver
    // =========================================================================
    static void runGridBenchmark(String name, java.util.function.IntFunction<Slp> gen) {
        double logProd = 0.0, maxRatio = 0.0;
        Map<Integer, Integer> rMap = new LinkedHashMap<>();
        for (int G : BUDGETS) {
            Slp slp = gen.apply(G);
            if (slp.gateCount() > G) throw new IllegalStateException(name + " exceeded G=" + G);
            int exactRoots = certifyExact(slp, G <= 32);
            rMap.put(G, exactRoots);
            double ratio = (double) exactRoots / G;
            logProd += Math.log(Math.max(ratio, 1e-9));
            if (ratio > maxRatio) maxRatio = ratio;
        }
        double geoRatio = Math.exp(logProd / BUDGETS.length);
        System.out.printf("| %-28s | %2d | %2d | %2d | %2d | %2d | %2d | %2d | %3d | %3d | %3d | %4d | %4d | %.4f | %.4f |%n",
                name,
                rMap.get(8), rMap.get(12), rMap.get(16), rMap.get(24), rMap.get(32), rMap.get(48),
                rMap.get(64), rMap.get(96), rMap.get(128), rMap.get(256), rMap.get(512), rMap.get(1024),
                geoRatio, maxRatio);
    }

    public static void main(String[] args) throws Exception {
        System.out.println("=== 1. EXPORTING & RE-AUDITING EXACT WITNESSES (z(f) = deg(f)) ===");
        exportWitness("witness_G8.txt", "Finite-Difference Quadratic Witness (G=8)", buildFiniteDiff(8), true);
        exportWitness("witness_taxicab_1729.txt", "Taxicab a=1729 Complete 4-Fiber SLP (25 const + 11 poly = 36 gates)", buildTaxicab1729Complete(), true);
        exportWitness("witness_G128_monic.txt", "Monic Eisenstein d=6 Witness (G=128)", buildMonicEisenstein(128), false);
        exportWitness("witness_G1024_monic.txt", "Monic Eisenstein d=6 Witness (G=1024)", buildMonicEisenstein(1024), false);
        exportWitness("witness_G128_dual.txt", "Dual x-Scaling Eisenstein d=6 Witness (G=128)", buildDualXScaling(128), false);
        exportWitness("witness_G1024_dual.txt", "Dual x-Scaling Eisenstein d=6 Witness (G=1024)", buildDualXScaling(1024), false);

        System.out.println("\n=== 2. 12-POINT EXACT-CERTIFIED BENCHMARK (MONOTONE FALLBACK ACROSS ALL FAMILIES) ===");
        System.out.println("| Construction                 | r8 |r12 |r16 |r24 |r32 |r48 |r64 | r96 |r128 |r256 | r512 |r1024 | geo    | max r/G|");
        System.out.println("|------------------------------|---:|---:|---:|---:|---:|---:|---:|----:|----:|----:|-----:|-----:|-------:|-------:|");
        runGridBenchmark("Consecutive Squares (d=2)", TauExactCertifier::buildBaseline);
        runGridBenchmark("Finite-Difference (d=2)", TauExactCertifier::buildFiniteDiff);
        runGridBenchmark("Gaussian Fibers (d=4)", TauExactCertifier::buildGaussianD4);
        runGridBenchmark("Monic Eisenstein (d=6)", TauExactCertifier::buildMonicEisenstein);
        runGridBenchmark("Dual x-Scaling (d=6)", TauExactCertifier::buildDualXScaling);
    }
}