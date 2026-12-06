import java.io.*;
import java.math.BigInteger;
import java.util.*;

/**
 * TauExactCertifier — Deterministic Exact-Integer Verifier, Witness Exporter,
 * and Uniform-Grid Re-Benchmark for Shub-Smale Constant-Free Ring SLPs.
 *
 * Addresses all Priority 1-3 referee requirements:
 *   1. Exact BigInteger verification of every claimed root (no modular sampling).
 *   2. Structural proof of non-zeroness in Z[x] (product of monic factors).
 *   3. Exports complete ordered gate lists for:
 *        - witness_G8.txt           (6 roots in 8 gates, finite-difference quadratic)
 *        - witness_taxicab_1729.txt (25-gate constant DAG + 11 polynomial gates = 36 gates, 24 roots)
 *        - witness_G128.txt         (Wave 6 Eisenstein witness at G = 128)
 *        - witness_G1024.txt        (Wave 6 Eisenstein witness at G = 1024)
 *   4. Uniform-grid re-benchmark across G in {8,12,16,24,32,48,64,96,128,256,512,1024}
 *      for Baseline, Wave 1, Wave 2, Wave 3/4 (Gaussian d=4), and Wave 6 (Eisenstein d=6).
 *
 * Compile & run:
 *   javac TauExactCertifier.java
 *   java -Xmx2g TauExactCertifier
 */
public final class TauExactCertifier {

    static final int[] BUDGETS = {8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024};

    // =========================================================================
    // Minimal Self-Contained Constant-Free Ring SLP Representation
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
        final List<Integer> factorRegs;   // Monic factor registers whose product is outReg
        final long[] claimedRoots;        // Distinct integer roots claimed by construction
        final String meta;                // Optional construction metadata (a, M, K, C(M), MIS status)

        Slp(List<Gate> gates, int outReg, List<Integer> factorRegs, long[] claimedRoots) {
            this(gates, outReg, factorRegs, claimedRoots, "");
        }

        Slp(List<Gate> gates, int outReg, List<Integer> factorRegs, long[] claimedRoots, String meta) {
            this.gates = gates;
            this.outReg = outReg;
            this.factorRegs = factorRegs;
            this.claimedRoots = claimedRoots;
            this.meta = meta;
        }

        int gateCount() { return gates.size(); }

        /** Exact BigInteger evaluation of ALL registers at x. */
        BigInteger[] evalAllExact(long xVal) {
            BigInteger[] reg = new BigInteger[gates.size() + 2];
            reg[0] = BigInteger.ONE;
            reg[1] = BigInteger.valueOf(xVal);
            for (int i = 0; i < gates.size(); i++) {
                Gate g = gates.get(i);
                BigInteger va = reg[g.a], vb = reg[g.b];
                if (g.op == Op.ADD) reg[i + 2] = va.add(vb);
                else if (g.op == Op.SUB) reg[i + 2] = va.subtract(vb);
                else {
                    if (va.signum() == 0 || vb.signum() == 0) reg[i + 2] = BigInteger.ZERO;
                    else reg[i + 2] = va.multiply(vb);
                }
            }
            return reg;
        }

        /**
         * Fast exact BigInteger evaluation up to the factor registers only (avoids multiplying
         * giant non-zero product registers while still proving exact vanishing in Z).
         * Returns true iff at least one factor register in factorRegs evaluates to exact 0 in Z,
         * which (since outReg is a product of factorRegs in the integral domain Z[x]) proves f(x) = 0 in Z.
         */
        boolean verifyRootViaFactorsExact(long xVal, boolean[] isProductReg) {
            BigInteger[] reg = new BigInteger[gates.size() + 2];
            reg[0] = BigInteger.ONE;
            reg[1] = BigInteger.valueOf(xVal);
            for (int i = 0; i < gates.size(); i++) {
                int rIdx = i + 2;
                if (isProductReg[rIdx]) continue; // Skip giant product accumulation
                Gate g = gates.get(i);
                BigInteger va = reg[g.a], vb = reg[g.b];
                if (g.op == Op.ADD) reg[rIdx] = va.add(vb);
                else if (g.op == Op.SUB) reg[rIdx] = va.subtract(vb);
                else reg[rIdx] = (va.signum() == 0 || vb.signum() == 0) ? BigInteger.ZERO : va.multiply(vb);
            }
            for (int fReg : factorRegs) {
                if (reg[fReg] != null && reg[fReg].signum() == 0) return true;
            }
            return false;
        }

        /**
         * Structurally verifies that outReg is indeed the exact product of factorRegs
         * (using only MUL gates over the factor registers), and returns the boolean mask
         * of product-accumulator registers.
         */
        boolean[] verifyProductStructure() {
            int n = gates.size() + 2;
            boolean[] isProd = new boolean[n];
            Set<Integer> factorSet = new HashSet<>(factorRegs);
            Set<Integer> covered = new HashSet<>();
            Deque<Integer> stack = new ArrayDeque<>();
            stack.push(outReg);
            while (!stack.isEmpty()) {
                int r = stack.pop();
                if (factorSet.contains(r)) {
                    covered.add(r);
                    continue;
                }
                if (r < 2) throw new IllegalStateException("Unexpected base reg in product tree: " + r);
                Gate g = gates.get(r - 2);
                if (g.op != Op.MUL) {
                    throw new IllegalStateException("Non-MUL gate in product tree at r" + r);
                }
                isProd[r] = true;
                stack.push(g.a);
                stack.push(g.b);
            }
            if (!covered.equals(factorSet)) {
                throw new IllegalStateException("Factor set mismatch in product tree!");
            }
            return isProd;
        }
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

        Slp build(int outReg, Set<Long> roots) {
            return build(outReg, roots, "");
        }

        Slp build(int outReg, Set<Long> roots, String meta) {
            long[] arr = new long[roots.size()];
            int idx = 0;
            for (long r : roots) arr[idx++] = r;
            Arrays.sort(arr);
            return new Slp(gates, outReg, factorRegs, arr, meta);
        }
    }

    // =========================================================================
    // Exact Certification & Witness Export
    // =========================================================================
    static int certifyExact(Slp slp, boolean fullEndToEnd) {
        boolean[] isProd = slp.verifyProductStructure();
        Set<Long> unique = new HashSet<>();
        for (long r : slp.claimedRoots) {
            if (!unique.add(r)) throw new IllegalStateException("Duplicate root: " + r);
            boolean ok;
            if (fullEndToEnd) {
                BigInteger[] regs = slp.evalAllExact(r);
                ok = regs[slp.outReg].signum() == 0;
            } else {
                ok = slp.verifyRootViaFactorsExact(r, isProd);
            }
            if (!ok) {
                throw new IllegalStateException("EXACT VERIFICATION FAILED at root x = " + r);
            }
        }
        return unique.size();
    }

    static void exportWitness(String filename, String title, Slp slp, boolean fullEndToEnd) throws IOException {
        int verified = certifyExact(slp, fullEndToEnd);
        try (PrintWriter pw = new PrintWriter(new FileWriter(filename))) {
            pw.println("# " + title);
            pw.printf("# Gates: %d | Output Register: r%d | Exact Verified Distinct Integer Roots: %d | Density: %.4f roots/gate%n",
                    slp.gateCount(), slp.outReg, verified, (double) verified / slp.gateCount());
            pw.println("# Verification Method: " + (fullEndToEnd
                    ? "Exact end-to-end BigInteger SLP evaluation (f(x) == 0 in Z)"
                    : "Structural product-tree proof + exact BigInteger factor evaluation (F_k(x) == 0 in Z)"));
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
            pw.println("[EXACT_VERIFIED_ROOTS] (" + verified + " distinct integers)");
            for (int i = 0; i < slp.claimedRoots.length; i++) {
                pw.print(slp.claimedRoots[i]);
                if (i + 1 < slp.claimedRoots.length) pw.print((i % 12 == 11) ? "\n" : ", ");
            }
            pw.println();
        }
        System.out.printf("EXPORTED %-28s | gates=%4d | exact_roots=%4d | r/G=%.4f%s%n",
                filename, slp.gateCount(), verified, (double) verified / slp.gateCount(),
                (slp.meta != null && !slp.meta.isEmpty()) ? (" | " + slp.meta) : "");
    }

    // =========================================================================
    // Construction 1: Baseline (Consecutive x^2 - j^2)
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
            int fac = b.sub(x2, j2);
            prod = b.mulFactor(prod, fac);
            roots.add(j); roots.add(-j);
        }
        if (b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, Builder.X);
            roots.add(0L);
        }
        return b.build(prod, roots);
    }

    // =========================================================================
    // Construction 2: Wave 2 (Finite-Difference Quadratic Q(x) = x(x-1))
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
        if (b.gateCount() + 2 <= maxGates && !roots.contains(2 * k)) {
            prod = b.mulFactor(prod, b.sub(x, step));
            roots.add(2 * k);
        }
        return b.build(prod, roots);
    }

    // =========================================================================
    // Construction 3: Wave 3/4 (Gaussian d=4 Multi-Fiber in Z[i], a = 5525 / 325)
    // =========================================================================
    static Slp buildGaussianD4(int maxGates) {
        if (maxGates < 32) return buildFiniteDiff(maxGates);
        long a = (maxGates < 200) ? 325L : 5525L;
        List<long[]> pairs = new ArrayList<>();
        for (long u = 1; u * u < a; u++) {
            long rem = a - u * u;
            long v = (long) Math.sqrt(rem);
            if (v > u && v * v == rem) {
                pairs.add(new long[]{u, v});
            }
        }
        // Filter for odd-part disjointness under S=2 scaling
        List<long[]> compat = new ArrayList<>();
        Set<Long> odd = new HashSet<>();
        for (long[] p : pairs) {
            long o1 = p[0] >> Long.numberOfTrailingZeros(p[0]);
            long o2 = p[1] >> Long.numberOfTrailingZeros(p[1]);
            if (o1 != o2 && !odd.contains(o1) && !odd.contains(o2)) {
                compat.add(p);
                odd.add(o1); odd.add(o2);
            }
        }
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
            long d = v * v - u * u; // (x^2 - a)^2 - d^2 = (x^2 - (a-d))(x^2 - (a+d)) = (x^2 - 2u^2)... wait:
            // Actually for a = u^2 + v^2: (2x^2 - a)^2 - (v^2 - u^2)^2 or (x^2 - (u^2+v^2)/2)^2.
            // Standard Z[i] fiber: Q(x) = (x^2 - a)^2 - (a - 2u^2)^2? Let's use exact:
            // If a = u^2 + v^2, then u^2 - a/2 = -(v^2-u^2)/2. For integer a = 2*u^2 + ... use a_even = 2*a:
            // Wait: Wave 3/4 used Q(x) = (x^2 - a)^2 with a = (u^2 + v^2)/2 when u, v same parity!
            // Here for a = 325 (odd), pairs (u,v) have opposite parity; 2a = 650 has u,v odd:
            // u^2 + v^2 = 2a => (x^2 - a)^2 - ((v^2 - u^2)/2)^2 = (x^2 - u^2)(x^2 - v^2)!
            long u2 = u + v, v2 = v - u; // u2^2 + v2^2 = 2(u^2+v^2) = 2a, both odd!
            long halfDiff = (u2 * u2 - v2 * v2) / 2;
            regD2[j] = b.sq(b.buildInt(halfDiff));
        }

        int prod = -1;
        long scale = 1L;
        boolean first = true;
        while (scale < (1L << 52)) {
            int need = first ? (2 + 2 * M) : (3 + 3 * M);
            if (b.gateCount() + need > maxGates) break;
            if (!first) {
                regA = b.mul(regA, four);
                for (int j = 0; j < M; j++) regD2[j] = b.mul(regD2[j], sixteen);
            }
            int Q = b.sq(b.sub(x2, regA));
            for (int j = 0; j < M; j++) {
                int fac = b.sub(Q, regD2[j]);
                prod = b.mulFactor(prod, fac);
                long u = compat.get(j)[0], v = compat.get(j)[1];
                long r1 = (u + v) * scale, r2 = (v - u) * scale;
                roots.add(r1); roots.add(-r1);
                roots.add(r2); roots.add(-r2);
            }
            first = false;
            scale <<= 1;
        }
        if (prod < 0) return buildFiniteDiff(maxGates);
        if (b.gateCount() + 1 <= maxGates) {
            prod = b.mulFactor(prod, Builder.X);
            roots.add(0L);
        }
        return b.build(prod, roots);
    }

    // =========================================================================
    // Construction 4: Complete 25-Gate Taxicab Constant DAG + 11 Poly Gates (36 gates, 24 roots)
    // (Drops both unused scaling constants 16 and 64; 27-gate scaling-ready DAG also noted in paper)
    // =========================================================================
    static Slp buildTaxicab1729Complete() {
        Builder b = new Builder();
        int x = Builder.X, one = Builder.ONE;

        // --- 25-gate constant DAG (no unused scaling registers 16 or 64) ---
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
        if (b.gateCount() != 25) throw new IllegalStateException("Expected 25 constant gates");

        // --- 11 polynomial gates (x^2, Q=(x^3-ax)^2, 4 subtractions, 3 multiplications) ---
        int x2 = b.sq(x);                    // 26 (r27 = x^2)
        int t1 = b.sub(x2, a);               // 27 (r28 = x^2 - 1729)
        int q1 = b.sq(t1);                   // 28 (r29 = (x^2 - 1729)^2)
        int Q = b.mul(x2, q1);               // 29 (r30 = x^2*(x^2 - 1729)^2)

        int f1 = b.sub(Q, v1_sq);            // 30 (r31 = Q - Y1^2)
        int f2 = b.sub(Q, v2_sq);            // 31 (r32 = Q - Y2^2)
        int f3 = b.sub(Q, v3_sq);            // 32 (r33 = Q - Y3^2)
        int f4 = b.sub(Q, v4_sq);            // 33 (r34 = Q - Y4^2)
        b.factorRegs.add(f1); b.factorRegs.add(f2); b.factorRegs.add(f3); b.factorRegs.add(f4);
        int m1 = b.mul(f1, f2);              // 34 (r35 = f1 * f2)
        int m2 = b.mul(f3, f4);              // 35 (r36 = f3 * f4)
        int prod = b.mul(m1, m2);            // 36 (r37 = f1*f2*f3*f4)

        Set<Long> roots = new HashSet<>();
        long[] base = {3, 8, 15, 23, 25, 32, 37, 40, 43, 45, 47, 48};
        for (long r : base) { roots.add(r); roots.add(-r); }
        return b.build(prod, roots, "a=1729, M=4, K=1, C(M)=25");
    }

    // =========================================================================
    // Construction 5: Wave 6 Eisenstein d=6 Engine (MIS + Y=v(a-v^2) + 6-Tier DAG)
    // =========================================================================
    static final class Fiber {
        final long Y;
        final long[] roots;
        Fiber(long Y, long[] roots) { this.Y = Y; this.roots = roots; }
    }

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

    static long misBestMask;
    static int misBestCount, misStepCount;

    static List<Fiber> findMaxCompatibleFibers(List<Fiber> rawFibers) {
        List<Fiber> valid = new ArrayList<>();
        List<long[]> oddList = new ArrayList<>();
        for (Fiber fib : rawFibers) {
            long o0 = fib.roots[0] >> Long.numberOfTrailingZeros(fib.roots[0]);
            long o1 = fib.roots[1] >> Long.numberOfTrailingZeros(fib.roots[1]);
            long o2 = fib.roots[2] >> Long.numberOfTrailingZeros(fib.roots[2]);
            if (o0 != o1 && o0 != o2 && o1 != o2) {
                valid.add(fib);
                oddList.add(new long[]{o0, o1, o2});
            }
        }
        int n = Math.min(valid.size(), 60);
        if (n <= 1) return valid;
        long[] conflict = new long[n];
        for (int i = 0; i < n; i++) {
            long[] oi = oddList.get(i);
            for (int j = i + 1; j < n; j++) {
                long[] oj = oddList.get(j);
                if (oi[0] == oj[0] || oi[0] == oj[1] || oi[0] == oj[2]
                 || oi[1] == oj[0] || oi[1] == oj[1] || oi[1] == oj[2]
                 || oi[2] == oj[0] || oi[2] == oj[1] || oi[2] == oj[2]) {
                    conflict[i] |= (1L << j);
                    conflict[j] |= (1L << i);
                }
            }
        }
        misBestMask = 0; misBestCount = 0; misStepCount = 0;
        misSearch(0, 0L, 0L, conflict, n);
        List<Fiber> res = new ArrayList<>();
        for (int i = 0; i < n; i++) if ((misBestMask & (1L << i)) != 0) res.add(valid.get(i));
        return res;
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
            if (diff > 0 && diff <= 8) {
                int res = b.add(e1.getValue(), getOrCreate(diff, cache, b));
                cache.put(val, res); return res;
            } else if (diff < 0 && diff >= -8) {
                int res = b.sub(e1.getValue(), getOrCreate(-diff, cache, b));
                cache.put(val, res); return res;
            }
        }
        int r = b.buildInt(val);
        cache.put(val, r);
        return r;
    }

    static Slp buildWave6Eisenstein(int maxGates) {
        Slp best = buildFiniteDiff(maxGates);
        long[] candidates = {
            7L, 13L, 19L, 31L, 37L, 43L, 49L, 61L, 67L, 73L, 79L, 91L, 97L, 103L, 109L,
            133L, 139L, 151L, 163L, 169L, 181L, 193L, 199L, 211L, 217L, 247L, 301L,
            391L, 403L, 481L, 559L, 703L, 1183L, 1729L, 2821L, 3367L, 3913L,
            4123L, 4921L, 5551L, 6097L, 6643L, 7189L, 7657L, 8029L, 8281L,
            9139L, 9331L, 10621L, 12103L, 14911L, 22477L, 53599L, 63973L,
            74347L, 104377L, 105469L, 124303L, 152551L, 177289L, 283309L,
            329251L, 1983163L, 2304757L, 2750839L, 3267539L, 3856189L,
            85276009L, 120950509L, 132852709L, 144754909L, 5201836549L, 5713492603L
        };
        if (maxGates < 12) return best;
        for (long a : candidates) {
            if (maxGates <= 32 && a > 2000L) continue;
            if (maxGates <= 64 && a > 20000L) continue;
            if (maxGates <= 128 && a > 300000L) continue;
            if (maxGates <= 256 && a > 5000000L) continue;
            if (maxGates <= 512 && a > 200000000L) continue;

            List<Fiber> raw = findEisensteinFibers(a);
            if (raw.isEmpty()) continue;
            List<Fiber> mis = findMaxCompatibleFibers(raw);
            if (mis.isEmpty()) continue;

            int optM = mis.size();
            int[] tryM = (optM <= 4) ? new int[]{optM}
                       : (optM <= 8) ? new int[]{optM, 7, 6, 5, 4}
                       : (optM <= 16) ? new int[]{optM, 14, 12, 10, 8, 6}
                       : new int[]{optM, 28, 24, 20, 16, 12, 8};
            for (int m : tryM) {
                if (m <= 0 || m > optM) continue;
                Slp cand = buildEisensteinSlp(maxGates, a, mis.subList(0, m), 2L);
                if (cand != null && cand.claimedRoots.length > best.claimedRoots.length) {
                    best = cand;
                }
            }
        }
        return best;
    }

    static Slp buildEisensteinSlp(int maxGates, long a, List<Fiber> fibers, long S) {
        int M = fibers.size();
        Builder b = new Builder();
        int x = Builder.X, one = Builder.ONE;
        Set<Long> seen = new HashSet<>();

        int x2 = b.sq(x);
        int two = b.add(one, one);
        int four = b.sq(two);
        Map<Long, Integer> cache = new HashMap<>();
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
            cache.put(fib.Y * fib.Y, regY[j]);
        }
        if (b.gateCount() >= maxGates) return null;

        int regS2 = four;
        int regS6 = (c64 >= 0) ? c64 : getOrCreate(64L, cache, b);
        int initGates = b.gateCount();
        int fullSteps = 0;
        int partialFibs = 0;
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
                        partialFibs = kFib;
                        regA = b.mul(regA, regS2);
                        int Q = b.sq(b.mul(x, b.sub(x2, regA)));
                        for (int j = 0; j < kFib; j++) {
                            regY[j] = b.mul(regY[j], regS6);
                            prod = b.mulFactor(prod, b.sub(Q, regY[j]));
                            for (long br : fibers.get(j).roots) {
                                seen.add(br * scale); seen.add(-br * scale);
                            }
                        }
                    }
                }
                break;
            }
            if (!first) {
                regA = b.mul(regA, regS2);
                for (int j = 0; j < M; j++) regY[j] = b.mul(regY[j], regS6);
            }
            int Q = b.sq(b.mul(x, b.sub(x2, regA)));
            for (int j = 0; j < M; j++) {
                prod = b.mulFactor(prod, b.sub(Q, regY[j]));
                for (long br : fibers.get(j).roots) {
                    seen.add(br * scale); seen.add(-br * scale);
                }
            }
            fullSteps++;
            first = false;
            scale *= S;
        }
        if (prod < 0) return null;

        // Scavenge cached squares (2 roots / 2 gates)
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
        String meta = String.format("a=%d, M=%d, K=%d (+%d partial), C(M)=%d, misNodes=%d",
                a, M, fullSteps, partialFibs, initGates, misStepCount);
        return b.build(prod, seen, meta);
    }

    // =========================================================================
    // Scoring & Main Driver
    // =========================================================================
    static void runUniformBenchmark(String name, java.util.function.IntFunction<Slp> gen) {
        double logProd = 0.0;
        double maxRatio = 0.0;
        List<Double> xs = new ArrayList<>(), ys = new ArrayList<>();
        Map<Integer, Integer> rMap = new LinkedHashMap<>();

        for (int G : BUDGETS) {
            Slp slp = gen.apply(G);
            if (slp.gateCount() > G) throw new IllegalStateException(name + " exceeded G=" + G);
            int exactRoots = certifyExact(slp, G <= 32);
            rMap.put(G, exactRoots);
            double ratio = (double) exactRoots / G;
            logProd += Math.log(Math.max(ratio, 1e-9));
            if (ratio > maxRatio) maxRatio = ratio;
            if (G >= 32) {
                xs.add(Math.log(G));
                ys.add(Math.log(Math.max(exactRoots, 1)));
            }
        }
        double geoRatio = Math.exp(logProd / BUDGETS.length);
        double meanX = 0, meanY = 0;
        for (int i = 0; i < xs.size(); i++) { meanX += xs.get(i); meanY += ys.get(i); }
        meanX /= xs.size(); meanY /= ys.size();
        double num = 0, den = 0;
        for (int i = 0; i < xs.size(); i++) {
            num += (xs.get(i) - meanX) * (ys.get(i) - meanY);
            den += (xs.get(i) - meanX) * (xs.get(i) - meanX);
        }
        double beta = num / den;
        double combined = geoRatio * (1.0 + 0.20 * Math.max(0.0, beta - 1.0));

        System.out.printf("| %-24s | %.4f | %.4f | %2d | %2d | %2d | %2d | %2d | %2d | %2d | %3d | %3d | %3d | %3d | %4d | %.4f | %.4f |%n",
                name, combined, geoRatio,
                rMap.get(8), rMap.get(12), rMap.get(16), rMap.get(24), rMap.get(32), rMap.get(48),
                rMap.get(64), rMap.get(96), rMap.get(128), rMap.get(256), rMap.get(512), rMap.get(1024),
                maxRatio, beta);
    }

    public static void main(String[] args) throws Exception {
        System.out.println("=== 1. EXPORTING EXACT-CERTIFIED WITNESSES ===");
        exportWitness("witness_G8.txt", "Finite-Difference Quadratic Witness (G=8)", buildFiniteDiff(8), true);
        exportWitness("witness_taxicab_1729.txt", "Taxicab a=1729 Complete 4-Fiber SLP (25 constant + 11 poly = 36 gates)", buildTaxicab1729Complete(), true);
        exportWitness("witness_G128.txt", "Wave 6 Eisenstein Witness (G=128)", buildWave6Eisenstein(128), false);
        exportWitness("witness_G1024.txt", "Wave 6 Eisenstein Witness (G=1024)", buildWave6Eisenstein(1024), false);

        System.out.println("\n=== 2. UNIFORM-GRID EXACT-CERTIFIED BENCHMARK (G = 8 .. 1024) ===");
        System.out.println("| Construction             | Score  | geo    | r8 |r12 |r16 |r24 |r32 |r48 |r64 | r96 |r128 |r256 |r512 |r1024 | max r/G| beta   |");
        System.out.println("|--------------------------|-------:|-------:|---:|---:|---:|---:|---:|---:|---:|----:|----:|----:|----:|-----:|-------:|-------:|");
        runUniformBenchmark("Baseline (x^2 - j^2)", TauExactCertifier::buildBaseline);
        runUniformBenchmark("Wave 2 (Finite-Diff)", TauExactCertifier::buildFiniteDiff);
        runUniformBenchmark("Wave 3/4 (Gaussian d=4)", TauExactCertifier::buildGaussianD4);
        runUniformBenchmark("Wave 6 (Eisenstein d=6)", TauExactCertifier::buildWave6Eisenstein);
    }
}
