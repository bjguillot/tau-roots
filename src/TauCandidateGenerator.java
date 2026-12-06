import java.util.*;

/**
 * Evolvable Candidate Generator for Direct Shub-Smale Root-Packing (tau_roots/ — Wave 6).
 *
 * Wave 5 broke the d=4 Gaussian ceiling (1.333 roots/gate) by discovering the d=6 Eisenstein
 * family Q(x) = (x^3 - a*x)^2 with odd-part collision filtering, reaching 1,435 distinct integer
 * roots in 1,024 gates (1.4014 roots/gate, beta = 1.2262).
 *
 * Wave 6 Goal: Push past 1.80 -> 2.00+ roots/gate (r_1024 > 1,800..2,048+) by:
 *   1. Compressing constant-DAG setup for high-M Eisenstein bases (shared addition chains / factoring).
 *   2. Discovering degree-8 / degree-10 / degree-12 multi-fiber families (e.g., Q(x) = (x^4 - a*x^2 + b)^2,
 *      Prouhet-Tarry-Escott polynomials, or cyclotomic norms) that break the d=6 ceiling of 2.00 roots/gate!
 */
public final class TauCandidateGenerator {

    // EVOLVE-BLOCK-START
    public static TauSlp generatePoly(int maxGates) {
        int fbRoots = countFallbackRoots(maxGates);

        // Rich candidate set: 1-prime through 7-prime Eisenstein bases (up to 64 fibers)
        long[] candidates = {
            7L, 13L, 19L, 31L, 37L, 43L, 49L, 61L, 67L, 73L, 79L, 91L, 97L, 103L, 109L,
            133L, 139L, 151L, 163L, 169L, 181L, 193L, 199L, 211L, 217L, 247L, 301L,
            391L, 403L, 481L, 559L, 703L, 1183L, 1729L, 2821L, 3367L, 3913L,
            4123L, 4921L, 5551L, 6097L, 6643L, 7189L, 7657L, 8029L, 8281L,
            9139L, 9331L, 10621L, 12103L, 14911L, 22477L, 53599L, 63973L,
            74347L, 104377L, 105469L, 124303L, 152551L, 177289L, 283309L,
            329251L, 1983163L, 2304757L, 2750839L, 3267539L, 3856189L,
            85276009L, 120950509L, 120972943L, 132852709L, 132871921L,
            144754909L, 144770899L, 5201836549L, 5713492603L
        };
        CandidateResult best = null;

        if (maxGates >= 10) {
            for (long a : candidates) {
                // Adaptive pruning by gate budget
                if (maxGates <= 32 && a > 2000L) continue;
                if (maxGates <= 64 && a > 20000L) continue;
                if (maxGates <= 128 && a > 300000L) continue;
                if (maxGates <= 256 && a > 5000000L) continue;
                if (maxGates <= 512 && a > 200000000L) continue;

                List<Fiber> raw = findFibers(a);
                if (raw.isEmpty()) continue;

                int maxM = raw.size();
                int[] mList;
                if (maxM <= 4) {
                    mList = new int[]{maxM};
                } else if (maxM <= 8) {
                    mList = new int[]{maxM, 7, 6, 5, 4, 3};
                } else if (maxM <= 16) {
                    mList = new int[]{maxM, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4};
                } else if (maxM <= 32) {
                    mList = new int[]{maxM, 30, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8};
                } else {
                    mList = new int[]{maxM, 60, 56, 52, 48, 44, 40, 36, 32, 28, 26, 24, 22, 20, 18, 16, 12, 8};
                }

                long optS = findOptimalScale(raw);
                long[] scalesToTry = (optS >= 5 && optS <= 16)
                    ? new long[]{2L, 4L, 3L, optS}
                    : new long[]{2L, 4L, 3L};

                for (long S : scalesToTry) {
                    for (int m : mList) {
                        if (m <= 0 || m > maxM) continue;
                        List<Fiber> sub = raw.subList(0, m);
                        CandidateResult res = buildMultiFiberDegree6(maxGates, a, sub, S);
                        if (res != null && (best == null || res.rootCount > best.rootCount)) {
                            best = res;
                        }
                    }
                }

                // S = 2 with Maximum Independent Set subset
                List<Fiber> optScale2 = findMaxCompatibleFibers(raw);
                if (!optScale2.isEmpty()) {
                    int optM = optScale2.size();
                    int[] tryM;
                    if (optM <= 4) tryM = new int[]{optM};
                    else if (optM <= 8) tryM = new int[]{optM, 7, 6, 5, 4, 3};
                    else if (optM <= 16) tryM = new int[]{optM, 14, 12, 10, 8, 6, 4};
                    else tryM = new int[]{optM, 28, 24, 20, 16, 12, 8};
                    for (int m : tryM) {
                        if (m <= 0 || m > optM) continue;
                        List<Fiber> sub = optScale2.subList(0, m);
                        CandidateResult res = buildMultiFiberDegree6(maxGates, a, sub, 2L);
                        if (res != null && (best == null || res.rootCount > best.rootCount)) {
                            best = res;
                        }
                    }
                }
            }
        }

        if (best == null || best.rootCount < fbRoots) {
            return buildSmallFallback(maxGates);
        }
        return best.slp;
    }

    private static final class CandidateResult {
        final TauSlp slp;
        final int rootCount;
        CandidateResult(TauSlp slp, int rootCount) {
            this.slp = slp;
            this.rootCount = rootCount;
        }
    }

    private static final class Fiber {
        final long Y;
        final long[] roots;
        Fiber(long Y, long[] roots) {
            this.Y = Y;
            this.roots = roots;
        }
    }

    /** Finds all representations a = u^2 + uv + v^2 with u > v > 0 in < 0.05 ms. */
    private static List<Fiber> findFibers(long a) {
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
        // Sort fibers with smallest v first for minimal constant synthesis cost
        fibers.sort(Comparator.comparingLong(f -> f.roots[1]));
        return fibers;
    }

    /**
     * Solves Maximum Independent Set on fiber odd-part conflicts using bitmasks.
     * Roots r1 * 2^k1 == r2 * 2^k2 iff oddPart(r1) == oddPart(r2).
     * Disjoint odd parts guarantee ZERO collisions under S = 2 for ALL steps.
     */
    private static List<Fiber> findMaxCompatibleFibers(List<Fiber> rawFibers) {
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
        int n = valid.size();
        if (n <= 1) return valid;
        if (n > 60) n = 60; // Cap to bitmask capacity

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

        misBestMask = 0;
        misBestCount = 0;
        misStepCount = 0;
        misSearch(0, 0L, 0L, conflict, n);

        List<Fiber> result = new ArrayList<>();
        for (int i = 0; i < n; i++) {
            if ((misBestMask & (1L << i)) != 0) {
                result.add(valid.get(i));
            }
        }
        return result;
    }

    private static long misBestMask = 0;
    private static int misBestCount = 0;
    private static int misStepCount = 0;

    private static void misSearch(int i, long curMask, long forbidden, long[] conflict, int n) {
        if (++misStepCount > 25000) return;
        if (Long.bitCount(curMask) + (n - i) <= misBestCount) return;
        if (i == n) {
            int cnt = Long.bitCount(curMask);
            if (cnt > misBestCount) {
                misBestCount = cnt;
                misBestMask = curMask;
            }
            return;
        }
        if ((forbidden & (1L << i)) == 0) {
            misSearch(i + 1, curMask | (1L << i), forbidden | conflict[i], conflict, n);
        }
        misSearch(i + 1, curMask, forbidden, conflict, n);
    }

    /**
     * Smart constant DAG synthesizer with recursive factorization and small-offset decomposition.
     */
    private static int getOrCreate(long val, Map<Long, Integer> cache, TauSlp.Builder b) {
        Integer reg = cache.get(val);
        if (reg != null) return reg;

        // 1. Direct single-op add from cache
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long v1 = e1.getKey();
            long need = val - v1;
            Integer r2 = cache.get(need);
            if (r2 != null) {
                int res = b.add(e1.getValue(), r2);
                cache.put(val, res);
                return res;
            }
        }

        // 2. Direct single-op sub from cache
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long v1 = e1.getKey();
            long need = v1 - val;
            Integer r2 = cache.get(need);
            if (r2 != null) {
                int res = b.sub(e1.getValue(), r2);
                cache.put(val, res);
                return res;
            }
        }

        // 3. Direct single-op mul or sq from cache
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long v1 = e1.getKey();
            if (v1 > 1 && val % v1 == 0) {
                long need = val / v1;
                Integer r2 = cache.get(need);
                if (r2 != null) {
                    int res = (v1 == need) ? b.sq(e1.getValue()) : b.mul(e1.getValue(), r2);
                    cache.put(val, res);
                    return res;
                }
            }
        }

        // 4. Prefer factor already in cache
        for (Map.Entry<Long, Integer> e1 : cache.entrySet()) {
            long c = e1.getKey();
            if (c > 1 && val % c == 0) {
                int rq = getOrCreate(val / c, cache, b);
                int res = (c == val / c) ? b.sq(e1.getValue()) : b.mul(e1.getValue(), rq);
                cache.put(val, res);
                return res;
            }
        }

        // 5. Recursive factorization into non-trivial divisors (prefer divisor near sqrt)
        long bestD = -1;
        for (long d = 2; d * d <= val; d++) {
            if (val % d == 0) {
                bestD = d;
            }
        }
        if (bestD > 1) {
            int rd = getOrCreate(bestD, cache, b);
            int rq = getOrCreate(val / bestD, cache, b);
            int res = (bestD == val / bestD) ? b.sq(rd) : b.mul(rd, rq);
            cache.put(val, res);
            return res;
        }

        // 6. Small offset from an existing cached value: val = c +- diff (diff <= 8)
        for (Map.Entry<Long, Integer> e1 : new ArrayList<>(cache.entrySet())) {
            long c = e1.getKey();
            long diff = val - c;
            if (diff > 0 && diff <= 8) {
                int rdiff = getOrCreate(diff, cache, b);
                int res = b.add(e1.getValue(), rdiff);
                cache.put(val, res);
                return res;
            } else if (diff < 0 && diff >= -8) {
                int rdiff = getOrCreate(-diff, cache, b);
                int res = b.sub(e1.getValue(), rdiff);
                cache.put(val, res);
                return res;
            }
        }

        int r = b.buildInt(val);
        cache.put(val, r);
        return r;
    }

    /** Finds minimal scale S >= 2 that eliminates all cross-step root collisions. */
    private static long findOptimalScale(List<Fiber> fibers) {
        Set<Long> baseRoots = new HashSet<>();
        long maxR = 0;
        for (Fiber f : fibers) {
            for (long r : f.roots) {
                baseRoots.add(r);
                if (r > maxR) maxR = r;
            }
        }
        for (long s = 2; s <= Math.min(1000L, maxR + 2); s++) {
            boolean ok = true;
            for (long r : baseRoots) {
                long curr = r;
                while (curr <= maxR / s) {
                    curr *= s;
                    if (baseRoots.contains(curr)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) break;
            }
            if (ok) return s;
        }
        return -1;
    }

    /**
     * Multi-Fiber Degree-6 family: Q(x) = (x^3 - a*x)^2.
     * Evaluates M size-6 fibers simultaneously per step with collision-free scaling S.
     */
    private static CandidateResult buildMultiFiberDegree6(int maxGates, long a, List<Fiber> fibers, long S) {
        int M = fibers.size();
        if (M == 0 || S < 2) return null;

        TauSlp.Builder b = new TauSlp.Builder();
        int x = TauSlp.Builder.X;
        int one = TauSlp.Builder.ONE;
        List<Long> hints = new ArrayList<>();
        Set<Long> seen = new HashSet<>();

        int x2 = b.sq(x);
        int two = b.add(one, one);
        int four = b.sq(two);

        Map<Long, Integer> cache = new HashMap<>();
        cache.put(1L, one);
        cache.put(2L, two);
        cache.put(4L, four);

        int sixteen = (maxGates >= 20) ? b.sq(four) : -1;
        int c64 = (maxGates >= 20) ? b.mul(sixteen, four) : -1;
        if (sixteen >= 0) cache.put(16L, sixteen);
        if (c64 >= 0) cache.put(64L, c64);

        int regA = getOrCreate(a, cache, b);

        // Single-variable fiber synthesis: Y = v * (a - v^2), Y^2 = (v * (a - v^2))^2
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
                int diff = b.sub(regA, rv2);
                regYval = b.mul(rv, diff);
            }
            cache.put(fib.Y, regYval);
            int y2 = b.sq(regYval);
            regY[j] = y2;
            cache.put(fib.Y * fib.Y, regY[j]);
        }

        if (b.gateCount() >= maxGates) return null;

        int regS2, regS6;
        if (S == 2) {
            regS2 = four;
            regS6 = (c64 >= 0) ? c64 : getOrCreate(64L, cache, b);
        } else if (S == 4) {
            regS2 = (sixteen >= 0) ? sixteen : getOrCreate(16L, cache, b);
            regS6 = b.sq((c64 >= 0) ? c64 : getOrCreate(64L, cache, b));
            cache.put(4096L, regS6);
        } else if (S == 3) {
            int three = getOrCreate(3L, cache, b);
            Integer r9 = cache.get(9L);
            regS2 = (r9 != null) ? r9 : b.sq(three);
            cache.put(9L, regS2);
            int regS3 = b.mul(regS2, three);
            cache.put(27L, regS3);
            regS6 = b.sq(regS3);
            cache.put(729L, regS6);
        } else {
            int regS = getOrCreate(S, cache, b);
            regS2 = b.sq(regS);
            cache.put(S * S, regS2);
            int regS4 = b.sq(regS2);
            cache.put(S * S * S * S, regS4);
            regS6 = b.mul(regS4, regS2);
            cache.put(S * S * S * S * S * S, regS6);
        }

        long maxBaseRoot = 0;
        for (Fiber f : fibers) {
            for (long r : f.roots) {
                if (r > maxBaseRoot) maxBaseRoot = r;
            }
        }

        int prod = -1;
        long scale = 1L;
        boolean first = true;

        // Extended bit-ceiling: safely within |root| < 2^60
        long maxSafeScale = (maxBaseRoot > 0) ? ((1L << 58) / maxBaseRoot) : (1L << 58);

        while (scale <= maxSafeScale) {
            int neededFull = first ? (2 + 2 * M) : (4 + 3 * M);
            if (b.gateCount() + neededFull > maxGates) {
                int remaining = maxGates - b.gateCount();
                if (first) {
                    if (remaining >= 4) {
                        int fibersToRun = Math.min(M, (remaining - 2) / 2);
                        if (fibersToRun > 0) {
                            int t = b.sub(x2, regA);
                            int m = b.mul(x, t);
                            int Q = b.sq(m);
                            for (int j = 0; j < fibersToRun; j++) {
                                int fac = b.sub(Q, regY[j]);
                                prod = (prod < 0) ? fac : b.mul(prod, fac);
                                for (long br : fibers.get(j).roots) {
                                    long r = br * scale;
                                    if (seen.add(r) && (r > 4096L || r < -4096L)) hints.add(r);
                                    long nr = -r;
                                    if (seen.add(nr) && (nr > 4096L || nr < -4096L)) hints.add(nr);
                                }
                            }
                        }
                    }
                } else {
                    if (remaining >= 7) {
                        int fibersToRun = Math.min(M, (remaining - 4) / 3);
                        if (fibersToRun > 0) {
                            regA = b.mul(regA, regS2);
                            int t = b.sub(x2, regA);
                            int m = b.mul(x, t);
                            int Q = b.sq(m);
                            for (int j = 0; j < fibersToRun; j++) {
                                regY[j] = b.mul(regY[j], regS6);
                                int fac = b.sub(Q, regY[j]);
                                prod = b.mul(prod, fac);
                                for (long br : fibers.get(j).roots) {
                                    long r = br * scale;
                                    if (seen.add(r) && (r > 4096L || r < -4096L)) hints.add(r);
                                    long nr = -r;
                                    if (seen.add(nr) && (nr > 4096L || nr < -4096L)) hints.add(nr);
                                }
                            }
                        }
                    }
                }
                break;
            }

            if (!first) {
                regA = b.mul(regA, regS2);
                for (int j = 0; j < M; j++) {
                    regY[j] = b.mul(regY[j], regS6);
                }
            }

            int t = b.sub(x2, regA);
            int m = b.mul(x, t);
            int Q = b.sq(m);

            for (int j = 0; j < M; j++) {
                int fac = b.sub(Q, regY[j]);
                prod = (prod < 0) ? fac : b.mul(prod, fac);

                for (long br : fibers.get(j).roots) {
                    long r = br * scale;
                    if (seen.add(r) && (r > 4096L || r < -4096L)) hints.add(r);
                    long nr = -r;
                    if (seen.add(nr) && (nr > 4096L || nr < -4096L)) hints.add(nr);
                }
            }
            first = false;
            scale *= S;
        }

        if (prod < 0) return null;

        // 1. Add slack roots via cheap quadratic sub(x2, r^2) from cached squares (2 roots / 2 gates)
        for (Map.Entry<Long, Integer> entry : new ArrayList<>(cache.entrySet())) {
            long val = entry.getKey();
            int reg = entry.getValue();
            if (val <= 0 || val > 1_000_000_000_000_000L) continue;
            long s = (long) Math.sqrt(val);
            if (s * s == val && s > 0 && !seen.contains(s) && !seen.contains(-s)) {
                if (b.gateCount() + 2 <= maxGates) {
                    int fac = b.sub(x2, reg);
                    prod = b.mul(prod, fac);
                    seen.add(s);
                    seen.add(-s);
                    if (s > 4096L) hints.add(s);
                    if (-s < -4096L) hints.add(-s);
                }
            }
        }

        // 2. Add root 0 with remaining odd gate (1 root / 1 gate)
        if (!seen.contains(0L) && b.gateCount() + 1 <= maxGates) {
            prod = b.mul(prod, x);
            seen.add(0L);
        }

        // 3. Fill any remaining slack gates with linear factors from cached integers (1 root / 2 gates)
        for (Map.Entry<Long, Integer> entry : new ArrayList<>(cache.entrySet())) {
            long val = entry.getKey();
            int reg = entry.getValue();
            if (val <= 0 || val > 1_000_000_000L) continue;
            if (!seen.contains(val) && b.gateCount() + 2 <= maxGates) {
                int fac = b.sub(x, reg);
                prod = b.mul(prod, fac);
                seen.add(val);
                if (val > 4096L) hints.add(val);
            }
            if (!seen.contains(-val) && b.gateCount() + 2 <= maxGates) {
                int fac = b.add(x, reg);
                prod = b.mul(prod, fac);
                seen.add(-val);
                if (-val < -4096L) hints.add(-val);
            }
        }

        return new CandidateResult(b.build(prod, toArray(hints)), seen.size());
    }

    private static int countFallbackRoots(int maxGates) {
        if (maxGates <= 1) return 1;
        if (maxGates == 2) return 2;
        int gates = 3;
        int roots = 2;
        if (gates + 2 <= maxGates) { gates += 2; roots += 2; }
        while (gates + 3 <= maxGates) { gates += 3; roots += 2; }
        if (gates + 2 <= maxGates) { roots += 1; }
        return roots;
    }

    private static TauSlp buildSmallFallback(int maxGates) {
        TauSlp.Builder b = new TauSlp.Builder();
        int x = TauSlp.Builder.X;
        int one = TauSlp.Builder.ONE;
        if (maxGates <= 2) {
            return b.build(maxGates == 2 ? b.mul(x, b.sub(x, one)) : x);
        }
        int two = b.add(one, one);
        int q = b.mul(x, b.sub(x, one));
        int prod = q;
        int curFac = q;
        if (b.gateCount() + 2 <= maxGates) {
            curFac = b.sub(q, two);
            prod = b.mul(prod, curFac);
        }
        int step = two;
        while (b.gateCount() + 3 <= maxGates) {
            step = b.add(step, two);
            curFac = b.sub(curFac, step);
            prod = b.mul(prod, curFac);
        }
        if (b.gateCount() + 2 <= maxGates) {
            prod = b.mul(prod, b.sub(x, step));
        }
        return b.build(prod);
    }

    private static long[] toArray(List<Long> list) {
        long[] arr = new long[list.size()];
        for (int i = 0; i < arr.length; i++) arr[i] = list.get(i);
        return arr;
    }
    // EVOLVE-BLOCK-END
}
