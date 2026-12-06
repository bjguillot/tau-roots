import java.util.*;

/**
 * Modular Screening Evaluator for Evolutionary Search (tau_roots/ — Waves 4-6, G up to 1024).
 *
 * NOTE: This class is the fast modular screening heuristic used to rank candidates during
 * OpenEvolve search. Because |f(x)| can exceed 2^185 at large G, modular evaluation is NOT
 * a formal root certificate. All published witnesses and root counts are independently and
 * deterministically certified in exact BigInteger / symbolic Z[x] arithmetic by
 * TauExactCertifier.java.
 *
 * For each gate budget G in {8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024}:
 *   1. Calls TauCandidateGenerator.generatePoly(G) and enforces slp.gateCount() <= G.
 *   2. Screens f(x) != 0 via 15 modular evaluations (5 pseudorandom points across each of the
 *      first 3 distinct 31-bit primes).
 *   3. Screens candidate integer roots x in Z (dense sweep [-4096, 4096] + up to 500,000
 *      hintRoots), accepting candidates satisfying f(x) == 0 mod all 6 primes (product > 2^185).
 *   4. Computes geo_ratio = geomean(r(G) / G), beta_slope (log-log OLS slope of r(G) vs G for
 *      G >= 32), and combined_score = geo_ratio * (1.0 + 0.20 * max(0.0, beta_slope - 1.0)).
 */
public final class TauEvaluator {

    private static final long[] PRIMES = {
        2_147_483_647L,
        2_147_483_629L,
        2_147_483_587L,
        2_147_483_579L,
        2_147_483_563L,
        2_147_483_549L
    };

    private static final int[] BUDGETS = {8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024};
    private static final int SWEEP_RADIUS = 4096;

    private static boolean isNonZeroPoly(TauSlp slp, long[] regs) {
        SplittableRandom rng = new SplittableRandom(0x5A17_C0DE_1234_5678L);
        for (int pi = 0; pi < 3; pi++) {
            long p = PRIMES[pi];
            for (int t = 0; t < 5; t++) {
                long x = rng.nextLong(1L, p - 1L);
                if (slp.evalMod(x, p, regs) != 0L) return true;
            }
        }
        return false;
    }

    private static boolean isVerifiedRoot(TauSlp slp, long x, long[] regs) {
        for (long p : PRIMES) {
            if (slp.evalMod(x, p, regs) != 0L) return false;
        }
        return true;
    }

    private static int countDistinctRoots(TauSlp slp, long[] regs) {
        Set<Long> roots = new HashSet<>(512);
        long p0 = PRIMES[0];

        // 1. Dense sweep [-SWEEP_RADIUS, SWEEP_RADIUS]
        for (long x = -SWEEP_RADIUS; x <= SWEEP_RADIUS; x++) {
            if (slp.evalMod(x, p0, regs) == 0L) {
                if (isVerifiedRoot(slp, x, regs)) roots.add(x);
            }
        }

        // 2. Verify any hintRoots (for sparse/large integer roots outside [-4096, 4096])
        int maxHints = Math.min(slp.hintRoots.length, 500_000);
        for (int i = 0; i < maxHints; i++) {
            long x = slp.hintRoots[i];
            if (x >= -SWEEP_RADIUS && x <= SWEEP_RADIUS) continue;
            if (slp.evalMod(x, p0, regs) == 0L && isVerifiedRoot(slp, x, regs)) {
                roots.add(x);
            }
        }
        return roots.size();
    }

    public static void main(String[] args) {
        long t0 = System.nanoTime();
        int n = BUDGETS.length;
        int[] rootCounts = new int[n];
        double logProd = 0.0;
        double maxRatio = 0.0;

        System.out.println("----------------------------------------------------------------------------");
        System.out.println("  TauEvaluator (Wave 4) — Direct Shub-Smale Root-Packing (G = 8 .. 1024)");
        System.out.println("----------------------------------------------------------------------------");

        for (int i = 0; i < n; i++) {
            int G = BUDGETS[i];
            TauSlp slp = TauCandidateGenerator.generatePoly(G);
            if (slp == null) {
                fail("Returned null SLP for budget G=" + G);
                return;
            }
            if (slp.gateCount() > G) {
                fail("Gate budget exceeded: used " + slp.gateCount() + " > G=" + G);
                return;
            }
            long[] regs = new long[slp.gateCount() + 2];
            if (!isNonZeroPoly(slp, regs)) {
                fail("Polynomial is identically zero at budget G=" + G);
                return;
            }
            int r = countDistinctRoots(slp, regs);
            rootCounts[i] = r;
            double ratio = (double) r / G;
            if (ratio > maxRatio) maxRatio = ratio;
            logProd += Math.log(Math.max(1e-6, ratio));

            System.out.printf(Locale.ROOT,
                "  G=%-4d | used=%-4d (MUL=%-4d) | distinct_roots=%-6d | r/G=%.4f%n",
                G, slp.gateCount(), slp.mulCount(), r, ratio);
        }

        double geoRatio = Math.exp(logProd / n);

        // Log-log OLS slope beta of log(r) vs log(G) for G >= 32 (indices 4..n-1)
        double sx = 0, sy = 0, sxx = 0, sxy = 0;
        int cnt = 0;
        for (int i = 4; i < n; i++) {
            if (rootCounts[i] <= 0) continue;
            double lx = Math.log(BUDGETS[i]);
            double ly = Math.log(rootCounts[i]);
            sx += lx; sy += ly; sxx += lx * lx; sxy += lx * ly;
            cnt++;
        }
        double betaSlope = (cnt >= 2 && (cnt * sxx - sx * sx) > 1e-12)
            ? (cnt * sxy - sx * sy) / (cnt * sxx - sx * sx)
            : 0.0;

        double combinedScore = geoRatio * (1.0 + 0.20 * Math.max(0.0, betaSlope - 1.0));
        long evalMs = (System.nanoTime() - t0) / 1_000_000L;

        System.out.println("----------------------------------------------------------------------------");
        System.out.printf(Locale.ROOT,
            "  SCORE | combined=%.6f | geo_r/G=%.4f | max_r/G=%.4f | beta=%.4f | %d ms%n",
            combinedScore, geoRatio, maxRatio, betaSlope, evalMs);
        System.out.println("----------------------------------------------------------------------------");

        System.out.printf(Locale.ROOT,
            "{\"passed\":true,\"combined_score\":%.6f,\"geo_ratio\":%.6f,\"max_ratio\":%.6f," +
            "\"beta_slope\":%.6f,\"r_8\":%d,\"r_32\":%d,\"r_128\":%d,\"r_256\":%d,\"r_512\":%d,\"r_1024\":%d,\"eval_ms\":%d}%n",
            combinedScore, geoRatio, maxRatio, betaSlope,
            rootCounts[0], rootCounts[4], rootCounts[8], rootCounts[9], rootCounts[10], rootCounts[11], evalMs);
    }

    private static void fail(String msg) {
        System.out.println("FAIL: " + msg);
        System.out.println("{\"passed\":false,\"combined_score\":0.0,\"error\":\"" + msg.replace("\"", "'") + "\"}");
    }
}
