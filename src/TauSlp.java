import java.util.*;

/**
 * Immutable Constant-Free Univariate Ring Straight-Line Program (SLP) over Z[x].
 *
 * Register 0 = 1
 * Register 1 = x
 * Gate i (0 <= i < gateCount) writes register (i + 2) using ONLY ADD, SUB, MUL
 * of earlier registers [0 .. i + 1].
 *
 * No divisions, no arbitrary constants, no BGS/wheel library.
 */
public final class TauSlp {
    public static final byte OP_ADD = 0;
    public static final byte OP_SUB = 1;
    public static final byte OP_MUL = 2;

    public final byte[] op;
    public final int[] a;
    public final int[] b;
    public final int gateCount;
    public final int outReg;
    public final long[] hintRoots; // Optional candidate integer roots to verify (strictly checked by evaluator!)

    public TauSlp(byte[] op, int[] a, int[] b, int gateCount, int outReg, long[] hintRoots) {
        if (gateCount < 0 || outReg < 0 || outReg > gateCount + 1) {
            throw new IllegalArgumentException("Invalid SLP outReg=" + outReg + ", gateCount=" + gateCount);
        }
        for (int i = 0; i < gateCount; i++) {
            int maxSrc = i + 1;
            if (a[i] < 0 || a[i] > maxSrc || b[i] < 0 || b[i] > maxSrc) {
                throw new IllegalArgumentException("Invalid DAG edge at gate " + i);
            }
            if (op[i] < 0 || op[i] > 2) {
                throw new IllegalArgumentException("Invalid op at gate " + i);
            }
        }
        this.op = op;
        this.a = a;
        this.b = b;
        this.gateCount = gateCount;
        this.outReg = outReg;
        this.hintRoots = (hintRoots != null) ? hintRoots : new long[0];
    }

    public int gateCount() { return gateCount; }

    public int mulCount() {
        int m = 0;
        for (int i = 0; i < gateCount; i++) if (op[i] == OP_MUL) m++;
        return m;
    }

    /** Evaluates f(x) mod p for a 31-bit prime p (no 64-bit overflow). */
    public long evalMod(long x, long p, long[] regs) {
        regs[0] = 1L;
        long xm = x % p;
        if (xm < 0L) xm += p;
        regs[1] = xm;
        final byte[] ops = this.op;
        final int[] aa = this.a;
        final int[] bb = this.b;
        final int n = this.gateCount;
        for (int i = 0; i < n; i++) {
            long va = regs[aa[i]];
            long vb = regs[bb[i]];
            byte o = ops[i];
            long r;
            if (o == OP_ADD) {
                r = va + vb;
                if (r >= p) r -= p;
            } else if (o == OP_SUB) {
                r = va - vb;
                if (r < 0L) r += p;
            } else {
                r = (va * vb) % p;
            }
            regs[i + 2] = r;
        }
        return regs[outReg];
    }

    /** Minimal raw SLP builder (no pre-built BGS/wheel/FFT primitives). */
    public static final class Builder {
        public static final int ONE = 0;
        public static final int X = 1;

        private byte[] op = new byte[128];
        private int[] a = new int[128];
        private int[] b = new int[128];
        private int size = 0;
        private int zeroReg = -1;
        private final Map<Long, Integer> constCache = new HashMap<>();

        public Builder() {
            constCache.put(1L, ONE);
        }

        public int gateCount() { return size; }

        private int emit(byte o, int ra, int rb) {
            if (size == op.length) {
                int next = op.length << 1;
                op = Arrays.copyOf(op, next);
                a = Arrays.copyOf(a, next);
                b = Arrays.copyOf(b, next);
            }
            op[size] = o;
            a[size] = ra;
            b[size] = rb;
            return (size++) + 2;
        }

        public int zero() {
            if (zeroReg < 0) {
                zeroReg = emit(OP_SUB, ONE, ONE);
                constCache.put(0L, zeroReg);
            }
            return zeroReg;
        }

        public int add(int ra, int rb) {
            if (zeroReg >= 0) {
                if (ra == zeroReg) return rb;
                if (rb == zeroReg) return ra;
            }
            return emit(OP_ADD, ra, rb);
        }

        public int sub(int ra, int rb) {
            if (zeroReg >= 0 && rb == zeroReg) return ra;
            if (ra == rb) return zero();
            return emit(OP_SUB, ra, rb);
        }

        public int mul(int ra, int rb) {
            if (zeroReg >= 0 && (ra == zeroReg || rb == zeroReg)) return zeroReg;
            if (ra == ONE) return rb;
            if (rb == ONE) return ra;
            return emit(OP_MUL, ra, rb);
        }

        public int sq(int ra) { return mul(ra, ra); }

        public int buildInt(long val) {
            if (val < 0L) return sub(zero(), buildInt(-val));
            Integer cached = constCache.get(val);
            if (cached != null) return cached;
            if (val == 0L) return zero();
            if (val == 1L) return ONE;
            int topBit = 63 - Long.numberOfLeadingZeros(val);
            int acc = ONE;
            for (int bit = topBit - 1; bit >= 0; bit--) {
                acc = add(acc, acc);
                if (((val >> bit) & 1L) != 0L) acc = add(acc, ONE);
            }
            constCache.put(val, acc);
            return acc;
        }

        public TauSlp build(int outReg, long... hintRoots) {
            return new TauSlp(
                Arrays.copyOf(op, size),
                Arrays.copyOf(a, size),
                Arrays.copyOf(b, size),
                size,
                outReg,
                hintRoots
            );
        }
    }
}
