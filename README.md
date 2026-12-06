# tau-roots

Constructive lower bounds for Shub–Smale constant-free ring Straight-Line Program (SLP) root-packing ($G \le 1024$) via degree-6 Eisenstein norm fibers, bounded branch-and-bound Maximum Independent Set (MIS) odd-part collision filtering, and shared constant-DAG synthesis.

## Gate Convention

* **Free input registers:** `r0 = 1`, `r1 = x`
* **Primitive gates (cost 1 each):** `ADD (+)`, `SUB (-)`, `MUL (*)` (including squaring)
* **Output:** $f(x) = r_{G+1} \in \mathbb{Z}[x] \setminus \{0\}$

## One-Command Exact Certification

Every reported witness is verified in exact arbitrary-precision `BigInteger` arithmetic (no modular sampling) and exported as an ordered gate list:

```bash
javac src/TauExactCertifier.java
java -Xmx2g -cp src TauExactCertifier
```

## Uniform-Grid Exact-Certified Results ($G \in \{8, \dots, 1024\}$)

| Construction | Score | geo | $r(8)$ | $r(12)$ | $r(16)$ | $r(24)$ | $r(32)$ | $r(48)$ | $r(64)$ | $r(96)$ | $r(128)$ | $r(256)$ | $r(512)$ | $r(1024)$ | $\max r/G$ | $\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Baseline ($x^2 - j^2$) | 0.5326 | 0.5326 | 5 | 7 | 9 | 13 | 17 | 25 | 33 | 49 | 65 | 129 | 257 | 513 | 0.6250 | 0.9846 |
| Wave 2 (Finite-Diff $d=2$) | 0.6778 | 0.6778 | 6 | 8 | 11 | 16 | 22 | 32 | 43 | 64 | 86 | 171 | 342 | 683 | 0.7500 | 0.9952 |
| Wave 3/4 (Gaussian $d=4$) | 0.6747 | 0.6580 | 6 | 8 | 11 | 16 | 22 | 32 | 24 | 49 | 85 | 177 | 449 | 833 | 0.8770 | 1.1272 |
| **Wave 6 (Eisenstein $d=6$)** | **0.9940** | **0.9460** | **6** | **8** | **11** | **16** | **22** | **39** | **56** | **103** | **155** | **360** | **788** | **1,669** | **1.6299** | **1.2540** |

## Exported Standalone Witnesses

* `witnesses/witness_G8.txt` — 8 gates, 6 exact roots (`0.7500` roots/gate)
* `witnesses/witness_taxicab_1729.txt` — 36 gates (25 constant + 11 polynomial), 24 exact roots (`0.6667` roots/gate) | `a=1729, M=4, K=1, C(M)=25`
* `witnesses/witness_G128.txt` — 128 gates, 155 exact roots (`1.2109` roots/gate) | `a=12103, M=5, K=5 (+0 partial), C(M)=35, misNodes=12`
* `witnesses/witness_G1024.txt` — 1,024 gates, 1,669 exact roots (`1.6299` roots/gate) | `a=105469, M=8, K=34 (+6 partial), C(M)=59, misNodes=17`

## Environment & AI Disclosure

* **Java:** OpenJDK `27.0.1.1` (Homebrew, 64-bit Server VM)
* **Evolutionary Framework:** `openevolve` `0.4.1` (Python 3.15, 3 MAP-Elites islands, seed 42)
* **LLM Endpoints:** Google AI Studio (`gemini-3.8-flash`, `gemini-4-hydrogen`; exact parameters in `configs/`)
* **Verification:** All root counts and gate counts are deterministically certified by `TauExactCertifier.java` without relying on LLM reasoning.