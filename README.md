# tau-roots

Constructive lower bounds for Shub–Smale $\{1, x\}$-initialized constant-free ring Straight-Line Program (SLP) root-packing ($G \le 1024$) via degree-6 Eisenstein norm fibers, bounded branch-and-bound Maximum Independent Set (MIS) odd-part collision filtering, deterministic shared constant-DAG synthesis, and non-monic dual $x$-scaling.

## Gate Convention

* **Free input registers:** `r0 = 1`, `r1 = x` ($\tau_{\{1,x\}}(f)$ model; within $+2$ gates of the $\{-1, 0, 1, x\}$ basis under unit-cost $\{+, -, \times\}$ gates since $0 = 1 - 1$ and $-1 = 0 - 1$)

* **Primitive gates (cost 1 each):** `ADD (+)`, `SUB (-)`, `MUL (*)` (including squaring)

* **Output:** $f(x) = r_{G+1} \in \mathbb{Z}[x] \setminus \{0\}$ for $G \ge 1$

## One-Command Symbolic-Leaf Certification & File Re-Certification

Every reported witness is certified via full SLP syntax checks, strict rooted binary `MUL`-tree verification ($T_{\mathrm{int}}$ halting at leaf registers $L$, with no shared internal nodes and no stray input operands outside $L$), exact symbolic ascending-degree `BigInteger[]` leaf expansion from scratch starting at `(r0=1, r1=x)`, exact `BigInteger` root evaluation proving $z(f) = \deg(f)$, and round-trip reparsing and re-certification from the serialized witness file with full 64-character SHA-256 checksums:

```bash
# From the GitHub repository root:
javac src/TauExactCertifier.java && java -Xmx2g -cp src TauExactCertifier

# Or from the arXiv ancillary bundle (anc/):
javac anc/TauExactCertifier.java && java -Xmx2g -cp anc TauExactCertifier
```

*(Software scope note: `TauExactCertifier.java` currently parses serialized root lists through signed 64-bit `long` before converting each root to `BigInteger` for exact Horner evaluation; this covers all $G \le 1024$ witnesses and would parse directly into `BigInteger` for larger roots.)*

## 12-Point Certified Results (Curated 73-Norm Prefix Portfolio)

Note that Monic Gaussian ($d=4$) is an unoptimized 2-norm baseline without constant-DAG sharing, partial levels, or dual $x$-scaling. Cells marked $\dagger$ are inherited from a simpler baseline family in an earlier row at the same budget $G$ (length $\le G$, no dummy padding). Bold marks the winning native construction at each budget. All entries are certified constructive lower bounds over the curated search (not global SLP optima).

| Construction Family | $R(8)$ | $R(12)$ | $R(16)$ | $R(24)$ | $R(32)$ | $R(48)$ | $R(64)$ | $R(96)$ | $R(128)$ | $R(256)$ | $R(512)$ | $R(1024)$ | $R(96)/96$ | $R(1024)/1024$ | Fixed-$M$ / Asymp. | $M\to\infty$ Env. |
| ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- | ----- |
| Consecutive Squares ($d=2$) | 5 | 7 | 9 | 13 | 17 | 25 | 33 | 49 | 65 | 129 | 257 | 513 | 0.5104 | 0.5010 | 0.5000 | 0.5000 |
| Finite-Difference ($d=2$) | **6** | **8** | **11** | **16** | **22** | 32 | 43 | 64 | 86 | 171 | 342 | 683 | 0.6667 | 0.6670 | 0.6667 | 0.6667 |
| Monic Gaussian ($d=4$) | $6^\dagger$ | $8^\dagger$ | $11^\dagger$ | $16^\dagger$ | $22^\dagger$ | $32^\dagger$ | $43^\dagger$ | $64^\dagger$ | $86^\dagger$ | 216 | 469 | 1,033 | $0.6667^\dagger$ | 1.0088 | 1.1429 | 1.3333 |
| Monic Eisenstein ($d=6$) | $6^\dagger$ | $8^\dagger$ | $11^\dagger$ | $16^\dagger$ | $22^\dagger$ | **39** | **56** | 103 | 155 | 360 | 788 | 1,669 | 1.0729 | 1.6299 | 1.7143 | 2.0000 |
| **Dual $x$-Scaling ($d=6$)** | $6^\dagger$ | $8^\dagger$ | $11^\dagger$ | $16^\dagger$ | $22^\dagger$ | $39^\dagger$ | $56^\dagger$ | **121** | **182** | **452** | **1,020** | **2,250** | **1.2604** | **2.1973** | **2.4000** | **3.0000** |

## Exported Standalone Witnesses ($z(f) = \deg(f)$ Proven)

Five-term ledgers list $C_{\mathrm{init}} + \mathrm{step}_0 + (K-1)\cdot\mathrm{perStep} + \mathrm{partial} + \mathrm{slack} = G$, where $C_{\mathrm{init}}$ includes $x^2$. Full 64-character SHA-256 hashes are listed in `witnesses/SHA256SUMS`.

* `witnesses/witness_G8.txt` — 8 gates, 6 roots (`0.7500` r/G) | `sha256=feb6cef497b598c8` | Finite-Difference $d=2, k=2$

* `witnesses/witness_taxicab_1729.txt` — 36 gates (25 const + 11 poly), 24 roots (`0.6667` r/G) | `sha256=5f3672f84b525ce7` | Single-scale ($K=1$) `a=1729, M=4`

* `witnesses/witness_G128_monic.txt` — 128 gates, 155 roots (`1.2109` r/G) | `sha256=a4e690cfa65afe45` | `35 + 12 + 4(19) + 0 + 5 = 128` (`a=12103, M=5, K=5`)

* `witnesses/witness_G1024_monic.txt` — 1,024 gates, 1,669 roots (`1.6299` r/G) | `sha256=014949f755c7fabf` | `59 + 18 + 33(28) + 22 + 1 = 1024` (`a=105469, M=8, K=34`)

* `witnesses/witness_G128_dual.txt` — 128 gates, 182 roots (`1.4219` r/G) | `sha256=e64af6ca2a8c67cf` | `44 + 12 + 5(14) + 0 + 2 = 128` (`a=12103, M=5, E=5, K=6`)

* `witnesses/witness_G1024_dual.txt` — 1,024 gates, 2,250 roots (`2.1973` r/G) | `sha256=0c8c8ced6bcfa658` | `88 + 18 + 45(20) + 18 + 0 = 1024` (`a=53599, M=8, E=46, K=46`)

## Environment & AI Disclosure

* **Java:** OpenJDK `27.0.1.1` (Homebrew, 64-bit Server VM)

* **Evolutionary Framework:** `openevolve` `0.4.1` (Python 3.15, 3 MAP-Elites islands, seed 42)

* **AI Provenance:** Monic generator mutated via Google AI Studio endpoints (`gemini-3.8-flash`, `gemini-4-hydrogen`); dual $x$-scaling proposed during an AI-assisted technical critique session using a Gemini high-reasoning configuration.

* **Verification:** All root counts, degrees, and gate counts are deterministically certified by `TauExactCertifier.java` via strict product-tree verification, exact symbolic leaf expansion, and round-trip serialized file re-certification without relying on LLM reasoning. Witness regeneration and certification are deterministic under the archived source, configuration, and specified toolchain.