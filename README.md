# Two-Term Logarithmic Asymptotics of the Stiff-Fluid Sound Hydrohedron

**Author:** Whetstone Math (`whetstone@outside-context.dev`) · **Date:** December 2026 · **Paper:** [paper/main.pdf](paper/main.pdf) (18 pages)

> **TL;DR.** Under full-disc microcausality $`\operatorname{Im}\omega(k) \le |\operatorname{Im} k|`$ on $`|k| < R`$, the maximal sound attenuation vanishes as $`\delta = 1 - c_s \downarrow 0`$ via the two-term logarithmic law below.
> This rules out a nonzero limiting value of $`R\beta_2`$ in the full-disc analytic class (Heller–Serantes–Spaliński–Withers, *Nature Physics* 2024 / `arXiv:2305.07703v2`, Sec. 4 fn. 2) and exhibits logarithmic enhancement relative to the linear pinching of higher odd coefficients in non-dissipative branches and the linear attenuation ceiling in suitable polynomial hydrodynamic models with bounded $`R\tau_\star`$.

```math
R\,\Gamma_s^{\max}(1 - \delta)
\;=\;
\frac{4}{\pi}\,\delta\ln\frac{1}{\delta}
\;+\;
\frac{4}{\pi}\,\delta\ln\ln\frac{1}{\delta}
\;+\;
O(\delta)
\qquad (\delta = 1 - c_s \downarrow 0)
```

![Stiff-fluid sound attenuation bounds and two-term logarithmic scaling](assets/overview.png)

## Main Results

Full constants, proof dependencies, and verification mappings are recorded in [THEOREM_MAP.json](THEOREM_MAP.json).

| Result | Location | Summary |
|---|---|---|
| **Measure reduction & rigidity** | Prop. 2.1, Rem. 2.2 | Reduces full-disc microcausality to a Stieltjes-dominated convex set $`\mathcal{A} \subset \mathcal{P}([0,1])`$ and gives the global ceiling $`R\Gamma_s^{\max}(c_s) \le 2(48\pi/5)^{1/3}(1-c_s)^{2/3}`$. |
| **1D Legendre bridge & strip duality** | Lem. 3.1, §3 | Establishes $`R\Gamma_s^{\max}(c_s) = 2\inf_{B>0}[B(1-c_s) + \Delta_{\mathrm{primal}}(B)]`$ and conformal strip $`\operatorname{sech}`$-convolution weak duality. |
| **Exponential sandwich & pure comb** | Thm. 4.1 | Pairs a Jacobi-$`\operatorname{dn}`$ comb dual certificate and background-free pure comb $`\Delta_{\mathrm{dual}}(b\vartheta_4(e^{-\pi b/2})^2) \le U(b)`$ with a global minorant $`L(B)`$. |
| **Closed-form primal witness** | Prop. 4.2 | Evaluates $`I(\Omega)`$ in closed form for a pole-free branch $`\omega_\Omega \in A(\mathbb{D})`$ ($`R=1`$), confining $`\Delta_{\mathrm{primal,dual}}(B)/(Be^{-\pi B/2})`$ asymptotically to $`[\frac{4}{\pi}e^{1/3}, 4]`$. |
| **Two-term law & certified Table 1** | Cor. 4.3, §5 | Proves the two-term law with normalized $`O(\delta)`$ corridor $`[\frac{4}{3} + \ln\frac{4}{\pi}, 1 + \ln 4]`$ and certifies 56 Table 1 entries across $`[0.5, 0.999]`$ ($`R\Gamma_s^{\max}(0.999) \in [0.013715, 0.014843]`$). |

## Quick Start

Run the primary verification suite from the archive root using only the Python 3 standard library (zero external packages required):

```bash
# 1. Verify bundle checksums (~1 s)
sha256sum -c SHA256SUMS.txt

# 2. Run all 6 verification suites (~25 s; 55-digit directed-rounding certification + consistency checks)
python3 -B -O verify.py

# 3. Run all 21 fault-injection and ambient-context isolation tests (~3–5 min)
python3 -B -O test_verify_negative.py

# 4. (Optional) Rebuild and axiom-audit the zero-dependency Lean 4 (v4.36.0) package (~10–15 s)
(cd lean && lake build)

# 5. (Optional) Regenerate figures (requires numpy + matplotlib) and recompile paper/main.pdf
python3 -B -O paper/generate_figs.py
(cd paper && for _ in 1 2 3; do TZ=UTC SOURCE_DATE_EPOCH=0 pdflatex -interaction=nonstopmode main.tex; done)
```

## Repository Layout

```text
.
├── paper/
│   ├── main.tex                          # Self-contained LaTeX manuscript
│   ├── main.pdf                          # Deterministically compiled PDF
│   ├── generate_figs.py                  # Vector figure generator (float64, zero quadrature)
│   └── figures/                          # fig1_excess_sandwich.pdf, fig2_stiff_sound_envelope.pdf
├── assets/
│   └── overview.png                      # 150 DPI README preview rendered from Fig. 2
├── lean/
│   ├── StiffSoundHydrohedron.lean        # Auxiliary Lean 4 algebraic sanity checks (26 decls)
│   ├── StiffSoundHydrohedron/AxiomAudit.lean
│   ├── lakefile.toml
│   └── lean-toolchain                    # leanprover/lean4:v4.36.0
├── verify.py                             # Pure-stdlib 6-suite verifier (zero bare asserts)
├── test_verify_negative.py               # 20 fault-injection tests + 1 context-isolation regression
├── BUILD_RECEIPT.log                     # Clean Lean v4.36.0 build & axiom-gate transcript
├── THEOREM_MAP.json                      # Result-by-result map of classical, interval & Lean layers
├── MANIFEST.json                         # Machine-readable file inventory
├── LICENSE                               # MIT License (code, manuscript, and figures)
└── SHA256SUMS.txt                        # SHA-256 integrity manifest
```

## Trust Boundary

This archive separates four verification layers explicitly (full mapping in [THEOREM_MAP.json](THEOREM_MAP.json)):

- **Classical analysis (`paper/main.pdf`):** All complex-analytic, measure-theoretic, elliptic-function, residue, and asymptotic proofs are classical and are **not** formalized in Lean.
- **Directed-rounding certification (`verify.py`):** Certifies the principal mathematical constants represented in `verify.py`, the Corollary 4.3 Jacobi modular asymptotic at $`b \in \{0.4, 0.2, 0.1\}`$, and all 56 outward-rounded Table 1 entries (7 proved bounds across 8 speeds, including global branch-and-bound for $`\inf_L`$, pure-comb $`\inf_{U,\mathrm{pure}}`$, and padded $`\inf_U`$) to the displayed precision using 55-digit directed-rounding arithmetic.
- **Midpoint & numerical consistency checks (`verify.py` Suites 1–4):** Non-enclosed 55-digit Decimal midpoint checks (trapezoidal quadratures including a $`< 10^{-40}`$ check of $`I(\Omega)`$, and Newton illustrations) and a separate binary64 two-atom diagnostic on a dense $`v`$-grid at $`c_s \in \{0.5, 1/\sqrt{3}\}`$.
- **Auxiliary Lean 4 algebraic sanity checks (`lean/`):** Zero-dependency Lean 4 (`v4.36.0`, 0 `sorry`, 0 `native_decide`, standard axioms only) runs auxiliary algebraic sanity checks covering 14 ordered-field algebraic rearrangements and 6 integer constant inequalities conditional on 7-digit rational enclosures of $`\pi`$ and $`e`$ (plus 6 ordered-field helpers; 26 declarations total).

## Citation

```bibtex
@misc{whetstone2026stiffsound,
  author = {Whetstone Math},
  title  = {Two-Term Logarithmic Asymptotics of the Stiff-Fluid Sound Hydrohedron},
  year   = {2026},
  month  = dec,
  note   = {Archive \texttt{stiff-sound-hydrohedron-v6}}
}
```

## Authorship, AI Assistance, and License

Analytical derivations, manuscript drafting, the zero-dependency Lean 4 package (`StiffSoundHydrohedron`), and the Python 3 verification suite (`verify.py`) were produced primarily via AI-assisted mathematical research workflows under human direction and oversight. Independent line-by-line human verification of every analytic step has not been performed; all mathematical claims rest solely on the explicit proofs in `paper/main.pdf` and the independently reproducible artifacts in this archive.

Released under the [MIT License](LICENSE), which covers the source code, LaTeX manuscript, and figures in this archive.
