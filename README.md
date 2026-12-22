# Discretized Sum-Product Beyond the Parseval Threshold, Positive-Characteristic $L^2$-Flattening, and Nonlinear Fourier Decay over $\mathbb{F}_q((t))$

> **AI Authorship & Transparency Statement:** The mathematical proofs, Lean 4.36.0 formalization (8,940 lines across 8 files), and deterministic numerical verification suite in this repository were developed predominantly by **Gemini 4 Neon** under the direction, methodological supervision, and adversarial review protocol of human author **FWB1997**. See the [Honest Verification Boundary Table](#honest-verification-boundary) below for the exact scope of machine-verified versus paper-only results.

---

## Overview

This repository accompanies the research manuscript [`paper/main.tex`](paper/main.tex) (with synchronized Markdown edition [`paper/charp_sumproduct_fourier.md`](paper/charp_sumproduct_fourier.md)), which develops a positive-characteristic discretized sum-product and asymmetric $L^2$-flattening engine over the truncated local rings $R_m = \mathbb{F}_q[[t]]/(t^m)$ ($q = p^f$) and applies it to nonlinear Fourier decay, $t$-adic shift normality, and Fourier restriction on $K = \mathbb{F}_q((t))$.

### Core Mathematical Highlights

*(Numbering below matches the compiled LaTeX counters in [`paper/main.tex`](paper/main.tex): Theorems 1.1, 1.5, 1.7, 1.8, 1.9; Propositions 1.2, 1.11; Definition 1.4; Corollaries 1.6, 1.12, 1.13; Remarks 1.3, 1.10.)*

1. **Five-Line Supercritical Parseval Benchmark & Twisted Subring Sharpness (Theorem 1.1 & Proposition 1.2):**
   - For $\kappa_\nu + \kappa_\sigma > 1$, an elementary five-line Parseval proof (zero PFR, zero tree assumptions, **100% unconditionally verified in Lean 4**) yields
     $$\mathbb{E}_{b \sim \sigma}\|\nu \boxplus (b\nu)\|_2^2 \le \bigl(q^{-\frac{\eta}{2} m} + q^{-\frac{\Delta\eta}{2} m + 2\varepsilon m}\bigr)\|\nu\|_2^2, \qquad \Delta = \kappa_\nu + \kappa_\sigma - 1 > 0.$$
   - The critical line $\kappa_\nu + \kappa_\sigma = 1$ is pointwise sharp across the full **twisted subring family** $R^{(d,e,\gamma)}_m = \mathbb{F}_{p^e}[[\gamma t^d]]/(t^m)$ ($d \ge 1, e \mid f, df/e \ge 2, \gamma \in \mathbb{F}_q^\times$) and complementary $R^{(d,e,\gamma)}_m$-submodules $M^{(d,e,\gamma)}_m$ — including twisted rings like $\mathbb{F}_2[[\omega t]]/(t^m) \subset \mathbb{F}_4[[t]]/(t^m)$ that have valuation $\gcd = 1$ and full $\mathbb{F}_4$-span across degrees yet zero flattening.

2. **Shattering the $\kappa = 1/2$ Parseval Wall for Arbitrary $\kappa_\nu, \kappa_\sigma \in (0, 1)$ (Definition 1.4, Theorem 1.5, Corollary 1.6, Theorem 1.7):**
   - Below $\kappa_\nu + \kappa_\sigma = 1$, Parseval fails completely. Combining bounded-torsion PFR (Gowers--Green--Manners--Tao 2024, `arXiv:2404.02244`) on $(R_m, +) \cong \mathbb{F}_p^{fm}$ with four elementary structural pillars — a constant-1 direct-sum fiber lemma preserving zero-divisor density, a two-line product-of-differences submodularity lemma valid for arbitrary zero-divisors, a quantitative finite-scale Kneser--Mann theorem on $[0, m)$ with linear summand count $r = O(1/\kappa_\sigma)$, and a monotone ratio-subfield stabilizer chain — proves asymmetric $L^2$-flattening with explicit polynomial gain $\varepsilon_{\mathrm{flat}} = \min\!\bigl(c_1\frac{\kappa_\nu \kappa_\sigma \eta^2}{f^2 p^3},\, c_2\frac{\kappa_\sigma^3 \eta}{f},\, c_3\varepsilon_T\bigr)$ whenever $\sigma$ avoids the unit-invariant twisted valuation-periodic tree family $\mathcal{T}^*_{d,e,\gamma}(\lceil \delta_0 m \rceil)$ with exponent $\varepsilon_T > 0$ (complementing Longo--Salehi Golsefidy 2022 with explicit polynomial rates in prime-power local rings).
   - **Automatic regimes with zero tree assumptions (Corollary 1.6):** (a) arbitrary $\kappa_\nu > 0$ whenever $\kappa_\sigma > \max(1/2, \max_{e \mid f, e < f} e/f)$ (with $\max\emptyset = 0$ when $f = 1$); (b) regularly branching prime-field Cantor measures of arbitrarily small positive dimension ($\beta < 2\kappa_\sigma$).

3. **Unconditional Nonlinear Fourier Decay in Every Characteristic $p \ge 2$ & Sub-Half Multiplicative Convolutions (Theorems 1.8 & 1.9, Remark 1.10):**
   - Introduces the characteristic-2 **Frobenius-twisted Hasse--Schmidt nonlinearity cocycle** $\widetilde{N}(\phi) = D^{(3)}\phi/\phi'$ satisfying $\widetilde{N}(f \circ g) = \widetilde{N}(g) + (\widetilde{N}(f)\circ g)(g')^2$, the exact logarithmic ratio identity $D^{(2)}(g_1'/g_2')/(g_1'/g_2') = \widetilde{N}(g_1) - \widetilde{N}(g_2)$, and exact Frobenius-square derivative similitude $|\phi'(z_1) - \phi'(z_2)|_t = |D^{(3)}\phi(z_0)|_t |z_1 - z_2|_t^2$.
   - Proves unconditional power-law Fourier decay for Ahlfors-regular equilibrium measures of $f(z) = t^{-1}(z^{q-1} - 1)$ over $\mathbb{F}_q((t))$ (all odd $q \ge 5$) and in **wild characteristic $p = 2$** for $f(z) = t^{-1}(z^{2^f - 1} + 1)$ over $\mathbb{F}_{2^f}((t))$ (all $f \ge 3$, immune to the Frobenius derivative trap $\phi_{\mathbf{w}}' \in t^L \mathbb{F}_q[[t^2]]$).
   - Proves unconditional sub-half power-law Fourier decay for multiplicative convolutions of regularly branching $t$-adic Cantor measures at arbitrarily small positive Hausdorff dimension (e.g. $D = \{1, 2\} \subset \mathbb{F}_7^\times$ with $\dim_{\mathrm{H}} = \log_7 2 \approx 0.3562 < 1/2$).

4. **Sharp Positive-Characteristic Obstructions & Harmonic Corollaries (Proposition 1.11, Corollaries 1.12 & 1.13):**
   - Exhibits the **Drinfeld $\mathbb{F}_q$-additive polynomial family** $f_N(z) = t^{-(v_N + N)}\prod_{w \in W_N}(z - w)$ ($N \ge 3$), showing that polynomial degree $\ge 2$ does not imply nonlinearity in positive characteristic: its Cantor Julia sets have dimension $(N-1)/N \in [2/3, 1)$, satisfy $\gcd(v_t(J - J)) = 1$, and generate the entire local field $\mathbb{F}_q((t))$, yet carry exact $\{0, 1\}$ Fourier spectra.
   - Establishes **exact constant-1 $t$-adic DEL shift normality** (zero carry-induced $\log$-loss, **end-to-end formalized in Lean 4**) and local-field Tomas--Stein Fourier restriction (with sharp endpoint) and Steinhaus interior corollaries.

---

## Repository Layout

| Path | Description |
| --- | --- |
| `paper/main.tex` | Publication-grade AMS-art LaTeX manuscript (6 sections + Appendix A + 27 primary-source verified references) |
| `paper/charp_sumproduct_fourier.md` | Synchronized Markdown edition of the manuscript |
| `lean/lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) |
| `lean/lakefile.toml` & `lean/lake-manifest.json` | Portable Lake config pinned to `mathlib4` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`autoImplicit = false`, `relaxedAutoImplicit = false`) |
| `lean/CharpSumProduct.lean` | Root entry point executing `#print axioms` across all 91 flagship exported theorems (125 lines) |
| `lean/CharpSumProduct/DirectSumFiber.lean` | Constant-1 direct-sum fiber lemma, zero-divisor density preservation, difference submodularity, finite-field bilinear witnesses (569 lines) |
| `lean/CharpSumProduct/HasseSchmidtCocycle.lean` | Characteristic-free Hasse--Schmidt derivatives, $D^{(1)}, D^{(2)}, D^{(3)}$ chain rules, char-2 Frobenius cocycle, $\mathbb{F}_2$-additive annihilation, exact char-2 logarithmic ratio identity (Lemma 4.1(d)), Frobenius-square metric similitude (827 lines) |
| `lean/CharpSumProduct/FiniteRingHarmonic.lean` | General finite-ring DFT, Parseval, zero-loss ideal-coset Frostman preservation and $\ell^2$ contraction under `iterAsymStep`, exact constant-1 bidirectional Cauchy--Schwarz multilinear decay with invariant-predicate iterative flattening (1,666 lines) |
| `lean/CharpSumProduct/TruncPolyRing.lean` | Concrete `TruncPoly F m` ring, graded filtration slice telescoping, multiplication slice-growth bound, tree-branching bound (1,253 lines) |
| `lean/CharpSumProduct/SupercriticalParseval.lean` | Unconditional 5-line Supercritical Parseval Flattening (Theorem 1.1) and full Twisted Subring Sharpness Family (Proposition 1.2) (1,510 lines) |
| `lean/CharpSumProduct/SubHalfEngine.lean` | Zero-divisor product-of-differences submodularity, stabilizer-chain field generation, 4-line ratio-subfield descent, unconditional Schnirelmann 1930 basis theorem + Kneser--Schnirelmann interval lift, graded-slice contradiction with exact constant 64, faithful `GGMT_PFR_Prop` (1,839 lines) |
| `lean/CharpSumProduct/TadicNormalityAE.lean` | End-to-end measure-theoretic Corollary 1.12 on `Measure (ℕ → F)`: exact constant-1 cylinder $\ell^1$ norm, $O_\delta(1/N)$ DEL variance bound, Markov + Borel--Cantelli, simultaneous a.e. $t$-adic normality across all cylinders (1,151 lines) |
| `scripts/verify_charp_sumproduct_fourier.py` | 11 deterministic zero-noise exact arithmetic & full multidimensional FFT controls (R1, R2, R3, P1, P2, P3, P4a, P4b, N1a, N1b, N2; runs in about 6.25s) |
| `scripts/verify_lean_audit.py` | Automated audit script: Lean forbidden-token scan, live `lake build` + `#print axioms`, LaTeX closure, Markdown hygiene, portability check |
| `.github/workflows/ci.yml` | GitHub Actions CI running Python numerical controls, static audits, and live Lean 4.36.0 verification |

---

## Honest Verification Boundary

Every exported theorem in `lean/CharpSumProduct.lean` (91 flagship declarations across 8,940 lines) compiles with **0 errors**, **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

| Paper Result | Lean 4 Module & Key Theorems | Verification Status | Exact Boundary / External Inputs |
| --- | --- | --- | --- |
| **Theorem 1.1** (Supercritical Parseval) | `SupercriticalParseval.lean`: `ringDFT_mulShift_eq_pushProj`, `parseval_asymmetric_l2_flattening_supercritical` | **Unconditional in Lean 4** | Complete proof on `TruncPoly F m`; zero external axioms or PFR inputs. |
| **Proposition 1.2** (Twisted subring sharpness) | `SupercriticalParseval.lean`: `twistedSubring_add_twistedSharpModule_finrank`, `twistedSharpModule_uniform_zero_flattening` | **Unconditional in Lean 4** | Complete subring, submodule, exact dimension sum, and pointwise zero-flattening proof for every unit $b \in R^{(d, e, \gamma)}_m$; Frostman verification for $m \ge 2d$ proved in `paper/main.tex`. |
| **Lemmas 3.1 & 3.2** (Fiber & product submodularity) | `DirectSumFiber.lean`, `SubHalfEngine.lean`: `direct_sum_mul_fiber_finrank_bound`, `submodularity_mul_prod_finrank` | **Unconditional in Lean 4** | Full constant-1 fiber, zero-divisor preservation, and product-of-differences submodularity. |
| **Theorem 3.3** (Finite-scale Kneser--Mann) | `SubHalfEngine.lean`: `schnirelmann_basis_covering`, `kneser_mann_interval_lift` | **Conditional on Kneser (1955)** | Step 1b, Step 2 (full Schnirelmann 1930 basis theorem proved from scratch with $r_1 = 2\lceil 3/\alpha \rceil$), and Step 3 are unconditional for the $\varepsilon_B = 0$ variant; finite-cyclic Kneser is passed as an explicit `Prop` predicate `FiniteCyclicKneserProp`; the $\varepsilon_B > 0$ refinement with Mann's $r_1 = \lceil 3/\alpha \rceil$ is proved in `paper/main.tex`. |
| **Lemma 3.4 & Theorem 1.5 Step 3** | `TruncPolyRing.lean`, `SubHalfEngine.lean`: `stabilizer_chain_field_generation`, `homogeneous_coset_descent_to_twisted_tree`, `graded_slice_basis_contradiction` | **Unconditional in Lean 4** | Full stabilizer chain, abstract `CommGroup` homomorphism descent (ratio-subfield extraction in `TruncPoly` assembled on paper), tree branching, and graded-slice contradiction with exact constant 64. |
| **Theorem 1.5 Step 1** (BSG + GGMT PFR) | `SubHalfEngine.lean`: `GGMT_PFR_Prop` | **Paper proof** | Dyadic level-set reduction, per-$b$ two-set BSG (Tao--Vu 2006), double Cauchy--Schwarz, and bounded-torsion PFR (GGMT 2024) stated faithfully (`GGMT_PFR_Prop`) and assembled in `paper/main.tex`. |
| **Theorem 1.7** (Multilinear bridge) | `FiniteRingHarmonic.lean`: `iterAsymStep_preserves_ideal_bound`, `multilinear_expSum_power_decay_from_gain` | **Unconditional bridge** | Constant-1 bidirectional Cauchy--Schwarz, zero-loss Frostman preservation, `asymStep_l2_contraction`, and invariant-predicate iterative decay verified on arbitrary finite commutative rings; flattening input enters via Theorems 1.1/1.5. |
| **Lemma 4.1(a)-(d)** (Char-2 Hasse--Schmidt cocycle) | `HasseSchmidtCocycle.lean`: `char2_frobenius_cocycle_comp`, `char2_additive_series_frobeniusNonlinearity_eq_zero`, `char2_log_ratio_hasse_deriv`, `ultrametric_char2_frobenius_similitude` | **Unconditional in Lean 4** | Exact formal-series chain rules ($D^{(1)}, D^{(2)}, D^{(3)}$), Frobenius-twisted cocycle, $\mathbb{F}_2$-additive annihilation, exact logarithmic ratio identity (d), and ultrametric Frobenius-square similitude. |
| **Theorems 1.8-1.9, Prop. 1.11, Cor. 1.13** | Paper Sections 4-5 + Appendix A | **Paper proof + exact FFT controls** | Analytic Gibbs decoupling, Hensel branch lifting, Drinfeld subgroups, and Bak--Seeger restriction proved in `paper/main.tex` and stress-tested by 11 deterministic FFT controls. |
| **Corollary 1.12** (a.e. $t$-adic shift normality) | `TadicNormalityAE.lean`: `cylinder_fourier_l1_norm_eq_one`, `tadic_weyl_l2_variance_bound`, `tadic_normal_all_cylinders_ae` | **End-to-end in Lean 4** | Full measure-theoretic proof on `Measure (ℕ → F)` including exact constant-1 cylinder $\ell^1$ norm, Markov + Borel--Cantelli along $j^2$, and simultaneous convergence across all cylinders. |

---

## Reproducing All Checks

### 1. Deterministic Numerical Dual-Litmus Suite (Python 3 + NumPy)

```bash
python scripts/verify_charp_sumproduct_fourier.py
```

Expected final line (total runtime around 6.25 seconds):

```text
ALL_CHARP_DUAL_LITMUS_CHECKS_PASSED
```

### 2. Full Lean 4.36.0 Build, `#print axioms`, LaTeX & Hygiene Audit

```bash
cd lean && lake exe cache get && lake build && cd ..
python scripts/verify_lean_audit.py
```

For environments without a local Lean installation, run the static checks:

```bash
python scripts/verify_lean_audit.py --static-only
```

---

## License

Released under the [MIT License](LICENSE).
