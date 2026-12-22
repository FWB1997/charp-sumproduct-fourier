# Discretized Sum-Product Beyond the Parseval Threshold, Positive-Characteristic $L^2$-Flattening, and Nonlinear Fourier Decay over $\mathbb{F}_q((t))$

> **AI Authorship & Transparency Statement:** The mathematical proofs, Lean 4.36.0 formalization (12,318 lines across 11 files, 113 `#print axioms` exported theorems, 0 errors, 0 warnings), and deterministic numerical verification suite in this repository were developed predominantly by **Gemini 4 Neon** under the direction, methodological supervision, and adversarial review protocol of human author **FWB1997**. See the [Honest Verification Boundary Table](#honest-verification-boundary) below for the exact scope of machine-verified versus paper-only results.

---

## Overview

This repository accompanies the research manuscript [`paper/main.tex`](paper/main.tex) (with synchronized Markdown edition [`paper/charp_sumproduct_fourier.md`](paper/charp_sumproduct_fourier.md)), which develops a positive-characteristic discretized sum-product and asymmetric $L^2$-flattening engine over the truncated local rings $R_m = \mathbb{F}_q[[t]]/(t^m)$ ($q = p^f$) and applies it to unconditional high-dimension and sub-half ($\dim_{\mathrm{H}} < 1/2$) nonlinear Fourier decay, $t$-adic shift normality, and Fourier restriction on $K = \mathbb{F}_q((t))$.

### Core Mathematical Highlights

*(Numbering below matches the compiled LaTeX counters in [`paper/main.tex`](paper/main.tex): Theorems 1.1, 1.5, 1.8, 1.9, 1.10; Propositions 1.2, 1.12; Definition 1.4; Corollaries 1.7, 1.13, 1.14; Remarks 1.3, 1.6, 1.11.)*

1. **Five-Line Supercritical Parseval Benchmark & Twisted Subring Sharpness (Theorem 1.1, Proposition 1.2, Remark 1.3):**
   - For $\kappa_\nu + \kappa_\sigma > 1$, an elementary five-line Parseval proof (zero PFR, zero tree assumptions, **100% unconditionally verified in Lean 4**) yields
     $$\mathbb{E}_{b \sim \sigma}\|\nu \boxplus (b\nu)\|_2^2 \le \bigl(q^{-\frac{\eta}{2} m} + q^{-\frac{\Delta\eta}{2} m + 2\varepsilon m}\bigr)\|\nu\|_2^2, \qquad \Delta = \kappa_\nu + \kappa_\sigma - 1 > 0.$$
   - The critical line $\kappa_\nu + \kappa_\sigma = 1$ is pointwise sharp across the full **twisted subring family** $R^{(d,e,\gamma)}_m = \mathbb{F}_{p^e}[[\gamma t^d]]/(t^m)$ ($d \ge 1, e \mid f, df/e \ge 2, \gamma \in \mathbb{F}_q^\times$) and complementary $R^{(d,e,\gamma)}_m$-submodules $M^{(d,e,\gamma)}_m$ — including twisted rings like $\mathbb{F}_2[[\omega t]]/(t^m) \subset \mathbb{F}_4[[t]]/(t^m)$ that have valuation $\gcd = 1$ and full $\mathbb{F}_4$-span across degrees yet zero flattening.

2. **Shattering the $\kappa = 1/2$ Parseval Wall via Quotient-Compatible Trees $\mathcal{Q}_{d,e,\gamma}$ (Definition 1.4, Theorem 1.5, Remark 1.6, Corollary 1.7, Theorem 1.8):**
   - Below $\kappa_\nu + \kappa_\sigma = 1$, Parseval fails completely. Combining bounded-torsion PFR (Gowers--Green--Manners--Tao 2024, `arXiv:2404.02244`) on $(R_m, +) \cong \mathbb{F}_p^{fm}$ with five elementary structural pillars — a constant-1 direct-sum fiber lemma preserving zero-divisor density, a two-line product-of-differences submodularity lemma valid for arbitrary zero-divisors, exact **unit-inversion invariance** $\Phi_H(u^{-1}) = \Phi_H(u)$, a quantitative finite-scale Kneser--Mann theorem on $[0, m)$ with linear summand count $r = O(1/\kappa_\sigma)$, and a monotone ratio-subfield stabilizer chain — proves asymmetric $L^2$-flattening and multilinear exponential-sum decay with explicit polynomial gain $\varepsilon_{\mathrm{flat}} = \min\!\bigl(c_1\frac{\kappa_\nu \kappa_\sigma \eta^2}{f^2 p^3},\, c_2\frac{\kappa_\sigma^3 \eta}{f},\, c_3\varepsilon_T\bigr)$ (noting explicitly the $p^{-3}$ dependence inherited from bounded-torsion PFR, Remark 1.6(1)) whenever $\sigma$ avoids the strictly smaller **quotient twisted valuation-periodic tree family** $\mathcal{Q}_{d,e,\gamma}(\lceil \delta_0 m \rceil) := \{B \subseteq R_m^\times : B/B \in \mathcal{T}_{d,e,\gamma}(\lceil \delta_0 m \rceil)\} \subsetneq \mathcal{T}^*_{d,e,\gamma}(\lceil \delta_0 m \rceil)$ with exponent $\varepsilon_T > 0$.
   - **Non-monomial closed subring obstruction (Remark 1.6(2) & Remark 2.1):** Exhibits $\mathbb{F}_2[[t^2+t^3]]/(t^m)$ (critical $\kappa_\nu = \kappa_\sigma = 1/2$) and $\mathbb{F}_2[[t^3+t^4]]/(t^m)$ (strictly sub-half $\kappa_\nu = \kappa_\sigma = 1/3$), which have identically zero flattening yet exponentially small intersection with every monomial subring coset $w R^{(d,e,\gamma)}_m + a$, demonstrating why monomial subring cosets alone are mathematically insufficient whereas $\mathcal{Q}_{d,e,\gamma}(L)$ captures every closed subring simultaneously.
   - **Automatic regimes with zero tree assumptions (Corollary 1.7):** (a) arbitrary $\kappa_\nu > 0$ whenever $\kappa_\sigma > \tau_f := \max(1/2, \max_{e \mid f, e < f} e/f)$ (with $\max\emptyset = 0$ when $f = 1$); (b) regularly branching prime-field Cantor measures of arbitrarily small positive dimension ($\beta < 2\kappa_\sigma$).

3. **Unconditional High-Dimension AND Sub-Half ($\dim_{\mathrm{H}} < 1/2$) Nonlinear Fourier Decay in Every Characteristic $p \ge 2$ (Theorems 1.9 & 1.10, Remark 1.11):**
   - Introduces the characteristic-2 **Frobenius-twisted Hasse--Schmidt nonlinearity cocycle** $\widetilde{N}(\phi) = D^{(3)}\phi/\phi'$ satisfying $\widetilde{N}(f \circ g) = \widetilde{N}(g) + (\widetilde{N}(f)\circ g)(g')^2$, the exact logarithmic ratio identity $D^{(2)}(g_1'/g_2')/(g_1'/g_2') = \widetilde{N}(g_1) - \widetilde{N}(g_2)$, and exact Frobenius-square derivative similitude $|\phi'(z_1) - \phi'(z_2)|_t = |D^{(3)}\phi(z_0)|_t |z_1 - z_2|_t^2$.
   - **Supercritical Parseval engine (Theorem 1.9):** Unconditional power-law Fourier decay for $f(z) = t^{-1}(z^{q-1} - 1)$ over $\mathbb{F}_q((t))$ (all odd $q \ge 5$) and in **wild characteristic $p = 2$** for $f(z) = t^{-1}(z^{2^f - 1} + 1)$ over $\mathbb{F}_{2^f}((t))$ (all $f \ge 3$).
   - **Sub-half PFR engine — unconditional nonlinear dynamical Fourier decay below $\dim_{\mathrm{H}} = 1/2$ (Theorem 1.10(a)-(c)):** Coupling quotient-compatibility of $\mathcal{Q}_{d,e,\gamma}(L_0)$ with mid-scale Taylor linearization proves unconditional power-law Fourier decay for:
     - **(a) Multiplicative convolutions** of regularly branching $t$-adic Cantor measures at arbitrarily small dimension ($D = \{1, 2\} \subset \mathbb{F}_7^\times$, $\dim_{\mathrm{H}} = \log_7 2 \approx 0.3562 < 1/2$);
     - **(b) Odd prime $p \ge 3$ nonlinear analytic IFS:** every regularly branching ($\beta < 2s$) nonlinear analytic Markov IFS over $\mathbb{F}_p((t))$ with non-coboundary $N(\phi_a)$, yielding unconditional decay for $f(z) = t^{-1}(z^2 - 1)$ over $\mathbb{F}_p((t))$ for **every odd prime $p \ge 3$** ($\dim_{\mathrm{H}} = \log_p 2$: $0.6309$ at $p=3$, $0.4307 < 1/2$ at $p=5$, $0.3562 < 1/2$ at $p=7$, and $\log_p 2 \to 0$ as $p \to \infty$);
     - **(c) Wild characteristic $p = 2$ nonlinear analytic IFS:** $f_5(z) = t^{-1}(z^5 + t z^3 + z^2 + z)$ over $\mathbb{F}_{16}((t))$, yielding unconditional decay for **both** its full 5-branch Julia set ($\dim_{\mathrm{H}} = \log_{16} 5 \approx 0.5805 < 8/9$, strictly below the Parseval wall) and its 3-branch nonlinear sub-IFS on $D_3 = \{0, \alpha, \alpha^2\}$ ($\dim_{\mathrm{H}} = \log_{16} 3 \approx 0.3962 < 1/2$).

4. **Drinfeld Calibration Family & Harmonic Corollaries (Proposition 1.12, Corollaries 1.13 & 1.14):**
   - Exhibits the **Drinfeld $\mathbb{F}_q$-additive polynomial contrast family** $f_N(z) = t^{-(v_N + N)}\prod_{w \in W_N}(z - w)$ ($N \ge 3$), calibrating why polynomial degree $\ge 2$ does not substitute for the non-coboundary cocycle hypothesis in positive characteristic: its Cantor Julia sets have dimension $(N-1)/N \in [2/3, 1)$, satisfy $\gcd(v_t(J - J)) = 1$, and generate the entire local field $\mathbb{F}_q((t))$, yet carry exact $\{0, 1\}$ Fourier spectra.
   - Establishes **exact constant-1 $t$-adic DEL shift normality** (zero carry-induced $\log$-loss, **end-to-end formalized in Lean 4**) and local-field Tomas--Stein Fourier restriction (with sharp endpoint) and Steinhaus interior corollaries.

---

## Repository Layout

| Path | Description |
| --- | --- |
| `paper/main.tex` | Publication-grade AMS-art LaTeX manuscript (6 sections + Appendix A + 27 primary-source verified references) |
| `paper/charp_sumproduct_fourier.md` | Synchronized Markdown edition of the manuscript |
| `lean/lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`) |
| `lean/lakefile.toml` & `lean/lake-manifest.json` | Portable Lake config pinned to `mathlib4` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`autoImplicit = false`, `relaxedAutoImplicit = false`) |
| `lean/CharpSumProduct.lean` | Root `module` entry point executing `#print axioms` across all 113 flagship exported theorems (158 lines) |
| `lean/CharpSumProduct/DirectSumFiber.lean` | Constant-1 direct-sum fiber lemma, zero-divisor density preservation, difference submodularity, finite-field bilinear witnesses (573 lines) |
| `lean/CharpSumProduct/HasseSchmidtCocycle.lean` | Characteristic-free Hasse--Schmidt derivatives, $D^{(1)}, D^{(2)}, D^{(3)}$ chain rules, char-2 Frobenius cocycle, $\mathbb{F}_2$-additive annihilation, exact char-2 logarithmic ratio identity (Lemma 4.1(d)), Frobenius-square metric similitude (827 lines) |
| `lean/CharpSumProduct/TruncPolyRing.lean` | Single canonical `TruncPoly F m` ring, graded filtration slice telescoping, multiplication slice-growth bound, tree-branching bound (1,257 lines) |
| `lean/CharpSumProduct/FiniteRingHarmonic.lean` | General finite-ring DFT, Parseval, zero-loss ideal-coset Frostman preservation and $\ell^2$ contraction under `iterAsymStep`, exact constant-1 bidirectional Cauchy--Schwarz multilinear decay with invariant-predicate iterative flattening (1,502 lines) |
| `lean/CharpSumProduct/SupercriticalParseval.lean` | Unconditional 5-line Supercritical Parseval Flattening (Theorem 1.1) and full Twisted Subring Sharpness Family (Proposition 1.2) on canonical `TruncPoly F m` (1,455 lines) |
| `lean/CharpSumProduct/Kneser.lean` | **Unconditional** finite-abelian Kneser Addition Theorem (1955) via DeVos's inductive proof and `finiteCyclicKneser_proved` (928 lines) |
| `lean/CharpSumProduct/Mann.lean` | **Unconditional** finite-scale Mann Theorem (1942) via Dyson's $e$-transform (1945) with sharp iterated covering `r = ⌈1/γ⌉₊` (554 lines) |
| `lean/CharpSumProduct/SubHalfEngine.lean` | Zero-divisor product-of-differences submodularity, stabilizer-chain field generation, **unconditional** exact Theorem 3.3 (`kneser_mann_interval_lift` with $\varepsilon_B \ge 0$ and Mann's sharp $r_1 = \lceil 3/\alpha \rceil$), graded-slice contradiction with exact constant 64 (2,004 lines) |
| `lean/CharpSumProduct/SubHalfConcrete.lean` | Concrete `TruncPoly F m` Theorem 1.5 wiring: exact unit-inversion invariance `finrank_add_mul_inv_eq`, quotient-tree $\mathcal{Q}_{d,e,\gamma}$ invariance, concrete Lemma 3.4 ratio-subfield descent, live `GGMT_PFR_Prop` bridge, and end-to-end concrete assembly `theorem1_5_subhalf_steps123_assembly` (1,905 lines) |
| `lean/CharpSumProduct/TadicNormalityAE.lean` | End-to-end measure-theoretic Corollary 1.13 on `Measure (ℕ → F)`: exact constant-1 cylinder $\ell^1$ norm, $O_\delta(1/N)$ DEL variance bound, Markov + Borel--Cantelli, simultaneous a.e. $t$-adic normality across all cylinders (1,155 lines) |
| `scripts/verify_charp_sumproduct_fourier.py` | 13 deterministic zero-noise exact arithmetic & full multidimensional FFT controls (R1-R4, P1-P5, N1a, N1b, N2; runs in about 7.64s) |
| `scripts/verify_lean_audit.py` | Automated audit script: Lean forbidden-token scan, live `lake build` + `#print axioms`, LaTeX closure, Markdown hygiene, portability check |
| `.github/workflows/ci.yml` | GitHub Actions CI running Python numerical controls, static audits, and live Lean 4.36.0 verification |

---

## Honest Verification Boundary

Every exported theorem in `lean/CharpSumProduct.lean` (**113 flagship declarations across 12,318 lines in 11 uniform Lean 4.36 `module` files**) compiles with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 unused `Prop` shells**, **0 custom axioms**, and depends strictly on `[propext, Classical.choice, Quot.sound]`.

| Paper Result | Lean 4 Module & Key Theorems | Verification Status | Exact Boundary / External Inputs |
| --- | --- | --- | --- |
| **Theorem 1.1** (Supercritical Parseval) | `SupercriticalParseval.lean`: `ringDFT_mulShift_eq_pushProj`, `parseval_asymmetric_l2_flattening_supercritical` | **Unconditional in Lean 4** | Complete proof on canonical `TruncPoly F m`; zero external axioms or PFR inputs. |
| **Proposition 1.2** (Twisted subring sharpness) | `SupercriticalParseval.lean`: `twistedSubring_add_twistedSharpModule_finrank`, `twistedSharpModule_uniform_zero_flattening` | **Unconditional in Lean 4** | Complete subring, submodule, exact dimension sum, and pointwise zero-flattening proof for every unit $b \in R^{(d, e, \gamma)}_m$; Frostman verification for $m \ge 2d$ proved in `paper/main.tex`. |
| **Lemmas 3.1 & 3.2** (Fiber & product submodularity) | `DirectSumFiber.lean`, `SubHalfEngine.lean`: `direct_sum_mul_fiber_finrank_bound`, `submodularity_mul_prod_finrank` | **Unconditional in Lean 4** | Full constant-1 fiber, zero-divisor density preservation, and product-of-differences submodularity. |
| **Theorem 3.3** (Finite-scale Kneser--Mann) | `Kneser.lean`, `Mann.lean`, `SubHalfEngine.lean`: `kneser_addition_theorem`, `mann_finite_scale_theorem`, `kneser_mann_interval_lift` | **Unconditional in Lean 4** | Full finite-abelian Kneser (1955), full finite-scale Mann (1942) via Dyson (1945), and exact Theorem 3.3 with $\varepsilon_B \ge 0$ and Mann's sharp $r_1 = \lceil 3/\alpha \rceil$ proved from scratch. |
| **Lemma 3.4, $\mathcal{Q}_{d,e,\gamma}$, & Theorem 1.5 Step 3** | `TruncPolyRing.lean`, `SubHalfEngine.lean`, `SubHalfConcrete.lean`: `finrank_add_mul_inv_eq`, `isQuotientTwistedTree_unit_mul_iff`, `concrete_truncPoly_ratio_descent`, `graded_slice_basis_contradiction` | **Unconditional in Lean 4** | Exact unit-inversion invariance $\Phi_H(u^{-1}) = \Phi_H(u)$, quotient-tree $\mathcal{Q}_{d,e,\gamma}$ invariance, concrete `TruncPoly F m` ratio-subfield descent, stabilizer chain, tree branching, and graded-slice contradiction with exact constant 64. |
| **Theorem 1.5 Steps 1-2-3 assembly** | `SubHalfConcrete.lean`: `step1_pfr_double_subspace_to_growth`, `step1_pfr_to_quotient_submodularity`, `theorem1_5_subhalf_steps123_assembly` | **Conditional on GGMT PFR (2024)** | End-to-end concrete `TruncPoly F m` assembly wiring `GGMT_PFR_Prop` through Steps 2-3 to the exact slice bound; initial dyadic/BSG/double-CS extraction feeding PFR is proved in `paper/main.tex`. |
| **Theorem 1.8** (Multilinear bridge) | `FiniteRingHarmonic.lean`: `iterAsymStep_preserves_ideal_bound`, `multilinear_expSum_power_decay_from_gain` | **Unconditional bridge** | Constant-1 bidirectional Cauchy--Schwarz, zero-loss Frostman preservation, `asymStep_l2_contraction`, and invariant-predicate iterative decay on arbitrary finite commutative rings; flattening input enters via Theorems 1.1/1.5. |
| **Lemma 4.1(a)-(d)** (Char-2 Hasse--Schmidt cocycle) | `HasseSchmidtCocycle.lean`: `char2_frobenius_cocycle_comp`, `char2_additive_series_frobeniusNonlinearity_eq_zero`, `char2_log_ratio_hasse_deriv`, `ultrametric_char2_frobenius_similitude` | **Unconditional in Lean 4** | Exact formal-series chain rules ($D^{(1)}, D^{(2)}, D^{(3)}$), Frobenius-twisted cocycle, $\mathbb{F}_2$-additive annihilation, exact logarithmic ratio identity (d), and ultrametric Frobenius-square similitude. |
| **Theorems 1.9-1.10, Prop. 1.12, Cor. 1.14** | Paper Sections 4-5 + Appendix A | **Paper proof + exact FFT controls** | Analytic Gibbs decoupling, Hensel/Taylor branch lifting, Drinfeld contrast family, and Bak--Seeger restriction proved in `paper/main.tex` and stress-tested by 13 deterministic FFT controls. |
| **Corollary 1.13** (a.e. $t$-adic shift normality) | `TadicNormalityAE.lean`: `cylinder_fourier_l1_norm_eq_one`, `tadic_weyl_l2_variance_bound`, `tadic_normal_all_cylinders_ae` | **End-to-end in Lean 4** | Full measure-theoretic proof on `Measure (ℕ → F)` including exact constant-1 cylinder $\ell^1$ norm, Markov + Borel--Cantelli along $j^2$, and simultaneous convergence across all cylinders. |

---

## Reproducing All Checks

### 1. Deterministic Numerical Dual-Litmus Suite (Python 3 + NumPy)

```bash
python scripts/verify_charp_sumproduct_fourier.py
```

Expected final line (total runtime around 7.64 seconds):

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
