module

public import CharpSumProduct.SupercriticalParseval
public import CharpSumProduct.HasseSchmidtCocycle
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Proposition 1.2 Full Frostman Bounds, Drinfeld `𝔽_q`-Additive Contrast Family,
and Ultrametric Inductive Tree-Pruning Engine

This module proves unconditionally (with ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Section 1 — Proposition 1.2 Full Frostman Bounds (`twistedSharpModule` and units of
   `twistedSubring`)**:
   * Exact coordinatewise fiber counts for `truncMap hk` on `twistedSharpModule E W d γ`
     and for `truncUnitHom hk` on `(twistedSubring E d γ)ˣ`.
   * `twistedSharpModule_uniform_frostman`: uniform Frostman bound at every scale `k ≤ m`
     for the uniform probability measure on `twistedSharpModule E W d γ`.
   * `twistedSubring_units_uniform_frostman_sharp` and `twistedSubring_units_uniform_frostman`:
     uniform Frostman bounds at every scale `k ≤ m` for the uniform probability measure on the
     units of `twistedSubring E d γ`.

2. **Section 2 — Proposition 1.12: Drinfeld `𝔽_q`-Additive Contrast Family & Exact `{0, 1}`
   Haar Fourier Spectrum**:
   * `oreMoorePoly`: the Ore–Moore polynomial `L_W(X) = ∏_{w ∈ W} (X - C w)`.
   * `oreMoorePoly_isQLinearPoly`: every nonzero coefficient of `L_W` lies at a `q`-power degree
     `q ^ r` (`q = |F|`).
   * `oreMoorePoly_F_linear` and `oreMoorePoly_additive`: exact `F`-linearity and additivity of
     `L_W`.
   * `oreMoorePoly_derivative_const` and `oreMoorePoly_char2_hasseDeriv_three_eq_zero`: constant
     first derivative, vanishing second derivative, and vanishing `D^{(3)}` in characteristic `2`.
   * `submoduleUniformMeasure`, `addSubgroup_uniform_dft_zero_or_one`, and
     `proper_addSubgroup_has_nonzero_unit_dft_peak`: exact `{0, 1}` Pontryagin Fourier spectrum of
     any `ZMod p`-submodule `H ≤ TruncPoly F m`, and existence of a nonzero frequency `ξ ≠ 0` with
     `ringDFT = 1` whenever `H ≠ ⊤`.

3. **Section 3 — Ultrametric Inductive Tree-Pruning Engine**:
   * `tree_pruning_uniform_bound`: Subcase B backward-induction bound `F root ≤ (1 - ρ) ^ T`.
   * `tree_pruning_alternating_node_bound` and `tree_pruning_alternating_bound`: Subcase A
     deterministic hit/forbidden alternating backward-induction bound `F root ≤ (1 - ρ) ^ (T / 2)`.
   * `prime_field_non_trapping_iff_val_diff_gcd_one`: equivalence between arithmetic progression
     trapping of pairwise valuation differences and a common divisor `d ≥ 2` of differences of
     valuation differences.
   * `char2_frobenius_odd_d_tree_pullback`: wild characteristic-2 Frobenius square-root reduction
     for odd `d`.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset

namespace CharpSumProduct

open FiniteRingHarmonic (ringDFT)

/-! ## Section 1: Proposition 1.2 Full Frostman Bounds -/

section Proposition12Frostman

variable {F : Type*} {m : ℕ}

/-- Uniform probability measure on an `E`-submodule `M ≤ TruncPoly F m`. -/
noncomputable def twistedUniformMeasure [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (M : Submodule E (TruncPoly F m)) : TruncPoly F m → ℝ :=
  letI : DecidablePred (· ∈ M) := Classical.decPred _
  let cardM : ℝ := (Finset.univ.filter (fun x : TruncPoly F m => x ∈ M)).card
  fun x => if x ∈ M then cardM⁻¹ else 0

/-- Uniform probability measure on the units of `twistedSubring E d γ` inside `(TruncPoly F m)ˣ`. -/
noncomputable def twistedSubringUnitsUniformMeasure [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (d : ℕ) (γ : F) : (TruncPoly F m)ˣ → ℝ :=
  letI : DecidablePred (fun b : (TruncPoly F m)ˣ => b.val ∈ twistedSubring (m := m) E d γ) :=
    Classical.decPred _
  let cardU : ℝ :=
    (Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
      b.val ∈ twistedSubring (m := m) E d γ)).card
  fun b => if b.val ∈ twistedSubring (m := m) E d γ then cardU⁻¹ else 0

/-- Helper constructor for units of `TruncPoly F n` from nonzero constant coefficient. -/
private noncomputable def mkTruncUnit [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (u : TruncPoly F n) (hu : u.coeff ⟨0, hn⟩ ≠ 0) : (TruncPoly F n)ˣ :=
  (isUnit_of_coeff_zero_ne_zero hn hu).unit

@[simp]
private lemma mkTruncUnit_val [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (u : TruncPoly F n) (hu : u.coeff ⟨0, hn⟩ ≠ 0) :
    (mkTruncUnit hn u hu).val = u :=
  (isUnit_of_coeff_zero_ne_zero hn hu).unit_spec

/-- Exact count of indices `i < n` divisible by `d ≥ 1` is `(n + d - 1) / d`. -/
private lemma card_fin_dvd_eq (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ.filter (fun i : Fin n => d ∣ i.1)).card = (n + d - 1) / d := by
  have hd0 : 0 < d := by omega
  let q := (n + d - 1) / d
  let e : {i : Fin n // d ∣ i.1} ≃ Fin q :=
    { toFun := fun i =>
        ⟨i.1.1 / d, by
          rcases i.2 with ⟨c, hc⟩
          have hc_eq : i.1.1 / d = c := by rw [hc, Nat.mul_div_cancel_left c hd0]
          rw [hc_eq]
          have hlt : d * c < n := hc ▸ i.1.2
          have hle : (c + 1) * d ≤ n + d - 1 := by
            rw [add_mul, one_mul, mul_comm c d]
            omega
          have hdiv : c + 1 ≤ (n + d - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr hle
          omega⟩
      invFun := fun j =>
        ⟨⟨d * j.1, by
          have hj : j.1 + 1 ≤ (n + d - 1) / d := j.2
          have hmul : (j.1 + 1) * d ≤ n + d - 1 := (Nat.le_div_iff_mul_le hd0).mp hj
          rw [add_mul, one_mul, mul_comm j.1 d] at hmul
          omega⟩, dvd_mul_right d j.1⟩
      left_inv := fun ⟨⟨i, hi⟩, hdi⟩ => by
        apply Subtype.ext
        ext
        exact Nat.mul_div_cancel' hdi
      right_inv := fun ⟨j, hj⟩ => by
        ext
        exact Nat.mul_div_cancel_left j hd0 }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- Upper bound `d * ((n + d - 1) / d) ≤ n + d` for `d ≥ 1`. -/
private lemma mul_ceil_div_le (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    d * ((n + d - 1) / d) ≤ n + d := by
  have h := Nat.mul_div_le (n + d - 1) d
  omega

/-- Lower bound `n ≤ d * ((n + d - 1) / d)` for `d ≥ 1`. -/
private lemma le_mul_ceil_div (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    n ≤ d * ((n + d - 1) / d) := by
  have hd0 : 0 < d := by omega
  have hmod : (n + d - 1) % d < d := Nat.mod_lt _ hd0
  have hdiv : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod _ _
  omega

/-- Exact cardinality of `twistedSharpModule E W d γ` for any `m`, hyperplane `W`, `d ≥ 1`,
and `γ ≠ 0`. -/
lemma card_twistedSharpModule_filter [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (W : Submodule E F)
    (hW : Module.finrank E W + 1 = Module.finrank E F)
    {d : ℕ} (hd : 1 ≤ d) {γ : F} (hγ : γ ≠ 0) :
    letI : DecidablePred (· ∈ twistedSharpModule (m := m) E W d γ) := Classical.decPred _
    (Finset.univ.filter (fun x : TruncPoly F m => x ∈ twistedSharpModule (m := m) E W d γ)).card =
      (Nat.card E) ^ (m * Module.finrank E F - (m + d - 1) / d) := by
  classical
  have hcard1 :
      (Finset.univ.filter (fun x : TruncPoly F m => x ∈ twistedSharpModule (m := m) E W d γ)).card =
        Fintype.card (twistedSharpModule (m := m) E W d γ) := by
    rw [Fintype.card_subtype]
  rw [hcard1, ← Nat.card_eq_fintype_card]
  have hfin :
      Module.finrank E (twistedSharpModule (m := m) E W d γ) =
        m * Module.finrank E F - (m + d - 1) / d := by
    have hsum := twistedSubring_add_twistedSharpModule_finrank (m := m) E W hW d hγ
    have hsub := twistedSubring_finrank_eq_card_dvd (m := m) E d hγ
    rw [card_fin_dvd_eq m hd] at hsub
    omega
  rw [Module.natCard_eq_pow_finrank (K := E) (V := twistedSharpModule (m := m) E W d γ), hfin]

/-- Exact fiber cardinality of `truncMap hk` restricted to `twistedSharpModule E W d γ`:
every `y ∈ twistedSharpModule (m := k) E W d γ` has fiber size equal to
`|twistedSharpModule (m := m)| / |twistedSharpModule (m := k)|`, while `y ∉ M_k` has empty fiber. -/
lemma card_twistedSharpModule_fiber_mul [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (W : Submodule E F) (d : ℕ) (γ : F)
    {k : ℕ} (hk : k ≤ m) (y : TruncPoly F k)
    (hy : y ∈ twistedSharpModule (m := k) E W d γ) :
    letI : DecidablePred (· ∈ twistedSharpModule (m := m) E W d γ) := Classical.decPred _
    letI : DecidablePred (· ∈ twistedSharpModule (m := k) E W d γ) := Classical.decPred _
    (Finset.univ.filter (fun x : TruncPoly F m =>
        x ∈ twistedSharpModule (m := m) E W d γ ∧ truncMap hk x = y)).card *
      (Finset.univ.filter (fun z : TruncPoly F k =>
        z ∈ twistedSharpModule (m := k) E W d γ)).card =
      (Finset.univ.filter (fun x : TruncPoly F m =>
        x ∈ twistedSharpModule (m := m) E W d γ)).card := by
  classical
  let M_m := twistedSharpModule (m := m) E W d γ
  let M_k := twistedSharpModule (m := k) E W d γ
  let Fib := {x : TruncPoly F m // x ∈ M_m ∧ truncMap hk x = y}
  let e : (Fib × {z : TruncPoly F k // z ∈ M_k}) ≃ {x : TruncPoly F m // x ∈ M_m} :=
    { toFun := fun ⟨⟨x, hx, _⟩, ⟨z, hz⟩⟩ =>
        ⟨⟨fun i => if hi : i.1 < k then z.coeff ⟨i.1, hi⟩ else x.coeff i⟩, by
          intro i hdi
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            exact hz ⟨i.1, hi⟩ hdi
          · simp only [hi, ↓reduceDIte]
            exact hx i hdi⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨⟨⟨fun i => if hi : i.1 < k then y.coeff ⟨i.1, hi⟩ else x.coeff i⟩, by
            intro i hdi
            by_cases hi : i.1 < k
            · simp only [hi, ↓reduceDIte]
              exact hy ⟨i.1, hi⟩ hdi
            · simp only [hi, ↓reduceDIte]
              exact hx i hdi, by
            ext j
            simp [truncMap]⟩,
          ⟨truncMap hk x, fun j hdj => hx ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hdj⟩⟩
      left_inv := fun ⟨⟨x, hx, hxy⟩, ⟨z, hz⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          ext i
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            have hcoeff := congrArg (fun p : TruncPoly F k => p.coeff ⟨i.1, hi⟩) hxy
            simpa [truncMap] using hcoeff.symm
          · simp [hi]
        · apply Subtype.ext
          ext j
          simp [truncMap]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : i.1 < k
        · simp [truncMap, hi]
        · simp [hi] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod] at h
  simpa [Fib, M_m, M_k, Fintype.card_subtype] using h

/-- Exact formula for `pushProj hk` of the uniform measure on `twistedSharpModule`:
it equals `|M_k|⁻¹` on `M_k` and `0` outside `M_k`. -/
theorem pushProj_twistedSharpModule_uniform [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (W : Submodule E F) (d : ℕ) (γ : F)
    {k : ℕ} (hk : k ≤ m) (y : TruncPoly F k) :
    letI : DecidablePred (· ∈ twistedSharpModule (m := k) E W d γ) := Classical.decPred _
    pushProj hk (twistedUniformMeasure E (twistedSharpModule (m := m) E W d γ)) y =
      if y ∈ twistedSharpModule (m := k) E W d γ then
        ((Finset.univ.filter (fun z : TruncPoly F k =>
          z ∈ twistedSharpModule (m := k) E W d γ)).card : ℝ)⁻¹
      else 0 := by
  classical
  let M_m := twistedSharpModule (m := m) E W d γ
  let M_k := twistedSharpModule (m := k) E W d γ
  unfold pushProj twistedUniformMeasure
  split_ifs with hy
  · have hy' : y ∈ M_k := hy
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = y),
            if x ∈ M_m then
              ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m)).card : ℝ)⁻¹
            else 0) =
          ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m ∧ truncMap hk x = y)).card : ℝ) *
            ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m)).card : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      have hfilt :
          (Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = y)).filter
              (fun x => x ∈ M_m) =
            Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m ∧ truncMap hk x = y) := by
        ext x
        simp [and_comm]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    change (∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = y),
        if x ∈ M_m then
          ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m)).card : ℝ)⁻¹
        else 0) =
      ((Finset.univ.filter (fun z : TruncPoly F k => z ∈ M_k)).card : ℝ)⁻¹
    rw [hsum]
    have hprod := card_twistedSharpModule_fiber_mul E W d γ hk y hy'
    have hcard_k_pos : (0 : ℝ) <
        (Finset.univ.filter (fun z : TruncPoly F k => z ∈ M_k)).card := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M_k.zero_mem⟩⟩)
    have hcard_m_pos : (0 : ℝ) <
        (Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m)).card := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M_m.zero_mem⟩⟩)
    have hprodR :
        ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m ∧ truncMap hk x = y)).card : ℝ) *
          ((Finset.univ.filter (fun z : TruncPoly F k => z ∈ M_k)).card : ℝ) =
        ((Finset.univ.filter (fun x : TruncPoly F m => x ∈ M_m)).card : ℝ) := by
      exact_mod_cast hprod
    have hfib_ne :
        ((Finset.univ.filter (fun x : TruncPoly F m =>
          x ∈ M_m ∧ truncMap hk x = y)).card : ℝ) ≠ 0 :=
      left_ne_zero_of_mul (hprodR.trans_ne hcard_m_pos.ne')
    rw [← hprodR]
    field_simp [hcard_k_pos.ne', hcard_m_pos.ne', hfib_ne]
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hx_eq : truncMap hk x = y := (Finset.mem_filter.mp hx).2
    have hnot : x ∉ twistedSharpModule (m := m) E W d γ := by
      intro hxM
      apply hy
      rw [← hx_eq]
      intro j hdj
      exact hxM ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hdj
    simp [hnot]

/-- Relation between subfield sizes `Nat.card E = p ^ e`, `Fintype.card F = p ^ f`, and
`finrank E F`: `f = e * finrank E F` and `0 < e`, `0 < f`. -/
private lemma subfield_card_exp_rel [Field F] [Fintype F]
    (E : Subfield F) {p e f : ℕ} (hp : 1 < p)
    (hcardE : Nat.card E = p ^ e) (hcardF : Fintype.card F = p ^ f) :
    0 < e ∧ 0 < f ∧ f = e * Module.finrank E F := by
  classical
  have hE1 : 1 < Nat.card E := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hF1 : 1 < Fintype.card F := Fintype.one_lt_card
  have he0 : 0 < e := by
    by_contra h
    have hez : e = 0 := by omega
    rw [hez, pow_zero] at hcardE
    omega
  have hf0 : 0 < f := by
    by_contra h
    have hfz : f = 0 := by omega
    rw [hfz, pow_zero] at hcardF
    omega
  have hpow : Fintype.card F = Nat.card E ^ Module.finrank E F := by
    have h := Module.natCard_eq_pow_finrank (K := E) (V := F)
    simpa [Nat.card_eq_fintype_card] using h
  rw [hcardF, hcardE, ← pow_mul] at hpow
  have hfeq : f = e * Module.finrank E F := Nat.pow_right_injective hp hpow
  exact ⟨he0, hf0, hfeq⟩

/-- Real power conversion `(Nat.card E : ℝ) = (Fintype.card F : ℝ) ^ (e / f)`. -/
private lemma card_subfield_eq_rpow [Field F] [Fintype F]
    (E : Subfield F) {p e f : ℕ} (hp : 1 < p)
    (hcardE : Nat.card E = p ^ e) (hcardF : Fintype.card F = p ^ f) :
    (Nat.card E : ℝ) = (Fintype.card F : ℝ) ^ ((e : ℝ) / (f : ℝ)) := by
  obtain ⟨_, hf0, _⟩ := subfield_card_exp_rel E hp hcardE hcardF
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hfR : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf0)
  rw [hcardE, hcardF]
  push_cast
  rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_natCast (p : ℝ) f, ← Real.rpow_mul hp0]
  congr 1
  field_simp [hfR]

/-- **Proposition 1.2 (Full Frostman Bound for `twistedSharpModule`)**:
For the uniform probability measure `ν` on `twistedSharpModule (m := m) E W d γ`,
at EVERY truncation scale `k ≤ m` and every `y : TruncPoly F k`:
`pushProj hk ν y ≤ (Fintype.card F : ℝ) ^ (-(1 - (e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1)`. -/
theorem twistedSharpModule_uniform_frostman
    [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (W : Submodule E F)
    (hW : Module.finrank E W + 1 = Module.finrank E F)
    {p d e f : ℕ} (hp : 1 < p) (hd : 1 ≤ d)
    (hcardE : Nat.card E = p ^ e) (hcardF : Fintype.card F = p ^ f)
    {γ : F} (hγ : γ ≠ 0) :
    let ν := twistedUniformMeasure (m := m) E (twistedSharpModule (m := m) E W d γ)
    ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      pushProj hk ν y ≤
        (Fintype.card F : ℝ) ^
          (-(1 - (e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1) := by
  classical
  intro ν k hk y
  obtain ⟨he0, hf0, hfeq⟩ := subfield_card_exp_rel E hp hcardE hcardF
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (le_of_lt (Fintype.one_lt_card (α := F)))
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  rw [pushProj_twistedSharpModule_uniform E W d γ hk y]
  split_ifs with hy
  · rw [card_twistedSharpModule_filter (m := k) E W hW hd hγ]
    set r : ℕ := Module.finrank E F
    set c : ℕ := (k + d - 1) / d
    have hr_pos : 0 < r := Module.finrank_pos
    have hc_le_kr : c ≤ k * r := by
      have h1 : c ≤ k := by
        dsimp only [c]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [Nat.div_eq_of_lt (by omega : d - 1 < d)]
        · refine Nat.div_le_of_le_mul ?_
          rcases d with _ | d'
          · omega
          · rw [Nat.succ_mul]
            have hdk : d' ≤ d' * k := Nat.le_mul_of_pos_right d' hkpos
            omega
      exact le_trans h1 (Nat.le_mul_of_pos_right k hr_pos)
    have hE_rpow : (Nat.card E : ℝ) = (Fintype.card F : ℝ) ^ ((e : ℝ) / (f : ℝ)) :=
      card_subfield_eq_rpow E hp hcardE hcardF
    have hLHS :
        (((Nat.card E ^ (k * r - c) : ℕ) : ℝ))⁻¹ =
          (Fintype.card F : ℝ) ^ (-(((k * r - c : ℕ) : ℝ) * ((e : ℝ) / (f : ℝ)))) := by
      push_cast
      rw [hE_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_neg hq_pos.le]
      congr 1
      ring
    rw [hLHS]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    have hsub_cast : ((k * r - c : ℕ) : ℝ) = (k : ℝ) * (r : ℝ) - (c : ℝ) := by
      rw [Nat.cast_sub hc_le_kr, Nat.cast_mul]
    rw [hsub_cast]
    have hf_cast : (f : ℝ) = (e : ℝ) * (r : ℝ) := by exact_mod_cast hfeq
    have heR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he0
    have hfR : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf0
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hc_ub : (c : ℝ) ≤ (k : ℝ) / (d : ℝ) + 1 := by
      have hnat : d * c ≤ k + d := mul_ceil_div_le k hd
      have hreal : (d : ℝ) * (c : ℝ) ≤ (k : ℝ) + (d : ℝ) := by exact_mod_cast hnat
      have hdiv : (c : ℝ) ≤ ((k : ℝ) + (d : ℝ)) / (d : ℝ) :=
        (le_div_iff₀ hdR).mpr (by linarith)
      linarith [show ((k : ℝ) + (d : ℝ)) / (d : ℝ) = (k : ℝ) / (d : ℝ) + 1 by
        field_simp [hdR.ne']]
    have hef_le : (e : ℝ) / (f : ℝ) ≤ 1 := by
      rw [hf_cast, div_le_one (by positivity)]
      nlinarith
    have hterm1 : ((k : ℝ) * (r : ℝ)) * ((e : ℝ) / (f : ℝ)) = (k : ℝ) := by
      rw [hf_cast]
      field_simp [heR.ne', (show (r : ℝ) ≠ 0 by linarith)]
    have hterm2 : (c : ℝ) * ((e : ℝ) / (f : ℝ)) ≤
        ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1 := by
      calc
        (c : ℝ) * ((e : ℝ) / (f : ℝ))
            ≤ ((k : ℝ) / (d : ℝ) + 1) * ((e : ℝ) / (f : ℝ)) :=
              mul_le_mul_of_nonneg_right hc_ub (by positivity)
        _ = ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + (e : ℝ) / (f : ℝ) := by
              field_simp [hdR.ne', hfR.ne']
        _ ≤ ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1 := by linarith
    have hexp_eq :
        -(((k : ℝ) * (r : ℝ) - (c : ℝ)) * ((e : ℝ) / (f : ℝ))) =
          -(k : ℝ) + (c : ℝ) * ((e : ℝ) / (f : ℝ)) := by
      linarith [hterm1]
    rw [hexp_eq]
    linarith
  · exact Real.rpow_nonneg hq_pos.le _

/-- Characterization of units of `TruncPoly F n` (`0 < n`): `b.val.coeff 0 ≠ 0`. -/
private lemma unit_coeff_zero_ne_zero [Field F] {n : ℕ} (hn : 0 < n) (b : (TruncPoly F n)ˣ) :
    b.val.coeff ⟨0, hn⟩ ≠ 0 := by
  intro h0
  have h1 : (b.val * (b⁻¹ : (TruncPoly F n)ˣ).val).coeff ⟨0, hn⟩ = 1 := by
    rw [Units.mul_inv]
    simp
  have hzero : (b.val * (b⁻¹ : (TruncPoly F n)ˣ).val).coeff ⟨0, hn⟩ = 0 := by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · have hsum0 : i.1 + j.1 = 0 := hsum
      have hi0 : i = ⟨0, hn⟩ := Fin.ext (by omega)
      rw [hi0, h0, zero_mul]
    · rfl
  exact zero_ne_one (hzero.symm.trans h1)

/-- Exact cardinality of the units of `twistedSubring (m := n) E d γ` for `0 < n`, `1 ≤ d`,
`γ ≠ 0`: equals `(Nat.card E - 1) * Nat.card E ^ ((n + d - 1) / d - 1)`. -/
lemma card_twistedSubring_units_filter [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {γ : F} (hγ : γ ≠ 0) :
    letI : DecidablePred (fun b : (TruncPoly F n)ˣ => b.val ∈ twistedSubring (m := n) E d γ) :=
      Classical.decPred _
    (Finset.univ.filter (fun b : (TruncPoly F n)ˣ =>
      b.val ∈ twistedSubring (m := n) E d γ)).card =
      (Nat.card E - 1) * Nat.card E ^ ((n + d - 1) / d - 1) := by
  classical
  let R := twistedSubring (m := n) E d γ
  let U := {b : (TruncPoly F n)ˣ // b.val ∈ R}
  let D := {i : Fin n // d ∣ i.1 ∧ i.1 ≠ 0}
  have hD_card : Fintype.card D = (n + d - 1) / d - 1 := by
    have htot := card_fin_dvd_eq n hd
    let A := Finset.univ.filter (fun i : Fin n => d ∣ i.1)
    let z : Fin n := ⟨0, hn⟩
    have hz : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_zero d⟩
    have hD_eq : A.erase z = Finset.univ.filter (fun i : Fin n => d ∣ i.1 ∧ i.1 ≠ 0) := by
      ext i
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, z]
      constructor
      · rintro ⟨hne, hdi⟩
        exact ⟨hdi, fun hi0 => hne (Fin.ext hi0)⟩
      · rintro ⟨hdi, hi0⟩
        exact ⟨fun h => hi0 (congrArg Fin.val h), hdi⟩
    rw [Fintype.card_subtype, ← hD_eq, Finset.card_erase_of_mem hz, htot]
  let e : U ≃ ({c : E // c ≠ 0} × (D → E)) :=
    { toFun := fun ⟨b, hb⟩ =>
        let c0 : E := Classical.choose (hb.2 ⟨0, hn⟩ (dvd_zero d))
        have hc0 : b.val.coeff ⟨0, hn⟩ = (c0 : F) := by
          dsimp only [c0]
          simpa only [Nat.zero_div, pow_zero, mul_one] using
            Classical.choose_spec (hb.2 ⟨0, hn⟩ (dvd_zero d))
        have hc0_ne : c0 ≠ 0 := by
          intro h0
          apply unit_coeff_zero_ne_zero hn b
          rw [hc0, h0, ZeroMemClass.coe_zero]
        ⟨⟨c0, hc0_ne⟩, fun i => Classical.choose (hb.2 i.1 i.2.1)⟩
      invFun := fun ⟨⟨c0, hc0⟩, g⟩ =>
        let x : TruncPoly F n :=
          ⟨fun i =>
            if hi0 : i.1 = 0 then (c0 : F)
            else if hdi : d ∣ i.1 then (g ⟨i, hdi, hi0⟩ : F) * γ ^ (i.1 / d)
            else 0⟩
        have hxR : x ∈ R := by
          refine ⟨fun i hnd => ?_, fun i hdi => ?_⟩
          · have hi0 : i.1 ≠ 0 := fun h => hnd (h ▸ dvd_zero d)
            simp [x, hi0, hnd]
          · by_cases hi0 : i.1 = 0
            · refine ⟨c0, ?_⟩
              simp [x, hi0]
            · refine ⟨g ⟨i, hdi, hi0⟩, ?_⟩
              simp [x, hi0, hdi]
        have hx0 : x.coeff ⟨0, hn⟩ ≠ 0 := by
          simp only [x, ↓reduceDIte]
          exact_mod_cast hc0
        ⟨mkTruncUnit hn x hx0, by simpa only [mkTruncUnit_val] using hxR⟩
      left_inv := fun ⟨b, hb⟩ => by
        apply Subtype.ext
        apply Units.ext
        dsimp only
        rw [mkTruncUnit_val]
        ext i
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte]
          have hi : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [hi]
          simpa only [Nat.zero_div, pow_zero, mul_one] using
            (Classical.choose_spec (hb.2 ⟨0, hn⟩ (dvd_zero d))).symm
        · by_cases hdi : d ∣ i.1
          · simp only [hi0, hdi, ↓reduceDIte]
            exact (Classical.choose_spec (hb.2 i hdi)).symm
          · simp only [hi0, hdi, ↓reduceDIte]
            exact (hb.1 i hdi).symm
      right_inv := fun ⟨⟨c0, hc0⟩, g⟩ => by
        let x0 : TruncPoly F n :=
          ⟨fun i =>
            if hi0 : i.1 = 0 then (c0 : F)
            else if hdi : d ∣ i.1 then (g ⟨i, hdi, hi0⟩ : F) * γ ^ (i.1 / d)
            else 0⟩
        have hx0_ne : x0.coeff ⟨0, hn⟩ ≠ 0 := by
          simp only [x0, ↓reduceDIte]
          exact_mod_cast hc0
        apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          dsimp only
          have hspec := Classical.choose_spec (show ∃ c : E,
            (mkTruncUnit hn x0 hx0_ne).val.coeff ⟨0, hn⟩ = (c : F) * γ ^ (0 / d) from
              ⟨c0, by rw [mkTruncUnit_val]; simp [x0]⟩)
          have hlhs : (mkTruncUnit hn x0 hx0_ne).val.coeff ⟨0, hn⟩ = (c0 : F) := by
            rw [mkTruncUnit_val]
            simp [x0]
          have heq := hspec.symm.trans hlhs
          exact mul_right_cancel₀ (pow_ne_zero _ hγ) (heq.trans (by simp))
        · funext i
          apply Subtype.ext
          dsimp only
          have hspec := Classical.choose_spec (show ∃ c : E,
            (mkTruncUnit hn x0 hx0_ne).val.coeff i.1 = (c : F) * γ ^ (i.1.1 / d) from
              ⟨g i, by rw [mkTruncUnit_val]; simp [x0, i.2.2, i.2.1]⟩)
          have hlhs : (mkTruncUnit hn x0 hx0_ne).val.coeff i.1 = (g i : F) * γ ^ (i.1.1 / d) := by
            rw [mkTruncUnit_val]
            simp [x0, i.2.2, i.2.1]
          exact mul_right_cancel₀ (pow_ne_zero _ hγ) (hspec.symm.trans hlhs) }
  have hcardU := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun, hD_card] at hcardU
  have hcard_nz : Fintype.card {c : E // c ≠ 0} = Fintype.card E - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard_nz] at hcardU
  simpa [U, R, Fintype.card_subtype, Nat.card_eq_fintype_card] using hcardU

/-- Exact fiber cardinality of `truncUnitHom hk` restricted to units of `twistedSubring`:
for `1 ≤ k ≤ m` and `y ∈ (twistedSubring (m := k))ˣ`,
`|fiber(y)| * |U_k| = |U_m|`. -/
lemma card_twistedSubring_units_fiber_mul [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (d : ℕ) (γ : F)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (y : (TruncPoly F k)ˣ)
    (hy : y.val ∈ twistedSubring (m := k) E d γ) :
    letI : DecidablePred (fun b : (TruncPoly F m)ˣ => b.val ∈ twistedSubring (m := m) E d γ) :=
      Classical.decPred _
    letI : DecidablePred (fun z : (TruncPoly F k)ˣ => z.val ∈ twistedSubring (m := k) E d γ) :=
      Classical.decPred _
    (Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
        b.val ∈ twistedSubring (m := m) E d γ ∧ truncUnitHom hk b = y)).card *
      (Finset.univ.filter (fun z : (TruncPoly F k)ˣ =>
        z.val ∈ twistedSubring (m := k) E d γ)).card =
      (Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
        b.val ∈ twistedSubring (m := m) E d γ)).card := by
  classical
  have hm : 0 < m := by omega
  have hk0 : 0 < k := by omega
  let R_m := twistedSubring (m := m) E d γ
  let R_k := twistedSubring (m := k) E d γ
  let Fib := {b : (TruncPoly F m)ˣ // b.val ∈ R_m ∧ truncUnitHom hk b = y}
  let e : (Fib × {z : (TruncPoly F k)ˣ // z.val ∈ R_k}) ≃ {b : (TruncPoly F m)ˣ // b.val ∈ R_m} :=
    { toFun := fun ⟨⟨b, hb, _⟩, ⟨z, hz⟩⟩ =>
        let x : TruncPoly F m :=
          ⟨fun i => if hi : i.1 < k then z.val.coeff ⟨i.1, hi⟩ else b.val.coeff i⟩
        have hxR : x ∈ R_m := by
          refine ⟨fun i hnd => ?_, fun i hdi => ?_⟩
          · by_cases hi : i.1 < k
            · simp only [x, hi, ↓reduceDIte]; exact hz.1 ⟨i.1, hi⟩ hnd
            · simp only [x, hi, ↓reduceDIte]; exact hb.1 i hnd
          · by_cases hi : i.1 < k
            · simp only [x, hi, ↓reduceDIte]; exact hz.2 ⟨i.1, hi⟩ hdi
            · simp only [x, hi, ↓reduceDIte]; exact hb.2 i hdi
        have hx0 : x.coeff ⟨0, hm⟩ ≠ 0 := by
          simp only [x, hk0, ↓reduceDIte]
          exact unit_coeff_zero_ne_zero hk0 z
        ⟨mkTruncUnit hm x hx0, by simpa only [mkTruncUnit_val] using hxR⟩
      invFun := fun ⟨b, hb⟩ =>
        let x : TruncPoly F m :=
          ⟨fun i => if hi : i.1 < k then y.val.coeff ⟨i.1, hi⟩ else b.val.coeff i⟩
        have hxR : x ∈ R_m := by
          refine ⟨fun i hnd => ?_, fun i hdi => ?_⟩
          · by_cases hi : i.1 < k
            · simp only [x, hi, ↓reduceDIte]; exact hy.1 ⟨i.1, hi⟩ hnd
            · simp only [x, hi, ↓reduceDIte]; exact hb.1 i hnd
          · by_cases hi : i.1 < k
            · simp only [x, hi, ↓reduceDIte]; exact hy.2 ⟨i.1, hi⟩ hdi
            · simp only [x, hi, ↓reduceDIte]; exact hb.2 i hdi
        have hx0 : x.coeff ⟨0, hm⟩ ≠ 0 := by
          simp only [x, hk0, ↓reduceDIte]
          exact unit_coeff_zero_ne_zero hk0 y
        let u := mkTruncUnit hm x hx0
        have hu_val : u.val = x := mkTruncUnit_val hm x hx0
        have hu_trunc : truncUnitHom hk u = y := by
          apply Units.ext
          rw [truncUnitHom_val, hu_val]
          ext j
          simp [x, truncMap]
        have hb_trunc : (truncUnitHom hk b).val ∈ R_k := by
          rw [truncUnitHom_val]
          refine ⟨fun j hnd => hb.1 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hnd,
            fun j hdj => hb.2 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hdj⟩
        ⟨⟨u, hu_val ▸ hxR, hu_trunc⟩, ⟨truncUnitHom hk b, hb_trunc⟩⟩
      left_inv := fun ⟨⟨b, hb, hby⟩, ⟨z, hz⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          apply Units.ext
          dsimp only
          rw [mkTruncUnit_val]
          ext i
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            have hcoeff := congrArg (fun p : (TruncPoly F k)ˣ => p.val.coeff ⟨i.1, hi⟩) hby
            simpa [truncUnitHom_val, truncMap] using hcoeff.symm
          · simp only [hi, ↓reduceDIte, mkTruncUnit_val]
        · apply Subtype.ext
          apply Units.ext
          dsimp only
          rw [truncUnitHom_val, mkTruncUnit_val]
          ext j
          simp [truncMap]
      right_inv := fun ⟨b, hb⟩ => by
        apply Subtype.ext
        apply Units.ext
        dsimp only
        rw [mkTruncUnit_val]
        ext i
        by_cases hi : i.1 < k
        · simp [truncUnitHom_val, truncMap, hi]
        · simp only [hi, ↓reduceDIte, mkTruncUnit_val] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod] at h
  simpa [Fib, R_m, R_k, Fintype.card_subtype] using h

/-- **Proposition 1.2 (Sharp `+ 1` Frostman Bound for Units of `twistedSubring`)**:
For the uniform probability measure `σ` on `(twistedSubring (m := m) E d γ)ˣ` (`0 < m`),
at EVERY scale `k ≤ m` and every `y : (TruncPoly F k)ˣ`:
`pushProjUnit hk σ y ≤ (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1)`. -/
theorem twistedSubring_units_uniform_frostman_sharp
    [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F)
    {p d e f : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (_hm : 0 < m)
    (hcardE : Nat.card E = p ^ e) (hcardF : Fintype.card F = p ^ f)
    {γ : F} (hγ : γ ≠ 0) :
    let σ := twistedSubringUnitsUniformMeasure (m := m) E d γ
    ∀ (k : ℕ) (hk : k ≤ m) (y : (TruncPoly F k)ˣ),
      pushProjUnit hk σ y ≤
        (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1) := by
  classical
  intro σ k hk y
  obtain ⟨_, hf0, _⟩ := subfield_card_exp_rel E hp hcardE hcardF
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hσ0 : ∀ b : (TruncPoly F m)ˣ, 0 ≤ σ b := by
      intro b
      unfold σ twistedSubringUnitsUniformMeasure
      split_ifs <;> positivity
    have hcard_pos : (0 : ℝ) <
        (Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
          b.val ∈ twistedSubring (m := m) E d γ)).card := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_twistedSubring E d γ⟩⟩)
    have hσ1 : ∑ b : (TruncPoly F m)ˣ, σ b = 1 := by
      unfold σ twistedSubringUnitsUniformMeasure
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard_pos.ne'
    have hle1 : pushProjUnit hk σ y ≤ 1 := by
      calc
        pushProjUnit hk σ y
            ≤ ∑ b : (TruncPoly F m)ˣ, σ b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun b _ _ => hσ0 b)
        _ = 1 := hσ1
    calc
      pushProjUnit hk σ y ≤ 1 := hle1
      _ ≤ (Fintype.card F : ℝ) := hq1
      _ = (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * ((0 : ℕ) : ℝ) + 1) := by
            simp
  · let R_m := twistedSubring (m := m) E d γ
    let R_k := twistedSubring (m := k) E d γ
    unfold pushProjUnit σ twistedSubringUnitsUniformMeasure
    by_cases hy : y.val ∈ R_k
    · have hsum :
          (∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = y),
              if b.val ∈ R_m then
                ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card : ℝ)⁻¹
              else 0) =
            ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
                b.val ∈ R_m ∧ truncUnitHom hk b = y)).card : ℝ) *
              ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card : ℝ)⁻¹ := by
        rw [← Finset.sum_filter]
        have hfilt :
            (Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = y)).filter
                (fun b => b.val ∈ R_m) =
              Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
                b.val ∈ R_m ∧ truncUnitHom hk b = y) := by
          ext b
          simp [and_comm]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hprod := card_twistedSubring_units_fiber_mul E d γ hk0 hk y hy
      have hcard_k_pos : (0 : ℝ) <
          (Finset.univ.filter (fun z : (TruncPoly F k)ˣ => z.val ∈ R_k)).card := by
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_twistedSubring E d γ⟩⟩)
      have hcard_m_pos : (0 : ℝ) <
          (Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card := by
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_twistedSubring E d γ⟩⟩)
      have hprodR :
          ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
              b.val ∈ R_m ∧ truncUnitHom hk b = y)).card : ℝ) *
            ((Finset.univ.filter (fun z : (TruncPoly F k)ˣ => z.val ∈ R_k)).card : ℝ) =
          ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card : ℝ) := by
        exact_mod_cast hprod
      have hratio :
          ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
              b.val ∈ R_m ∧ truncUnitHom hk b = y)).card : ℝ) *
            ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card : ℝ)⁻¹ =
          ((Finset.univ.filter (fun z : (TruncPoly F k)ˣ => z.val ∈ R_k)).card : ℝ)⁻¹ := by
        have hfib_ne :
            ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ =>
              b.val ∈ R_m ∧ truncUnitHom hk b = y)).card : ℝ) ≠ 0 :=
          left_ne_zero_of_mul (hprodR.trans_ne hcard_m_pos.ne')
        rw [← hprodR]
        field_simp [hcard_k_pos.ne', hcard_m_pos.ne', hfib_ne]
      rw [hratio, card_twistedSubring_units_filter E hk0 hd hγ]
      set c : ℕ := (k + d - 1) / d
      have hc1 : 1 ≤ c := by
        dsimp only [c]
        have : d ≤ k + d - 1 := by omega
        exact Nat.div_pos this (by omega)
      have hE2 : 2 ≤ Nat.card E := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      have hE_pos : (0 : ℝ) < (Nat.card E : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card E)
      have hE_ge1 : (1 : ℝ) ≤ (Nat.card E : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.card E)
      have hdenom_lb : (Nat.card E : ℝ) ^ c / 2 ≤
          (((Nat.card E - 1) * Nat.card E ^ (c - 1) : ℕ) : ℝ) := by
        have hnat : Nat.card E ^ c ≤ 2 * ((Nat.card E - 1) * Nat.card E ^ (c - 1)) := by
          have hpow : Nat.card E ^ c = Nat.card E * Nat.card E ^ (c - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hc1, pow_succ']
          rw [hpow, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        have hreal : (Nat.card E : ℝ) ^ c ≤
            2 * (((Nat.card E - 1) * Nat.card E ^ (c - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hinv_le :
          ((((Nat.card E - 1) * Nat.card E ^ (c - 1) : ℕ) : ℝ))⁻¹ ≤
            2 * ((Nat.card E : ℝ) ^ c)⁻¹ := by
        have hpos1 : (0 : ℝ) < (Nat.card E : ℝ) ^ c / 2 := by positivity
        have h1 := inv_anti₀ hpos1 hdenom_lb
        simpa [div_eq_mul_inv, mul_comm] using h1
      have hE_rpow : (Nat.card E : ℝ) = (Fintype.card F : ℝ) ^ ((e : ℝ) / (f : ℝ)) :=
        card_subfield_eq_rpow E hp hcardE hcardF
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfR : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf0
      have hc_lb : (k : ℝ) / (d : ℝ) ≤ (c : ℝ) := by
        have hnat : k ≤ d * c := le_mul_ceil_div k hd
        have hreal : (k : ℝ) ≤ (d : ℝ) * (c : ℝ) := by exact_mod_cast hnat
        exact (div_le_iff₀ hdR).mpr (by linarith)
      have hpow_lb : (Nat.card E : ℝ) ^ ((k : ℝ) / (d : ℝ)) ≤ (Nat.card E : ℝ) ^ c := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hE_ge1 hc_lb
      calc
        ((((Nat.card E - 1) * Nat.card E ^ (c - 1) : ℕ) : ℝ))⁻¹
            ≤ 2 * ((Nat.card E : ℝ) ^ c)⁻¹ := hinv_le
        _ ≤ (Fintype.card F : ℝ) * ((Nat.card E : ℝ) ^ ((k : ℝ) / (d : ℝ)))⁻¹ := by
              refine mul_le_mul hq2 (inv_anti₀ (by positivity) hpow_lb) (by positivity) hq_pos.le
        _ = (Fintype.card F : ℝ) ^ (1 : ℝ) *
              ((Fintype.card F : ℝ) ^ (((e : ℝ) / (f : ℝ)) * ((k : ℝ) / (d : ℝ))))⁻¹ := by
              rw [Real.rpow_one, hE_rpow, ← Real.rpow_mul hq_pos.le]
        _ = (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 1) := by
              rw [← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
              congr 1
              field_simp [hdR.ne', hfR.ne']
              ring
    · have hzero :
          (∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = y),
              if b.val ∈ R_m then
                ((Finset.univ.filter (fun b : (TruncPoly F m)ˣ => b.val ∈ R_m)).card : ℝ)⁻¹
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hby : truncUnitHom hk b = y := (Finset.mem_filter.mp hb).2
        have hnot : b.val ∉ R_m := by
          intro hbR
          apply hy
          rw [← hby, truncUnitHom_val]
          refine ⟨fun j hnd => hbR.1 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hnd,
            fun j hdj => hbR.2 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ hdj⟩
        simp [hnot]
      rw [hzero]
      exact Real.rpow_nonneg hq_pos.le _

/-- **Proposition 1.2 (Full Frostman Bound for Units of `twistedSubring`)**:
For the uniform probability measure `σ` on `(twistedSubring (m := m) E d γ)ˣ` (`0 < m`),
at EVERY scale `k ≤ m` and every `y : (TruncPoly F k)ˣ`:
`pushProjUnit hk σ y ≤ (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 2)`. -/
theorem twistedSubring_units_uniform_frostman
    [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F)
    {p d e f : ℕ} (hp : 1 < p) (hd : 1 ≤ d) (hm : 0 < m)
    (hcardE : Nat.card E = p ^ e) (hcardF : Fintype.card F = p ^ f)
    {γ : F} (hγ : γ ≠ 0) :
    let σ := twistedSubringUnitsUniformMeasure (m := m) E d γ
    ∀ (k : ℕ) (hk : k ≤ m) (y : (TruncPoly F k)ˣ),
      pushProjUnit hk σ y ≤
        (Fintype.card F : ℝ) ^ (-((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (k : ℝ) + 2) := by
  intro σ k hk y
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (le_of_lt (Fintype.one_lt_card (α := F)))
  exact le_trans (twistedSubring_units_uniform_frostman_sharp E hp hd hm hcardE hcardF hγ k hk y)
    (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))

end Proposition12Frostman

/-! ## Section 2: Proposition 1.12 — Drinfeld `𝔽_q`-Additive Contrast Family & Exact `{0, 1}` Haar Fourier Spectrum -/

section DrinfeldOreMoore

open Polynomial

/-- The Ore–Moore vanishing polynomial `L_W(X) = ∏_{w ∈ W} (X - C w)` associated to a finite
set `W : Finset K`. -/
noncomputable def oreMoorePoly {K : Type*} [CommRing K] (W : Finset K) : Polynomial K :=
  ∏ w ∈ W, (Polynomial.X - Polynomial.C w)

/-- A polynomial `P ∈ K[X]` is `q`-linearized if every nonzero coefficient sits at a power `q ^ r`. -/
def IsQLinearPoly {K : Type*} [Semiring K] (q : ℕ) (P : Polynomial K) : Prop :=
  ∀ n : ℕ, P.coeff n ≠ 0 → ∃ r : ℕ, n = q ^ r

/-- The polynomial identity `∏_{c : F} (X - C c) = X ^ |F| - X` over any finite field `F`. -/
private lemma prod_X_sub_C_eq_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] :
    ∏ c : F, (Polynomial.X - Polynomial.C c) = Polynomial.X ^ (Fintype.card F) - Polynomial.X := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hmonic_lhs : (∏ c : F, (Polynomial.X - Polynomial.C c)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c
  have hmonic_rhs : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Monic :=
    Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]
      exact_mod_cast (by omega : 1 < Fintype.card F))
  have hdeg_lhs : (∏ c : F, (Polynomial.X - Polynomial.C c)).natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)]
    simp
  have hdeg_rhs : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).natDegree =
      Fintype.card F := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
  have hdvd : (∏ c : F, (Polynomial.X - Polynomial.C c)) ∣
      (Polynomial.X ^ Fintype.card F - Polynomial.X) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C (fun x y h => h) hab
    · intro c _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card, sub_self]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_lhs hmonic_rhs hdvd
    (by rw [hdeg_rhs, hdeg_lhs])).symm

/-- Over any `F`-algebra `K` (`F` finite field) and any `P : Polynomial K`, `α : K`:
`∏_{c : F} (P - C (algebraMap F K c * α)) = P ^ |F| - C (α ^ (|F| - 1)) * P`. -/
private lemma prod_sub_C_algebraMap_mul {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (P : Polynomial K) (α : K) :
    ∏ c : F, (P - Polynomial.C (algebraMap F K c * α)) =
      P ^ Fintype.card F - Polynomial.C (α ^ (Fintype.card F - 1)) * P := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpolyK :
      ∏ c : F, (Polynomial.X - Polynomial.C (algebraMap F K c)) =
        (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) := by
    have h := congrArg (Polynomial.map (algebraMap F K)) (prod_X_sub_C_eq_X_pow_card_sub_X F)
    simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C] using h
  by_cases hα : α = 0
  · subst hα
    have hq1 : Fintype.card F - 1 ≠ 0 := by omega
    simp [zero_pow hq1]
  · have hcomp := congrArg (fun Q : Polynomial K => Q.comp (Polynomial.C α⁻¹ * P)) hpolyK
    simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.pow_comp] at hcomp
    have hmul := congrArg (fun Q : Polynomial K => Polynomial.C (α ^ Fintype.card F) * Q) hcomp
    have hLHS :
        Polynomial.C (α ^ Fintype.card F) *
            ∏ c : F, (Polynomial.C α⁻¹ * P - Polynomial.C (algebraMap F K c)) =
          ∏ c : F, (P - Polynomial.C (algebraMap F K c * α)) := by
      have hCpow : Polynomial.C (α ^ Fintype.card F) = ∏ _c : F, Polynomial.C α := by
        rw [Finset.prod_const, Finset.card_univ, ← map_pow]
      rw [hCpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul, ← map_mul,
        mul_comm α]
    have hRHS :
        Polynomial.C (α ^ Fintype.card F) *
            ((Polynomial.C α⁻¹ * P) ^ Fintype.card F - Polynomial.C α⁻¹ * P) =
          P ^ Fintype.card F - Polynomial.C (α ^ (Fintype.card F - 1)) * P := by
      rw [mul_sub, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hα,
        one_pow, map_one, one_mul, ← mul_assoc, ← map_mul]
      congr 2
      have hpow : α ^ Fintype.card F * α⁻¹ = α ^ (Fintype.card F - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card F), pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hα, mul_one]
      rw [hpow]
    rw [← hLHS, ← hRHS]
    exact hmul

/-- Every finite field `F` has prime characteristic `p` with `|F| = p ^ n` for some `n`,
and any `F`-algebra field `K` shares the same characteristic `p`. -/
private lemma exists_prime_char_card_pow (F K : Type*) [Field F] [Fintype F] [Field K]
    [Algebra F K] :
    ∃ (p n : ℕ), p.Prime ∧ CharP F p ∧ CharP K p ∧ Fintype.card F = p ^ n := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero F p with hpr | rfl
    · exact hpr
    · exfalso
      have : CharZero F := CharP.charP_to_charZero F
      exact not_finite F
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  have hK : CharP K p := (RingHom.charP_iff_charP (algebraMap F K) p).mp hp
  exact ⟨p, n, hp_prime, hp, hK, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- In a commutative ring of prime characteristic `p`, `(a - b) ^ (p ^ k) = a ^ (p ^ k) - b ^ (p ^ k)`. -/
private lemma sub_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (a b : R) (k : ℕ) :
    (a - b) ^ (p ^ k) = a ^ (p ^ k) - b ^ (p ^ k) := by
  have h : ((a - b) + b) ^ (p ^ k) = (a - b) ^ (p ^ k) + b ^ (p ^ k) :=
    add_pow_char_pow (a - b) b p k
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- In a commutative semiring of prime characteristic `p`, finite sums distribute over `p ^ k` powers. -/
private lemma finset_sum_pow_prime_pow {ι R : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (s : Finset ι) (f : ι → R) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, f i ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

/-- In a field `K` over a finite field `F`, raising a polynomial `P` to the `|F|`-th power
expands termwise: `(P ^ q).coeff n = 0` unless `n = m * q` with `P.coeff m ≠ 0`. -/
private lemma coeff_pow_card_ne_zero {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (P : Polynomial K) (n : ℕ) (hn : (P ^ Fintype.card F).coeff n ≠ 0) :
    ∃ m : ℕ, P.coeff m ≠ 0 ∧ n = m * Fintype.card F := by
  classical
  obtain ⟨p, e, hp_prime, _, hK, hcard⟩ := exists_prime_char_card_pow F K
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP K p := hK
  have : CharP (Polynomial K) p :=
    (RingHom.charP_iff_charP (Polynomial.C : K →+* Polynomial K) p).mp hK
  have hP : P = ∑ m ∈ P.support, Polynomial.monomial m (P.coeff m) := P.as_sum_support
  have hPpow : P ^ Fintype.card F =
      ∑ m ∈ P.support, Polynomial.monomial (m * Fintype.card F) (P.coeff m ^ Fintype.card F) := by
    conv_lhs => rw [hP, hcard]
    rw [finset_sum_pow_prime_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hcard, Polynomial.monomial_pow]
  have hcoeff_sum :
      (∑ m ∈ P.support,
          Polynomial.monomial (m * Fintype.card F) (P.coeff m ^ Fintype.card F)).coeff n =
        ∑ m ∈ P.support,
          (Polynomial.monomial (m * Fintype.card F) (P.coeff m ^ Fintype.card F)).coeff n := by
    simp
  rw [hPpow, hcoeff_sum] at hn
  obtain ⟨m, hm_supp, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  by_cases hmn : m * Fintype.card F = n
  · exact ⟨m, Polynomial.mem_support_iff.mp hm_supp, hmn.symm⟩
  · exfalso
    apply hm_ne
    simp [Polynomial.coeff_monomial, hmn]

/-- `IsQLinearPoly q` is preserved by `P ↦ P ^ q - C c * P`. -/
private lemma isQLinearPoly_pow_sub_C_mul {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {P : Polynomial K} (hP : IsQLinearPoly (Fintype.card F) P) (c : K) :
    IsQLinearPoly (Fintype.card F) (P ^ Fintype.card F - Polynomial.C c * P) := by
  intro n hn
  rw [Polynomial.coeff_sub] at hn
  by_cases h1 : (P ^ Fintype.card F).coeff n ≠ 0
  · obtain ⟨m, hm, rfl⟩ := coeff_pow_card_ne_zero P n h1
    obtain ⟨r, rfl⟩ := hP m hm
    exact ⟨r + 1, by rw [pow_succ]⟩
  · push Not at h1
    rw [h1, zero_sub, neg_ne_zero, Polynomial.coeff_C_mul] at hn
    exact hP n (right_ne_zero_of_mul hn)

/-- Any `q`-linearized polynomial `P` satisfies exact `F`-linearity on `K`. -/
lemma isQLinearPoly_eval_F_linear {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {P : Polynomial K} (hP : IsQLinearPoly (Fintype.card F) P)
    (a b : F) (x y : K) :
    P.eval (a • x + b • y) = a • P.eval x + b • P.eval y := by
  classical
  obtain ⟨p, e, hp_prime, _, hK, hcard⟩ := exists_prime_char_card_pow F K
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP K p := hK
  have hcr (c : F) (r : ℕ) : c ^ (Fintype.card F ^ r) = c := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hpow_lin (r : ℕ) :
      (a • x + b • y) ^ (Fintype.card F ^ r) =
        a • x ^ (Fintype.card F ^ r) + b • y ^ (Fintype.card F ^ r) := by
    have hq_r : Fintype.card F ^ r = p ^ (e * r) := by rw [hcard, ← pow_mul]
    have hsmul_pow (c : F) (z : K) :
        (c • z) ^ (Fintype.card F ^ r) = c • z ^ (Fintype.card F ^ r) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hcr c r]
    rw [hq_r, add_pow_char_pow, ← hq_r, hsmul_pow, hsmul_pow]
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : P.coeff n = 0
  · simp [hn]
  · obtain ⟨r, rfl⟩ := hP n hn
    rw [hpow_lin r, mul_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def]
    ring

/-- Any `q`-linearized polynomial `P` satisfies the polynomial translation identity
`P.comp (X - C a) = P - C (P.eval a)`. -/
private lemma isQLinearPoly_comp_X_sub_C {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {P : Polynomial K} (hP : IsQLinearPoly (Fintype.card F) P) (a : K) :
    P.comp (Polynomial.X - Polynomial.C a) = P - Polynomial.C (P.eval a) := by
  classical
  obtain ⟨p, e, hp_prime, _, hK, hcard⟩ := exists_prime_char_card_pow F K
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP K p := hK
  have : CharP (Polynomial K) p :=
    (RingHom.charP_iff_charP (Polynomial.C : K →+* Polynomial K) p).mp hK
  have hPsum : P = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * Polynomial.X ^ n := by
    conv_lhs => rw [P.as_sum_support]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hLHS : P.comp (Polynomial.X - Polynomial.C a) =
      ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X - Polynomial.C a) ^ n := by
    conv_lhs => rw [hPsum]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
  have hRHS : P - Polynomial.C (P.eval a) =
      ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n - Polynomial.C (a ^ n)) := by
    have heval : Polynomial.C (P.eval a) =
        ∑ n ∈ P.support, Polynomial.C (P.coeff n) * Polynomial.C (a ^ n) := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
    calc
      P - Polynomial.C (P.eval a)
          = (∑ n ∈ P.support, Polynomial.C (P.coeff n) * Polynomial.X ^ n) -
              ∑ n ∈ P.support, Polynomial.C (P.coeff n) * Polynomial.C (a ^ n) :=
            congrArg₂ (· - ·) hPsum heval
      _ = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n - Polynomial.C (a ^ n)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ => (mul_sub _ _ _).symm
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨r, rfl⟩ := hP n (Polynomial.mem_support_iff.mp hn)
  have hq_r : Fintype.card F ^ r = p ^ (e * r) := by rw [hcard, ← pow_mul]
  rw [hq_r, sub_pow_prime_pow, ← hq_r, Polynomial.C_pow]

/-- **Ore–Moore `q`-Linearization Theorem**: For any finite-dimensional `F`-submodule
`S : Submodule F K` over a finite field `F`, the vanishing polynomial `oreMoorePoly W`
(where `W : Finset K` has the same elements as `S`) is `|F|`-linearized: every nonzero
coefficient sits at a power `|F| ^ r`. -/
theorem oreMoorePoly_isQLinearPoly {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S) :
    IsQLinearPoly (Fintype.card F) (oreMoorePoly W) := by
  classical
  have hfinS : Module.Finite F S := by
    have : Finite S := by
      refine Finite.of_injective (fun x : S => (⟨x.1, (hW x.1).mpr x.2⟩ : W)) ?_
      intro a b hab
      exact Subtype.ext (congrArg (fun z : W => z.1) hab)
    exact Module.Finite.of_finite
  suffices ∀ (d : ℕ) (S : Submodule F K) [Module.Finite F S] (W : Finset K),
      (∀ x : K, x ∈ W ↔ x ∈ S) → Module.finrank F S = d →
      IsQLinearPoly (Fintype.card F) (oreMoorePoly W) from
    this (Module.finrank F S) S W hW rfl
  intro d
  induction d with
  | zero =>
    intro S _ W hWS hdim
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hW0 : W = {0} := by
      ext x
      rw [hWS, hbot, Submodule.mem_bot, Finset.mem_singleton]
    rw [hW0]
    unfold oreMoorePoly
    simp only [Finset.prod_singleton, map_zero, sub_zero]
    intro n hn
    rw [Polynomial.coeff_X] at hn
    split_ifs at hn with h1
    · exact ⟨0, by simp [h1]⟩
    · exact absurd rfl hn
  | succ d ih =>
    intro S _ W hWS hdim
    let b := Module.finBasisOfFinrankEq F S hdim
    let last : Fin (d + 1) := Fin.last d
    let v : K := (b last : K)
    let S' : Submodule F K := Submodule.span F (Set.range (fun i : Fin d => (b i.castSucc : K)))
    have hS'_le : S' ≤ S := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (b i.castSucc).2
    have hS'_fin : Module.Finite F S' := Module.Finite.span_of_finite F (Set.finite_range _)
    have hlin_ind : LinearIndependent F (fun i : Fin d => (b i.castSucc : K)) := by
      have h1 : LinearIndependent F (fun i : Fin (d + 1) => (b i : K)) :=
        b.linearIndependent.map' S.subtype S.ker_subtype
      exact h1.comp Fin.castSucc (Fin.castSucc_injective d)
    have hdimS' : Module.finrank F S' = d := by
      rw [finrank_span_eq_card hlin_ind, Fintype.card_fin]
    let W' : Finset K := W.filter (· ∈ S')
    have hW'S' : ∀ x : K, x ∈ W' ↔ x ∈ S' := by
      intro x
      simp only [W', Finset.mem_filter, hWS]
      exact ⟨fun h => h.2, fun hx => ⟨hS'_le hx, hx⟩⟩
    have hv_not_mem : v ∉ S' := by
      intro hvS'
      have hv_eq : (b last : S) ∈ Submodule.span F (Set.range (fun i : Fin d => b i.castSucc)) := by
        have hmap : S' = (Submodule.span F (Set.range (fun i : Fin d => b i.castSucc))).map S.subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        rw [hmap, Submodule.mem_map] at hvS'
        rcases hvS' with ⟨u, hu, huv⟩
        have : u = b last := Subtype.ext huv
        rwa [← this]
      have hnot := b.linearIndependent.notMem_span_image (s := Set.range Fin.castSucc) (x := last)
        (by
          rintro ⟨i, hi⟩
          have : i.1 = d := by simpa [last] using congrArg Fin.val hi
          omega)
      rw [← Set.range_comp] at hnot
      exact hnot hv_eq
    have hdecomp : ∀ x ∈ S, ∃! p : F × K, p.2 ∈ S' ∧ x = p.1 • v + p.2 := by
      intro x hx
      let coords := b.repr ⟨x, hx⟩
      let c : F := coords last
      let u : K := ∑ i : Fin d, coords i.castSucc • (b i.castSucc : K)
      have hu : u ∈ S' :=
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hxu : x = c • v + u := by
        have hsum := b.sum_repr ⟨x, hx⟩
        have hval := congrArg S.subtype hsum
        rw [map_sum, Fin.sum_univ_castSucc] at hval
        simpa [c, v, u, last, coords, add_comm] using hval.symm
      refine ⟨(c, u), ⟨hu, hxu⟩, ?_⟩
      rintro ⟨c', u'⟩ ⟨hu', hxu'⟩
      have hsub : (c' - c) • v = u - u' := by
        have h1 : c' • v + u' = c • v + u := hxu'.symm.trans hxu
        rw [sub_smul, sub_eq_sub_iff_add_eq_add]
        simpa [add_comm] using h1
      have hc_eq : c' = c := by
        by_contra hne
        have hsub_ne : c' - c ≠ 0 := sub_ne_zero.mpr hne
        have hv_in : v ∈ S' := by
          have h1 : (c' - c)⁻¹ • ((c' - c) • v) ∈ S' :=
            Submodule.smul_mem S' _ (hsub ▸ S'.sub_mem hu hu')
          rwa [inv_smul_smul₀ hsub_ne] at h1
        exact hv_not_mem hv_in
      have hu_eq : u' = u := by
        rw [hc_eq] at hxu'
        exact add_left_cancel (hxu'.symm.trans hxu)
      exact Prod.ext hc_eq hu_eq
    let Pset : Finset (F × K) := (Finset.univ : Finset F) ×ˢ W'
    have hW_eq_image :
        W = Pset.image (fun p : F × K => p.1 • v + p.2) := by
      ext x
      simp only [Pset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, hWS, hW'S']
      constructor
      · intro hx
        obtain ⟨⟨c, u⟩, ⟨hu, hxu⟩, _⟩ := hdecomp x hx
        exact ⟨(c, u), hu, hxu.symm⟩
      · rintro ⟨⟨c, u⟩, hu, rfl⟩
        exact S.add_mem (S.smul_mem c (b last).2) (hS'_le hu)
    have hinj : Set.InjOn (fun p : F × K => p.1 • v + p.2) (Pset : Set (F × K)) := by
      rintro ⟨c₁, u₁⟩ h1 ⟨c₂, u₂⟩ h2 heq
      have hu1 : u₁ ∈ S' := (hW'S' u₁).mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      have hu2 : u₂ ∈ S' := (hW'S' u₂).mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      have hx : c₁ • v + u₁ ∈ S := S.add_mem (S.smul_mem c₁ (b last).2) (hS'_le hu1)
      obtain ⟨_, _, huniq⟩ := hdecomp (c₁ • v + u₁) hx
      have e1 := huniq (c₁, u₁) ⟨hu1, rfl⟩
      have e2 := huniq (c₂, u₂) ⟨hu2, heq⟩
      exact e1.trans e2.symm
    have hP'_q : IsQLinearPoly (Fintype.card F) (oreMoorePoly W') := ih S' W' hW'S' hdimS'
    have hprod_eq :
        oreMoorePoly W =
          (oreMoorePoly W') ^ Fintype.card F -
            Polynomial.C (((oreMoorePoly W').eval v) ^ (Fintype.card F - 1)) * oreMoorePoly W' := by
      unfold oreMoorePoly
      rw [hW_eq_image, Finset.prod_image hinj]
      dsimp only [Pset]
      rw [Finset.prod_product]
      have hinner (c : F) :
          ∏ u ∈ W', (Polynomial.X - Polynomial.C (c • v + u)) =
            oreMoorePoly W' - Polynomial.C (algebraMap F K c * (oreMoorePoly W').eval v) := by
        have hcomp :
            ∏ u ∈ W', (Polynomial.X - Polynomial.C (c • v + u)) =
              (oreMoorePoly W').comp (Polynomial.X - Polynomial.C (c • v)) := by
          unfold oreMoorePoly
          rw [Polynomial.prod_comp]
          refine Finset.prod_congr rfl fun u _ => ?_
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, sub_sub]
        rw [hcomp, isQLinearPoly_comp_X_sub_C hP'_q (c • v)]
        have hlin := isQLinearPoly_eval_F_linear hP'_q c 0 v 0
        simp only [zero_smul, add_zero] at hlin
        rw [hlin, Algebra.smul_def]
      simp_rw [hinner]
      exact prod_sub_C_algebraMap_mul (oreMoorePoly W') ((oreMoorePoly W').eval v)
    rw [hprod_eq]
    exact isQLinearPoly_pow_sub_C_mul hP'_q _

/-- **Proposition 1.12 (Exact `F`-Linearity of Ore–Moore Polynomials)**:
For any finite-dimensional `F`-submodule `S : Submodule F K` over a finite field `F` and
`W : Finset K` representing `S`, `L_W(a • x + b • y) = a • L_W(x) + b • L_W(y)`. -/
theorem oreMoorePoly_F_linear {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S)
    (a b : F) (x y : K) :
    (oreMoorePoly W).eval (a • x + b • y) =
      a • (oreMoorePoly W).eval x + b • (oreMoorePoly W).eval y :=
  isQLinearPoly_eval_F_linear (oreMoorePoly_isQLinearPoly S W hW) a b x y

/-- **Proposition 1.12 (Additivity of Ore–Moore Polynomials)**:
`(oreMoorePoly W).eval (x + y) = (oreMoorePoly W).eval x + (oreMoorePoly W).eval y`. -/
theorem oreMoorePoly_additive {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S)
    (x y : K) :
    (oreMoorePoly W).eval (x + y) = (oreMoorePoly W).eval x + (oreMoorePoly W).eval y := by
  simpa using oreMoorePoly_F_linear S W hW 1 1 x y

/-- **Proposition 1.12 (Constant Derivative of Ore–Moore Polynomials)**:
`Polynomial.derivative (oreMoorePoly W) = Polynomial.C ((oreMoorePoly W).coeff 1)`.
In particular, its second derivative vanishes identically. -/
theorem oreMoorePoly_derivative_const {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S) :
    Polynomial.derivative (oreMoorePoly W) = Polynomial.C ((oreMoorePoly W).coeff 1) := by
  obtain ⟨p, e, hp_prime, _, hK, hcard⟩ := exists_prime_char_card_pow F K
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP K p := hK
  have he_pos : 0 < e := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    by_contra h
    have hez : e = 0 := by omega
    rw [hez, pow_zero] at hcard
    omega
  have hQ := oreMoorePoly_isQLinearPoly S W hW
  ext n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hc : (oreMoorePoly W).coeff (n + 1 + 1) = 0
    · rw [hc, zero_mul]
    · obtain ⟨r, hr⟩ := hQ (n + 1 + 1) hc
      have hr_pos : 0 < r := by
        by_contra h
        have hrz : r = 0 := by omega
        rw [hrz, pow_zero] at hr
        omega
      have hp_dvd : p ∣ (n + 1 + 1) := by
        rw [hr, hcard, ← pow_mul]
        exact dvd_pow_self p (Nat.mul_ne_zero (Nat.ne_of_gt he_pos) (Nat.ne_of_gt hr_pos))
      have hcast : ((n + 1 + 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hp_dvd
      have hcast' : ((n + 1 : ℕ) : K) + 1 = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcast
      rw [hcast', mul_zero]

/-- Corollary: The second derivative of every Ore–Moore polynomial vanishes identically. -/
theorem oreMoorePoly_second_derivative_eq_zero {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S) :
    Polynomial.derivative (Polynomial.derivative (oreMoorePoly W)) = 0 := by
  rw [oreMoorePoly_derivative_const S W hW, Polynomial.derivative_C]

/-- Corollary: In characteristic `2`, the third Hasse–Schmidt derivative `D^{(3)}` vanishes
identically on every Ore–Moore polynomial viewed as a formal power series. -/
theorem oreMoorePoly_char2_hasseDeriv_three_eq_zero
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [CharP K 2]
    (S : Submodule F K) (W : Finset K) (hW : ∀ x : K, x ∈ W ↔ x ∈ S) :
    hasseDeriv 3 (oreMoorePoly W : PowerSeries K) = 0 := by
  obtain ⟨p, e, hp_prime, _, hK, hcard⟩ := exists_prime_char_card_pow F K
  have hp2 : p = 2 := CharP.eq K hK ‹CharP K 2›
  subst hp2
  have hQ := oreMoorePoly_isQLinearPoly S W hW
  refine char2_additive_series_hasseDeriv_three_eq_zero fun n hn => ?_
  rw [Polynomial.coeff_coe] at hn
  obtain ⟨r, hr⟩ := hQ n hn
  exact ⟨e * r, by rw [hr, hcard, ← pow_mul]⟩

end DrinfeldOreMoore

section PontryaginSubgroupSpectrum

/-- Uniform probability measure on a `ZMod p`-submodule `H ≤ TruncPoly F m`. -/
noncomputable def submoduleUniformMeasure
    {F : Type*} {p : ℕ} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ}
    (H : Submodule (ZMod p) (TruncPoly F m)) : TruncPoly F m → ℝ :=
  letI : DecidablePred (· ∈ H) := Classical.decPred _
  fun x => if x ∈ H then (Nat.card H : ℝ)⁻¹ else 0

/-- **Proposition 1.12 (Exact `{0, 1}` Haar Fourier Spectrum of Any Additive Submodule)**:
For any `ZMod p`-submodule `H ≤ TruncPoly F m` and every frequency `ξ : TruncPoly F m`,
the DFT of the uniform measure `μ_H` takes value strictly in `{0, 1}`. -/
theorem addSubgroup_uniform_dft_zero_or_one
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (H : Submodule (ZMod p) (TruncPoly F m)) (ξ : TruncPoly F m) :
    ringDFT (residueChar F m hm) (fun x => (submoduleUniformMeasure H x : ℂ)) ξ = 1 ∨
      ringDFT (residueChar F m hm) (fun x => (submoduleUniformMeasure H x : ℂ)) ξ = 0 := by
  classical
  let ψ := residueChar F m hm
  let s : Finset (TruncPoly F m) := Finset.univ.filter (· ∈ H)
  have hs_card : s.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs_pos : (0 : ℕ) < Nat.card H := by
    rw [← hs_card]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩
  have hcard_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  have hdft_eq :
      ringDFT ψ (fun x => (submoduleUniformMeasure H x : ℂ)) ξ =
        (Nat.card H : ℂ)⁻¹ * ∑ h ∈ s, ψ (ξ * h) := by
    unfold ringDFT submoduleUniformMeasure
    rw [Finset.mul_sum]
    symm
    dsimp only [s]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hdft_eq]
  by_cases hall : ∀ h ∈ H, ψ (ξ * h) = 1
  · left
    have hsum : ∑ h ∈ s, ψ (ξ * h) = (Nat.card H : ℂ) := by
      have : ∑ h ∈ s, ψ (ξ * h) = ∑ _h ∈ s, (1 : ℂ) :=
        Finset.sum_congr rfl fun h hh => hall h (Finset.mem_filter.mp hh).2
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
    rw [hsum, inv_mul_cancel₀ hcard_ne]
  · right
    push Not at hall
    rcases hall with ⟨h₀, hh₀, hne1⟩
    set S : ℂ := ∑ h ∈ s, ψ (ξ * h)
    have hshift : ψ (ξ * h₀) * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ => h + h₀) ?_ ?_ ?_ ?_
      · intro h hh
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, H.add_mem (Finset.mem_filter.mp hh).2 hh₀⟩
      · intro h₁ _ h₂ _ heq
        exact add_right_cancel heq
      · intro h hh
        refine ⟨h - h₀,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.sub_mem (Finset.mem_filter.mp hh).2 hh₀⟩,
          sub_add_cancel h h₀⟩
      · intro h _
        rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
    have hzero : (ψ (ξ * h₀) - 1) * S = 0 := by linear_combination hshift
    have hS0 : S = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)
    rw [hS0, mul_zero]

/-- **Proposition 1.12 (Existence of a Nonzero Unit-Modulus Fourier Peak for Proper Submodules)**:
If `H < ⊤` is any proper `ZMod p`-submodule of `TruncPoly F m`, there exists a nonzero frequency
`ξ ≠ 0` such that `ringDFT (residueChar F m hm) μ_H ξ = 1`. -/
theorem proper_addSubgroup_has_nonzero_unit_dft_peak
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (H : Submodule (ZMod p) (TruncPoly F m)) (hH : H ≠ ⊤) :
    ∃ ξ : TruncPoly F m, ξ ≠ 0 ∧
      ringDFT (residueChar F m hm) (fun x => (submoduleUniformMeasure H x : ℂ)) ξ = 1 := by
  classical
  let ψ := residueChar F m hm
  let μ := fun x => (submoduleUniformMeasure H x : ℂ)
  let s : Finset (TruncPoly F m) := Finset.univ.filter (· ∈ H)
  have hs_card : s.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs_pos : (0 : ℕ) < Nat.card H := by
    rw [← hs_card]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩
  have hlt : Nat.card H < Fintype.card F ^ m := by
    have hne : ∃ x : TruncPoly F m, x ∉ H := by
      by_contra hall
      push Not at hall
      apply hH
      ext x
      simp [hall x]
    rcases hne with ⟨x₀, hx₀⟩
    have hss : s ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ s, fun heq => ?_⟩
      have : x₀ ∈ s := heq ▸ Finset.mem_univ x₀
      exact hx₀ (Finset.mem_filter.mp this).2
    have hcard_lt := Finset.card_lt_card hss
    rw [hs_card, Finset.card_univ, TruncPoly.card_truncPoly] at hcard_lt
    exact hcard_lt
  have hpars := parseval_truncPoly_ring F m hm μ
  have hl2 : ∑ x : TruncPoly F m, ‖μ x‖ ^ 2 = (Nat.card H : ℝ)⁻¹ := by
    have h1 :
        ∑ x : TruncPoly F m, ‖μ x‖ ^ 2 =
          ∑ x ∈ s, ((Nat.card H : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [μ, submoduleUniformMeasure]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp
    rw [h1, Finset.sum_const, nsmul_eq_mul, hs_card]
    have hne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    field_simp [hne]
  rw [hl2] at hpars
  have hsum_gt_one : (1 : ℝ) < ∑ ξ : TruncPoly F m, ‖ringDFT ψ μ ξ‖ ^ 2 := by
    rw [hpars]
    have hHpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr hs_pos
    have hltR : (Nat.card H : ℝ) < ((Fintype.card F ^ m : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [← div_eq_mul_inv, one_lt_div hHpos]
    exact hltR
  by_contra hnone
  push Not at hnone
  have hzero_of_ne (ξ : TruncPoly F m) (hξ : ξ ≠ 0) : ringDFT ψ μ ξ = 0 :=
    (addSubgroup_uniform_dft_zero_or_one F hm H ξ).resolve_left (hnone ξ hξ)
  have hsum_le_one : ∑ ξ : TruncPoly F m, ‖ringDFT ψ μ ξ‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single (0 : TruncPoly F m)]
    · rcases addSubgroup_uniform_dft_zero_or_one F hm H 0 with h1 | h0
      · rw [h1]; norm_num
      · rw [h0]; norm_num
    · intro ξ _ hξ
      rw [hzero_of_ne ξ hξ]
      simp
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  linarith

end PontryaginSubgroupSpectrum

/-! ## Section 3: Ultrametric Inductive Tree-Pruning Engine -/

section TreePruningEngine

/-- One-step weighted-average pruning inequality: if `P w ≥ 0`, `∑ w, P w = 1`,
`F_child w ≤ M` (`0 ≤ M`), and some `w₀` has `ρ ≤ P w₀` and `F_child w₀ ≤ 0`, then
`∑ w, P w * F_child w ≤ (1 - ρ) * M`. -/
private lemma one_step_pruning_le {α : Type*} [Fintype α] [DecidableEq α]
    {P F_child : α → ℝ} {ρ M : ℝ}
    (hP0 : ∀ w, 0 ≤ P w) (hP1 : ∑ w : α, P w = 1)
    (hM0 : 0 ≤ M) (hF_le : ∀ w, F_child w ≤ M)
    {w₀ : α} (hPw₀ : ρ ≤ P w₀) (hFw₀ : F_child w₀ ≤ 0) :
    ∑ w : α, P w * F_child w ≤ (1 - ρ) * M := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun w => P w * F_child w) (Finset.mem_univ w₀)
  have hPsplit := Finset.add_sum_erase Finset.univ P (Finset.mem_univ w₀)
  have hsum_erase_P : ∑ w ∈ Finset.univ.erase w₀, P w = 1 - P w₀ := by linarith
  calc
    ∑ w : α, P w * F_child w
        = P w₀ * F_child w₀ + ∑ w ∈ Finset.univ.erase w₀, P w * F_child w := hsplit.symm
    _ ≤ 0 + ∑ w ∈ Finset.univ.erase w₀, P w * M := by
          refine add_le_add (mul_nonpos_of_nonneg_of_nonpos (hP0 w₀) hFw₀) ?_
          exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hF_le w) (hP0 w)
    _ = (∑ w ∈ Finset.univ.erase w₀, P w) * M := by rw [zero_add, Finset.sum_mul]
    _ = (1 - P w₀) * M := by rw [hsum_erase_P]
    _ ≤ (1 - ρ) * M := mul_le_mul_of_nonneg_right (by linarith) hM0

/-- **Theorem 1.10(b)-(c) Engine — Subcase B Uniform Backward-Induction Tree-Pruning Bound**:
On a rooted finite-depth tree of depth `T` with conditional transition probabilities `P u w ≥ 0`,
`∑ w, P u w = 1`, if at every internal node `u` of depth `< T` some child `w` with `P u w ≥ ρ`
(`0 ≤ ρ ≤ 1`) has `F (child u w) = 0`, then `F root ≤ (1 - ρ) ^ T`. -/
theorem tree_pruning_uniform_bound
    {V α : Type*} [Fintype α]
    (T : ℕ) (root : V) (depth : V → ℕ) (child : V → α → V)
    (P : V → α → ℝ) (F : V → ℝ) (ρ : ℝ)
    (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hroot : depth root = 0)
    (hdepth : ∀ u w, depth (child u w) = depth u + 1)
    (hP0 : ∀ u w, 0 ≤ P u w)
    (hP1 : ∀ u, ∑ w : α, P u w = 1)
    (hF_leaf : ∀ u, depth u = T → F u ≤ 1)
    (hF_step : ∀ u, depth u < T → F u ≤ ∑ w : α, P u w * F (child u w))
    (hprune : ∀ u, depth u < T → ∃ w : α, ρ ≤ P u w ∧ F (child u w) = 0) :
    F root ≤ (1 - ρ) ^ T := by
  classical
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hind : ∀ k : ℕ, ∀ u : V, depth u + k = T → F u ≤ (1 - ρ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simpa using hF_leaf u (by omega)
    | succ k ih =>
      intro u hu
      have hlt : depth u < T := by omega
      obtain ⟨w₀, hPw₀, hFw₀⟩ := hprune u hlt
      have hchild : ∀ w : α, F (child u w) ≤ (1 - ρ) ^ k := fun w =>
        ih (child u w) (by rw [hdepth u w]; omega)
      calc
        F u ≤ ∑ w : α, P u w * F (child u w) := hF_step u hlt
        _ ≤ (1 - ρ) * (1 - ρ) ^ k :=
              one_step_pruning_le (hP0 u) (hP1 u) (pow_nonneg h1ρ k) hchild hPw₀ (le_of_eq hFw₀)
        _ = (1 - ρ) ^ (k + 1) := (pow_succ' (1 - ρ) k).symm
  exact hind T root (by omega)

/-- **Theorem 1.10(b)-(c) Engine — Subcase A Alternating Hit/Forbidden Backward Induction
(Node-Level Bound)**:
At every node `u` of depth `t ≤ T`,
`F u ≤ if isHit u then (1 - ρ) ^ ((T - t) / 2) else (1 - ρ) ^ ((T - t + 1) / 2)`. -/
theorem tree_pruning_alternating_node_bound
    {V α : Type*} [Fintype α]
    (T : ℕ) (depth : V → ℕ) (child : V → α → V)
    (P : V → α → ℝ) (F : V → ℝ) (isHit : V → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hdepth : ∀ u w, depth (child u w) = depth u + 1)
    (hP0 : ∀ u w, 0 ≤ P u w)
    (hP1 : ∀ u, ∑ w : α, P u w = 1)
    (hF_leaf : ∀ u, depth u = T → F u ≤ 1)
    (hF_step : ∀ u, depth u < T → F u ≤ ∑ w : α, P u w * F (child u w))
    (hforbid : ∀ u, depth u < T → isHit u = false → ∃ w : α, ρ ≤ P u w ∧ F (child u w) = 0)
    (hhit : ∀ u, depth u < T → isHit u = true → ∀ w : α, isHit (child u w) = false) :
    ∀ u : V, depth u ≤ T →
      F u ≤ if isHit u then (1 - ρ) ^ ((T - depth u) / 2)
        else (1 - ρ) ^ ((T - depth u + 1) / 2) := by
  classical
  have h1ρ0 : 0 ≤ 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ ≤ 1 := by linarith
  have hind : ∀ k : ℕ, ∀ u : V, depth u + k = T →
      F u ≤ if isHit u then (1 - ρ) ^ (k / 2) else (1 - ρ) ^ ((k + 1) / 2) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hleaf := hF_leaf u (by omega)
      cases isHit u <;> simpa using hleaf
    | succ k ih =>
      intro u hu
      have hlt : depth u < T := by omega
      cases hhit_u : isHit u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨w₀, hPw₀, hFw₀⟩ := hforbid u hlt hhit_u
        have hchild : ∀ w : α, F (child u w) ≤ (1 - ρ) ^ (k / 2) := by
          intro w
          have hw := ih (child u w) (by rw [hdepth u w]; omega)
          cases hhw : isHit (child u w)
          · rw [hhw] at hw
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            exact le_trans hw (pow_le_pow_of_le_one h1ρ0 h1ρ1 (Nat.div_le_div_right (by omega)))
          · rw [hhw] at hw
            simpa using hw
        have hexp : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
        calc
          F u ≤ ∑ w : α, P u w * F (child u w) := hF_step u hlt
          _ ≤ (1 - ρ) * (1 - ρ) ^ (k / 2) :=
                one_step_pruning_le (hP0 u) (hP1 u) (pow_nonneg h1ρ0 _) hchild hPw₀ (le_of_eq hFw₀)
          _ = (1 - ρ) ^ (k / 2 + 1) := (pow_succ' (1 - ρ) (k / 2)).symm
          _ = (1 - ρ) ^ ((k + 1 + 1) / 2) := by rw [hexp]
      · simp only [↓reduceIte]
        have hchild : ∀ w : α, F (child u w) ≤ (1 - ρ) ^ ((k + 1) / 2) := by
          intro w
          have hw := ih (child u w) (by rw [hdepth u w]; omega)
          rw [hhit u hlt hhit_u w] at hw
          simpa using hw
        calc
          F u ≤ ∑ w : α, P u w * F (child u w) := hF_step u hlt
          _ ≤ ∑ w : α, P u w * (1 - ρ) ^ ((k + 1) / 2) :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hchild w) (hP0 u w)
          _ = (∑ w : α, P u w) * (1 - ρ) ^ ((k + 1) / 2) := (Finset.sum_mul _ _ _).symm
          _ = (1 - ρ) ^ ((k + 1) / 2) := by rw [hP1 u, one_mul]
  intro u hu
  have hk : depth u + (T - depth u) = T := Nat.add_sub_of_le hu
  exact hind (T - depth u) u hk

/-- **Theorem 1.10(b)-(c) Engine — Subcase A Root Bound**:
Under the alternating hit/forbidden hypothesis, `F root ≤ (1 - ρ) ^ (T / 2)`. -/
theorem tree_pruning_alternating_bound
    {V α : Type*} [Fintype α]
    (T : ℕ) (root : V) (depth : V → ℕ) (child : V → α → V)
    (P : V → α → ℝ) (F : V → ℝ) (isHit : V → Bool) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hroot : depth root = 0)
    (hdepth : ∀ u w, depth (child u w) = depth u + 1)
    (hP0 : ∀ u w, 0 ≤ P u w)
    (hP1 : ∀ u, ∑ w : α, P u w = 1)
    (hF_leaf : ∀ u, depth u = T → F u ≤ 1)
    (hF_step : ∀ u, depth u < T → F u ≤ ∑ w : α, P u w * F (child u w))
    (hforbid : ∀ u, depth u < T → isHit u = false → ∃ w : α, ρ ≤ P u w ∧ F (child u w) = 0)
    (hhit : ∀ u, depth u < T → isHit u = true → ∀ w : α, isHit (child u w) = false) :
    F root ≤ (1 - ρ) ^ (T / 2) := by
  have h1ρ0 : 0 ≤ 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ ≤ 1 := by linarith
  have hnode := tree_pruning_alternating_node_bound T depth child P F isHit ρ hρ0 hρ1
    hdepth hP0 hP1 hF_leaf hF_step hforbid hhit root (by omega)
  rw [hroot, Nat.sub_zero] at hnode
  cases h : isHit root
  · rw [h] at hnode
    simp only [Bool.false_eq_true, ↓reduceIte] at hnode
    exact le_trans hnode (pow_le_pow_of_le_one h1ρ0 h1ρ1 (Nat.div_le_div_right (by omega)))
  · rw [h] at hnode
    simpa using hnode

/-- **Prime-Field Non-Trapping Criterion**:
Pairwise valuation differences `valDiff x y` (`x ≠ y`) are trapped inside a proper arithmetic
progression `d ∣ (v₀ + valDiff x y)` (`d ≥ 2`) if and only if some `d ≥ 2` divides every
difference `(valDiff x₁ y₁ : ℤ) - (valDiff x₂ y₂ : ℤ)` between pairwise valuations. -/
theorem prime_field_non_trapping_iff_val_diff_gcd_one
    {S : Type*} (valDiff : S → S → ℕ) :
    (∃ d : ℕ, 2 ≤ d ∧ ∃ v₀ : ℕ, ∀ x y : S, x ≠ y → d ∣ (v₀ + valDiff x y)) ↔
      (∃ d : ℕ, 2 ≤ d ∧ ∀ x₁ y₁ x₂ y₂ : S, x₁ ≠ y₁ → x₂ ≠ y₂ →
        (d : ℤ) ∣ ((valDiff x₁ y₁ : ℤ) - (valDiff x₂ y₂ : ℤ))) := by
  constructor
  · rintro ⟨d, hd, v₀, hdiv⟩
    refine ⟨d, hd, fun x₁ y₁ x₂ y₂ h₁ h₂ => ?_⟩
    have hd1 : (d : ℤ) ∣ ((v₀ : ℤ) + (valDiff x₁ y₁ : ℤ)) := by
      exact_mod_cast hdiv x₁ y₁ h₁
    have hd2 : (d : ℤ) ∣ ((v₀ : ℤ) + (valDiff x₂ y₂ : ℤ)) := by
      exact_mod_cast hdiv x₂ y₂ h₂
    have hsub := dvd_sub hd1 hd2
    simpa [add_sub_add_left_eq_sub] using hsub
  · rintro ⟨d, hd, hdiff⟩
    refine ⟨d, hd, ?_⟩
    by_cases hex : ∃ x₀ y₀ : S, x₀ ≠ y₀
    · rcases hex with ⟨x₀, y₀, h₀⟩
      refine ⟨d - valDiff x₀ y₀ % d, fun x y hxy => ?_⟩
      have hd0 : 0 < d := by omega
      have hmod_lt : valDiff x₀ y₀ % d < d := Nat.mod_lt _ hd0
      have hv0_dvd : d ∣ ((d - valDiff x₀ y₀ % d) + valDiff x₀ y₀) := by
        refine ⟨valDiff x₀ y₀ / d + 1, ?_⟩
        have hdm := Nat.div_add_mod (valDiff x₀ y₀) d
        rw [mul_add, mul_one]
        omega
      have hv0_dvdZ : (d : ℤ) ∣ (((d - valDiff x₀ y₀ % d : ℕ) : ℤ) + (valDiff x₀ y₀ : ℤ)) := by
        exact_mod_cast hv0_dvd
      have haddZ := dvd_add hv0_dvdZ (hdiff x y x₀ y₀ hxy h₀)
      have heqZ :
          (((d - valDiff x₀ y₀ % d : ℕ) : ℤ) + (valDiff x₀ y₀ : ℤ)) +
            ((valDiff x y : ℤ) - (valDiff x₀ y₀ : ℤ)) =
          (((d - valDiff x₀ y₀ % d) + valDiff x y : ℕ) : ℤ) := by
        push_cast
        ring
      rw [heqZ] at haddZ
      exact Int.natCast_dvd_natCast.mp haddZ
    · refine ⟨0, fun x y hxy => ?_⟩
      exact absurd ⟨x, y, hxy⟩ hex

/-- **Wild Characteristic-2 Frobenius Square-Root Pullback for Odd `d`**:
Over a finite field `F` of characteristic `2`, for any subfield `E : Subfield F`, units
`γ c₀ : Fˣ`, odd `d`, and `j r_b : ℕ`, there exist `v₀ : ℕ` and `u₀ : Fˣ` such that for all
`v : ℕ` and `x : F`,
`(d ∣ (j + 2 * r_b + 2 * v) ∧ (c₀ : F) * x ^ 2 ∈ (γ : F) ^ ((j + 2 * r_b + 2 * v) / d) • (E : Set F))`
implies
`(d ∣ (v₀ + v) ∧ x ∈ ((u₀ : F) * (γ : F) ^ ((v₀ + v) / d)) • (E : Set F))`. -/
theorem char2_frobenius_odd_d_tree_pullback
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (E : Subfield F) (γ c₀ : Fˣ) {d : ℕ} (hd_odd : Odd d) (j r_b : ℕ) :
    ∃ (v₀ : ℕ) (u₀ : Fˣ), ∀ (v : ℕ) (x : F),
      (d ∣ (j + 2 * r_b + 2 * v) ∧
        (c₀ : F) * x ^ 2 ∈ (γ : F) ^ ((j + 2 * r_b + 2 * v) / d) • (E : Set F)) →
      (d ∣ (v₀ + v) ∧
        x ∈ ((u₀ : F) * (γ : F) ^ ((v₀ + v) / d)) • (E : Set F)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Frobenius `a ↦ a ^ 2` is bijective on the finite field `F` and preserves `E` bijectively.
  have hfrob_inj : Function.Injective (frobenius F 2) := (frobenius F 2).injective
  have hfrob_surj : Function.Surjective (frobenius F 2) := Finite.surjective_of_injective hfrob_inj
  have hsq_mem_E : ∀ a : F, a ^ 2 ∈ E → a ∈ E := by
    intro a ha
    let fE : E → E := fun e => ⟨(e : F) ^ 2, E.pow_mem e.2 2⟩
    have hfE_inj : Function.Injective fE := by
      intro e₁ e₂ h
      apply Subtype.ext
      exact hfrob_inj (by simpa [fE, frobenius_def] using congrArg Subtype.val h)
    have hfE_surj : Function.Surjective fE := Finite.surjective_of_injective hfE_inj
    obtain ⟨e, he⟩ := hfE_surj ⟨a ^ 2, ha⟩
    have ha_eq : a = e := hfrob_inj (by
      have hv := congrArg Subtype.val he
      simpa [fE, frobenius_def] using hv.symm)
    rw [ha_eq]
    exact e.2
  -- Pick `u₀ : Fˣ` with `(u₀ : F) ^ 2 = (c₀⁻¹ : F) * ((γ⁻¹ : F) ^ (j + 2 * r_b))`.
  set target : Fˣ := c₀⁻¹ * (γ⁻¹) ^ (j + 2 * r_b)
  obtain ⟨u₀_val, hu₀_sq⟩ := hfrob_surj (target : F)
  have hu₀_sq' : u₀_val ^ 2 = (target : F) := by simpa [frobenius_def] using hu₀_sq
  have hu₀_ne : u₀_val ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hu₀_sq'
    exact target.ne_zero hu₀_sq'.symm
  let u₀ : Fˣ := Units.mk0 u₀_val hu₀_ne
  -- Arithmetic pullback for odd `d = 2 * k_d + 1`: set `v₀ = (k_d + 1) * (j + 2 * r_b)`.
  rcases hd_odd with ⟨k_d, hk_d⟩
  have hd_pos : 0 < d := by omega
  refine ⟨(k_d + 1) * (j + 2 * r_b), u₀, ?_⟩
  intro v x ⟨hdvd, hmem⟩
  -- Step 1: `d ∣ v₀ + v`.
  have hdvd_v0 : d ∣ ((k_d + 1) * (j + 2 * r_b) + v) := by
    have hmul : d ∣ (k_d + 1) * (j + 2 * r_b + 2 * v) := dvd_mul_of_dvd_right hdvd (k_d + 1)
    have heq : (k_d + 1) * (j + 2 * r_b + 2 * v) =
        ((k_d + 1) * (j + 2 * r_b) + v) + d * v := by
      rw [hk_d]
      ring
    rw [heq] at hmul
    exact (Nat.dvd_add_left (dvd_mul_right d v)).mp hmul
  refine ⟨hdvd_v0, ?_⟩
  -- Step 2: exact quotient identity `2 * ((v₀ + v) / d) = (j + 2 * r_b) + (j + 2 * r_b + 2 * v) / d`.
  set q₁ : ℕ := (j + 2 * r_b + 2 * v) / d
  set q₂ : ℕ := ((k_d + 1) * (j + 2 * r_b) + v) / d
  have hq1 : d * q₁ = j + 2 * r_b + 2 * v := Nat.mul_div_cancel' hdvd
  have hq2 : d * q₂ = (k_d + 1) * (j + 2 * r_b) + v := Nat.mul_div_cancel' hdvd_v0
  have hquot_id : 2 * q₂ = (j + 2 * r_b) + q₁ := by
    have hmul : d * (2 * q₂) = d * ((j + 2 * r_b) + q₁) := by
      calc
        d * (2 * q₂) = 2 * (d * q₂) := by ring
        _ = 2 * ((k_d + 1) * (j + 2 * r_b) + v) := by rw [hq2]
        _ = (2 * k_d + 1) * (j + 2 * r_b) + (j + 2 * r_b + 2 * v) := by ring
        _ = d * (j + 2 * r_b) + d * q₁ := by rw [← hk_d, ← hq1]
        _ = d * ((j + 2 * r_b) + q₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  -- Step 3: pull back membership via Frobenius on `E`.
  rcases Set.mem_smul_set.mp hmem with ⟨e, heE, heq⟩
  change (γ : F) ^ q₁ * e = (c₀ : F) * x ^ 2 at heq
  set scale : F := (u₀ : F) * (γ : F) ^ q₂
  have hscale_ne : scale ≠ 0 := mul_ne_zero u₀.ne_zero (pow_ne_zero _ γ.ne_zero)
  have hscale_sq : scale ^ 2 = (c₀⁻¹ : F) * (γ : F) ^ q₁ := by
    have hinv : (γ⁻¹ : F) * (γ : F) = 1 := by
      simp
    have hγ_pow : ((γ⁻¹ : F) ^ (j + 2 * r_b)) * ((γ : F) ^ q₂) ^ 2 = (γ : F) ^ q₁ := by
      rw [← pow_mul, mul_comm q₂ 2, hquot_id, pow_add (γ : F), ← mul_assoc, ← mul_pow, hinv,
        one_pow, one_mul]
    have hu₀_val_sq : (u₀ : F) ^ 2 = (c₀⁻¹ : F) * ((γ⁻¹ : F) ^ (j + 2 * r_b)) := by
      change u₀_val ^ 2 = (c₀⁻¹ : F) * ((γ⁻¹ : F) ^ (j + 2 * r_b))
      rw [hu₀_sq']
      simp [target]
    calc
      scale ^ 2 = (u₀ : F) ^ 2 * ((γ : F) ^ q₂) ^ 2 := mul_pow _ _ 2
      _ = ((c₀⁻¹ : F) * ((γ⁻¹ : F) ^ (j + 2 * r_b))) * ((γ : F) ^ q₂) ^ 2 := by
            rw [hu₀_val_sq]
      _ = (c₀⁻¹ : F) * (((γ⁻¹ : F) ^ (j + 2 * r_b)) * ((γ : F) ^ q₂) ^ 2) := by ring
      _ = (c₀⁻¹ : F) * (γ : F) ^ q₁ := by rw [hγ_pow]
  have hratio_sq : (x * scale⁻¹) ^ 2 = e := by
    have hc0_inv : (c₀⁻¹ : F) * (c₀ : F) = 1 := by
      simp
    have hx_sq : x ^ 2 = scale ^ 2 * e := by
      calc
        x ^ 2 = ((c₀⁻¹ : F) * (c₀ : F)) * x ^ 2 := by rw [hc0_inv, one_mul]
        _ = (c₀⁻¹ : F) * ((c₀ : F) * x ^ 2) := by ring
        _ = (c₀⁻¹ : F) * ((γ : F) ^ q₁ * e) := by rw [heq]
        _ = ((c₀⁻¹ : F) * (γ : F) ^ q₁) * e := by ring
        _ = scale ^ 2 * e := by rw [hscale_sq]
    rw [mul_pow, hx_sq, mul_assoc, mul_comm e, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hscale_ne, one_pow, one_mul]
  have he'_mem : x * scale⁻¹ ∈ E := hsq_mem_E (x * scale⁻¹) (hratio_sq ▸ heE)
  refine Set.mem_smul_set.mpr ⟨x * scale⁻¹, he'_mem, ?_⟩
  change scale * (x * scale⁻¹) = x
  rw [mul_comm x scale⁻¹, ← mul_assoc, mul_inv_cancel₀ hscale_ne, one_mul]

end TreePruningEngine

end CharpSumProduct
