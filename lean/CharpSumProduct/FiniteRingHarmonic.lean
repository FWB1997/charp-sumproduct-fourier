import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Finite Commutative Ring Harmonic Analysis, Ultrametric Frostman Preservation,
Constant-1 Multilinear Cauchy–Schwarz Decay, and Truncated Polynomial Rings

This module provides the harmonic-analytic infrastructure for sum-product and
multilinear exponential sum decay over finite commutative rings `R`, specialized
to the truncated polynomial ring `TruncPoly F m ≅ 𝔽_q[t] / (t^m)`.

## Main definitions and results

1. **Finite Commutative Ring DFT, Convolution & Parseval**:
   * `IsNondegenerateChar`, `isNondegenerateChar_of_kernel`, `isNondegenerateChar_iff_kernel`.
   * `ringDFT`, `parseval_finite_ring`.
   * `addConv`, `negMeasure`, `unitMulPush`, `unitMulConv`, `asymStep`, `l2NormSq`.
   * `dft_addConv`, `dft_mulPush`, `dft_unitMulConv`.
   * `unitMulConv_l2_contraction`, `addConv_l2_contraction`, `asymStep_l2_contraction`.

2. **Ultrametric Frostman Preservation**:
   * `addConv_preserves_coset_bound` for any `AddSubgroup R`.
   * `unitMulPush_preserves_ideal_bound`, `unitMulConv_preserves_ideal_bound`,
     `asymStep_preserves_ideal_bound`, `iterAsymStep_preserves_ideal_bound` for any `Ideal R`.

3. **Constant-1 Bidirectional Cauchy–Schwarz Iteration & Multilinear Decay**:
   * `iterAsymStep`, `multiExpSum`, `biMultiExpSum`.
   * `multilinear_cauchy_schwarz_step`, `iterated_cauchy_schwarz_const1`,
     `iterated_bidirectional_cauchy_schwarz_const1`.
   * `terminal_bilinear_plancherel_bound`, `multilinear_expSum_bound_from_flattening`.
   * `multilinear_expSum_power_decay`, `iterAsymStep_flattening_threshold`,
     `multilinear_expSum_power_decay_from_gain`, `biMultiExpSum_power_decay`.

4. **Truncated Polynomial Ring `𝔽_q[t] / (t^m)` & Canonical Residue Character**:
   * `TruncPoly F m` with `CommRing`, `Fintype`, `DecidableEq`, `card_truncPoly`,
     explicit Cauchy-product formula `truncPoly_mul_coeff`, and truncation ideals `truncPolyIdeal`.
   * `truncPolyResidueChar F m hm` with explicit exponential formula
     `truncPolyResidueChar_apply_exp` and non-degeneracy proof
     `truncPoly_residueChar_nondegenerate`.
-/

open scoped BigOperators
open Finset

namespace CharpSumProduct.FiniteRingHarmonic

section Definitions

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- A unitary additive character `ψ : AddChar R ℂ` satisfying full orthogonality on `R`. -/
def IsNondegenerateChar (ψ : AddChar R ℂ) : Prop :=
  (∀ x : R, ‖ψ x‖ = 1) ∧
    (∀ x : R, ∑ y : R, ψ (x * y) = if x = 0 then (Fintype.card R : ℂ) else 0)

/-- Discrete Fourier transform on a finite commutative ring `R` with respect to an
additive character `ψ : AddChar R ℂ`. -/
def ringDFT (ψ : AddChar R ℂ) (f : R → ℂ) (ξ : R) : ℂ :=
  ∑ x : R, f x * ψ (ξ * x)

/-- Additive convolution on a finite commutative ring `R`. -/
def addConv {α : Type*} [Semiring α] (f g : R → α) (x : R) : α :=
  ∑ y : R, f y * g (x - y)

/-- Negation pushforward `x ↦ f (-x)` of a function on `R`. -/
def negMeasure {α : Type*} (f : R → α) (x : R) : α :=
  f (-x)

/-- Unit multiplicative pushforward `x ↦ f (b⁻¹ * x)` for a unit `b : Rˣ`. -/
def unitMulPush {α : Type*} (b : Rˣ) (f : R → α) (x : R) : α :=
  f ((b⁻¹ : Rˣ).val * x)

/-- Asymmetric unit-multiplicative convolution: `σ` is supported on units `Rˣ`,
while `ν` is defined on all of `R`. -/
def unitMulConv {α : Type*} [Semiring α] (σ : Rˣ → α) (ν : R → α) (x : R) : α :=
  ∑ b : Rˣ, σ b * ν ((b⁻¹ : Rˣ).val * x)

/-- One asymmetric flattening step `(σ · ν) ⊞ (-(σ · ν))`. -/
def asymStep (σ : Rˣ → ℝ) (ν : R → ℝ) : R → ℝ :=
  addConv (unitMulConv σ ν) (negMeasure (unitMulConv σ ν))

/-- Squared `ℓ²` norm on `R`. -/
def l2NormSq (f : R → ℝ) : ℝ :=
  ∑ x : R, (f x) ^ 2

/-- Iterated asymmetric flattening step applying `σ 0, σ 1, ..., σ (k - 1)` successively. -/
def iterAsymStep : (k : ℕ) → (Fin k → Rˣ → ℝ) → (R → ℝ) → (R → ℝ)
  | 0, _, ν => ν
  | k + 1, σ, ν => iterAsymStep k (Fin.tail σ) (asymStep (σ 0) ν)

/-- The `(k + 2)`-fold multilinear exponential sum pairing `μ₀`, unit measures `σ : Fin k → Rˣ → ℝ`,
and terminal measure `μ₁` at frequency `ξ : R`. -/
def multiExpSum (ψ : AddChar R ℂ) (ξ : R)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ) : ℂ :=
  ∑ x : R, ∑ y : R, ∑ u : Fin k → Rˣ,
    ((μ₀ x : ℂ) * (μ₁ y : ℂ) * ∏ i : Fin k, (σ i (u i) : ℂ)) *
      ψ (ξ * x * y * ∏ i : Fin k, (u i).val)

/-- Two-sided multilinear exponential sum pairing `(μ, σ)` on the left with `(ν, τ)` on the right. -/
def biMultiExpSum (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) : ℂ :=
  ∑ x : R, ∑ y : R, ∑ u : Fin r → Rˣ, ∑ v : Fin s → Rˣ,
    ((μ x : ℂ) * (ν y : ℂ) * (∏ i : Fin r, (σ i (u i) : ℂ)) * (∏ j : Fin s, (τ j (v j) : ℂ))) *
      ψ (ξ * x * y * (∏ i : Fin r, (u i).val) * (∏ j : Fin s, (v j).val))

end Definitions

section CharacterAndHarmonicBasics

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- Kernel characterization of a nondegenerate additive character on a finite commutative ring. -/
lemma isNondegenerateChar_of_kernel {ψ : AddChar R ℂ}
    (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (hker : ∀ x : R, (∀ y : R, ψ (x * y) = 1) → x = 0) :
    IsNondegenerateChar ψ := by
  refine ⟨hnorm, fun x => ?_⟩
  split_ifs with hx
  · simp [hx]
  · have hne : ψ.mulShift x ≠ 1 := by
      intro h1
      apply hx
      apply hker
      intro y
      have hy := DFunLike.congr_fun h1 y
      simpa [AddChar.mulShift_apply, mul_comm] using hy
    have hcomm : (∑ y : R, ψ (x * y)) = ∑ y : R, ψ.mulShift x y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [AddChar.mulShift_apply, mul_comm]
    rw [hcomm]
    exact AddChar.sum_eq_zero_of_ne_one hne

/-- Equivalence between orthogonality and trivial multiplicative kernel for unitary characters. -/
lemma isNondegenerateChar_iff_kernel {ψ : AddChar R ℂ} :
    IsNondegenerateChar ψ ↔
      (∀ x : R, ‖ψ x‖ = 1) ∧ (∀ x : R, (∀ y : R, ψ (x * y) = 1) → x = 0) := by
  constructor
  · intro hψ
    refine ⟨hψ.1, fun x hx => ?_⟩
    by_contra hx0
    have hsum := hψ.2 x
    simp [hx0] at hsum
    have hones : (∑ y : R, ψ (x * y)) = (Fintype.card R : ℂ) := by
      simp [hx]
    have hcard_pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨0⟩
    have hcard_ne : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    exact hcard_ne (hones.symm.trans hsum)
  · intro h
    exact isNondegenerateChar_of_kernel h.1 h.2

omit [Fintype R] [DecidableEq R] in
/-- For a unitary additive character `ψ : AddChar R ℂ`, complex conjugation equals negation. -/
lemma star_addChar_eq_neg {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (x : R) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  have hmul1 : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hmul2 : ψ x * starRingEnd ℂ (ψ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm x]
    norm_num
  have hne : ψ x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul1
    exact zero_ne_one hmul1
  exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)

/-- **Parseval's Identity** for `ringDFT` on any finite commutative ring with a nondegenerate
additive character. -/
theorem parseval_finite_ring {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (f : R → ℂ) :
    ∑ ξ : R, ‖ringDFT ψ f ξ‖ ^ 2 = (Fintype.card R : ℝ) * ∑ x : R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  have hexpand :
      (∑ ξ : R, ringDFT ψ f ξ * starRingEnd ℂ (ringDFT ψ f ξ)) =
        ∑ x : R, ∑ y : R, (f x * starRingEnd ℂ (f y)) * ∑ ξ : R, ψ ((x - y) * ξ) := by
    have h1 :
        (∑ ξ : R, ringDFT ψ f ξ * starRingEnd ℂ (ringDFT ψ f ξ)) =
          ∑ ξ : R, ∑ x : R, ∑ y : R,
            (f x * starRingEnd ℂ (f y)) * ψ ((x - y) * ξ) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [ringDFT, map_sum, map_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_addChar_eq_neg hψ.1]
      have hchar : ψ (ξ * x) * ψ (-(ξ * y)) = ψ ((x - y) * ξ) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        f x * ψ (ξ * x) * (starRingEnd ℂ (f y) * ψ (-(ξ * y)))
            = (f x * starRingEnd ℂ (f y)) * (ψ (ξ * x) * ψ (-(ξ * y))) := by ring
        _ = (f x * starRingEnd ℂ (f y)) * ψ ((x - y) * ξ) := by rw [hchar]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have horth (x : R) :
      (∑ y : R, (f x * starRingEnd ℂ (f y)) * ∑ ξ : R, ψ ((x - y) * ξ)) =
        (Fintype.card R : ℂ) * (f x * starRingEnd ℂ (f x)) := by
    simp only [hψ.2, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp_rw [horth, ← Finset.mul_sum]

omit [DecidableEq R] in
/-- **Convolution Theorem** for `ringDFT` and additive convolution. -/
theorem dft_addConv (ψ : AddChar R ℂ) (f g : R → ℂ) (ξ : R) :
    ringDFT ψ (addConv f g) ξ = ringDFT ψ f ξ * ringDFT ψ g ξ := by
  simp only [ringDFT, addConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (y : R) :
      (∑ x : R, f y * g (x - y) * ψ (ξ * x)) =
        (f y * ψ (ξ * y)) * ∑ z : R, g z * ψ (ξ * z) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
    simp only [Equiv.subRight_apply]
    have hphase : ψ (ξ * x) = ψ (ξ * y) * ψ (ξ * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hphase]
    ring
  simp_rw [hinner]

omit [DecidableEq R] in
/-- **DFT of Unit Multiplicative Pushforward**. -/
theorem dft_mulPush (ψ : AddChar R ℂ) (b : Rˣ) (f : R → ℂ) (ξ : R) :
    ringDFT ψ (unitMulPush b f) ξ = ringDFT ψ f (b.val * ξ) := by
  simp only [ringDFT, unitMulPush]
  refine Fintype.sum_equiv (b⁻¹).mulLeft _ _ fun x => ?_
  have hx : ξ * x = b.val * ξ * ((b⁻¹ : Rˣ).val * x) := by
    calc
      ξ * x = ξ * (1 * x) := by rw [one_mul]
      _ = ξ * ((b.val * (b⁻¹ : Rˣ).val) * x) := by rw [Units.mul_inv]
      _ = b.val * ξ * ((b⁻¹ : Rˣ).val * x) := by ring
  simp only [Units.mulLeft_apply]
  rw [hx]

/-- **DFT of Asymmetric Unit-Multiplicative Convolution**. -/
theorem dft_unitMulConv (ψ : AddChar R ℂ) (σ : Rˣ → ℂ) (ν : R → ℂ) (ξ : R) :
    ringDFT ψ (unitMulConv σ ν) ξ = ∑ b : Rˣ, σ b * ringDFT ψ ν (b.val * ξ) := by
  simp only [ringDFT, unitMulConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpush := dft_mulPush ψ b ν ξ
  simp only [ringDFT, unitMulPush] at hpush
  rw [← hpush, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end CharacterAndHarmonicBasics

section PreservationAndYoung

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

omit [CommRing R] [DecidableEq R] in
lemma l2NormSq_nonneg (f : R → ℝ) : 0 ≤ l2NormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq R] in
lemma l2NormSq_negMeasure (f : R → ℝ) : l2NormSq (negMeasure f) = l2NormSq f := by
  simpa only [l2NormSq, negMeasure] using
    Fintype.sum_equiv (Equiv.neg R) (fun x => (f (-x)) ^ 2) (fun x => (f x) ^ 2) (fun _ => rfl)

omit [Fintype R] [DecidableEq R] in
lemma negMeasure_nonneg {f : R → ℝ} (hf : ∀ x, 0 ≤ f x) (x : R) :
    0 ≤ negMeasure f x :=
  hf (-x)

omit [DecidableEq R] in
lemma negMeasure_sum (f : R → ℝ) : ∑ x : R, negMeasure f x = ∑ x : R, f x := by
  simpa only [negMeasure] using
    Fintype.sum_equiv (Equiv.neg R) (fun x => f (-x)) f (fun _ => rfl)

omit [DecidableEq R] in
lemma addConv_nonneg {f g : R → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : R) :
    0 ≤ addConv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (x - y))

omit [DecidableEq R] in
lemma addConv_sum (f g : R → ℝ) :
    ∑ x : R, addConv f g x = (∑ x : R, f x) * (∑ x : R, g x) := by
  simp only [addConv]
  rw [Finset.sum_comm]
  have hshift (y : R) : ∑ x : R, f y * g (x - y) = f y * ∑ z : R, g z := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g (fun _ => rfl)
  simp_rw [hshift, ← Finset.sum_mul]

omit [Fintype R] [DecidableEq R] in
lemma unitMulPush_nonneg (b : Rˣ) {f : R → ℝ} (hf : ∀ x, 0 ≤ f x) (x : R) :
    0 ≤ unitMulPush b f x :=
  hf _

omit [DecidableEq R] in
lemma unitMulPush_sum (b : Rˣ) (f : R → ℝ) :
    ∑ x : R, unitMulPush b f x = ∑ x : R, f x :=
  Fintype.sum_equiv (b⁻¹).mulLeft (fun x => f ((b⁻¹ : Rˣ).val * x)) f (fun _ => rfl)

omit [DecidableEq R] in
lemma l2NormSq_unitMulPush (b : Rˣ) (f : R → ℝ) :
    l2NormSq (unitMulPush b f) = l2NormSq f :=
  Fintype.sum_equiv (b⁻¹).mulLeft
    (fun x => (f ((b⁻¹ : Rˣ).val * x)) ^ 2) (fun x => (f x) ^ 2) (fun _ => rfl)

lemma unitMulConv_nonneg {σ : Rˣ → ℝ} {ν : R → ℝ}
    (hσ : ∀ b, 0 ≤ σ b) (hν : ∀ x, 0 ≤ ν x) (x : R) :
    0 ≤ unitMulConv σ ν x :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hσ b) (hν _)

lemma unitMulConv_sum (σ : Rˣ → ℝ) (ν : R → ℝ) :
    ∑ x : R, unitMulConv σ ν x = (∑ b : Rˣ, σ b) * (∑ x : R, ν x) := by
  simp only [unitMulConv]
  rw [Finset.sum_comm]
  have hmul (b : Rˣ) : ∑ x : R, σ b * ν ((b⁻¹ : Rˣ).val * x) = σ b * ∑ z : R, ν z := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (b⁻¹).mulLeft (fun x => ν ((b⁻¹ : Rˣ).val * x)) ν (fun _ => rfl)
  simp_rw [hmul, ← Finset.sum_mul]

lemma asymStep_nonneg {σ : Rˣ → ℝ} {ν : R → ℝ}
    (hσ : ∀ b, 0 ≤ σ b) (hν : ∀ x, 0 ≤ ν x) (x : R) :
    0 ≤ asymStep σ ν x :=
  addConv_nonneg (unitMulConv_nonneg hσ hν) (negMeasure_nonneg (unitMulConv_nonneg hσ hν)) x

lemma asymStep_sum (σ : Rˣ → ℝ) (ν : R → ℝ) :
    ∑ x : R, asymStep σ ν x = ((∑ b : Rˣ, σ b) * (∑ x : R, ν x)) ^ 2 := by
  rw [asymStep, addConv_sum, negMeasure_sum, unitMulConv_sum, sq]

/-- Weighted Cauchy–Schwarz helper for real sums with nonnegative weights summing to at most `1`. -/
private lemma weighted_sq_le_sum_sq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i ≤ 1) :
    (∑ i : ι, w i * a i) ^ 2 ≤ ∑ i : ι, w i * (a i) ^ 2 := by
  have hrew : ∑ i : ι, w i * a i = ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * a i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 i)]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  have h1 : ∑ i : ι, (Real.sqrt (w i)) ^ 2 = ∑ i : ι, w i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw0 i)
  have h2 : ∑ i : ι, (Real.sqrt (w i) * a i) ^ 2 = ∑ i : ι, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw0 i)]
  rw [h1, h2] at hcs
  have hnonneg : 0 ≤ ∑ i : ι, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg (a i))
  calc
    (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * a i)) ^ 2
        ≤ (∑ i : ι, w i) * ∑ i : ι, w i * (a i) ^ 2 := hcs
    _ ≤ 1 * ∑ i : ι, w i * (a i) ^ 2 := mul_le_mul_of_nonneg_right hw1 hnonneg
    _ = ∑ i : ι, w i * (a i) ^ 2 := one_mul _

/-- **Young `ℓ²` Contraction** for asymmetric unit-multiplicative convolution. -/
theorem unitMulConv_l2_contraction {σ : Rˣ → ℝ} (ν : R → ℝ)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1) :
    l2NormSq (unitMulConv σ ν) ≤ l2NormSq ν := by
  have hpt (x : R) :
      (unitMulConv σ ν x) ^ 2 ≤ ∑ b : Rˣ, σ b * (ν ((b⁻¹ : Rˣ).val * x)) ^ 2 :=
    weighted_sq_le_sum_sq σ (fun b => ν ((b⁻¹ : Rˣ).val * x)) hσ0 hσ1
  calc
    l2NormSq (unitMulConv σ ν)
        ≤ ∑ x : R, ∑ b : Rˣ, σ b * (ν ((b⁻¹ : Rˣ).val * x)) ^ 2 :=
      Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ b : Rˣ, ∑ x : R, σ b * (ν ((b⁻¹ : Rˣ).val * x)) ^ 2 := Finset.sum_comm
    _ = ∑ b : Rˣ, σ b * l2NormSq ν := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (b⁻¹).mulLeft
        (fun x => (ν ((b⁻¹ : Rˣ).val * x)) ^ 2) (fun x => (ν x) ^ 2) (fun _ => rfl)
    _ = (∑ b : Rˣ, σ b) * l2NormSq ν := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * l2NormSq ν := mul_le_mul_of_nonneg_right hσ1 (l2NormSq_nonneg ν)
    _ = l2NormSq ν := one_mul _

omit [DecidableEq R] in
/-- **Young `ℓ²` Contraction** for additive convolution against a sub-probability measure. -/
theorem addConv_l2_contraction (f : R → ℝ) {g : R → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∑ x : R, g x ≤ 1) :
    l2NormSq (addConv f g) ≤ l2NormSq f := by
  have hpt (x : R) :
      (addConv f g x) ^ 2 ≤ ∑ y : R, g (x - y) * (f y) ^ 2 := by
    have hcomm : addConv f g x = ∑ y : R, g (x - y) * f y := by
      simp only [addConv, mul_comm]
    rw [hcomm]
    have hsum : ∑ y : R, g (x - y) ≤ 1 := by
      have heq : ∑ y : R, g (x - y) = ∑ z : R, g z :=
        Fintype.sum_equiv (Equiv.subLeft x) (fun y => g (x - y)) g (fun _ => rfl)
      rwa [heq]
    exact weighted_sq_le_sum_sq (fun y => g (x - y)) f (fun y => hg0 (x - y)) hsum
  calc
    l2NormSq (addConv f g)
        ≤ ∑ x : R, ∑ y : R, g (x - y) * (f y) ^ 2 := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y : R, ∑ x : R, g (x - y) * (f y) ^ 2 := Finset.sum_comm
    _ = ∑ y : R, (∑ z : R, g z) * (f y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g (fun _ => rfl)
    _ = (∑ z : R, g z) * l2NormSq f := (Finset.mul_sum _ _ _).symm
    _ ≤ 1 * l2NormSq f := mul_le_mul_of_nonneg_right hg1 (l2NormSq_nonneg f)
    _ = l2NormSq f := one_mul _

/-- **Young `ℓ²` Contraction** for one asymmetric flattening step. -/
theorem asymStep_l2_contraction {σ : Rˣ → ℝ} {ν : R → ℝ}
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : R, ν x ≤ 1)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1) :
    l2NormSq (asymStep σ ν) ≤ l2NormSq ν := by
  have hneg0 : ∀ x, 0 ≤ negMeasure (unitMulConv σ ν) x :=
    negMeasure_nonneg (unitMulConv_nonneg hσ0 hν0)
  have hneg1 : ∑ x : R, negMeasure (unitMulConv σ ν) x ≤ 1 := by
    rw [negMeasure_sum, unitMulConv_sum]
    have hν_sum_nn : 0 ≤ ∑ x : R, ν x := Finset.sum_nonneg fun x _ => hν0 x
    calc
      (∑ b : Rˣ, σ b) * (∑ x : R, ν x) ≤ 1 * 1 := mul_le_mul hσ1 hν1 hν_sum_nn zero_le_one
      _ = 1 := one_mul 1
  exact (addConv_l2_contraction (unitMulConv σ ν) hneg0 hneg1).trans
    (unitMulConv_l2_contraction ν hσ0 hσ1)

lemma iterAsymStep_nonneg :
    ∀ {k : ℕ} {σ : Fin k → Rˣ → ℝ} {ν : R → ℝ},
      (∀ i b, 0 ≤ σ i b) → (∀ x, 0 ≤ ν x) → ∀ x, 0 ≤ iterAsymStep k σ ν x
  | 0, _, _, _, hν0, x => hν0 x
  | _ + 1, _, _, hσ0, hν0, x =>
    iterAsymStep_nonneg (fun i => hσ0 i.succ) (asymStep_nonneg (hσ0 0) hν0) x

lemma iterAsymStep_sum_le_one :
    ∀ {k : ℕ} {σ : Fin k → Rˣ → ℝ} {ν : R → ℝ},
      (∀ i b, 0 ≤ σ i b) → (∀ i, ∑ b : Rˣ, σ i b ≤ 1) →
      (∀ x, 0 ≤ ν x) → ∑ x : R, ν x ≤ 1 →
      ∑ x : R, iterAsymStep k σ ν x ≤ 1
  | 0, _, _, _, _, _, hν1 => hν1
  | _ + 1, σ, ν, hσ0, hσ1, hν0, hν1 => by
    apply iterAsymStep_sum_le_one (fun i => hσ0 i.succ) (fun i => hσ1 i.succ)
      (asymStep_nonneg (hσ0 0) hν0)
    rw [asymStep_sum]
    have hσ_nn : 0 ≤ ∑ b : Rˣ, σ 0 b := Finset.sum_nonneg fun b _ => hσ0 0 b
    have hν_nn : 0 ≤ ∑ x : R, ν x := Finset.sum_nonneg fun x _ => hν0 x
    have hprod_nn : 0 ≤ (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) := mul_nonneg hσ_nn hν_nn
    have hprod_le : (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 := by
      calc
        (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 * 1 :=
          mul_le_mul (hσ1 0) hν1 hν_nn zero_le_one
        _ = 1 := one_mul 1
    nlinarith

lemma iterAsymStep_sum_eq_one :
    ∀ {k : ℕ} {σ : Fin k → Rˣ → ℝ} {ν : R → ℝ},
      (∀ i, ∑ b : Rˣ, σ i b = 1) → ∑ x : R, ν x = 1 →
      ∑ x : R, iterAsymStep k σ ν x = 1
  | 0, _, _, _, hν1 => hν1
  | _ + 1, σ, ν, hσ1, hν1 => by
    apply iterAsymStep_sum_eq_one (fun i => hσ1 i.succ)
    rw [asymStep_sum, hσ1 0, hν1]
    norm_num

lemma iterAsymStep_l2_contraction :
    ∀ {k : ℕ} {σ : Fin k → Rˣ → ℝ} {ν : R → ℝ},
      (∀ i b, 0 ≤ σ i b) → (∀ i, ∑ b : Rˣ, σ i b ≤ 1) →
      (∀ x, 0 ≤ ν x) → ∑ x : R, ν x ≤ 1 →
      l2NormSq (iterAsymStep k σ ν) ≤ l2NormSq ν
  | 0, _, _, _, _, _, _ => le_rfl
  | _ + 1, σ, ν, hσ0, hσ1, hν0, hν1 => by
    have hstep_nn : ∀ x, 0 ≤ asymStep (σ 0) ν x := asymStep_nonneg (hσ0 0) hν0
    have hstep_sum : ∑ x : R, asymStep (σ 0) ν x ≤ 1 := by
      rw [asymStep_sum]
      have hσ_nn : 0 ≤ ∑ b : Rˣ, σ 0 b := Finset.sum_nonneg fun b _ => hσ0 0 b
      have hν_nn : 0 ≤ ∑ x : R, ν x := Finset.sum_nonneg fun x _ => hν0 x
      have hprod_nn : 0 ≤ (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) := mul_nonneg hσ_nn hν_nn
      have hprod_le : (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 := by
        calc
          (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 * 1 :=
            mul_le_mul (hσ1 0) hν1 hν_nn zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    exact (iterAsymStep_l2_contraction (fun i => hσ0 i.succ) (fun i => hσ1 i.succ)
        hstep_nn hstep_sum).trans
      (asymStep_l2_contraction hν0 hν1 (hσ0 0) (hσ1 0))

end PreservationAndYoung

section UltrametricFrostman

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

omit [DecidableEq R] in
/-- **Ultrametric Frostman Preservation under Additive Convolution**:
If every coset of an additive subgroup `I` (such as an ultrametric ball `t^j R_m`) has
`ν`-mass at most `M`, then convolving `ν` with any sub-probability measure `τ` preserves the
exact same coset mass bound `M` with zero loss. -/
theorem addConv_preserves_coset_bound
    (I : AddSubgroup R) [DecidablePred (· ∈ I)]
    {ν τ : R → ℝ} {M : ℝ}
    (hν0 : ∀ x, 0 ≤ ν x)
    (hτ0 : ∀ x, 0 ≤ τ x)
    (hτ1 : ∑ x : R, τ x ≤ 1)
    (hbound : ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ν x ≤ M) :
    ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), addConv ν τ x ≤ M := by
  have hM_nn : 0 ≤ M := by
    have h0 := hbound 0
    exact le_trans (Finset.sum_nonneg fun x _ => hν0 x) h0
  intro z
  have hrew :
      (∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), addConv ν τ x) =
        ∑ w : R, τ w * ∑ y ∈ Finset.univ.filter (fun y => y - (z - w) ∈ I), ν y := by
    have hstep1 :
        (∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), addConv ν τ x) =
          ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ∑ w : R, ν (x - w) * τ w := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [addConv]
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun x => x - w) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : x - w - (z - w) = x - z := by abel
      rwa [heq]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + w, ?_, add_sub_cancel_right y w⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : y + w - z = y - (z - w) := by abel
      rwa [heq]
    · intro x _
      ring
  rw [hrew]
  calc
    (∑ w : R, τ w * ∑ y ∈ Finset.univ.filter (fun y => y - (z - w) ∈ I), ν y)
        ≤ ∑ w : R, τ w * M :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbound (z - w)) (hτ0 w)
    _ = (∑ w : R, τ w) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hτ1 hM_nn
    _ = M := one_mul M

omit [DecidableEq R] in
/-- Unit multiplicative pushforward preserves coset mass bounds for any ideal `I : Ideal R`. -/
theorem unitMulPush_preserves_ideal_bound
    (I : Ideal R) [DecidablePred (· ∈ I)]
    (b : Rˣ) {ν : R → ℝ} {M : ℝ}
    (hbound : ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ν x ≤ M) :
    ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulPush b ν x ≤ M := by
  intro z
  have hrew :
      (∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulPush b ν x) =
        ∑ y ∈ Finset.univ.filter (fun y => y - (b⁻¹ : Rˣ).val * z ∈ I), ν y := by
    refine Finset.sum_nbij (fun x => (b⁻¹ : Rˣ).val * x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : (b⁻¹ : Rˣ).val * x - (b⁻¹ : Rˣ).val * z = (b⁻¹ : Rˣ).val * (x - z) := by ring
      rw [heq]
      exact I.mul_mem_left (b⁻¹ : Rˣ).val hx
    · intro x₁ _ x₂ _ h
      exact (b⁻¹).mulLeft.injective h
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨b.val * y, ?_, by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : b.val * y - z = b.val * (y - (b⁻¹ : Rˣ).val * z) := by
        calc
          b.val * y - z = b.val * y - (b.val * (b⁻¹ : Rˣ).val) * z := by
            rw [Units.mul_inv, one_mul]
          _ = b.val * (y - (b⁻¹ : Rˣ).val * z) := by ring
      rw [heq]
      exact I.mul_mem_left b.val hy
    · intro x _
      rfl
  rw [hrew]
  exact hbound ((b⁻¹ : Rˣ).val * z)

/-- Asymmetric unit-multiplicative convolution preserves coset mass bounds for any ideal `I`. -/
theorem unitMulConv_preserves_ideal_bound
    (I : Ideal R) [DecidablePred (· ∈ I)]
    {σ : Rˣ → ℝ} {ν : R → ℝ} {M : ℝ}
    (hν0 : ∀ x, 0 ≤ ν x)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1)
    (hbound : ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ν x ≤ M) :
    ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulConv σ ν x ≤ M := by
  have hM_nn : 0 ≤ M := le_trans (Finset.sum_nonneg fun x _ => hν0 x) (hbound 0)
  intro z
  have hrew :
      (∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulConv σ ν x) =
        ∑ b : Rˣ, σ b * ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulPush b ν x := by
    simp only [unitMulConv, unitMulPush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hrew]
  calc
    (∑ b : Rˣ, σ b * ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), unitMulPush b ν x)
        ≤ ∑ b : Rˣ, σ b * M :=
      Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (unitMulPush_preserves_ideal_bound I b hbound z) (hσ0 b)
    _ = (∑ b : Rˣ, σ b) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hσ1 hM_nn
    _ = M := one_mul M

/-- One asymmetric flattening step preserves ideal-coset Frostman bounds with zero loss. -/
theorem asymStep_preserves_ideal_bound
    (I : Ideal R) [DecidablePred (· ∈ I)]
    {σ : Rˣ → ℝ} {ν : R → ℝ} {M : ℝ}
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : R, ν x ≤ 1)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1)
    (hbound : ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ν x ≤ M) :
    ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), asymStep σ ν x ≤ M := by
  have hmul_bound := unitMulConv_preserves_ideal_bound I hν0 hσ0 hσ1 hbound
  have hmul_nn : ∀ x, 0 ≤ unitMulConv σ ν x := unitMulConv_nonneg hσ0 hν0
  have hneg_nn : ∀ x, 0 ≤ negMeasure (unitMulConv σ ν) x := negMeasure_nonneg hmul_nn
  have hneg_sum : ∑ x : R, negMeasure (unitMulConv σ ν) x ≤ 1 := by
    rw [negMeasure_sum, unitMulConv_sum]
    have hν_nn : 0 ≤ ∑ x : R, ν x := Finset.sum_nonneg fun x _ => hν0 x
    calc
      (∑ b : Rˣ, σ b) * (∑ x : R, ν x) ≤ 1 * 1 := mul_le_mul hσ1 hν1 hν_nn zero_le_one
      _ = 1 := one_mul 1
  exact addConv_preserves_coset_bound I.toAddSubgroup hmul_nn hneg_nn hneg_sum hmul_bound

/-- Iterated asymmetric flattening preserves ideal-coset Frostman bounds for all `k` with zero loss. -/
theorem iterAsymStep_preserves_ideal_bound
    (I : Ideal R) [DecidablePred (· ∈ I)] :
    ∀ {k : ℕ} {σ : Fin k → Rˣ → ℝ} {ν : R → ℝ} {M : ℝ},
      (∀ x, 0 ≤ ν x) → ∑ x : R, ν x ≤ 1 →
      (∀ i b, 0 ≤ σ i b) → (∀ i, ∑ b : Rˣ, σ i b ≤ 1) →
      (∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), ν x ≤ M) →
      ∀ z : R, ∑ x ∈ Finset.univ.filter (fun x => x - z ∈ I), iterAsymStep k σ ν x ≤ M := by
  intro k
  induction k with
  | zero =>
    intro σ ν M _ _ _ _ hbound
    exact hbound
  | succ k ih =>
    intro σ ν M hν0 hν1 hσ0 hσ1 hbound
    have hstep_nn : ∀ x, 0 ≤ asymStep (σ 0) ν x := asymStep_nonneg (hσ0 0) hν0
    have hstep_sum : ∑ x : R, asymStep (σ 0) ν x ≤ 1 := by
      rw [asymStep_sum]
      have hσ_nn : 0 ≤ ∑ b : Rˣ, σ 0 b := Finset.sum_nonneg fun b _ => hσ0 0 b
      have hν_nn : 0 ≤ ∑ x : R, ν x := Finset.sum_nonneg fun x _ => hν0 x
      have hprod_nn : 0 ≤ (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) := mul_nonneg hσ_nn hν_nn
      have hprod_le : (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 := by
        calc
          (∑ b : Rˣ, σ 0 b) * (∑ x : R, ν x) ≤ 1 * 1 :=
            mul_le_mul (hσ1 0) hν1 hν_nn zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    have hstep_bound := asymStep_preserves_ideal_bound I hν0 hν1 (hσ0 0) (hσ1 0) hbound
    exact ih hstep_nn hstep_sum (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hstep_bound

end UltrametricFrostman

section AsymmetricCauchySchwarz

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- Inner unit-convolution identity: substituting `z = b * x` rewrites the `(x, b)` sum
as a Fourier evaluation of `unitMulConv σ₀ μ`. -/
private lemma inner_unitMulConv_expSum (ψ : AddChar R ℂ) (μ : R → ℝ) (σ₀ : Rˣ → ℝ) (η : R) :
    (∑ x : R, ∑ b : Rˣ, ((μ x : ℂ) * (σ₀ b : ℂ)) * ψ (η * x * b.val)) =
      ∑ z : R, ((unitMulConv σ₀ μ z : ℝ) : ℂ) * ψ (η * z) := by
  rw [Finset.sum_comm]
  have hterm (b : Rˣ) :
      (∑ x : R, ((μ x : ℂ) * (σ₀ b : ℂ)) * ψ (η * x * b.val)) =
        ∑ z : R, ((σ₀ b : ℂ) * (μ ((b⁻¹ : Rˣ).val * z) : ℂ)) * ψ (η * z) := by
    refine Fintype.sum_equiv b.mulLeft _ _ fun x => ?_
    have hinv : (b⁻¹ : Rˣ).val * b.mulLeft x = x := by
      simp [Units.mulLeft_apply, ← mul_assoc]
    have hphase : η * x * b.val = η * b.mulLeft x := by
      simp only [Units.mulLeft_apply]
      ring
    rw [hinv, hphase, mul_comm (μ x : ℂ) (σ₀ b : ℂ)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [unitMulConv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]

/-- Squaring the modulus of the Fourier evaluation of `unitMulConv σ₀ μ` yields the Fourier
evaluation of the difference convolution `asymStep σ₀ μ`. -/
private lemma norm_sq_expSum_eq_asymStep {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (μ : R → ℝ) (σ₀ : Rˣ → ℝ) (η : R) :
    ((‖∑ z : R, ((unitMulConv σ₀ μ z : ℝ) : ℂ) * ψ (η * z)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : R, (asymStep σ₀ μ d : ℂ) * ψ (η * d) := by
  set ν := unitMulConv σ₀ μ
  have hsq :
      ((‖∑ z : R, (ν z : ℂ) * ψ (η * z)‖ ^ 2 : ℝ) : ℂ) =
        (∑ z₁ : R, (ν z₁ : ℂ) * ψ (η * z₁)) *
          starRingEnd ℂ (∑ z₂ : R, (ν z₂ : ℂ) * ψ (η * z₂)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have houter :
      (∑ z₁ : R, ∑ z₂ : R,
          (ν z₁ : ℂ) * ψ (η * z₁) * ((ν z₂ : ℂ) * (starRingEnd ℂ) (ψ (η * z₂)))) =
        ∑ z₁ : R, ∑ d : R, ((ν z₁ : ℂ) * (ν (-(d - z₁)) : ℂ)) * ψ (η * d) := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    refine Fintype.sum_equiv (Equiv.subLeft z₁) _ _ fun z₂ => ?_
    simp only [Equiv.subLeft_apply]
    rw [star_addChar_eq_neg hnorm]
    have hneg : -(z₁ - z₂ - z₁) = z₂ := by ring
    rw [hneg]
    have hchar : ψ (η * z₁) * ψ (-(η * z₂)) = ψ (η * (z₁ - z₂)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      (ν z₁ : ℂ) * ψ (η * z₁) * ((ν z₂ : ℂ) * ψ (-(η * z₂)))
          = ((ν z₁ : ℂ) * (ν z₂ : ℂ)) * (ψ (η * z₁) * ψ (-(η * z₂))) := by ring
      _ = ((ν z₁ : ℂ) * (ν z₂ : ℂ)) * ψ (η * (z₁ - z₂)) := by rw [hchar]
  rw [houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [asymStep, addConv, negMeasure, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rfl

/-- Core weighted constant-1 asymmetric Cauchy–Schwarz identity and inequality over an
arbitrary finite index set `ι` with sub-probability weights `w : ι → ℝ`. -/
private lemma weighted_asymmetric_cauchy_schwarz_const1 {ι : Type*} [Fintype ι]
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    (w : ι → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t : ι, w t ≤ 1)
    (φ : ι → R) (μ : R → ℝ) (σ₀ : Rˣ → ℝ) :
    let S₁ : ℂ := ∑ t : ι, (w t : ℂ) *
      (∑ x : R, ∑ b : Rˣ, ((μ x : ℂ) * (σ₀ b : ℂ)) * ψ (φ t * x * b.val))
    let S₂ : ℂ := ∑ t : ι, (w t : ℂ) *
      (∑ d : R, (asymStep σ₀ μ d : ℂ) * ψ (φ t * d))
    S₂ = ((∑ t : ι, w t * ‖∑ z : R, ((unitMulConv σ₀ μ z : ℝ) : ℂ) * ψ (φ t * z)‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ S₂.re ∧ S₂.im = 0 ∧ ‖S₁‖ ^ 2 ≤ S₂.re ∧ ‖S₁‖ ^ 2 ≤ ‖S₂‖ := by
  intro S₁ S₂
  set A : ι → ℂ := fun t => ∑ z : R, ((unitMulConv σ₀ μ z : ℝ) : ℂ) * ψ (φ t * z)
  have hS₁ : S₁ = ∑ t : ι, (w t : ℂ) * A t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner_unitMulConv_expSum]
  have hS₂ : S₂ = ((∑ t : ι, w t * ‖A t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [← Complex.ofReal_pow]
    exact (norm_sq_expSum_eq_asymStep hnorm μ σ₀ (φ t)).symm
  have hre : S₂.re = ∑ t : ι, w t * ‖A t‖ ^ 2 := by
    rw [hS₂, Complex.ofReal_re]
  have him : S₂.im = 0 := by
    rw [hS₂, Complex.ofReal_im]
  have hnn : 0 ≤ S₂.re := by
    rw [hre]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hw0 t) (sq_nonneg _)
  have hnorm_S₂ : ‖S₂‖ = S₂.re := by
    rw [hre, hS₂, Complex.norm_real, Real.norm_of_nonneg (by rwa [← hre])]
  have hS₁_le : ‖S₁‖ ≤ ∑ t : ι, w t * ‖A t‖ := by
    rw [hS₁]
    calc
      ‖∑ t : ι, (w t : ℂ) * A t‖ ≤ ∑ t : ι, ‖(w t : ℂ) * A t‖ := norm_sum_le _ _
      _ = ∑ t : ι, w t * ‖A t‖ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 t)]
  have hcs : ‖S₁‖ ^ 2 ≤ S₂.re := by
    rw [hre]
    calc
      ‖S₁‖ ^ 2 ≤ (∑ t : ι, w t * ‖A t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS₁_le 2
      _ ≤ ∑ t : ι, w t * ‖A t‖ ^ 2 :=
        weighted_sq_le_sum_sq w (fun t => ‖A t‖) hw0 hw1
  refine ⟨hS₂, hnn, him, hcs, ?_⟩
  rwa [hnorm_S₂]

/-- Product of sub-probability sums over `Fin r` is at most `1`. -/
private lemma prod_unit_weights_sum_le_one {r : ℕ} {σ : Fin r → Rˣ → ℝ}
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1) :
    ∑ u : Fin r → Rˣ, ∏ i : Fin r, σ i (u i) ≤ 1 := by
  have hrew : (∑ u : Fin r → Rˣ, ∏ i : Fin r, σ i (u i)) = ∏ i : Fin r, ∑ b : Rˣ, σ i b :=
    (Fintype.prod_sum σ).symm
  rw [hrew]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun b _ => hσ0 i b) (fun i _ => hσ1 i)

/-- Splitting a tuple `Fin (r + 1) → α` into its head and tail. -/
private def finSuccEquiv (α : Type*) (r : ℕ) : (Fin (r + 1) → α) ≃ α × (Fin r → α) where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  left_inv u := Fin.cons_self_tail u
  right_inv p := by
    cases p with
    | mk a f =>
      simp only [Fin.cons_zero, Fin.tail_cons]

/-- `multiExpSum` is the one-sided specialization of `biMultiExpSum` with `s = 0`. -/
lemma multiExpSum_eq_biMultiExpSum (ψ : AddChar R ℂ) (ξ : R)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ) :
    multiExpSum ψ ξ μ₀ σ μ₁ = biMultiExpSum ψ ξ μ₀ σ μ₁ Fin.elim0 := by
  unfold multiExpSum biMultiExpSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun u _ => ?_
  simp

/-- Symmetry of `biMultiExpSum` exchanging `(μ, σ)` with `(ν, τ)`. -/
lemma biMultiExpSum_symm (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ σ ν τ = biMultiExpSum ψ ξ ν τ μ σ := by
  unfold biMultiExpSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have hphase :
      ξ * x * y * (∏ i : Fin r, (u i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * x * (∏ j : Fin s, (v j).val) * (∏ i : Fin r, (u i).val) := by ring
  rw [hphase]
  ring

/-- Collapse of `biMultiExpSum` when both unit-measure tuples are empty (`r = s = 0`). -/
lemma biMultiExpSum_zero_zero (ψ : AddChar R ℂ) (ξ : R) (μ ν : R → ℝ) :
    biMultiExpSum ψ ξ μ Fin.elim0 ν Fin.elim0 =
      ∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (ξ * x * y) := by
  unfold biMultiExpSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp

/-- Collapse of `multiExpSum` when `k = 0`. -/
lemma multiExpSum_zero (ψ : AddChar R ℂ) (ξ : R) (μ₀ μ₁ : R → ℝ) :
    multiExpSum ψ ξ μ₀ Fin.elim0 μ₁ =
      ∑ x : R, ∑ y : R, (μ₀ x : ℂ) * (μ₁ y : ℂ) * ψ (ξ * x * y) := by
  rw [multiExpSum_eq_biMultiExpSum, biMultiExpSum_zero_zero]

/-- Rewrite `biMultiExpSum` with `Fin.cons σ₀ σ` into weighted form over
`R × (Fin r → Rˣ) × (Fin s → Rˣ)`. -/
private lemma biMultiExpSum_cons_left_eq (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ (Fin.cons σ₀ σ) ν τ =
      ∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ),
        ((ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j)) : ℝ) : ℂ) *
          (∑ x : R, ∑ b : Rˣ, ((μ x : ℂ) * (σ₀ b : ℂ)) *
            ψ ((ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) *
              x * b.val)) := by
  unfold biMultiExpSum
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit :
      (∑ x : R, ∑ u : Fin (r + 1) → Rˣ, ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) *
              (∏ i : Fin (r + 1), ((Fin.cons σ₀ σ : Fin (r + 1) → Rˣ → ℝ) i (u i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (ξ * x * y * (∏ i : Fin (r + 1), (u i).val) * (∏ j : Fin s, (v j).val))) =
        ∑ x : R, ∑ q : Rˣ × (Fin r → Rˣ), ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ q.1 : ℂ) * ∏ i : Fin r, (σ i (q.2 i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (ξ * x * y * (q.1.val * ∏ i : Fin r, (q.2 i).val) * (∏ j : Fin s, (v j).val)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (finSuccEquiv Rˣ r) _ _ fun u => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail]
  rw [hsplit]
  simp_rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have hswap :
      (∑ x : R, ∑ b : Rˣ, ∑ v : Fin s → Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ b : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (ξ * x * y * (b.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val))) =
        ∑ v : Fin s → Rˣ, ∑ x : R, ∑ b : Rˣ,
          ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ b : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
              (∏ j : Fin s, (τ j (v j) : ℂ))) *
            ψ (ξ * x * y * (b.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val)) := by
    have h1 :
        (∑ x : R, ∑ b : Rˣ, ∑ v : Fin s → Rˣ,
            ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ b : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
                (∏ j : Fin s, (τ j (v j) : ℂ))) *
              ψ (ξ * x * y * (b.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val))) =
          ∑ x : R, ∑ v : Fin s → Rˣ, ∑ b : Rˣ,
            ((μ x : ℂ) * (ν y : ℂ) * ((σ₀ b : ℂ) * ∏ i : Fin r, (σ i (u' i) : ℂ)) *
                (∏ j : Fin s, (τ j (v j) : ℂ))) *
              ψ (ξ * x * y * (b.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  have hphase :
      ξ * x * y * (b.val * ∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) * x * b.val := by ring
  rw [hphase]
  ring

/-- Rewrite `biMultiExpSum` into weighted form over `R × (Fin r → Rˣ) × (Fin s → Rˣ)`. -/
private lemma biMultiExpSum_left_eq_weighted (ψ : AddChar R ℂ) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ) :
    biMultiExpSum ψ ξ μ σ ν τ =
      ∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ),
        ((ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j)) : ℝ) : ℂ) *
          (∑ d : R, (μ d : ℂ) *
            ψ ((ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) * d)) := by
  unfold biMultiExpSum
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  have hphase :
      ξ * d * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) =
        ξ * y * (∏ i : Fin r, (u' i).val) * (∏ j : Fin s, (v j).val) * d := by ring
  rw [hphase]
  ring

/-- Single-step constant-1 Cauchy–Schwarz reduction on the left factor of `biMultiExpSum`
(with real-part positivity and exact constant `1`). -/
theorem biMultiExpSum_step_left_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1) :
    ‖biMultiExpSum ψ ξ μ (Fin.cons σ₀ σ) ν τ‖ ^ 2 ≤
        (biMultiExpSum ψ ξ (asymStep σ₀ μ) σ ν τ).re ∧
      0 ≤ (biMultiExpSum ψ ξ (asymStep σ₀ μ) σ ν τ).re ∧
      (biMultiExpSum ψ ξ (asymStep σ₀ μ) σ ν τ).im = 0 ∧
      ‖biMultiExpSum ψ ξ μ (Fin.cons σ₀ σ) ν τ‖ ^ 2 ≤
        ‖biMultiExpSum ψ ξ (asymStep σ₀ μ) σ ν τ‖ := by
  let w : R × (Fin r → Rˣ) × (Fin s → Rˣ) → ℝ :=
    fun p => ν p.1 * (∏ i : Fin r, σ i (p.2.1 i)) * (∏ j : Fin s, τ j (p.2.2 j))
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg
      (mul_nonneg (hν0 p.1) (Finset.prod_nonneg fun i _ => hσ0 i (p.2.1 i)))
      (Finset.prod_nonneg fun j _ => hτ0 j (p.2.2 j))
  have hw1 : ∑ p, w p ≤ 1 := by
    have hfactor :
        (∑ p : R × (Fin r → Rˣ) × (Fin s → Rˣ), w p) =
          (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) *
            (∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j)) := by
      simp only [w, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor]
    have hσ_nn : 0 ≤ ∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i) :=
      Finset.sum_nonneg fun u' _ => Finset.prod_nonneg fun i _ => hσ0 i (u' i)
    have hτ_nn : 0 ≤ ∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j) :=
      Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun j _ => hτ0 j (v j)
    have hσ_le : ∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i) ≤ 1 :=
      prod_unit_weights_sum_le_one hσ0 hσ1
    have hτ_le : ∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j) ≤ 1 :=
      prod_unit_weights_sum_le_one hτ0 hτ1
    have h12 : (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) ≤ 1 := by
      calc
        (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i))
            ≤ 1 * 1 := mul_le_mul hν1 hσ_le hσ_nn zero_le_one
        _ = 1 := one_mul 1
    calc
      (∑ y : R, ν y) * (∑ u' : Fin r → Rˣ, ∏ i : Fin r, σ i (u' i)) *
          (∑ v : Fin s → Rˣ, ∏ j : Fin s, τ j (v j))
          ≤ 1 * 1 := mul_le_mul h12 hτ_le hτ_nn zero_le_one
      _ = 1 := one_mul 1
  have hcore := weighted_asymmetric_cauchy_schwarz_const1 hnorm w hw0 hw1
    (fun p => ξ * p.1 * (∏ i : Fin r, (p.2.1 i).val) * (∏ j : Fin s, (p.2.2 j).val)) μ σ₀
  rcases hcore with ⟨_, hnn, him, hre, hnm⟩
  rw [← biMultiExpSum_cons_left_eq] at hre hnm
  rw [← biMultiExpSum_left_eq_weighted] at hnn him hre hnm
  exact ⟨hre, hnn, him, hnm⟩

/-- **Exact Constant-1 Multilinear Cauchy–Schwarz Step** on `multiExpSum`:
peels off one unit measure `σ₀` and replaces `μ₀` by `asymStep σ₀ μ₀` with constant `1`. -/
theorem multilinear_cauchy_schwarz_step
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ₀ : R → ℝ) {k : ℕ} (σ₀ : Rˣ → ℝ) (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hμ₁0 : ∀ y, 0 ≤ μ₁ y) (hμ₁1 : ∑ y : R, μ₁ y ≤ 1) :
    ‖multiExpSum ψ ξ μ₀ (Fin.cons σ₀ σ) μ₁‖ ^ 2 ≤
        (multiExpSum ψ ξ (asymStep σ₀ μ₀) σ μ₁).re ∧
      0 ≤ (multiExpSum ψ ξ (asymStep σ₀ μ₀) σ μ₁).re ∧
      (multiExpSum ψ ξ (asymStep σ₀ μ₀) σ μ₁).im = 0 ∧
      ‖multiExpSum ψ ξ μ₀ (Fin.cons σ₀ σ) μ₁‖ ^ 2 ≤
        ‖multiExpSum ψ ξ (asymStep σ₀ μ₀) σ μ₁‖ := by
  simpa only [multiExpSum_eq_biMultiExpSum] using
    biMultiExpSum_step_left_const1 hnorm ξ μ₀ σ₀ σ μ₁ Fin.elim0
      hσ0 hσ1 hμ₁0 hμ₁1 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

/-- Iterated constant-1 asymmetric flattening on the left factor of `biMultiExpSum`. -/
theorem iterated_asymmetric_flattening_left_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    {r : ℕ} :
    ∀ (μ : R → ℝ) (σ : Fin r → Rˣ → ℝ) (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ),
      (∀ i b, 0 ≤ σ i b) → (∀ i, ∑ b : Rˣ, σ i b ≤ 1) →
      (∀ y, 0 ≤ ν y) → ∑ y : R, ν y ≤ 1 →
      (∀ j v, 0 ≤ τ j v) → (∀ j, ∑ v : Rˣ, τ j v ≤ 1) →
      ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ r) ≤
        ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 ν τ‖ := by
  induction r with
  | zero =>
    intro μ σ ν s τ _ _ _ _ _ _
    have hσ : σ = Fin.elim0 := Subsingleton.elim σ Fin.elim0
    simp [iterAsymStep, hσ]
  | succ r ih =>
    intro μ σ ν s τ hσ0 hσ1 hν0 hν1 hτ0 hτ1
    have hstep :
        ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ 2 ≤
          ‖biMultiExpSum ψ ξ (asymStep (σ 0) μ) (Fin.tail σ) ν τ‖ := by
      have hcons : Fin.cons (σ 0) (Fin.tail σ) = σ := Fin.cons_self_tail σ
      rw [← hcons]
      exact (biMultiExpSum_step_left_const1 hnorm ξ μ (σ 0) (Fin.tail σ) ν τ
        (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hν0 hν1 hτ0 hτ1).2.2.2
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    calc
      ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + 1))
          = (‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ 2) ^ (2 ^ r) := by rw [hpow, pow_mul]
      _ ≤ ‖biMultiExpSum ψ ξ (asymStep (σ 0) μ) (Fin.tail σ) ν τ‖ ^ (2 ^ r) :=
        pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ r)
      _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep r (Fin.tail σ) (asymStep (σ 0) μ)) Fin.elim0 ν τ‖ :=
        ih (asymStep (σ 0) μ) (Fin.tail σ) ν τ
          (fun i => hσ0 i.succ) (fun i => hσ1 i.succ) hν0 hν1 hτ0 hτ1
      _ = ‖biMultiExpSum ψ ξ (iterAsymStep (r + 1) σ μ) Fin.elim0 ν τ‖ := rfl

/-- **One-Sided Iterated Constant-1 Cauchy–Schwarz Reduction** for `multiExpSum`. -/
theorem iterated_cauchy_schwarz_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hμ₁0 : ∀ y, 0 ≤ μ₁ y) (hμ₁1 : ∑ y : R, μ₁ y ≤ 1) :
    ‖multiExpSum ψ ξ μ₀ σ μ₁‖ ^ (2 ^ k) ≤
      ‖∑ x : R, ∑ y : R, (iterAsymStep k σ μ₀ x : ℂ) * (μ₁ y : ℂ) * ψ (ξ * x * y)‖ := by
  rw [multiExpSum_eq_biMultiExpSum, ← biMultiExpSum_zero_zero]
  exact iterated_asymmetric_flattening_left_const1 hnorm ξ μ₀ σ μ₁ Fin.elim0
    hσ0 hσ1 hμ₁0 hμ₁1 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

/-- **Two-Sided Iterated Constant-1 Bidirectional Cauchy–Schwarz Flattening**:
flattens `(μ, σ)` on the left in `r` steps and `(ν, τ)` on the right in `s` steps,
with exact constant `1`. -/
theorem iterated_bidirectional_cauchy_schwarz_const1
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1) (ξ : R)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1) :
    ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + s)) ≤
      ‖∑ x : R, ∑ y : R,
        (iterAsymStep r σ μ x : ℂ) * (iterAsymStep s τ ν y : ℂ) * ψ (ξ * x * y)‖ := by
  have hleft := iterated_asymmetric_flattening_left_const1 hnorm ξ μ σ ν τ
    hσ0 hσ1 hν0 hν1 hτ0 hτ1
  have hμr0 : ∀ x, 0 ≤ iterAsymStep r σ μ x := iterAsymStep_nonneg hσ0 hμ0
  have hμr1 : ∑ x : R, iterAsymStep r σ μ x ≤ 1 := iterAsymStep_sum_le_one hσ0 hσ1 hμ0 hμ1
  have hright := iterated_asymmetric_flattening_left_const1 hnorm ξ ν τ (iterAsymStep r σ μ)
    Fin.elim0 hτ0 hτ1 hμr0 hμr1 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [← biMultiExpSum_zero_zero]
  calc
    ‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ (r + s))
        = (‖biMultiExpSum ψ ξ μ σ ν τ‖ ^ (2 ^ r)) ^ (2 ^ s) := by
          rw [← pow_mul, ← pow_add]
    _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 ν τ‖ ^ (2 ^ s) :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hleft (2 ^ s)
    _ = ‖biMultiExpSum ψ ξ ν τ (iterAsymStep r σ μ) Fin.elim0‖ ^ (2 ^ s) := by
      rw [biMultiExpSum_symm]
    _ ≤ ‖biMultiExpSum ψ ξ (iterAsymStep s τ ν) Fin.elim0 (iterAsymStep r σ μ) Fin.elim0‖ :=
      hright
    _ = ‖biMultiExpSum ψ ξ (iterAsymStep r σ μ) Fin.elim0 (iterAsymStep s τ ν) Fin.elim0‖ := by
      rw [biMultiExpSum_symm]

end AsymmetricCauchySchwarz

section TerminalPlancherelAndDecay

variable {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]

/-- **Terminal Bilinear Plancherel Bound**: for a nondegenerate additive character `ψ` and
a unit frequency `ξ : Rˣ`, the bilinear exponential sum satisfies
`‖∑_{x,y} μ(x) ν(y) ψ(ξ x y)‖² ≤ |R| · ‖μ‖₂² · ‖ν‖₂²`. -/
theorem terminal_bilinear_plancherel_bound
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ) (μ ν : R → ℝ) :
    ‖∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (ξ.val * x * y)‖ ^ 2 ≤
      (Fintype.card R : ℝ) * l2NormSq μ * l2NormSq ν := by
  have hrew :
      (∑ x : R, ∑ y : R, (μ x : ℂ) * (ν y : ℂ) * ψ (ξ.val * x * y)) =
        ∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ringDFT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hphase : ξ.val * x * y = ξ.val * y * x := by ring
    rw [hphase]
    ring
  rw [hrew]
  have htri :
      ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ≤
        ∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ := by
    calc
      ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖
          ≤ ∑ y : R, ‖(ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ :=
        norm_sum_le _ _
      _ = ∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R)
    (fun y => |ν y|) (fun y => ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖)
  have hν_sq : ∑ y : R, |ν y| ^ 2 = l2NormSq ν :=
    Finset.sum_congr rfl fun y _ => sq_abs (ν y)
  have hdft_sq :
      ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 =
        (Fintype.card R : ℝ) * l2NormSq μ := by
    have hbij :
        ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 =
          ∑ η : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) η‖ ^ 2 :=
      Fintype.sum_equiv ξ.mulLeft
        (fun y => ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2)
        (fun η => ‖ringDFT ψ (fun x => (μ x : ℂ)) η‖ ^ 2)
        (fun _ => rfl)
    rw [hbij, parseval_finite_ring hψ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    ‖∑ y : R, (ν y : ℂ) * ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2
        ≤ (∑ y : R, |ν y| * ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ y : R, |ν y| ^ 2) * ∑ y : R, ‖ringDFT ψ (fun x => (μ x : ℂ)) (ξ.val * y)‖ ^ 2 := hcs
    _ = l2NormSq ν * ((Fintype.card R : ℝ) * l2NormSq μ) := by rw [hν_sq, hdft_sq]
    _ = (Fintype.card R : ℝ) * l2NormSq μ * l2NormSq ν := by ring

/-- **End-to-End Flattening-to-Bound Theorem** for the `(k + 2)`-fold multilinear
exponential sum at any unit frequency `ξ : Rˣ`. -/
theorem multilinear_expSum_bound_from_flattening
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hμ₁0 : ∀ y, 0 ≤ μ₁ y) (hμ₁1 : ∑ y : R, μ₁ y ≤ 1) :
    ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ^ (2 ^ (k + 1)) ≤
      (Fintype.card R : ℝ) * l2NormSq (iterAsymStep k σ μ₀) * l2NormSq μ₁ := by
  have hflat := iterated_cauchy_schwarz_const1 hψ.1 ξ.val μ₀ σ μ₁ hσ0 hσ1 hμ₁0 hμ₁1
  have hplanch := terminal_bilinear_plancherel_bound hψ ξ (iterAsymStep k σ μ₀) μ₁
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
  calc
    ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ^ (2 ^ (k + 1))
        = (‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ^ (2 ^ k)) ^ 2 := by rw [hpow, pow_mul]
    _ ≤ ‖∑ x : R, ∑ y : R,
          (iterAsymStep k σ μ₀ x : ℂ) * (μ₁ y : ℂ) * ψ (ξ.val * x * y)‖ ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hflat 2
    _ ≤ (Fintype.card R : ℝ) * l2NormSq (iterAsymStep k σ μ₀) * l2NormSq μ₁ := hplanch

/-- **Constant-1 Multilinear Exponential Sum Power Decay** (Theorem 1.7 harmonic reduction):
If `k` asymmetric flattening steps achieve `‖iterAsymStep k σ μ₀‖₂² ≤ |R|^{-(1 - η)}` and
the terminal measure satisfies `‖μ₁‖₂² ≤ |R|^{-κ}`, then for every unit frequency `ξ : Rˣ`:
`‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ≤ |R|^{-(κ - η) / 2^{k + 1}}` with exact constant `1`. -/
theorem multilinear_expSum_power_decay
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ)
    (η κ : ℝ)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hμ₁0 : ∀ y, 0 ≤ μ₁ y) (hμ₁1 : ∑ y : R, μ₁ y ≤ 1)
    (hflat : l2NormSq (iterAsymStep k σ μ₀) ≤ (Fintype.card R : ℝ) ^ (-(1 - η)))
    (hμ₁_l2 : l2NormSq μ₁ ≤ (Fintype.card R : ℝ) ^ (-κ)) :
    ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ≤
      (Fintype.card R : ℝ) ^ (-(κ - η) / (2 ^ (k + 1) : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ξ.val⟩
  have hbound := multilinear_expSum_bound_from_flattening hψ ξ μ₀ σ μ₁ hσ0 hσ1 hμ₁0 hμ₁1
  set N : ℝ := (Fintype.card R : ℝ)
  set K : ℕ := 2 ^ (k + 1)
  have hK_ne : K ≠ 0 := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hrpow_nn : 0 ≤ N ^ (-(1 - η)) := Real.rpow_nonneg hcard_pos.le _
  have hstep1 :
      N * l2NormSq (iterAsymStep k σ μ₀) * l2NormSq μ₁ ≤
        N * N ^ (-(1 - η)) * N ^ (-κ) := by
    have h1 : N * l2NormSq (iterAsymStep k σ μ₀) ≤ N * N ^ (-(1 - η)) :=
      mul_le_mul_of_nonneg_left hflat hcard_pos.le
    exact mul_le_mul h1 hμ₁_l2 (l2NormSq_nonneg _) (mul_nonneg hcard_pos.le hrpow_nn)
  have hstep2 :
      N * N ^ (-(1 - η)) * N ^ (-κ) = N ^ (-(κ - η)) := by
    calc
      N * N ^ (-(1 - η)) * N ^ (-κ)
          = N ^ (1 : ℝ) * N ^ (-(1 - η)) * N ^ (-κ) := by rw [Real.rpow_one]
      _ = N ^ (1 + -(1 - η) + -κ) := by
        rw [← Real.rpow_add hcard_pos, ← Real.rpow_add hcard_pos]
      _ = N ^ (-(κ - η)) := by congr 1; ring
  have hstep3 :
      (N ^ (-(κ - η) / (K : ℝ))) ^ K = N ^ (-(κ - η)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le,
      div_mul_cancel₀ _ hK_pos.ne']
  have hpow_le :
      ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ^ K ≤ (N ^ (-(κ - η) / (K : ℝ))) ^ K := by
    calc
      ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ^ K
          ≤ N * l2NormSq (iterAsymStep k σ μ₀) * l2NormSq μ₁ := hbound
      _ ≤ N * N ^ (-(1 - η)) * N ^ (-κ) := hstep1
      _ = N ^ (-(κ - η)) := hstep2
      _ = (N ^ (-(κ - η) / (K : ℝ))) ^ K := hstep3.symm
  have hcast : (K : ℝ) = (2 ^ (k + 1) : ℝ) := by simp [K]
  rw [← hcast]
  exact le_of_pow_le_pow_left₀ hK_ne (Real.rpow_nonneg hcard_pos.le _) hpow_le

/-- Iterative `L²`-flattening threshold lemma over an `asymStep`-invariant measure class `P`
(e.g. non-negative sub-probability measures obeying ideal-coset Frostman bounds via
`asymStep_preserves_ideal_bound`): if each asymmetric flattening step reduces `l2NormSq` by a
factor `|R|^{-ε}` down to threshold `|R|^{-(1 - η)}` for all `ν` satisfying `P ν`, then `k`
steps reach `max (|R|^{-(1 - η)}) (|R|^{-(κ₀ + k * ε)})`. -/
lemma iterAsymStep_flattening_bound (P : (R → ℝ) → Prop) (η ε : ℝ) (hε : 0 ≤ ε) :
    ∀ {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₀ : R → ℝ) (κ₀ : ℝ),
      P μ₀ →
      (∀ (i : Fin k) (ν : R → ℝ), P ν → P (asymStep (σ i) ν)) →
      l2NormSq μ₀ ≤ (Fintype.card R : ℝ) ^ (-κ₀) →
      (∀ (i : Fin k) (ν : R → ℝ), P ν →
        l2NormSq (asymStep (σ i) ν) ≤
          max ((Fintype.card R : ℝ) ^ (-(1 - η)))
            ((Fintype.card R : ℝ) ^ (-ε) * l2NormSq ν)) →
      l2NormSq (iterAsymStep k σ μ₀) ≤
        max ((Fintype.card R : ℝ) ^ (-(1 - η)))
          ((Fintype.card R : ℝ) ^ (-(κ₀ + (k : ℝ) * ε))) := by
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card R : ℝ) := lt_of_lt_of_le zero_lt_one hcard_ge_one
  intro k
  induction k with
  | zero =>
    intro σ μ₀ κ₀ _ _ hμ₀ _
    simp only [iterAsymStep, Nat.cast_zero, zero_mul, add_zero]
    exact le_max_of_le_right hμ₀
  | succ k ih =>
    intro σ μ₀ κ₀ hP₀ hP_step hμ₀ hgain
    have hP₁ : P (asymStep (σ 0) μ₀) := hP_step 0 μ₀ hP₀
    have hstep0 := hgain 0 μ₀ hP₀
    have hfactor_le :
        (Fintype.card R : ℝ) ^ (-ε) * l2NormSq μ₀ ≤
          (Fintype.card R : ℝ) ^ (-(κ₀ + ε)) := by
      calc
        (Fintype.card R : ℝ) ^ (-ε) * l2NormSq μ₀
            ≤ (Fintype.card R : ℝ) ^ (-ε) * (Fintype.card R : ℝ) ^ (-κ₀) :=
          mul_le_mul_of_nonneg_left hμ₀ (Real.rpow_nonneg hcard_pos.le _)
        _ = (Fintype.card R : ℝ) ^ (-(κ₀ + ε)) := by
          rw [← Real.rpow_add hcard_pos]
          congr 1; ring
    have hstep_bound :
        l2NormSq (asymStep (σ 0) μ₀) ≤
          max ((Fintype.card R : ℝ) ^ (-(1 - η))) ((Fintype.card R : ℝ) ^ (-(κ₀ + ε))) :=
      hstep0.trans (max_le_max_left _ hfactor_le)
    rcases le_total ((Fintype.card R : ℝ) ^ (-(κ₀ + ε)))
        ((Fintype.card R : ℝ) ^ (-(1 - η))) with hle | hle
    · rw [max_eq_left hle] at hstep_bound
      have hih := ih (Fin.tail σ) (asymStep (σ 0) μ₀) (1 - η) hP₁
        (fun i ν hν => hP_step i.succ ν hν) hstep_bound
        (fun i ν hν => hgain i.succ ν hν)
      refine hih.trans (max_le (le_max_left _ _) ?_)
      apply le_max_of_le_left
      exact Real.rpow_le_rpow_of_exponent_le hcard_ge_one (by nlinarith)
    · rw [max_eq_right hle] at hstep_bound
      have hih := ih (Fin.tail σ) (asymStep (σ 0) μ₀) (κ₀ + ε) hP₁
        (fun i ν hν => hP_step i.succ ν hν) hstep_bound
        (fun i ν hν => hgain i.succ ν hν)
      have hexp : -((κ₀ + ε) + (k : ℝ) * ε) = -(κ₀ + ((k + 1 : ℕ) : ℝ) * ε) := by
        push_cast; ring
      simpa only [iterAsymStep, hexp] using hih

/-- **Multilinear Power Decay from Per-Step `L²`-Flattening Gain** (Theorem 1.7 harmonic reduction):
Combines `iterAsymStep_flattening_bound` over an `asymStep`-invariant measure class `P`
with `multilinear_expSum_power_decay`: once `1 - η ≤ κ₀ + k * ε`, `k` flattening steps drive
`‖iterAsymStep k σ μ₀‖₂² ≤ |R|^{-(1 - η)}`, yielding
`‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ≤ |R|^{-(κ - η) / 2^{k + 1}}`. -/
theorem multilinear_expSum_power_decay_from_gain
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (P : (R → ℝ) → Prop)
    (μ₀ : R → ℝ) {k : ℕ} (σ : Fin k → Rˣ → ℝ) (μ₁ : R → ℝ)
    (η ε κ₀ κ : ℝ)
    (hε : 0 ≤ ε)
    (hsteps : 1 - η ≤ κ₀ + (k : ℝ) * ε)
    (hP₀ : P μ₀)
    (hP_step : ∀ (i : Fin k) (ν : R → ℝ), P ν → P (asymStep (σ i) ν))
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hμ₁0 : ∀ y, 0 ≤ μ₁ y) (hμ₁1 : ∑ y : R, μ₁ y ≤ 1)
    (hμ₀_l2 : l2NormSq μ₀ ≤ (Fintype.card R : ℝ) ^ (-κ₀))
    (hgain : ∀ (i : Fin k) (ν : R → ℝ), P ν →
      l2NormSq (asymStep (σ i) ν) ≤
        max ((Fintype.card R : ℝ) ^ (-(1 - η)))
          ((Fintype.card R : ℝ) ^ (-ε) * l2NormSq ν))
    (hμ₁_l2 : l2NormSq μ₁ ≤ (Fintype.card R : ℝ) ^ (-κ)) :
    ‖multiExpSum ψ ξ.val μ₀ σ μ₁‖ ≤
      (Fintype.card R : ℝ) ^ (-(κ - η) / (2 ^ (k + 1) : ℝ)) := by
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ξ.val⟩
  have hflat_max := iterAsymStep_flattening_bound P η ε hε σ μ₀ κ₀ hP₀ hP_step hμ₀_l2 hgain
  have hflat : l2NormSq (iterAsymStep k σ μ₀) ≤ (Fintype.card R : ℝ) ^ (-(1 - η)) := by
    refine hflat_max.trans (max_le le_rfl ?_)
    exact Real.rpow_le_rpow_of_exponent_le hcard_ge_one (by linarith)
  exact multilinear_expSum_power_decay hψ ξ μ₀ σ μ₁ η κ hσ0 hσ1 hμ₁0 hμ₁1 hflat hμ₁_l2

/-- **Two-Sided Constant-1 Multilinear Power Decay** for `biMultiExpSum`. -/
theorem biMultiExpSum_power_decay
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ξ : Rˣ)
    (μ : R → ℝ) {r : ℕ} (σ : Fin r → Rˣ → ℝ)
    (ν : R → ℝ) {s : ℕ} (τ : Fin s → Rˣ → ℝ)
    (η₁ η₂ : ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x : R, μ x ≤ 1)
    (hσ0 : ∀ i b, 0 ≤ σ i b) (hσ1 : ∀ i, ∑ b : Rˣ, σ i b ≤ 1)
    (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y : R, ν y ≤ 1)
    (hτ0 : ∀ j v, 0 ≤ τ j v) (hτ1 : ∀ j, ∑ v : Rˣ, τ j v ≤ 1)
    (hμ_flat : l2NormSq (iterAsymStep r σ μ) ≤ (Fintype.card R : ℝ) ^ (-(1 - η₁)))
    (hν_flat : l2NormSq (iterAsymStep s τ ν) ≤ (Fintype.card R : ℝ) ^ (-(1 - η₂))) :
    ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ≤
      (Fintype.card R : ℝ) ^ (-(1 - η₁ - η₂) / (2 ^ (r + s + 1) : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ξ.val⟩
  have hflat := iterated_bidirectional_cauchy_schwarz_const1 hψ.1 ξ.val μ σ ν τ
    hμ0 hμ1 hσ0 hσ1 hν0 hν1 hτ0 hτ1
  have hplanch := terminal_bilinear_plancherel_bound hψ ξ
    (iterAsymStep r σ μ) (iterAsymStep s τ ν)
  set N : ℝ := (Fintype.card R : ℝ)
  set K : ℕ := 2 ^ (r + s + 1)
  have hK_ne : K ≠ 0 := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hpow : K = 2 ^ (r + s) * 2 := by simp only [K]; ring
  have hbound :
      ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ K ≤
        N * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) := by
    calc
      ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ K
          = (‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ (2 ^ (r + s))) ^ 2 := by rw [hpow, pow_mul]
      _ ≤ ‖∑ x : R, ∑ y : R,
            (iterAsymStep r σ μ x : ℂ) * (iterAsymStep s τ ν y : ℂ) * ψ (ξ.val * x * y)‖ ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hflat 2
      _ ≤ N * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) := hplanch
  have hrpow_nn : 0 ≤ N ^ (-(1 - η₁)) := Real.rpow_nonneg hcard_pos.le _
  have hstep1 :
      N * l2NormSq (iterAsymStep r σ μ) * l2NormSq (iterAsymStep s τ ν) ≤
        N * N ^ (-(1 - η₁)) * N ^ (-(1 - η₂)) := by
    have h1 : N * l2NormSq (iterAsymStep r σ μ) ≤ N * N ^ (-(1 - η₁)) :=
      mul_le_mul_of_nonneg_left hμ_flat hcard_pos.le
    exact mul_le_mul h1 hν_flat (l2NormSq_nonneg _) (mul_nonneg hcard_pos.le hrpow_nn)
  have hstep2 :
      N * N ^ (-(1 - η₁)) * N ^ (-(1 - η₂)) = N ^ (-(1 - η₁ - η₂)) := by
    calc
      N * N ^ (-(1 - η₁)) * N ^ (-(1 - η₂))
          = N ^ (1 : ℝ) * N ^ (-(1 - η₁)) * N ^ (-(1 - η₂)) := by rw [Real.rpow_one]
      _ = N ^ (1 + -(1 - η₁) + -(1 - η₂)) := by
        rw [← Real.rpow_add hcard_pos, ← Real.rpow_add hcard_pos]
      _ = N ^ (-(1 - η₁ - η₂)) := by congr 1; ring
  have hstep3 :
      (N ^ (-(1 - η₁ - η₂) / (K : ℝ))) ^ K = N ^ (-(1 - η₁ - η₂)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le,
      div_mul_cancel₀ _ hK_pos.ne']
  have hpow_le :
      ‖biMultiExpSum ψ ξ.val μ σ ν τ‖ ^ K ≤ (N ^ (-(1 - η₁ - η₂) / (K : ℝ))) ^ K :=
    hbound.trans (hstep1.trans (hstep2.trans hstep3.symm).le)
  have hcast : (K : ℝ) = (2 ^ (r + s + 1) : ℝ) := by simp [K]
  rw [← hcast]
  exact le_of_pow_le_pow_left₀ hK_ne (Real.rpow_nonneg hcard_pos.le _) hpow_le

end TerminalPlancherelAndDecay

section TruncatedPolynomialRing

/-- The concrete truncated polynomial ring `F[t] / (t^m)`, represented by its coefficient
vector `Fin m → F`. -/
@[ext]
structure TruncPoly (F : Type*) (m : ℕ) where
  coeff : Fin m → F

namespace TruncPoly

/-- Equivalence between `TruncPoly F m` and coefficient vectors `Fin m → F`. -/
def coeffEquiv (F : Type*) (m : ℕ) : TruncPoly F m ≃ (Fin m → F) where
  toFun := TruncPoly.coeff
  invFun := TruncPoly.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype {F : Type*} {m : ℕ} [Fintype F] : Fintype (TruncPoly F m) :=
  Fintype.ofEquiv (Fin m → F) (coeffEquiv F m).symm

instance instDecidableEq {F : Type*} {m : ℕ} [DecidableEq F] : DecidableEq (TruncPoly F m) :=
  (coeffEquiv F m).decidableEq

/-- Cardinality of `TruncPoly F m` is `|F|^m`. -/
theorem card_truncPoly (F : Type*) (m : ℕ) [Fintype F] :
    Fintype.card (TruncPoly F m) = Fintype.card F ^ m := by
  rw [Fintype.card_congr (coeffEquiv F m), Fintype.card_fun, Fintype.card_fin]

section CommRingStructure

variable {F : Type*} [CommRing F] {m : ℕ}

/-- Lift a truncated polynomial to `Polynomial F` of degree `< m`. -/
noncomputable def toPoly (a : TruncPoly F m) : Polynomial F :=
  ∑ i : Fin m, Polynomial.monomial i.val (a.coeff i)

/-- Truncate a polynomial in `Polynomial F` modulo `X^m`. -/
def ofPoly (p : Polynomial F) : TruncPoly F m :=
  ⟨fun i => p.coeff i.val⟩

lemma toPoly_coeff (a : TruncPoly F m) (n : ℕ) :
    (toPoly a).coeff n = if h : n < m then a.coeff ⟨n, h⟩ else 0 := by
  unfold toPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ n := fun heq => hi (Fin.ext heq)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val ≠ n := fun heq => h (heq ▸ i.isLt)
    simp [hne]

@[simp]
lemma toPoly_coeff_fin (a : TruncPoly F m) (i : Fin m) :
    (toPoly a).coeff i.val = a.coeff i := by
  simp [toPoly_coeff, i.isLt]

@[simp]
lemma ofPoly_toPoly (a : TruncPoly F m) : ofPoly (toPoly a) = a := by
  ext i
  simp [ofPoly]

lemma ofPoly_mul_congr_left {p₁ p₂ q : Polynomial F}
    (h : ∀ i : Fin m, p₁.coeff i.val = p₂.coeff i.val) :
    (ofPoly (p₁ * q) : TruncPoly F m) = ofPoly (p₂ * q) := by
  ext k
  simp only [ofPoly, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : x.1 < m :=
    lt_of_le_of_lt (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2) k.isLt
  rw [h ⟨x.1, h1⟩]

lemma ofPoly_mul_congr_right {p q₁ q₂ : Polynomial F}
    (h : ∀ i : Fin m, q₁.coeff i.val = q₂.coeff i.val) :
    (ofPoly (p * q₁) : TruncPoly F m) = ofPoly (p * q₂) := by
  rw [mul_comm p q₁, mul_comm p q₂]
  exact ofPoly_mul_congr_left h

lemma ofPoly_mul_toPoly_ofPoly_left (p q : Polynomial F) :
    (ofPoly (toPoly (ofPoly p : TruncPoly F m) * q) : TruncPoly F m) = ofPoly (p * q) :=
  ofPoly_mul_congr_left fun i => by simp [ofPoly]

lemma ofPoly_mul_toPoly_ofPoly_right (p q : Polynomial F) :
    (ofPoly (p * toPoly (ofPoly q : TruncPoly F m)) : TruncPoly F m) = ofPoly (p * q) :=
  ofPoly_mul_congr_right fun i => by simp [ofPoly]

instance instZero : Zero (TruncPoly F m) := ⟨⟨fun _ => 0⟩⟩
instance instOne : One (TruncPoly F m) := ⟨⟨fun i => if i.val = 0 then 1 else 0⟩⟩
instance instAdd : Add (TruncPoly F m) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩
instance instNeg : Neg (TruncPoly F m) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance instSub : Sub (TruncPoly F m) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩
noncomputable instance instMul : Mul (TruncPoly F m) := ⟨fun a b => ofPoly (toPoly a * toPoly b)⟩

@[simp] lemma zero_coeff (i : Fin m) : (0 : TruncPoly F m).coeff i = 0 := rfl
@[simp] lemma add_coeff (a b : TruncPoly F m) (i : Fin m) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl
@[simp] lemma neg_coeff (a : TruncPoly F m) (i : Fin m) : (-a).coeff i = -a.coeff i := rfl
@[simp] lemma sub_coeff (a b : TruncPoly F m) (i : Fin m) :
    (a - b).coeff i = a.coeff i - b.coeff i := rfl
lemma mul_def (a b : TruncPoly F m) : a * b = ofPoly (toPoly a * toPoly b) := rfl
lemma one_def : (1 : TruncPoly F m) = ofPoly 1 := by
  ext i
  change (if i.val = 0 then (1 : F) else 0) = (1 : Polynomial F).coeff i.val
  simp [Polynomial.coeff_one]

lemma toPoly_zero : toPoly (0 : TruncPoly F m) = 0 := by
  ext n
  simp [toPoly_coeff]

lemma toPoly_add (a b : TruncPoly F m) : toPoly (a + b) = toPoly a + toPoly b := by
  ext n
  simp only [Polynomial.coeff_add, toPoly_coeff, add_coeff]
  split_ifs <;> simp

lemma ofPoly_add (p q : Polynomial F) :
    (ofPoly (p + q) : TruncPoly F m) = ofPoly p + ofPoly q := by
  ext i
  simp [ofPoly]

lemma ofPoly_zero : (ofPoly 0 : TruncPoly F m) = 0 := by
  ext i
  simp [ofPoly]

noncomputable instance instCommRing : CommRing (TruncPoly F m) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  neg_add_cancel a := by ext i; simp
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]
  mul_assoc a b c := by
    simp only [mul_def, ofPoly_mul_toPoly_ofPoly_left, ofPoly_mul_toPoly_ofPoly_right, mul_assoc]
  one_mul a := by
    rw [mul_def, one_def, ofPoly_mul_toPoly_ofPoly_left, one_mul, ofPoly_toPoly]
  mul_one a := by
    rw [mul_def, one_def, ofPoly_mul_toPoly_ofPoly_right, mul_one, ofPoly_toPoly]
  left_distrib a b c := by
    rw [mul_def, toPoly_add, mul_add, ofPoly_add, ← mul_def, ← mul_def]
  right_distrib a b c := by
    rw [mul_def, toPoly_add, add_mul, ofPoly_add, ← mul_def, ← mul_def]
  zero_mul a := by
    rw [mul_def, toPoly_zero, zero_mul, ofPoly_zero]
  mul_zero a := by
    rw [mul_def, toPoly_zero, mul_zero, ofPoly_zero]
  mul_comm a b := by
    rw [mul_def, mul_comm, ← mul_def]

/-- Explicit truncated Cauchy-product formula for multiplication in `TruncPoly F m`. -/
theorem truncPoly_mul_coeff (a b : TruncPoly F m) (k : Fin m) :
    (a * b).coeff k =
      ∑ x ∈ Finset.antidiagonal k.val,
        (if h1 : x.1 < m then a.coeff ⟨x.1, h1⟩ else 0) *
        (if h2 : x.2 < m then b.coeff ⟨x.2, h2⟩ else 0) := by
  simp only [mul_def, ofPoly, Polynomial.coeff_mul, toPoly_coeff]

/-- Monomial `c · t^i` in `TruncPoly F m`. -/
noncomputable def monomial (i : Fin m) (c : F) : TruncPoly F m :=
  ofPoly (Polynomial.monomial i.val c)

lemma toPoly_monomial (i : Fin m) (c : F) :
    toPoly (monomial i c) = Polynomial.monomial i.val c := by
  ext n
  rw [toPoly_coeff]
  simp only [monomial, ofPoly, Polynomial.coeff_monomial]
  by_cases h : i.val = n
  · subst h
    simp [i.isLt]
  · simp [h]

/-- Key residue pairing identity: multiplying `a` by `c · t^{m - 1 - i}` extracts `a_i * c`
as the top coefficient `(m - 1)`. -/
lemma mul_monomial_topCoeff (hm : 0 < m) (a : TruncPoly F m) (i : Fin m) (c : F) :
    (a * monomial ⟨m - 1 - i.val, by omega⟩ c).coeff ⟨m - 1, by omega⟩ = a.coeff i * c := by
  rw [mul_def, toPoly_monomial]
  simp only [ofPoly]
  have hcoeff :
      (a.toPoly * Polynomial.monomial (m - 1 - i.val) c).coeff (m - 1) =
        (a.toPoly * Polynomial.monomial (m - 1 - i.val) c).coeff (i.val + (m - 1 - i.val)) := by
    congr 1; omega
  rw [hcoeff, Polynomial.coeff_mul_monomial, toPoly_coeff_fin]

/-- Top-coefficient additive homomorphism `a ↦ a_{m-1}` from `TruncPoly F m` to `F`. -/
def topCoeffAddHom (F : Type*) [CommRing F] (m : ℕ) (hm : 0 < m) : TruncPoly F m →+ F where
  toFun a := a.coeff ⟨m - 1, by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The ultrametric ball / truncation ideal `t^k · (F[t] / (t^m))`, consisting of elements
whose coefficients in degrees `< k` vanish. -/
def truncPolyIdeal (F : Type*) [CommRing F] (m k : ℕ) : Ideal (TruncPoly F m) where
  carrier := {a | ∀ i : Fin m, i.val < k → a.coeff i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c a ha i hi := by
    change (c * a).coeff i = 0
    rw [truncPoly_mul_coeff]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_sum : x.1 + x.2 = i.val := Finset.mem_antidiagonal.mp hx
    have h2_lt_m : x.2 < m := lt_of_le_of_lt (by omega) i.isLt
    have h2_lt_k : x.2 < k := by omega
    simp [h2_lt_m, ha ⟨x.2, h2_lt_m⟩ h2_lt_k]

end CommRingStructure

section CanonicalResidueCharacter

/-- The canonical residue additive character on `TruncPoly F m ≅ 𝔽_q[t]/(t^m)`:
`ψ_m(a) = exp(2πi · Tr_{F/𝔽_p}(a_{m-1}) / p)`. -/
noncomputable def truncPolyResidueChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) :
    AddChar (TruncPoly F m) ℂ :=
  (ZMod.stdAddChar (N := p)).compAddMonoidHom
    ((Algebra.trace (ZMod p) F).toAddMonoidHom.comp (topCoeffAddHom F m hm))

/-- Explicit complex-exponential formula for `truncPolyResidueChar`. -/
theorem truncPolyResidueChar_apply_exp
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) (a : TruncPoly F m) :
    truncPolyResidueChar F m hm a =
      Complex.exp (2 * Real.pi * Complex.I *
        ((Algebra.trace (ZMod p) F (a.coeff ⟨m - 1, by omega⟩)).val : ℂ) / (p : ℂ)) := by
  simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Non-degeneracy of the trace `Tr_{F/𝔽_p}` over `ZMod p` for any finite field `F` of
characteristic `p`. -/
private lemma finiteField_trace_ne_zero_mul
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {a : F} (ha : a ≠ 0) :
    ∃ c : F, Algebra.trace (ZMod p) F (a * c) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) F).1 a
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra! hf
  exact ha (htr hf)

/-- **Non-Degeneracy of the Canonical Residue Character on `𝔽_q[t]/(t^m)`**:
for any finite field `F` of prime characteristic `p` and any precision `m > 0`,
`truncPolyResidueChar F m hm` is a nondegenerate unitary additive character on
`TruncPoly F m`. -/
theorem truncPoly_residueChar_nondegenerate
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) :
    IsNondegenerateChar (truncPolyResidueChar F m hm) := by
  apply isNondegenerateChar_of_kernel
  · intro a
    simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  · intro a ha
    by_contra ha0
    have hcoeff : ∃ i : Fin m, a.coeff i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (TruncPoly.ext (funext fun i => h i))
    rcases hcoeff with ⟨i, hi⟩
    rcases finiteField_trace_ne_zero_mul F hi with ⟨c, hc⟩
    let b : TruncPoly F m := monomial ⟨m - 1 - i.val, by omega⟩ c
    have h1 := ha b
    simp only [truncPolyResidueChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, topCoeffAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rw [mul_monomial_topCoeff hm a i c] at h1
    have hzero : Algebra.trace (ZMod p) F (a.coeff i * c) = 0 := by
      apply ZMod.injective_stdAddChar (N := p)
      simpa using h1
    exact hc hzero

/-- Specialization of Parseval's identity to `TruncPoly F m` with the canonical residue character. -/
theorem parseval_truncPoly
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) (f : TruncPoly F m → ℂ) :
    ∑ ξ : TruncPoly F m, ‖ringDFT (truncPolyResidueChar F m hm) f ξ‖ ^ 2 =
      ((Fintype.card F ^ m : ℕ) : ℝ) * ∑ x : TruncPoly F m, ‖f x‖ ^ 2 := by
  have h := parseval_finite_ring (truncPoly_residueChar_nondegenerate F m hm) f
  rwa [card_truncPoly] at h

end CanonicalResidueCharacter

end TruncPoly

end TruncatedPolynomialRing

end CharpSumProduct.FiniteRingHarmonic
