module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# End-to-End $\mu$-a.e. $t$-Adic Normality on $\mathbb{F}_q[[t]] \cong (\mathbb{N} \to F)$

This standalone module formalizes Corollary 1.12 end-to-end on actual probability measures
`μ : MeasureTheory.Measure (ℕ → F)` over the additive topological group
$\mathcal{O}_K = \mathbb{F}_q[[t]] \cong (\mathbb{N} \to F)$ (zero-carry characteristic-$p$
shift space):

1. **Exact $t$-Adic Shift, Characters, and Cylinder Indicators on `ℕ → F`**:
   - `tShift` and its iterates (`tShift_iterate`, `measurable_tShift`).
   - Finite dual frequencies `ξ : ℕ →₀ F`, exact ultrametric frequency norm `freqNorm`,
     frequency shift `shiftFreq`, exact zero-carry identity `tadicChar_tShift_iterate`,
     and exact ultrametric frequency separation `freqNorm_shiftFreq_sub`.
   - Cylinder sets `tadicCylinder`, finite frequency boxes `freqBox`, exact finite Fourier
     expansion `cylinder_fourier_expansion`, and exact $\ell^1$ Fourier norm
     `cylinder_fourier_l1_norm_eq_one`.

2. **Exact $O_\delta(1/N)$ DEL Variance Bound & End-to-End Borel–Cantelli $t$-Adic Normality**:
   - `HasPowerLawTadicFourierDecay`.
   - Uniform $O_\delta(1/N)$ Weyl $L^2$-variance bound `tadic_weyl_l2_variance_bound`.
   - Almost-everywhere Weyl equidistribution `tadic_weyl_ae_tendsto_zero` via Markov +
     Borel–Cantelli along squares + deterministic gap bridging.
   - Flagship Corollary 1.12 (`tadic_normal_all_cylinders_ae`): $\mu$-a.e. $t$-adic normality
     simultaneously across all cylinder lengths `n : ℕ` and all digit blocks `a : Fin n → F`.
-/

@[expose] public section

namespace CharpSumProduct.TadicNormalityAE

open scoped BigOperators Real ENNReal
open Finset MeasureTheory Filter

/-! ### Section 1: Exact $t$-Adic Shift, Characters, and Cylinder Indicators on `ℕ → F` -/

section ShiftAndFreq

variable {F : Type*}

/-- The exact $t$-adic shift `x ↦ (n ↦ x (n + 1))` on $\mathbb{F}_q[[t]] \cong (\mathbb{N} \to F)$. -/
def tShift (x : ℕ → F) : ℕ → F :=
  fun n => x (n + 1)

@[simp]
theorem tShift_apply (x : ℕ → F) (n : ℕ) : tShift x n = x (n + 1) :=
  rfl

/-- Iterating `tShift` `k` times shifts all coordinates by `k` (exact zero-carry dynamics). -/
@[simp]
theorem tShift_iterate (k : ℕ) (x : ℕ → F) (n : ℕ) : (tShift^[k] x) n = x (n + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, tShift_apply, Nat.add_assoc]

/-- `tShift` is measurable with respect to the product σ-algebra on `ℕ → F`. -/
theorem measurable_tShift [MeasurableSpace F] : Measurable (tShift (F := F)) :=
  Measurable.of_eval fun n => measurable_pi_apply (n + 1)

/-- Every iterate `tShift^[k]` is measurable on `ℕ → F`. -/
theorem measurable_tShift_iterate [MeasurableSpace F] (k : ℕ) :
    Measurable (tShift (F := F)^[k]) :=
  measurable_tShift.iterate k

/-- Ultrametric norm `|ξ|_t = q^(deg ξ + 1)` of a finite frequency `ξ : ℕ →₀ F`
representing `∑ j, ξ(j) t^{-(j+1)} ∈ t^{-1} F[t^{-1}]`. -/
noncomputable def freqNorm [Zero F] [Fintype F] [DecidableEq F] (ξ : ℕ →₀ F) : ℝ :=
  if h : ξ = 0 then 0
  else (Fintype.card F : ℝ) ^ (ξ.support.max' (Finsupp.support_nonempty_iff.mpr h) + 1)

@[simp]
theorem freqNorm_zero [Zero F] [Fintype F] [DecidableEq F] : freqNorm (0 : ℕ →₀ F) = 0 := by
  simp [freqNorm]

theorem freqNorm_nonneg [Zero F] [Fintype F] [DecidableEq F] (ξ : ℕ →₀ F) : 0 ≤ freqNorm ξ := by
  unfold freqNorm
  split_ifs
  · exact le_rfl
  · positivity

theorem freqNorm_pos [Field F] [Fintype F] [DecidableEq F] {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    0 < freqNorm ξ := by
  unfold freqNorm
  split_ifs with h
  · exact absurd h hξ
  · have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact pow_pos hcard _

theorem card_le_freqNorm [Field F] [Fintype F] [DecidableEq F] {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    (Fintype.card F : ℝ) ≤ freqNorm ξ := by
  unfold freqNorm
  split_ifs with h
  · exact absurd h hξ
  · have hcard1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.one_lt_card (α := F)).le
    calc
      (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card F : ℝ) ^ (ξ.support.max' (Finsupp.support_nonempty_iff.mpr hξ) + 1) :=
        pow_le_pow_right₀ hcard1 (Nat.succ_le_succ (Nat.zero_le _))

theorem one_le_freqNorm [Field F] [Fintype F] [DecidableEq F] {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    (1 : ℝ) ≤ freqNorm ξ := by
  have hcard1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  exact le_trans hcard1 (card_le_freqNorm hξ)

/-- Dual frequency shift `ξ ↦ t^{-k} ξ`, shifting the support of `ξ : ℕ →₀ F` right by `k`. -/
noncomputable def shiftFreq [AddCommMonoid F] (k : ℕ) (ξ : ℕ →₀ F) : ℕ →₀ F :=
  ξ.mapDomain (· + k)

theorem shiftFreq_apply_add [AddCommMonoid F] (k : ℕ) (ξ : ℕ →₀ F) (j : ℕ) :
    shiftFreq k ξ (j + k) = ξ j := by
  rw [shiftFreq, Finsupp.mapDomain_apply]
  simp only [Finsupp.single_apply, Nat.add_right_cancel_iff]
  by_cases hj : j ∈ ξ.support
  · rw [Finsupp.sum, Finset.sum_eq_single j]
    · simp
    · intro a _ ha
      simp [ha]
    · intro h
      exact absurd hj h
  · have h0 : ξ j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [h0, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : a ≠ j := fun heq => hj (heq ▸ ha)
    simp [hne]

theorem shiftFreq_apply_of_lt [AddCommMonoid F] {k j : ℕ} (ξ : ℕ →₀ F) (hjk : j < k) :
    shiftFreq k ξ j = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  dsimp only at hm
  omega

theorem shiftFreq_support [AddCommMonoid F] (k : ℕ) (ξ : ℕ →₀ F) :
    (shiftFreq k ξ).support = ξ.support.image (· + k) := by
  ext n
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hn
    by_cases hlt : n < k
    · exact absurd (shiftFreq_apply_of_lt ξ hlt) hn
    · refine ⟨n - k, ?_, Nat.sub_add_cancel (not_lt.mp hlt)⟩
      have heq : shiftFreq k ξ ((n - k) + k) = ξ (n - k) := shiftFreq_apply_add k ξ (n - k)
      rw [Nat.sub_add_cancel (not_lt.mp hlt)] at heq
      rwa [← heq]
  · rintro ⟨m, hm, rfl⟩
    rwa [shiftFreq_apply_add]

theorem shiftFreq_ne_zero [AddCommMonoid F] (k : ℕ) {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    shiftFreq k ξ ≠ 0 := by
  intro h0
  have hsupp : (shiftFreq k ξ).support = ∅ := by simp [h0]
  rw [shiftFreq_support, Finset.image_eq_empty, Finsupp.support_eq_empty] at hsupp
  exact hξ hsupp

theorem shiftFreq_sub_ne_zero [AddCommGroup F] {j k : ℕ} (hjk : j < k)
    {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    shiftFreq k ξ - shiftFreq j ξ ≠ 0 := by
  set m : ℕ := ξ.support.max' (Finsupp.support_nonempty_iff.mpr hξ)
  have hm_mem : m ∈ ξ.support := Finset.max'_mem _ _
  have hm_ne : ξ m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  have hj_zero : shiftFreq j ξ (m + k) = 0 := by
    by_contra hne
    have hmem : m + k ∈ (shiftFreq j ξ).support := Finsupp.mem_support_iff.mpr hne
    rw [shiftFreq_support, Finset.mem_image] at hmem
    rcases hmem with ⟨a, ha, haeq⟩
    have ha_le : a ≤ m := Finset.le_max' _ a ha
    omega
  intro h0
  have heval := congrFun (congrArg DFunLike.coe h0) (m + k)
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply,
    shiftFreq_apply_add, hj_zero, sub_zero] at heval
  exact hm_ne heval

/-- **Exact Ultrametric Frequency Separation**: for every `ξ ≠ 0` and `j < k`,
`|t^{-k} ξ - t^{-j} ξ|_t = q^k |ξ|_t`. -/
theorem freqNorm_shiftFreq_sub [AddCommGroup F] [Fintype F] [DecidableEq F] {j k : ℕ}
    (hjk : j < k) {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    freqNorm (shiftFreq k ξ - shiftFreq j ξ) = (Fintype.card F : ℝ) ^ k * freqNorm ξ := by
  set m : ℕ := ξ.support.max' (Finsupp.support_nonempty_iff.mpr hξ)
  have hm_mem : m ∈ ξ.support := Finset.max'_mem _ _
  have hm_ne : ξ m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  have hsub_ne : shiftFreq k ξ - shiftFreq j ξ ≠ 0 := shiftFreq_sub_ne_zero hjk hξ
  have hj_zero_of_ge : ∀ r : ℕ, m + k ≤ r → shiftFreq j ξ r = 0 := by
    intro r hr
    by_contra hne
    have hmem : r ∈ (shiftFreq j ξ).support := Finsupp.mem_support_iff.mpr hne
    rw [shiftFreq_support, Finset.mem_image] at hmem
    rcases hmem with ⟨a, ha, haeq⟩
    have ha_le : a ≤ m := Finset.le_max' _ a ha
    omega
  have hk_zero_of_gt : ∀ r : ℕ, m + k < r → shiftFreq k ξ r = 0 := by
    intro r hr
    by_contra hne
    have hmem : r ∈ (shiftFreq k ξ).support := Finsupp.mem_support_iff.mpr hne
    rw [shiftFreq_support, Finset.mem_image] at hmem
    rcases hmem with ⟨a, ha, haeq⟩
    have ha_le : a ≤ m := Finset.le_max' _ a ha
    omega
  have hmax :
      (shiftFreq k ξ - shiftFreq j ξ).support.max'
        (Finsupp.support_nonempty_iff.mpr hsub_ne) = m + k := by
    apply le_antisymm
    · apply Finset.max'_le
      intro r hr
      by_contra hgt
      have hgt' : m + k < r := not_le.mp hgt
      have hval : (shiftFreq k ξ - shiftFreq j ξ) r = 0 := by
        simp [hk_zero_of_gt r hgt', hj_zero_of_ge r hgt'.le]
      exact Finsupp.mem_support_iff.mp hr hval
    · apply Finset.le_max'
      rw [Finsupp.mem_support_iff]
      simp only [Finsupp.coe_sub, Pi.sub_apply, shiftFreq_apply_add,
        hj_zero_of_ge (m + k) le_rfl, sub_zero]
      exact hm_ne
  unfold freqNorm
  simp only [hsub_ne, hξ, ↓reduceDIte, hmax]
  rw [← pow_add]
  congr 1
  omega

end ShiftAndFreq

section Characters

variable {p : ℕ} [Fact p.Prime]
variable {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]

/-- The exact additive character on $\mathbb{F}_q[[t]] \cong (\mathbb{N} \to F)$ at finite
frequency `ξ : ℕ →₀ F`, given by `exp(2πi · Tr_{F/𝔽_p}(∑ j, ξ(j) x(j)) / p)`. -/
noncomputable def tadicChar (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    (ξ : ℕ →₀ F) (x : ℕ → F) : ℂ :=
  ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (ξ.sum fun j c => c * x j))

private lemma norm_stdAddChar_prime (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    ‖ZMod.stdAddChar (N := p) z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma star_stdAddChar_prime (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    star (ZMod.stdAddChar (N := p) z) = ZMod.stdAddChar (N := p) (-z) := by
  have hmul1 : ZMod.stdAddChar (N := p) z * ZMod.stdAddChar (N := p) (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hmul2 : ZMod.stdAddChar (N := p) z * star (ZMod.stdAddChar (N := p) z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdAddChar_prime p z]
    norm_num
  have hne : ZMod.stdAddChar (N := p) z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul1
    exact zero_ne_one hmul1
  exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)

theorem norm_tadicChar_eq_one (ξ : ℕ →₀ F) (x : ℕ → F) :
    ‖tadicChar p ξ x‖ = 1 :=
  norm_stdAddChar_prime p _

@[simp]
theorem tadicChar_zero_left (x : ℕ → F) : tadicChar p (0 : ℕ →₀ F) x = 1 := by
  simp [tadicChar]

@[simp]
theorem tadicChar_zero_right (ξ : ℕ →₀ F) : tadicChar p ξ (0 : ℕ → F) = 1 := by
  simp [tadicChar]

theorem tadicChar_add_left (ξ η : ℕ →₀ F) (x : ℕ → F) :
    tadicChar p (ξ + η) x = tadicChar p ξ x * tadicChar p η x := by
  unfold tadicChar
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    map_add, AddChar.map_add_eq_mul]

theorem tadicChar_add_right (ξ : ℕ →₀ F) (x y : ℕ → F) :
    tadicChar p ξ (x + y) = tadicChar p ξ x * tadicChar p ξ y := by
  unfold tadicChar
  have hsum :
      (ξ.sum fun j c => c * (x + y) j) =
        (ξ.sum fun j c => c * x j) + (ξ.sum fun j c => c * y j) := by
    simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum, map_add, AddChar.map_add_eq_mul]

theorem tadicChar_neg_left (ξ : ℕ →₀ F) (x : ℕ → F) :
    tadicChar p (-ξ) x = star (tadicChar p ξ x) := by
  unfold tadicChar
  rw [star_stdAddChar_prime p, ← map_neg]
  congr 2
  have hadd :
      ((-ξ).sum fun j c => c * x j) + (ξ.sum fun j c => c * x j) = 0 := by
    rw [← Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      neg_add_cancel, Finsupp.sum_zero_index]
  exact eq_neg_of_add_eq_zero_left hadd

theorem tadicChar_sub_left (ξ η : ℕ →₀ F) (x : ℕ → F) :
    tadicChar p (ξ - η) x = tadicChar p ξ x * star (tadicChar p η x) := by
  rw [sub_eq_add_neg, tadicChar_add_left, tadicChar_neg_left]

theorem tadicChar_neg_right (ξ : ℕ →₀ F) (x : ℕ → F) :
    tadicChar p ξ (-x) = star (tadicChar p ξ x) := by
  unfold tadicChar
  rw [star_stdAddChar_prime p, ← map_neg]
  congr 2
  simp only [Finsupp.sum, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem tadicChar_sub_right (ξ : ℕ →₀ F) (x y : ℕ → F) :
    tadicChar p ξ (x - y) = tadicChar p ξ x * star (tadicChar p ξ y) := by
  rw [sub_eq_add_neg, tadicChar_add_right, tadicChar_neg_right]

/-- **Exact Zero-Carry Shift Identity**: evaluating `tadicChar ξ` along `tShift^[k] x`
equals evaluating `tadicChar (shiftFreq k ξ)` at `x`. -/
theorem tadicChar_tShift_iterate (k : ℕ) (ξ : ℕ →₀ F) (x : ℕ → F) :
    tadicChar p ξ (tShift^[k] x) = tadicChar p (shiftFreq k ξ) x := by
  unfold tadicChar shiftFreq
  congr 2
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [tShift_iterate]

/-- Every `tadicChar p ξ` is measurable on `ℕ → F` (it depends only on finitely many
coordinates in `ξ.support`). -/
theorem measurable_tadicChar [MeasurableSpace F] [MeasurableSingletonClass F] (ξ : ℕ →₀ F) :
    Measurable (tadicChar p ξ : (ℕ → F) → ℂ) := by
  let proj : (ℕ → F) → (ξ.support → F) := fun x j => x j.1
  let f : (ξ.support → F) → ℂ := fun v =>
    ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (∑ j : ξ.support, ξ j.1 * v j))
  have hcomp : (tadicChar p ξ : (ℕ → F) → ℂ) = f ∘ proj := by
    funext x
    simp only [tadicChar, f, proj, Function.comp_apply, Finsupp.sum]
    congr 2
    exact (Finset.sum_coe_sort ξ.support (fun j => ξ j * x j)).symm
  rw [hcomp]
  have hproj : Measurable proj :=
    Measurable.of_eval fun j => measurable_pi_apply j.1
  have hf : Measurable f := measurable_of_finite f
  exact hf.comp hproj

/-- Every `tadicChar p ξ` is integrable with respect to any probability measure `μ` on `ℕ → F`. -/
theorem integrable_tadicChar [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : MeasureTheory.Measure (ℕ → F)) [MeasureTheory.IsProbabilityMeasure μ] (ξ : ℕ →₀ F) :
    Integrable (tadicChar p ξ) μ :=
  Integrable.of_bound (measurable_tadicChar (p := p) ξ).aestronglyMeasurable 1
    (ae_of_all μ fun x => by rw [norm_tadicChar_eq_one])

end Characters

section Cylinders

/-- Cylinder set of length `n` determined by digit prefix `a : Fin n → F`. -/
def tadicCylinder {F : Type*} (n : ℕ) (a : Fin n → F) : Set (ℕ → F) :=
  {x | ∀ i : Fin n, x i.1 = a i}

instance instDecidableMemTadicCylinder {F : Type*} [DecidableEq F] (n : ℕ) (a : Fin n → F) :
    DecidablePred (· ∈ tadicCylinder n a) :=
  fun x => show Decidable (∀ i : Fin n, x i.1 = a i) from inferInstance

theorem measurableSet_tadicCylinder {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    (n : ℕ) (a : Fin n → F) :
    MeasurableSet (tadicCylinder n a) := by
  have heq : tadicCylinder n a = ⋂ i : Fin n, (fun x : ℕ → F => x i.1) ⁻¹' {a i} := by
    ext x
    simp [tadicCylinder]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i.1) (measurableSet_singleton (a i))

/-- Zero-extension of a finite prefix `a : Fin n → F` to a sequence `ℕ → F`. -/
def extend {F : Type*} [Zero F] {n : ℕ} (a : Fin n → F) : ℕ → F :=
  fun i => if h : i < n then a ⟨i, h⟩ else 0

@[simp]
theorem extend_apply_lt {F : Type*} [Zero F] {n : ℕ} (a : Fin n → F) (i : Fin n) :
    extend a i.1 = a i := by
  simp [extend, i.isLt]

/-- Embedding of `Fin n → F` into finite frequencies `ℕ →₀ F` supported on `Finset.range n`. -/
noncomputable def finToFreq {F : Type*} [AddCommMonoid F] {n : ℕ} (v : Fin n → F) : ℕ →₀ F :=
  ∑ i : Fin n, Finsupp.single i.1 (v i)

theorem finToFreq_apply {F : Type*} [AddCommMonoid F] {n : ℕ} (v : Fin n → F) (j : ℕ) :
    finToFreq v j = if h : j < n then v ⟨j, h⟩ else 0 := by
  have hsum_apply : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Finsupp.single i.1 (v i)) j = ∑ i ∈ s, Finsupp.single i.1 (v i) j := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
  rw [finToFreq, hsum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin n)]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ j := fun heq => hi (Fin.ext heq)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.1 ≠ j := fun heq => h (heq ▸ i.isLt)
    simp [hne]

theorem finToFreq_injective {F : Type*} [AddCommMonoid F] {n : ℕ} :
    Function.Injective (finToFreq (F := F) (n := n)) := by
  intro v w hvw
  funext i
  have hi := congrFun (congrArg DFunLike.coe hvw) i.1
  simpa [finToFreq_apply, i.isLt] using hi

/-- The finite box of all frequencies `ξ : ℕ →₀ F` supported on `Finset.range n`. -/
noncomputable def freqBox {F : Type*} [AddCommMonoid F] [Fintype F] [DecidableEq F]
    (n : ℕ) : Finset (ℕ →₀ F) :=
  Finset.univ.image (finToFreq (F := F) (n := n))

theorem mem_freqBox_iff {F : Type*} [AddCommMonoid F] [Fintype F] [DecidableEq F]
    {n : ℕ} {ξ : ℕ →₀ F} :
    ξ ∈ freqBox (F := F) n ↔ ξ.support ⊆ Finset.range n := by
  simp only [freqBox, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩ j hj
    rw [Finset.mem_range]
    by_contra hge
    have hv : finToFreq v j = 0 := by simp [finToFreq_apply, hge]
    exact Finsupp.mem_support_iff.mp hj hv
  · intro hsupp
    refine ⟨fun i => ξ i.1, ?_⟩
    ext j
    rw [finToFreq_apply]
    split_ifs with h
    · rfl
    · by_contra hne
      have hj : j ∈ ξ.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      exact h (Finset.mem_range.mp (hsupp hj))

theorem zero_mem_freqBox {F : Type*} [AddCommMonoid F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (0 : ℕ →₀ F) ∈ freqBox (F := F) n := by
  rw [mem_freqBox_iff]
  simp

theorem card_freqBox {F : Type*} [AddCommMonoid F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (freqBox (F := F) n).card = Fintype.card F ^ n := by
  rw [freqBox, Finset.card_image_of_injective _ finToFreq_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

private lemma finiteField_trace_ne_zero_mul
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    {d : F} (hd : d ≠ 0) :
    ∃ c : F, Algebra.trace (ZMod p) F (c * d) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) F).1 d
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra! hf
  apply hd
  apply htr
  intro c
  rw [mul_comm]
  exact hf c

private lemma sum_trace_stdAddChar_mul
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    [Algebra (ZMod p) F] (d : F) :
    (∑ c : F, ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (c * d))) =
      if d = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hd
  · simp [hd]
  · let χ : AddChar F ℂ :=
      (ZMod.stdAddChar (N := p)).compAddMonoidHom
        ((Algebra.trace (ZMod p) F).toAddMonoidHom.comp (AddMonoidHom.mulRight d))
    have hχ_ne : χ ≠ 1 := by
      intro h1
      rcases finiteField_trace_ne_zero_mul p hd with ⟨c, hc⟩
      have hc1 := DFunLike.congr_fun h1 c
      simp only [χ, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, AddMonoidHom.mulRight_apply, one_apply] at hc1
      exact hc (ZMod.injective_stdAddChar (N := p) (by simpa using hc1))
    simpa [χ, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, AddMonoidHom.mulRight_apply] using
      AddChar.sum_eq_zero_of_ne_one hχ_ne

private lemma tadicChar_finToFreq (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    {n : ℕ} (v : Fin n → F) (x : ℕ → F) :
    tadicChar p (finToFreq v) x =
      ∏ i : Fin n, ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (v i * x i.1)) := by
  unfold tadicChar
  have hsum : ((finToFreq v).sum fun j c => c * x j) = ∑ i : Fin n, v i * x i.1 := by
    rw [finToFreq]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons,
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), ih]
  rw [hsum, map_sum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]

/-- **Exact Finite Fourier Expansion of Cylinder Indicators**: for every `n : ℕ` and
`a : Fin n → F`, the indicator of `tadicCylinder n a` is an exact finite linear combination
of additive characters over `freqBox n`. -/
theorem cylinder_fourier_expansion {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    (n : ℕ) (a : Fin n → F) (x : ℕ → F) :
    (tadicCylinder n a).indicator (fun _ => (1 : ℂ)) x =
      ((Fintype.card F : ℂ) ^ n)⁻¹ *
        ∑ ξ ∈ freqBox (F := F) n,
          star (tadicChar p ξ (extend a)) * tadicChar p ξ x := by
  have hcard_ne : ((Fintype.card F : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum_eq :
      (∑ ξ ∈ freqBox (F := F) n,
          star (tadicChar p ξ (extend a)) * tadicChar p ξ x) =
        ∏ i : Fin n,
          ∑ c : F, ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (c * (x i.1 - a i))) := by
    rw [freqBox, Finset.sum_image (fun v _ w _ h => finToFreq_injective h)]
    have hterm : ∀ v : Fin n → F,
        star (tadicChar p (finToFreq v) (extend a)) * tadicChar p (finToFreq v) x =
          ∏ i : Fin n,
            ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (v i * (x i.1 - a i))) := by
      intro v
      rw [mul_comm, ← tadicChar_sub_right, tadicChar_finToFreq]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Pi.sub_apply, extend_apply_lt]
    simp_rw [hterm]
    exact (Fintype.prod_sum
      (fun (i : Fin n) (c : F) =>
        ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (c * (x i.1 - a i))))).symm
  rw [hsum_eq]
  simp_rw [sum_trace_stdAddChar_mul p, sub_eq_zero]
  by_cases hx : x ∈ tadicCylinder n a
  · rw [Set.indicator_of_mem hx]
    have hprod :
        (∏ i : Fin n, if x i.1 = a i then (Fintype.card F : ℂ) else 0) =
          (Fintype.card F : ℂ) ^ n := by
      calc
        (∏ i : Fin n, if x i.1 = a i then (Fintype.card F : ℂ) else 0)
          = ∏ _i : Fin n, (Fintype.card F : ℂ) :=
              Finset.prod_congr rfl fun i _ => by simp [hx i]
        _ = (Fintype.card F : ℂ) ^ n := by simp
    rw [hprod, inv_mul_cancel₀ hcard_ne]
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ i : Fin n, x i.1 ≠ a i := by
      simpa [tadicCylinder] using hx
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin n, if x i.1 = a i then (Fintype.card F : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, mul_zero]

/-- **Exact $\ell^1$ Fourier Norm Equal to `1`**: the Fourier coefficients of every
$t$-adic cylinder indicator have exact $\ell^1$ norm equal to `1` (independent of `n` and `a`). -/
theorem cylinder_fourier_l1_norm_eq_one {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    (n : ℕ) (a : Fin n → F) :
    ∑ ξ ∈ freqBox (F := F) n,
      ‖((Fintype.card F : ℂ) ^ n)⁻¹ * star (tadicChar p ξ (extend a))‖ = 1 := by
  have hcard_rne : ((Fintype.card F : ℝ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc
    ∑ ξ ∈ freqBox (F := F) n,
        ‖((Fintype.card F : ℂ) ^ n)⁻¹ * star (tadicChar p ξ (extend a))‖
      = ∑ _ξ ∈ freqBox (F := F) n, ((Fintype.card F : ℝ) ^ n)⁻¹ := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_star,
            norm_tadicChar_eq_one (p := p), mul_one]
    _ = ((freqBox (F := F) n).card : ℝ) * ((Fintype.card F : ℝ) ^ n)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card F : ℝ) ^ n) * ((Fintype.card F : ℝ) ^ n)⁻¹ := by
          rw [card_freqBox, Nat.cast_pow]
    _ = 1 := mul_inv_cancel₀ hcard_rne

end Cylinders

/-! ### Section 2: Exact $O_\delta(1/N)$ DEL Variance Bound & End-to-End $t$-Adic Normality -/

section VarianceAndNormality

variable {p : ℕ} [Fact p.Prime]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
variable [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Power-law $t$-adic Fourier decay of a measure `μ` on $\mathbb{F}_q[[t]] \cong (\mathbb{N} \to F)$. -/
def HasPowerLawTadicFourierDecay (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace F]
    (μ : MeasureTheory.Measure (ℕ → F)) (C δ : ℝ) : Prop :=
  0 < C ∧ 0 < δ ∧
    ∀ ξ : ℕ →₀ F, ξ ≠ 0 →
      ‖∫ x, tadicChar p ξ x ∂μ‖ ≤ C * (freqNorm ξ) ^ (-δ)

private lemma complex_norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have htel : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [le_div_iff₀' h1r_pos, htel]
  linarith [pow_nonneg hr0 N]

/-- **Uniform $O_\delta(1/N)$ DEL $L^2$-Variance Bound**: for every nonzero frequency `ξ ≠ 0`
and every `N ≥ 1`, the $L^2$-variance of the Weyl average of `tadicChar p ξ` along `tShift`
is bounded uniformly in `ξ` by `(1 + 2 C / (1 - q^(-δ))) / N`. -/
theorem tadic_weyl_l2_variance_bound
    (μ : MeasureTheory.Measure (ℕ → F)) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawTadicFourierDecay p μ C δ)
    {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)‖ ^ 2 ∂μ ≤
      (1 + 2 * C / (1 - (Fintype.card F : ℝ) ^ (-δ))) / (N : ℝ) := by
  rcases hdec with ⟨hC, hδ, hdecay⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    change (1 : ℝ) < (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  set r : ℝ := q ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq_pos.le (-δ)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Expand ‖(1/N) ∑_{k<N} χ_ξ(T^k x)‖² pointwise into pairs (k, j)
  have hpt : ∀ x : ℕ → F,
      ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)‖ ^ 2 =
        (1 / (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x).re := by
    intro x
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow,
      complex_norm_sq_eq_re_mul_star, star_sum, Finset.sum_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tadicChar_tShift_iterate, tadicChar_tShift_iterate, ← tadicChar_sub_left]
  -- Step 2: Integrate term-by-term
  have hint_eq :
      ∫ x, ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)‖ ^ 2 ∂μ =
        (1 / (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (∫ x, tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x ∂μ).re := by
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact Complex.reCLM.integral_comp_comm (integrable_tadicChar (p := p) μ _)
      · intro j _
        exact Complex.reCLM.integrable_comp (integrable_tadicChar (p := p) μ _)
    · intro k _
      exact integrable_finsetSum _ fun j _ =>
        Complex.reCLM.integrable_comp (integrable_tadicChar (p := p) μ _)
  -- Step 3: Bound each pair (k, j) by 1 (diagonal) or C * r^(max k j) (off-diagonal)
  set A : ℕ → ℕ → ℝ :=
    fun k j => (∫ x, tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x ∂μ).re
  have hA_diag : ∀ k : ℕ, A k k = 1 := by
    intro k
    simp only [A, sub_self, tadicChar_zero_left, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul, Complex.one_re]
  have hA_symm : ∀ k j : ℕ, A k j = A j k := by
    intro k j
    simp only [A]
    change Complex.reCLM (∫ x, tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x ∂μ) =
      Complex.reCLM (∫ x, tadicChar p (shiftFreq j ξ - shiftFreq k ξ) x ∂μ)
    rw [← Complex.reCLM.integral_comp_comm (integrable_tadicChar (p := p) μ _),
      ← Complex.reCLM.integral_comp_comm (integrable_tadicChar (p := p) μ _)]
    refine MeasureTheory.integral_congr_ae (ae_of_all μ fun x => ?_)
    have hneg : shiftFreq k ξ - shiftFreq j ξ = -(shiftFreq j ξ - shiftFreq k ξ) := by abel
    change (tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x).re =
      (tadicChar p (shiftFreq j ξ - shiftFreq k ξ) x).re
    rw [hneg, tadicChar_neg_left, Complex.star_def, Complex.conj_re]
  have hA_lt : ∀ j k : ℕ, j < k → A k j ≤ C * r ^ k := by
    intro j k hjk
    have hne : shiftFreq k ξ - shiftFreq j ξ ≠ 0 := shiftFreq_sub_ne_zero hjk hξ
    have hfn : freqNorm (shiftFreq k ξ - shiftFreq j ξ) = q ^ k * freqNorm ξ :=
      freqNorm_shiftFreq_sub hjk hξ
    have hpow_le : q ^ k ≤ freqNorm (shiftFreq k ξ - shiftFreq j ξ) := by
      rw [hfn]
      calc
        q ^ k = q ^ k * 1 := (mul_one _).symm
        _ ≤ q ^ k * freqNorm ξ :=
          mul_le_mul_of_nonneg_left (one_le_freqNorm hξ) (pow_nonneg hq_pos.le k)
    have hrpow_le : (freqNorm (shiftFreq k ξ - shiftFreq j ξ)) ^ (-δ) ≤ r ^ k := by
      calc
        (freqNorm (shiftFreq k ξ - shiftFreq j ξ)) ^ (-δ)
          ≤ (q ^ k) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos hq_pos k) hpow_le (by linarith)
        _ = (q ^ (k : ℝ)) ^ (-δ) := by rw [Real.rpow_natCast]
        _ = q ^ ((k : ℝ) * (-δ)) := (Real.rpow_mul hq_pos.le _ _).symm
        _ = q ^ ((-δ) * (k : ℝ)) := by ring_nf
        _ = (q ^ (-δ)) ^ (k : ℝ) := Real.rpow_mul hq_pos.le _ _
        _ = r ^ k := Real.rpow_natCast r k
    calc
      A k j ≤ |A k j| := le_abs_self _
      _ ≤ ‖∫ x, tadicChar p (shiftFreq k ξ - shiftFreq j ξ) x ∂μ‖ := Complex.abs_re_le_norm _
      _ ≤ C * (freqNorm (shiftFreq k ξ - shiftFreq j ξ)) ^ (-δ) := hdecay _ hne
      _ ≤ C * r ^ k := mul_le_mul_of_nonneg_left hrpow_le hC.le
  -- Step 4: Bound each pair (k, j) uniformly by diagonal + upper triangle + lower triangle
  have hpair_le : ∀ k j : ℕ,
      A k j ≤
        (if k = j then (1 : ℝ) else 0) +
        (if j < k then C * r ^ k else 0) +
        (if k < j then C * r ^ j else 0) := by
    intro k j
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hne : k ≠ j := ne_of_gt hjk
      have hnot : ¬ (k < j) := not_lt.mpr hjk.le
      simp only [hne, hjk, hnot, ite_false, ite_true, zero_add, add_zero]
      exact hA_lt j k hjk
    · simp only [ite_true, lt_irrefl, ite_false, add_zero, hA_diag]
      exact le_rfl
    · have hne : k ≠ j := ne_of_lt hkj
      have hnot : ¬ (j < k) := not_lt.mpr hkj.le
      simp only [hne, hkj, hnot, ite_false, ite_true, zero_add]
      rw [hA_symm k j]
      exact hA_lt k j hkj
  -- Step 5: Sum over Finset.range N × Finset.range N
  have hsum_diag :
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k = j then (1 : ℝ) else 0) = (N : ℝ) := by
    calc
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k = j then (1 : ℝ) else 0)
        = ∑ k ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [hk]
      _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum_upper :
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if j < k then C * r ^ k else 0) ≤
        (N : ℝ) * (C / (1 - r)) := by
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if j < k then C * r ^ k else 0)
        ≤ ∑ _j ∈ Finset.range N, ∑ k ∈ Finset.range N, C * r ^ k := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hC.le (pow_nonneg hr0 k)
      _ = (N : ℝ) * (C * ∑ k ∈ Finset.range N, r ^ k) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C * (1 / (1 - r))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 N) hC.le) hN_pos.le
      _ = (N : ℝ) * (C / (1 - r)) := by ring
  have hsum_lower :
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k < j then C * r ^ j else 0) ≤
        (N : ℝ) * (C / (1 - r)) := by
    calc
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k < j then C * r ^ j else 0)
        ≤ ∑ _k ∈ Finset.range N, ∑ j ∈ Finset.range N, C * r ^ j := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hC.le (pow_nonneg hr0 j)
      _ = (N : ℝ) * (C * ∑ j ∈ Finset.range N, r ^ j) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C * (1 / (1 - r))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 N) hC.le) hN_pos.le
      _ = (N : ℝ) * (C / (1 - r)) := by ring
  have hdouble_le :
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, A k j) ≤
        (N : ℝ) + 2 * ((N : ℝ) * (C / (1 - r))) := by
    calc
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, A k j)
        ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ((if k = j then (1 : ℝ) else 0) +
             (if j < k then C * r ^ k else 0) +
             (if k < j then C * r ^ j else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hpair_le k j
      _ = (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k = j then (1 : ℝ) else 0) +
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if j < k then C * r ^ k else 0) +
          (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, if k < j then C * r ^ j else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (N : ℝ) + (N : ℝ) * (C / (1 - r)) + (N : ℝ) * (C / (1 - r)) := by
          rw [hsum_diag]
          linarith
      _ = (N : ℝ) + 2 * ((N : ℝ) * (C / (1 - r))) := by ring
  rw [hint_eq]
  calc
    (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, A k j
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) + 2 * ((N : ℝ) * (C / (1 - r)))) :=
        mul_le_mul_of_nonneg_left hdouble_le (by positivity)
    _ = (1 + 2 * C / (1 - r)) / (N : ℝ) := by
        field_simp [hN_pos.ne', h1r_pos.ne']

/-- Deterministic gap bridging lemma: if the Cesàro averages of a unit-bounded sequence
converge to `0` along squares `m ↦ m ^ 2`, then they converge to `0` along all `N`. -/
private lemma cesaro_tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℂ}
    (hf : ∀ k, ‖f k‖ ≤ 1)
    (hsq : Filter.Tendsto
      (fun m : ℕ => (1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, f k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hsq (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 / ε)
  set M : ℕ := max (max M₁ M₂) 1
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_pos : 1 ≤ M := le_max_right _ _
  refine ⟨M ^ 2, fun N hN => ?_⟩
  rw [dist_zero_right]
  set m : ℕ := Nat.sqrt N
  have hm_ge_M : M ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hN)
  have hm_pos : 1 ≤ m := le_trans hM_pos hm_ge_M
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_le_N : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have hN_lt : N < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by
    have : 1 ≤ m ^ 2 := one_le_pow₀ hm_pos
    omega)
  have hm2_cne : ((m ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    have : 1 ≤ m ^ 2 := one_le_pow₀ hm_pos
    omega)
  have hsplit :
      ∑ k ∈ Finset.range N, f k =
        (∑ k ∈ Finset.range (m ^ 2), f k) + ∑ k ∈ Finset.Ico (m ^ 2) N, f k := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := Finset.mem_range.mp hx1
      have h2 := (Finset.mem_Ico.mp hx2).1
      omega)]
    congr 1
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdecomp :
      (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, f k =
        ((((m ^ 2 : ℕ) : ℂ) / (N : ℂ)) *
          ((1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k)) +
          (1 / (N : ℂ)) * ∑ k ∈ Finset.Ico (m ^ 2) N, f k := by
    rw [hsplit, mul_add]
    congr 1
    rw [← mul_assoc]
    congr 1
    field_simp [hm2_cne]
  have hterm1 :
      ‖(((m ^ 2 : ℕ) : ℂ) / (N : ℂ)) *
        ((1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k)‖ < ε / 2 := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hratio : ((m ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast hm2_le_N
    have hsq_lt : ‖(1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k‖ < ε / 2 := by
      have := hM₁ m (le_trans hM1 hm_ge_M)
      rwa [dist_zero_right] at this
    calc
      ((m ^ 2 : ℕ) : ℝ) / (N : ℝ) *
          ‖(1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k‖
        ≤ 1 * ‖(1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k‖ :=
          mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ = ‖(1 / ((m ^ 2 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (m ^ 2), f k‖ := one_mul _
      _ < ε / 2 := hsq_lt
  have hterm2 :
      ‖(1 / (N : ℂ)) * ∑ k ∈ Finset.Ico (m ^ 2) N, f k‖ < ε / 2 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hdiff_nat : N - m ^ 2 ≤ 2 * m := by
      have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    have hsum_Ico : ‖∑ k ∈ Finset.Ico (m ^ 2) N, f k‖ ≤ 2 * (m : ℝ) := by
      calc
        ‖∑ k ∈ Finset.Ico (m ^ 2) N, f k‖
          ≤ ∑ k ∈ Finset.Ico (m ^ 2) N, ‖f k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (m ^ 2) N, (1 : ℝ) := Finset.sum_le_sum fun k _ => hf k
        _ = ((N - m ^ 2 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        _ ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_nat
    have hm2_le_N_r : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm2_le_N
    have hinv_le : 1 / (N : ℝ) ≤ 1 / (m : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hm_rpos 2) hm2_le_N_r
    have hM2_lt_m : 4 / ε < (m : ℝ) :=
      lt_of_lt_of_le hM₂ (by exact_mod_cast le_trans hM2 hm_ge_M)
    calc
      1 / (N : ℝ) * ‖∑ k ∈ Finset.Ico (m ^ 2) N, f k‖
        ≤ 1 / (m : ℝ) ^ 2 * (2 * (m : ℝ)) :=
          mul_le_mul hinv_le hsum_Ico (norm_nonneg _) (by positivity)
      _ = 2 / (m : ℝ) := by field_simp [hm_rpos.ne']
      _ < ε / 2 := by
          rw [div_lt_iff₀ hm_rpos]
          have hmul := (div_lt_iff₀ hε).mp hM2_lt_m
          linarith
  rw [hdecomp]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- **Almost-Everywhere Weyl Equidistribution**: for every nonzero frequency `ξ ≠ 0`,
the Weyl averages of `tadicChar p ξ` along `tShift` converge to `0` for `μ`-almost every `x`. -/
theorem tadic_weyl_ae_tendsto_zero
    (μ : MeasureTheory.Measure (ℕ → F)) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawTadicFourierDecay p μ C δ)
    {ξ : ℕ →₀ F} (hξ : ξ ≠ 0) :
    ∀ᵐ x ∂μ,
      Filter.Tendsto
        (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x))
        Filter.atTop (nhds 0) := by
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  have h1r_pos : 0 < 1 - (Fintype.card F : ℝ) ^ (-δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith [hdec.2.1]))
  set K : ℝ := 1 + 2 * C / (1 - (Fintype.card F : ℝ) ^ (-δ))
  have hK_nonneg : 0 ≤ K := by
    have hC := hdec.1
    positivity
  set S : ℕ → (ℕ → F) → ℂ :=
    fun N x => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)
  -- Step 1: For every m : ℕ, Borel-Cantelli along squares gives ‖S (j^2) x‖ < 1 / (m + 1) eventually
  have hae_m : ∀ m : ℕ,
      ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in Filter.atTop, ‖S (j ^ 2) x‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    set E : ℕ → Set (ℕ → F) := fun j => {x : ℕ → F | ε ≤ ‖S (j ^ 2) x‖}
    have hmarkov : ∀ j : ℕ, 1 ≤ j →
        μ.real (E j) ≤ (K / ε ^ 2) * (1 / ((j : ℝ) ^ 2)) := by
      intro j hj
      have hj2_ge1 : 1 ≤ j ^ 2 := one_le_pow₀ hj
      have hmeas_S : Measurable (S (j ^ 2)) :=
        measurable_const.mul
          (Finset.measurable_sum _ fun k _ =>
            (measurable_tadicChar (p := p) ξ).comp (measurable_tShift_iterate k))
      have hbound_S : ∀ x : ℕ → F, ‖S (j ^ 2) x‖ ^ 2 ≤ 1 := by
        intro x
        have hS_le : ‖S (j ^ 2) x‖ ≤ 1 := by
          simp only [S, norm_mul, norm_div, norm_one, Nat.cast_pow, norm_pow, Complex.norm_natCast]
          have hj2_rpos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
          calc
            1 / (j : ℝ) ^ 2 * ‖∑ k ∈ Finset.range (j ^ 2), tadicChar p ξ (tShift^[k] x)‖
              ≤ 1 / (j : ℝ) ^ 2 * ∑ k ∈ Finset.range (j ^ 2), ‖tadicChar p ξ (tShift^[k] x)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = 1 / (j : ℝ) ^ 2 * ∑ _k ∈ Finset.range (j ^ 2), (1 : ℝ) := by
                simp_rw [norm_tadicChar_eq_one (p := p)]
            _ = 1 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]
                field_simp [hj2_rpos.ne']
        nlinarith [norm_nonneg (S (j ^ 2) x)]
      have hint_sq : Integrable (fun x => ‖S (j ^ 2) x‖ ^ 2) μ := by
        refine Integrable.of_bound ((hmeas_S.norm.pow_const 2).aestronglyMeasurable) 1
          (ae_of_all μ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbound_S x
      have hset_eq : E j = {x : ℕ → F | ε ^ 2 ≤ ‖S (j ^ 2) x‖ ^ 2} := by
        ext x
        simp only [E, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact pow_le_pow_left₀ hε_pos.le h 2
        · intro h
          nlinarith [norm_nonneg (S (j ^ 2) x)]
      have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun x => sq_nonneg (‖S (j ^ 2) x‖)) hint_sq (ε ^ 2)
      rw [← hset_eq] at hmk
      have hv := tadic_weyl_l2_variance_bound (p := p) μ hdec hξ hj2_ge1
      have hv' : ∫ x : ℕ → F, ‖S (j ^ 2) x‖ ^ 2 ∂μ ≤ K / ((j : ℝ) ^ 2) := by
        simpa [S, K, Nat.cast_pow] using hv
      have hle : ε ^ 2 * μ.real (E j) ≤ K / ((j : ℝ) ^ 2) := le_trans hmk hv'
      have hε2_pos : 0 < ε ^ 2 := pow_pos hε_pos 2
      calc
        μ.real (E j)
          = (ε ^ 2)⁻¹ * (ε ^ 2 * μ.real (E j)) := by field_simp [hε2_pos.ne']
        _ ≤ (ε ^ 2)⁻¹ * (K / ((j : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε2_pos.le)
        _ = (K / ε ^ 2) * (1 / ((j : ℝ) ^ 2)) := by ring
    have hsumm_pseries : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsumm_dom :
        Summable (fun j : ℕ => (if j = 0 then (1 : ℝ) else 0) +
          (K / ε ^ 2) * (1 / ((j : ℝ) ^ 2))) := by
      refine Summable.add ?_ (hsumm_pseries.mul_left _)
      exact summable_of_ne_finset_zero (s := {0}) fun j hj => by
        simp only [Finset.mem_singleton] at hj
        simp [hj]
    have hsumm_real : Summable (fun j : ℕ => μ.real (E j)) := by
      refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.measureReal_nonneg) (fun j => ?_)
        hsumm_dom
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hle1 : μ.real (E 0) ≤ 1 := by
          calc
            μ.real (E 0) ≤ μ.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _)
            _ = 1 := MeasureTheory.probReal_univ
        have hnonneg2 : 0 ≤ (K / ε ^ 2) * (1 / ((0 : ℝ) ^ 2)) := by positivity
        simp only [ite_true, Nat.cast_zero]
        linarith
      · simp only [Nat.ne_of_gt hj, ite_false, zero_add]
        exact hmarkov j hj
    have htsum_ne_top : (∑' j : ℕ, μ (E j)) ≠ ∞ := by
      have hconv : (fun j : ℕ => μ (E j)) = fun j : ℕ => ENNReal.ofReal (μ.real (E j)) := by
        funext j
        exact (MeasureTheory.ofReal_measureReal (μ := μ) (s := E j)).symm
      rw [hconv]
      exact hsumm_real.tsum_ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with x hx
    filter_upwards [hx] with j hj
    exact not_le.mp hj
  -- Step 2: Intersect over all m : ℕ and bridge from squares to all N
  have hae_all :
      ∀ᵐ x ∂μ, ∀ m : ℕ, ∀ᶠ j : ℕ in Filter.atTop, ‖S (j ^ 2) x‖ < 1 / ((m : ℝ) + 1) :=
    MeasureTheory.ae_all_iff.mpr hae_m
  filter_upwards [hae_all] with x hx
  have hsq : Filter.Tendsto (fun j : ℕ => S (j ^ 2) x) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hx m)
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_zero_right]
    exact lt_trans (hJ j hj) hm
  exact cesaro_tendsto_zero_of_sq_tendsto_zero
    (fun k => le_of_eq (norm_tadicChar_eq_one (p := p) ξ (tShift^[k] x))) hsq

/-- **Corollary 1.12 (End-to-End Machine-Verified $t$-Adic Normality on $\mathbb{F}_q[[t]]$)**:
Every probability measure `μ` on `ℕ → F` with power-law $t$-adic Fourier decay gives full
measure to $t$-adic normal sequences across all cylinder lengths `n : ℕ` and all digit blocks
`a : Fin n → F`. -/
theorem tadic_normal_all_cylinders_ae
    (μ : MeasureTheory.Measure (ℕ → F)) [MeasureTheory.IsProbabilityMeasure μ]
    {C δ : ℝ} (hdec : HasPowerLawTadicFourierDecay p μ C δ) :
    ∀ᵐ x ∂μ, ∀ (n : ℕ) (a : Fin n → F),
      Filter.Tendsto
        (fun N : ℕ =>
          ((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card / (N : ℝ))
        Filter.atTop (nhds (((Fintype.card F : ℝ) ^ n)⁻¹)) := by
  rw [MeasureTheory.ae_all_iff]
  intro n
  rw [MeasureTheory.ae_all_iff]
  intro a
  -- Intersect the Weyl convergence a.e. sets over all nonzero frequencies in freqBox n
  have hae_box :
      ∀ᵐ x ∂μ, ∀ ξ : {ξ : ℕ →₀ F // ξ ∈ (freqBox (F := F) n).erase 0},
        Filter.Tendsto
          (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ.1 (tShift^[k] x))
          Filter.atTop (nhds 0) := by
    rw [MeasureTheory.ae_all_iff]
    intro ξ
    exact tadic_weyl_ae_tendsto_zero (p := p) μ hdec (Finset.ne_of_mem_erase ξ.2)
  filter_upwards [hae_box] with x hx
  -- Show the complex frequency-expanded average converges to ((card F : ℂ) ^ n)⁻¹
  have hsum_zero :
      Filter.Tendsto
        (fun N : ℕ =>
          ∑ ξ ∈ (freqBox (F := F) n).erase 0,
            star (tadicChar p ξ (extend a)) *
              ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)))
        Filter.atTop (nhds (0 : ℂ)) := by
    have hgen : ∀ s : Finset (ℕ →₀ F),
        (∀ ξ ∈ s, Filter.Tendsto
          (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x))
          Filter.atTop (nhds 0)) →
        Filter.Tendsto
          (fun N : ℕ => ∑ ξ ∈ s,
            star (tadicChar p ξ (extend a)) *
              ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)))
          Filter.atTop (nhds (0 : ℂ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _
        simp
      | cons ξ₀ s _ ih =>
        intro hs
        simp_rw [Finset.sum_cons]
        have h1 := (hs ξ₀ (Finset.mem_cons_self _ _)).const_mul (star (tadicChar p ξ₀ (extend a)))
        have h2 := ih fun ξ hξ => hs ξ (Finset.mem_cons_of_mem hξ)
        simpa using h1.add h2
    exact hgen _ fun ξ hξ => hx ⟨ξ, hξ⟩
  have hcomplex_tend :
      Filter.Tendsto
        (fun N : ℕ =>
          ((Fintype.card F : ℂ) ^ n)⁻¹ *
            (1 + ∑ ξ ∈ (freqBox (F := F) n).erase 0,
              star (tadicChar p ξ (extend a)) *
                ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x))))
        Filter.atTop (nhds (((Fintype.card F : ℂ) ^ n)⁻¹)) := by
    have h1 := (hsum_zero.const_add (1 : ℂ)).const_mul (((Fintype.card F : ℂ) ^ n)⁻¹)
    simpa using h1
  have hre_tend :
      Filter.Tendsto
        (fun N : ℕ =>
          (((Fintype.card F : ℂ) ^ n)⁻¹ *
            (1 + ∑ ξ ∈ (freqBox (F := F) n).erase 0,
              star (tadicChar p ξ (extend a)) *
                ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x)))).re)
        Filter.atTop (nhds (((Fintype.card F : ℝ) ^ n)⁻¹)) := by
    have hre := (Complex.continuous_re.continuousAt.tendsto).comp hcomplex_tend
    have htarget : ((((Fintype.card F : ℂ) ^ n)⁻¹)).re = ((Fintype.card F : ℝ) ^ n)⁻¹ := by
      have hcast : (((Fintype.card F : ℂ) ^ n)⁻¹) = ((((Fintype.card F : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    simpa [Function.comp_def, htarget] using hre
  refine hre_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_cne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_eq :
      ((((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card : ℂ) /
          (N : ℂ)) =
        ((Fintype.card F : ℂ) ^ n)⁻¹ *
          (1 + ∑ ξ ∈ (freqBox (F := F) n).erase 0,
            star (tadicChar p ξ (extend a)) *
              ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, tadicChar p ξ (tShift^[k] x))) := by
    have hind :
        (((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card : ℂ) =
          ∑ k ∈ Finset.range N,
            (tadicCylinder n a).indicator (fun _ => (1 : ℂ)) (tShift^[k] x) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hmem : tShift^[k] x ∈ tadicCylinder n a
      · simp [hmem]
      · simp [hmem]
    rw [hind, div_eq_mul_inv, mul_comm, ← one_div]
    simp_rw [cylinder_fourier_expansion (p := p) n a]
    rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit_zero := Finset.add_sum_erase (freqBox (F := F) n)
      (fun ξ => ∑ k ∈ Finset.range N,
        (1 / (N : ℂ)) * (star (tadicChar p ξ (extend a)) * tadicChar p ξ (tShift^[k] x)))
      (zero_mem_freqBox n)
    rw [← hsplit_zero]
    congr 1
    · simp only [tadicChar_zero_left, star_one, mul_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp [hN_cne]
    · refine Finset.sum_congr rfl fun ξ _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hcast_lhs :
      ((((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card : ℂ) /
          (N : ℂ)).re =
        ((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card / (N : ℝ) := by
    have hrew :
        ((((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card : ℂ) /
            (N : ℂ)) =
          ((((((Finset.range N).filter (fun k => tShift^[k] x ∈ tadicCylinder n a)).card : ℝ) /
              (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hrew, Complex.ofReal_re]
  rw [← hcard_eq, hcast_lhs]

end VarianceAndNormality

end CharpSumProduct.TadicNormalityAE
