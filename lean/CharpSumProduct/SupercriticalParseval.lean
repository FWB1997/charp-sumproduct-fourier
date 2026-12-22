import CharpSumProduct.TruncPolyRing
import CharpSumProduct.FiniteRingHarmonic

/-!
# Elementary Supercritical Parseval `L²`-Flattening & Twisted Subring Sharpness Family

This module proves unconditionally (with ZERO external axioms):

1. **Ring Equivalence Bridge (`truncPolyEquiv`) & Canonical Residue Character**:
   * `truncPolyEquiv`: explicit coordinate-preserving ring isomorphism
     `CharpSumProduct.TruncPoly F m ≃+* CharpSumProduct.FiniteRingHarmonic.TruncPoly F m`.
   * `residueChar`, `residueChar_apply_exp`, `residueChar_nondegenerate`, and
     `parseval_truncPoly_ring`.

2. **Exact Quotient-Projection Fourier Identity**:
   * `mulShift`: shift-by-`t^r` embedding `TruncPoly F k → TruncPoly F m` (`r + k = m`).
   * `truncRingHom`, `truncUnitHom`, `pushProj`, `pushProjUnit`.
   * `ringDFT_mulShift_eq_pushProj`: exact identity
     `ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (mulShift r hrk ζ) =`
     `ringDFT (residueChar F k hk) (fun y => (pushProj hkm ν y : ℂ)) ζ`.

3. **Theorem 1.1: Elementary Supercritical Parseval Flattening**:
   * `supercritical_high_freq_energy_bound`: pointwise bound on
     `∑ b, σ b * ‖ν̂(b · ξ)‖²` for medium/high frequencies `ξ`.
   * `parseval_asymmetric_l2_flattening_supercritical`: unconditional 5-line Parseval
     asymmetric `L²`-flattening theorem in the supercritical regime `κ_ν + κ_σ > 1`.
   * `asymStep_l2_flattening_supercritical`: matching unconditional flattening bound
     for the symmetricized step `asymStep σ ν = (σ · ν) ⊞ -(σ · ν)`.

4. **Proposition 1.2: General Twisted Subring Sharpness Family `R^{(d, e, γ)}`**:
   * `twistedSubring`, `one_mem_twistedSubring`, `mul_mem_twistedSubring`.
   * `twistedSharpModule`, `twistedSharpModule_mul_invariant`,
     `twistedSharpModule_unit_mul_eq`.
   * `exists_hyperplane_submodule`, `twistedSubring_finrank`,
     `twistedSharpModule_finrank`, `twistedSubring_add_twistedSharpModule_finrank`,
     and `twistedSharpModule_uniform_zero_flattening`.
-/

open scoped BigOperators
open Finset

namespace CharpSumProduct

open FiniteRingHarmonic (IsNondegenerateChar ringDFT addConv negMeasure unitMulPush
  unitMulConv asymStep l2NormSq parseval_finite_ring dft_addConv dft_mulPush dft_unitMulConv
  isNondegenerateChar_of_kernel isNondegenerateChar_iff_kernel star_addChar_eq_neg
  l2NormSq_nonneg)

/-! ## Section 1: Ring Equivalence Bridge and Canonical Residue Character -/

section RingEquivBridge

/-- Explicit coordinate-preserving ring equivalence between `CharpSumProduct.TruncPoly F m`
and `CharpSumProduct.FiniteRingHarmonic.TruncPoly F m`. -/
noncomputable def truncPolyEquiv (F : Type*) [CommRing F] (m : ℕ) :
    TruncPoly F m ≃+* FiniteRingHarmonic.TruncPoly F m where
  toFun a := ⟨a.coeff⟩
  invFun a := ⟨a.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    ext k
    change (a * b).coeff k = ((⟨a.coeff⟩ : FiniteRingHarmonic.TruncPoly F m) * ⟨b.coeff⟩).coeff k
    rw [TruncPoly.mul_coeff, FiniteRingHarmonic.TruncPoly.truncPoly_mul_coeff]
    have hprod :
        (∑ i : Fin m, ∑ j : Fin m,
            if i.1 + j.1 = k.1 then a.coeff i * b.coeff j else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1.1 + p.2.1 = k.1),
            a.coeff p.1 * b.coeff p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hprod]
    refine Finset.sum_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · intro x hx
      have hxsum : x.1 + x.2 = k.1 := Finset.mem_antidiagonal.mp hx
      have h1 : x.1 < m := lt_of_le_of_lt (by omega) k.2
      have h2 : x.2 < m := lt_of_le_of_lt (by omega) k.2
      refine ⟨(⟨x.1, h1⟩, ⟨x.2, h2⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxsum⟩
    · intro p _
      simp [p.1.2, p.2.2]

@[simp] lemma truncPolyEquiv_coeff {F : Type*} [CommRing F] {m : ℕ}
    (a : TruncPoly F m) (k : Fin m) :
    (truncPolyEquiv F m a).coeff k = a.coeff k := rfl

@[simp] lemma truncPolyEquiv_symm_coeff {F : Type*} [CommRing F] {m : ℕ}
    (a : FiniteRingHarmonic.TruncPoly F m) (k : Fin m) :
    ((truncPolyEquiv F m).symm a).coeff k = a.coeff k := rfl

/-- Canonical residue additive character on `CharpSumProduct.TruncPoly F m`, transferred
from `FiniteRingHarmonic.TruncPoly.truncPolyResidueChar` along `truncPolyEquiv`. -/
noncomputable def residueChar
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) :
    AddChar (TruncPoly F m) ℂ :=
  (FiniteRingHarmonic.TruncPoly.truncPolyResidueChar F m hm).compAddMonoidHom
    (truncPolyEquiv F m).toAddMonoidHom

lemma residueChar_apply
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) (a : TruncPoly F m) :
    residueChar F m hm a =
      (ZMod.stdAddChar (N := p)) (Algebra.trace (ZMod p) F (a.coeff ⟨m - 1, by omega⟩)) := rfl

/-- Explicit complex-exponential formula for `residueChar`. -/
theorem residueChar_apply_exp
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) (a : TruncPoly F m) :
    residueChar F m hm a =
      Complex.exp (2 * Real.pi * Complex.I *
        ((Algebra.trace (ZMod p) F (a.coeff ⟨m - 1, by omega⟩)).val : ℂ) / (p : ℂ)) :=
  FiniteRingHarmonic.TruncPoly.truncPolyResidueChar_apply_exp F m hm (truncPolyEquiv F m a)

/-- Non-degeneracy of the canonical residue character on `CharpSumProduct.TruncPoly F m`. -/
theorem residueChar_nondegenerate
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) :
    IsNondegenerateChar (residueChar F m hm) := by
  have hnd := FiniteRingHarmonic.TruncPoly.truncPoly_residueChar_nondegenerate F m hm
  have hker := (isNondegenerateChar_iff_kernel.mp hnd).2
  apply isNondegenerateChar_of_kernel
  · intro x
    exact hnd.1 (truncPolyEquiv F m x)
  · intro x hx
    have h0 : truncPolyEquiv F m x = 0 := by
      apply hker
      intro y
      have hy := hx ((truncPolyEquiv F m).symm y)
      simpa [residueChar, map_mul] using hy
    exact (truncPolyEquiv F m).injective (by simpa using h0)

/-- Parseval's identity on `CharpSumProduct.TruncPoly F m` for `residueChar`. -/
theorem parseval_truncPoly_ring
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) (hm : 0 < m) (f : TruncPoly F m → ℂ) :
    ∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) f ξ‖ ^ 2 =
      ((Fintype.card F ^ m : ℕ) : ℝ) * ∑ x : TruncPoly F m, ‖f x‖ ^ 2 := by
  have h := parseval_finite_ring (residueChar_nondegenerate F m hm) f
  rwa [TruncPoly.card_truncPoly] at h

end RingEquivBridge

/-! ## Section 2: Shift Embedding, Pushforwards, and Exact Quotient DFT Identity -/

section QuotientProjectionDFT

/-- Shift-by-`t^r` embedding `TruncPoly F k → TruncPoly F m` for `r + k = m`,
placing `a.coeff j` at index `r + j` and `0` below `r`. -/
def mulShift {F : Type*} [Zero F] {m k : ℕ} (r : ℕ) (hrk : r + k = m)
    (a : TruncPoly F k) : TruncPoly F m :=
  ⟨fun i => if h : r ≤ i.1 then a.coeff ⟨i.1 - r, by omega⟩ else 0⟩

@[simp] lemma mulShift_coeff_of_lt {F : Type*} [Zero F] {m k : ℕ} {r : ℕ}
    (hrk : r + k = m) (a : TruncPoly F k) {i : Fin m} (hi : i.1 < r) :
    (mulShift r hrk a).coeff i = 0 := by
  simp [mulShift, not_le.mpr hi]

@[simp] lemma mulShift_coeff_of_le {F : Type*} [Zero F] {m k : ℕ} {r : ℕ}
    (hrk : r + k = m) (a : TruncPoly F k) {i : Fin m} (hi : r ≤ i.1) :
    (mulShift r hrk a).coeff i = a.coeff ⟨i.1 - r, by omega⟩ := by
  simp [mulShift, hi]

@[simp] lemma mulShift_coeff_add {F : Type*} [Zero F] {m k : ℕ} {r : ℕ}
    (hrk : r + k = m) (a : TruncPoly F k) (j : Fin k) :
    (mulShift r hrk a).coeff ⟨r + j.1, by omega⟩ = a.coeff j := by
  have hle : r ≤ r + j.1 := Nat.le_add_right r j.1
  simp only [mulShift, hle, ↓reduceDIte]
  congr 1
  ext
  simp

/-- Truncation ring homomorphism `TruncPoly F m →+* TruncPoly F k` for `k ≤ m`. -/
def truncRingHom {F : Type*} [CommRing F] {m k : ℕ} (hk : k ≤ m) :
    TruncPoly F m →+* TruncPoly F k where
  toFun := truncMap hk
  map_one' := by
    ext j
    simp [truncMap]
  map_mul' a b := projTrunc_mul (K := F) hk a b
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma truncRingHom_apply {F : Type*} [CommRing F] {m k : ℕ}
    (hk : k ≤ m) (x : TruncPoly F m) :
    truncRingHom hk x = truncMap hk x := rfl

/-- Induced truncation group homomorphism on unit groups `(TruncPoly F m)ˣ →* (TruncPoly F k)ˣ`. -/
def truncUnitHom {F : Type*} [CommRing F] {m k : ℕ} (hk : k ≤ m) :
    (TruncPoly F m)ˣ →* (TruncPoly F k)ˣ :=
  Units.map (truncRingHom hk).toMonoidHom

@[simp] lemma truncUnitHom_val {F : Type*} [CommRing F] {m k : ℕ}
    (hk : k ≤ m) (b : (TruncPoly F m)ˣ) :
    (truncUnitHom hk b).val = truncMap hk b.val := rfl

/-- Pushforward of a real-valued function `ν : TruncPoly F m → ℝ` along truncation
`truncMap hk` (equivalently `projTrunc hk`) to `TruncPoly F k`. -/
def pushProj {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (ν : TruncPoly F m → ℝ) (y : TruncPoly F k) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = y), ν x

/-- Pushforward of a unit-group measure `σ : (TruncPoly F m)ˣ → ℝ` along `truncUnitHom hk`. -/
def pushProjUnit {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (σ : (TruncPoly F m)ˣ → ℝ) (y : (TruncPoly F k)ˣ) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hk b = y), σ b

lemma pushProj_nonneg {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) {ν : TruncPoly F m → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (y : TruncPoly F k) :
    0 ≤ pushProj hk ν y :=
  Finset.sum_nonneg fun x _ => hν0 x

lemma sum_pushProj {F : Type*} [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (ν : TruncPoly F m → ℝ) :
    ∑ y : TruncPoly F k, pushProj hk ν y = ∑ x : TruncPoly F m, ν x := by
  unfold pushProj
  exact Finset.sum_fiberwise Finset.univ (truncMap hk) ν

lemma pushProjUnit_nonneg {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) {σ : (TruncPoly F m)ˣ → ℝ} (hσ0 : ∀ b, 0 ≤ σ b) (y : (TruncPoly F k)ˣ) :
    0 ≤ pushProjUnit hk σ y :=
  Finset.sum_nonneg fun b _ => hσ0 b

lemma sum_pushProjUnit {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) (σ : (TruncPoly F m)ˣ → ℝ) :
    ∑ y : (TruncPoly F k)ˣ, pushProjUnit hk σ y = ∑ b : (TruncPoly F m)ˣ, σ b := by
  unfold pushProjUnit
  exact Finset.sum_fiberwise Finset.univ (truncUnitHom hk) σ

/-- Multiplying `mulShift r hrk a` by `b : TruncPoly F m` shifts the product `truncMap b * a`. -/
lemma mul_mulShift {F : Type*} [CommRing F] {m r k : ℕ}
    (hrk : r + k = m) (hkm : k ≤ m) (b : TruncPoly F m) (a : TruncPoly F k) :
    b * mulShift r hrk a = mulShift r hrk (truncMap hkm b * a) := by
  ext l
  by_cases hl : r ≤ l.1
  · rw [mulShift_coeff_of_le hrk _ hl, TruncPoly.mul_coeff, TruncPoly.mul_coeff]
    have hshift :
        (∑ i : Fin m, ∑ j : Fin m,
            if i.1 + j.1 = l.1 then b.coeff i * (mulShift r hrk a).coeff j else 0) =
          ∑ i : Fin m, ∑ j : Fin k,
            if i.1 + (r + j.1) = l.1 then b.coeff i * a.coeff j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt :
          (∑ j : Fin m, if i.1 + j.1 = l.1 then b.coeff i * (mulShift r hrk a).coeff j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => r ≤ j.1),
              if i.1 + j.1 = l.1 then b.coeff i * (mulShift r hrk a).coeff j else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : r ≤ j.1
        · simp [hj]
        · simp [hj, mulShift_coeff_of_lt hrk a (not_le.mp hj)]
      rw [hfilt]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - r, by
        have := (Finset.mem_filter.mp hj).2
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.1 - r = j₂.1 - r := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨r + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r j.1⟩, ?_⟩
        ext
        simp
      · intro j hj
        have hjr : r ≤ j.1 := (Finset.mem_filter.mp hj).2
        rw [mulShift_coeff_of_le hrk a hjr]
        have hadd : r + (j.1 - r) = j.1 := by omega
        simp only [hadd]
    rw [hshift]
    have hfiltI :
        (∑ i : Fin m, ∑ j : Fin k,
            if i.1 + (r + j.1) = l.1 then b.coeff i * a.coeff j else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k),
            ∑ j : Fin k,
              if i.1 + (r + j.1) = l.1 then b.coeff i * a.coeff j else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < k
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.1 + (r + j.1) ≠ l.1 := by omega
        simp [hne]
    rw [hfiltI]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i _
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 hkm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
    · intro i hi
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : i.1 + (r + j.1) = l.1 ↔ i.1 + j.1 = l.1 - r := by omega
      simp only [hiff, truncMap_coeff]
  · have hlt : l.1 < r := not_le.mp hl
    rw [mulShift_coeff_of_lt hrk _ hlt, TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · have hjlt : j.1 < r := by omega
      rw [mulShift_coeff_of_lt hrk a hjlt, mul_zero]
    · rfl

/-- Exact top-coefficient identity for pairing a shifted frequency `mulShift r hrk ζ` with `x`. -/
lemma mulShift_mul_topCoeff {F : Type*} [CommRing F] {m r k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hrk : r + k = m) (hkm : k ≤ m)
    (ζ : TruncPoly F k) (x : TruncPoly F m) :
    (mulShift r hrk ζ * x).coeff ⟨m - 1, by omega⟩ =
      (ζ * truncMap hkm x).coeff ⟨k - 1, by omega⟩ := by
  rw [mul_comm (mulShift r hrk ζ) x, mul_mulShift hrk hkm x ζ, mul_comm (truncMap hkm x) ζ]
  have hle : r ≤ m - 1 := by omega
  rw [mulShift_coeff_of_le hrk _ hle]
  congr 1
  ext
  dsimp
  omega

/-- **Exact Quotient-Projection Fourier Identity**: evaluating `ringDFT` of `ν` at a
shifted frequency `mulShift r hrk ζ` equals the `TruncPoly F k` DFT of the pushforward
`pushProj hkm ν` at `ζ`. -/
theorem ringDFT_mulShift_eq_pushProj
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m r k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hrk : r + k = m) (hkm : k ≤ m)
    (ν : TruncPoly F m → ℝ) (ζ : TruncPoly F k) :
    ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (mulShift r hrk ζ) =
      ringDFT (residueChar F k hk) (fun y => (pushProj hkm ν y : ℂ)) ζ := by
  unfold ringDFT
  have hchar (x : TruncPoly F m) :
      residueChar F m hm (mulShift r hrk ζ * x) =
        residueChar F k hk (ζ * truncMap hkm x) := by
    rw [residueChar_apply, residueChar_apply, mulShift_mul_topCoeff hm hk hrk hkm ζ x]
  simp_rw [hchar]
  rw [← Finset.sum_fiberwise Finset.univ (truncMap hkm)
    (fun x => (ν x : ℂ) * residueChar F k hk (ζ * truncMap hkm x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hfib :
      (∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => truncMap hkm x = y),
          (ν x : ℂ) * residueChar F k hk (ζ * truncMap hkm x)) =
        ∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => truncMap hkm x = y),
          (ν x : ℂ) * residueChar F k hk (ζ * y) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hfib, ← Finset.sum_mul, pushProj, Complex.ofReal_sum]

end QuotientProjectionDFT

/-! ## Section 3: Theorem 1.1 — Elementary Supercritical Parseval Flattening -/

section SupercriticalParseval

/-- Every element of `TruncPoly F k` (`F` finite field, `0 < k`) with nonzero constant term
is a unit. -/
lemma isUnit_of_coeff_zero_ne_zero {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 0 < k) {u : TruncPoly F k} (hu0 : u.coeff ⟨0, hk⟩ ≠ 0) :
    IsUnit u := by
  have hinj : Function.Injective (fun x : TruncPoly F k => u * x) :=
    TruncPoly.mulLeft_injective_of_coeff_zero_ne_zero hk hu0
  have hsurj : Function.Surjective (fun x : TruncPoly F k => u * x) :=
    Finite.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj 1
  dsimp only at hv
  exact ⟨⟨u, v, hv, by rw [mul_comm, hv]⟩, rfl⟩

/-- Any element `ξ : TruncPoly F m` not vanishing on all coordinates `< r₀` (`r₀ ≤ m`)
factors as `ξ = mulShift r hrk u.val` for some `r < r₀`, `k = m - r`, and unit
`u : (TruncPoly F k)ˣ`. -/
lemma exists_mulShift_unit_decomp {F : Type*} [Field F] [Fintype F] {m r₀ : ℕ}
    (hr₀ : r₀ ≤ m) {ξ : TruncPoly F m}
    (hξ : ¬ ∀ i : Fin m, i.1 < r₀ → ξ.coeff i = 0) :
    ∃ (r k : ℕ) (hrk : r + k = m) (u : (TruncPoly F k)ˣ),
      0 < k ∧ r < r₀ ∧ mulShift r hrk u.val = ξ := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < r₀, ξ.coeff ⟨n, lt_of_lt_of_le hn hr₀⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hξ
    intro i hi
    exact hall i.1 hi
  let r : ℕ := Nat.find hex
  have hr_spec : ∃ hn : r < r₀, ξ.coeff ⟨r, lt_of_lt_of_le hn hr₀⟩ ≠ 0 := Nat.find_spec hex
  rcases hr_spec with ⟨hr_lt, hcoeff_ne⟩
  have hr_min : ∀ i : Fin m, i.1 < r → ξ.coeff i = 0 := by
    intro i hi
    have hnot := Nat.find_min hex hi
    push Not at hnot
    exact hnot (lt_trans hi hr_lt)
  let k : ℕ := m - r
  have hk : 0 < k := by omega
  have hrk : r + k = m := by omega
  let u₀ : TruncPoly F k := ⟨fun j => ξ.coeff ⟨r + j.1, by omega⟩⟩
  have hu₀_ne : u₀.coeff ⟨0, hk⟩ ≠ 0 := by
    simpa [u₀] using hcoeff_ne
  obtain ⟨u, hu⟩ := isUnit_of_coeff_zero_ne_zero hk hu₀_ne
  refine ⟨r, k, hrk, u, hk, hr_lt, ?_⟩
  ext i
  by_cases hi : r ≤ i.1
  · rw [mulShift_coeff_of_le hrk _ hi, hu]
    dsimp [u₀]
    congr 1
    ext
    dsimp
    omega
  · rw [mulShift_coeff_of_lt hrk _ (not_le.mp hi)]
    exact (hr_min i (not_le.mp hi)).symm

/-- `ℓ²` bound for a nonnegative sub-probability pushforward with uniform `ℓ^∞` bound. -/
private lemma l2NormSq_pushProj_le {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {m k : ℕ}
    (hk : k ≤ m) {ν : TruncPoly F m → ℝ} {M : ℝ}
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : TruncPoly F m, ν x ≤ 1)
    (hM : ∀ y : TruncPoly F k, pushProj hk ν y ≤ M) :
    l2NormSq (pushProj hk ν) ≤ M := by
  have hM0 : 0 ≤ M := le_trans (pushProj_nonneg hk hν0 0) (hM 0)
  calc
    l2NormSq (pushProj hk ν)
        = ∑ y : TruncPoly F k, pushProj hk ν y * pushProj hk ν y := by
          unfold l2NormSq
          refine Finset.sum_congr rfl fun y _ => sq _
    _ ≤ ∑ y : TruncPoly F k, M * pushProj hk ν y :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hM y) (pushProj_nonneg hk hν0 y)
    _ = M * ∑ y : TruncPoly F k, pushProj hk ν y := (Finset.mul_sum _ _ _).symm
    _ = M * ∑ x : TruncPoly F m, ν x := by rw [sum_pushProj]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hν1 hM0
    _ = M := mul_one M

/-- Trivial `L¹` upper bound `‖ν̂(ξ)‖ ≤ 1` for any nonnegative sub-probability measure `ν`. -/
private lemma norm_ringDFT_le_one {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hnorm : ∀ x : R, ‖ψ x‖ = 1)
    {ν : R → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : R, ν x ≤ 1) (ξ : R) :
    ‖ringDFT ψ (fun x => (ν x : ℂ)) ξ‖ ≤ 1 := by
  unfold ringDFT
  calc
    ‖∑ x : R, (ν x : ℂ) * ψ (ξ * x)‖
        ≤ ∑ x : R, ‖(ν x : ℂ) * ψ (ξ * x)‖ := norm_sum_le _ _
    _ = ∑ x : R, ν x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν0 x), hnorm, mul_one]
    _ ≤ 1 := hν1

/-- Exact cardinality of the low-frequency ideal `{ξ | ∀ i < m - k_low, ξ.coeff i = 0}` is
`|F| ^ k_low` whenever `k_low ≤ m`. -/
private lemma card_lowFreq_filter (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    {m k_low : ℕ} (hk_low : k_low ≤ m) :
    (Finset.univ.filter
        (fun ξ : TruncPoly F m => ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0)).card =
      Fintype.card F ^ k_low := by
  let e : {ξ : TruncPoly F m // ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0} ≃
      (Fin k_low → F) :=
    { toFun := fun ξ j => ξ.1.coeff ⟨(m - k_low) + j.1, by omega⟩
      invFun := fun f =>
        ⟨⟨fun i => if h : m - k_low ≤ i.1 then f ⟨i.1 - (m - k_low), by omega⟩ else 0⟩,
          fun i hi => by simp [not_le.mpr hi]⟩
      left_inv := fun ⟨ξ, hξ⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : m - k_low ≤ i.1
        · simp only [hi, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
        · simp only [hi, ↓reduceDIte]
          exact (hξ i (not_le.mp hi)).symm
      right_inv := fun f => by
        funext j
        have hle : m - k_low ≤ (m - k_low) + j.1 := Nat.le_add_right _ _
        simp only [hle, ↓reduceDIte]
        congr 1
        ext
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

/-- Pointwise supercritical high-frequency energy bound: for any frequency `ξ = mulShift r hrk u`
with `u` a unit in `TruncPoly F k`, `1 ≤ k ≤ m`, and `(η / 2) * m ≤ k`,
`∑ b, σ b * ‖ν̂(b · ξ)‖² ≤ q ^ (-((κ_ν + κ_σ - 1) * η / 2) * m + 2 * ε * m)`. -/
theorem supercritical_high_freq_energy_bound
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m r k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hrk : r + k = m) (hkm : k ≤ m)
    (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ)
    (η κ_ν κ_σ ε : ℝ)
    (hΔ : 0 < κ_ν + κ_σ - 1)
    (hk_cut : (η / 2) * (m : ℝ) ≤ (k : ℝ))
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : TruncPoly F m, ν x ≤ 1)
    (hν_frost : ∀ y : TruncPoly F k,
      pushProj hkm ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ)))
    (hσ_frost : ∀ y : (TruncPoly F k)ˣ,
      pushProjUnit hkm σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)))
    (u : (TruncPoly F k)ˣ) :
    ∑ b : (TruncPoly F m)ˣ,
        σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * mulShift r hrk u.val)‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    show (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  let νk : TruncPoly F k → ℝ := pushProj hkm ν
  let ψk := residueChar F k hk
  have hdft_eq (b : (TruncPoly F m)ˣ) :
      ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * mulShift r hrk u.val) =
        ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm b * u).val) := by
    rw [mul_mulShift hrk hkm b.val u.val]
    exact ringDFT_mulShift_eq_pushProj F hm hk hrk hkm ν ((truncUnitHom hkm b * u).val)
  have hgroup :
      (∑ b : (TruncPoly F m)ˣ,
          σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ))
            (b.val * mulShift r hrk u.val)‖ ^ 2) =
        ∑ w : (TruncPoly F k)ˣ,
          pushProjUnit hkm σ w * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := by
    simp_rw [hdft_eq]
    rw [← Finset.sum_fiberwise Finset.univ (truncUnitHom hkm)
      (fun b => σ b * ‖ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm b * u).val)‖ ^ 2)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfib :
        (∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hkm b = w),
            σ b * ‖ringDFT ψk (fun y => (νk y : ℂ)) ((truncUnitHom hkm b * u).val)‖ ^ 2) =
          ∑ b ∈ Finset.univ.filter (fun b : (TruncPoly F m)ˣ => truncUnitHom hkm b = w),
            σ b * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2]
    rw [hfib, ← Finset.sum_mul, pushProjUnit]
  have hsum_units :
      (∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2) ≤
        ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 := by
    have hshift :
        (∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2) =
          ∑ z : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) z.val‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ => rfl
    rw [hshift]
    let emb : (TruncPoly F k)ˣ ↪ TruncPoly F k := ⟨Units.val, fun _ _ h => Units.ext h⟩
    calc
      ∑ z : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) z.val‖ ^ 2
          = ∑ ζ ∈ Finset.univ.map emb, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            (Finset.sum_map Finset.univ emb
              (fun ζ => ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2)).symm
      _ ≤ ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
  have hpars :
      ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 =
        q ^ (k : ℝ) * l2NormSq νk := by
    have hp := parseval_truncPoly_ring F k hk (fun y => (νk y : ℂ))
    have hnorm : ∑ y : TruncPoly F k, ‖(νk y : ℂ)‖ ^ 2 = l2NormSq νk := by
      unfold l2NormSq
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Nat.cast_pow, ← Real.rpow_natCast] at hp
    exact hp
  have hl2k : l2NormSq νk ≤ q ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ)) :=
    l2NormSq_pushProj_le hkm hν0 hν1 hν_frost
  have hexp_le :
      -κ_σ * (k : ℝ) + ε * (m : ℝ) + (k : ℝ) + (-κ_ν * (k : ℝ) + ε * (m : ℝ)) ≤
        -((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ) := by
    have hmul : (κ_ν + κ_σ - 1) * ((η / 2) * (m : ℝ)) ≤ (κ_ν + κ_σ - 1) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_cut hΔ.le
    linarith
  calc
    ∑ b : (TruncPoly F m)ˣ,
        σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ))
          (b.val * mulShift r hrk u.val)‖ ^ 2
        = ∑ w : (TruncPoly F k)ˣ,
            pushProjUnit hkm σ w * ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 := hgroup
    _ ≤ ∑ w : (TruncPoly F k)ˣ,
            q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) *
              ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_right (hσ_frost w) (sq_nonneg _)
    _ = q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) *
          ∑ w : (TruncPoly F k)ˣ, ‖ringDFT ψk (fun y => (νk y : ℂ)) (w * u).val‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) *
          ∑ ζ : TruncPoly F k, ‖ringDFT ψk (fun y => (νk y : ℂ)) ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_units (Real.rpow_nonneg hq_pos.le _)
    _ = q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) * (q ^ (k : ℝ) * l2NormSq νk) := by rw [hpars]
    _ ≤ q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) *
          (q ^ (k : ℝ) * q ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hl2k (Real.rpow_nonneg hq_pos.le _))
            (Real.rpow_nonneg hq_pos.le _)
    _ = q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ) + (k : ℝ) + (-κ_ν * (k : ℝ) + ε * (m : ℝ))) := by
          rw [← mul_assoc, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    _ ≤ q ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp_le

/-- Abstract Parseval identity for real-valued functions on any finite commutative ring. -/
private lemma parseval_finite_ring_real {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (f : R → ℝ) :
    ∑ ξ : R, ‖ringDFT ψ (fun x => (f x : ℂ)) ξ‖ ^ 2 = (Fintype.card R : ℝ) * l2NormSq f := by
  have hp := parseval_finite_ring hψ (fun x => (f x : ℂ))
  have hnorm : ∑ x : R, ‖(f x : ℂ)‖ ^ 2 = l2NormSq f := by
    unfold l2NormSq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hnorm] at hp

/-- Abstract Parseval identity for the average `∑ b, σ b * l2NormSq (addConv ν (unitMulPush b ν))`. -/
private lemma parseval_avg_addConv_unitMulPush {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ) (ν : R → ℝ) (σ : Rˣ → ℝ) :
    (Fintype.card R : ℝ) *
        (∑ b : Rˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν))) =
      ∑ ξ : R,
        ‖ringDFT ψ (fun x => (ν x : ℂ)) ξ‖ ^ 2 *
          (∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2) := by
  have hb_eq (b : Rˣ) :
      (Fintype.card R : ℝ) * l2NormSq (addConv ν (unitMulPush b ν)) =
        ∑ ξ : R,
          ‖ringDFT ψ (fun x => (ν x : ℂ)) ξ‖ ^ 2 *
            ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 := by
    rw [← parseval_finite_ring_real hψ]
    have hfun :
        (fun x => ((addConv ν (unitMulPush b ν) x : ℝ) : ℂ)) =
          addConv (fun x => (ν x : ℂ)) (unitMulPush b (fun x => (ν x : ℂ))) := by
      funext x
      simp [addConv, unitMulPush]
    rw [hfun]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [dft_addConv, dft_mulPush, norm_mul, mul_pow]
  rw [Finset.mul_sum]
  have h1 :
      (∑ b : Rˣ, (Fintype.card R : ℝ) * (σ b * l2NormSq (addConv ν (unitMulPush b ν)))) =
        ∑ b : Rˣ, ∑ ξ : R,
          σ b * (‖ringDFT ψ (fun x => (ν x : ℂ)) ξ‖ ^ 2 *
            ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, mul_comm (Fintype.card R : ℝ) (σ b), mul_assoc, hb_eq b, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Weighted Cauchy–Schwarz helper for nonnegative sub-probability weights. -/
private lemma weighted_sq_le_sum_sq' {ι : Type*} [Fintype ι]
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

/-- Abstract pointwise Fourier energy bound `‖(asymStep σ ν)̂(ξ)‖² ≤ (∑ b, σ b ‖ν̂(bξ)‖²)²`. -/
private lemma norm_sq_ringDFT_asymStep_le {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    {ν : R → ℝ} {σ : Rˣ → ℝ} (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1) (ξ : R) :
    ‖ringDFT ψ (fun x => ((asymStep σ ν x : ℝ) : ℂ)) ξ‖ ^ 2 ≤
      (∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2) ^ 2 := by
  let μ : R → ℝ := unitMulConv σ ν
  let μℂ : R → ℂ := fun x => (μ x : ℂ)
  have hdft_neg : ringDFT ψ (negMeasure μℂ) ξ = starRingEnd ℂ (ringDFT ψ μℂ ξ) := by
    unfold ringDFT negMeasure
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg R) _ _ fun x => ?_
    simp only [Equiv.neg_apply, map_mul, μℂ, Complex.conj_ofReal]
    congr 1
    rw [star_addChar_eq_neg hψ.1]
    congr 1
    ring
  have hfun : (fun x => ((asymStep σ ν x : ℝ) : ℂ)) = addConv μℂ (negMeasure μℂ) := by
    funext x
    simp [asymStep, addConv, negMeasure, μ, μℂ]
  have hμ_fun : μℂ = unitMulConv (fun b => (σ b : ℂ)) (fun x => (ν x : ℂ)) := by
    funext x
    simp [μ, μℂ, unitMulConv]
  rw [hfun, dft_addConv, hdft_neg, norm_mul, RCLike.norm_conj, ← sq]
  have hμ_le :
      ‖ringDFT ψ μℂ ξ‖ ^ 2 ≤
        ∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 := by
    rw [hμ_fun, dft_unitMulConv]
    have htri :
        ‖∑ b : Rˣ, (σ b : ℂ) * ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ≤
          ∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ := by
      calc
        ‖∑ b : Rˣ, (σ b : ℂ) * ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖
            ≤ ∑ b : Rˣ, ‖(σ b : ℂ) * ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ := norm_sum_le _ _
        _ = ∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ0 b)]
    calc
      ‖∑ b : Rˣ, (σ b : ℂ) * ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2
          ≤ (∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 :=
            weighted_sq_le_sum_sq' σ
              (fun b => ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖) hσ0 hσ1
  exact pow_le_pow_left₀ (sq_nonneg _) hμ_le 2

/-- Abstract total Fourier energy bound `∑ ξ, ∑ b, σ b ‖ν̂(bξ)‖² ≤ |R| * l2NormSq ν`. -/
private lemma sum_unit_energy_le_parseval {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    {ψ : AddChar R ℂ} (hψ : IsNondegenerateChar ψ)
    (ν : R → ℝ) {σ : Rˣ → ℝ} (hσ1 : ∑ b : Rˣ, σ b ≤ 1) :
    ∑ ξ : R, (∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2) ≤
      (Fintype.card R : ℝ) * l2NormSq ν := by
  have hpars := parseval_finite_ring_real hψ ν
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card R : ℝ) := Nat.cast_nonneg _
  calc
    ∑ ξ : R, ∑ b : Rˣ, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2
        = ∑ b : Rˣ, ∑ ξ : R, σ b * ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 :=
          Finset.sum_comm
    _ = ∑ b : Rˣ, σ b * ((Fintype.card R : ℝ) * l2NormSq ν) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum, ← hpars]
          congr 1
          exact Fintype.sum_equiv b.mulLeft
            (fun ξ => ‖ringDFT ψ (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2)
            (fun ξ => ‖ringDFT ψ (fun x => (ν x : ℂ)) ξ‖ ^ 2)
            (fun _ => rfl)
    _ = (∑ b : Rˣ, σ b) * ((Fintype.card R : ℝ) * l2NormSq ν) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ((Fintype.card R : ℝ) * l2NormSq ν) :=
          mul_le_mul_of_nonneg_right hσ1 (mul_nonneg hcard_nn (l2NormSq_nonneg ν))
    _ = (Fintype.card R : ℝ) * l2NormSq ν := one_mul _

/-- Helper for the low-frequency cutoff `k_low = ⌈(η / 2) m⌉ - 1` and its low/high properties. -/
private lemma low_cutoff_spec {m : ℕ} (hm : 0 < m) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let k_low : ℕ := Nat.ceil ((η / 2) * (m : ℝ)) - 1
    k_low ≤ m ∧
      (k_low : ℝ) ≤ (η / 2) * (m : ℝ) ∧
      ∀ k : ℕ, k_low < k → (η / 2) * (m : ℝ) ≤ (k : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcut_pos : (0 : ℝ) < (η / 2) * (m : ℝ) := by positivity
  have hcut_lt_m : (η / 2) * (m : ℝ) < (m : ℝ) := by nlinarith
  let c : ℕ := Nat.ceil ((η / 2) * (m : ℝ))
  have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr hcut_pos
  have hk_lt : ((c - 1 : ℕ) : ℝ) < (η / 2) * (m : ℝ) := by
    by_contra hle
    push Not at hle
    have hck : c ≤ c - 1 := Nat.ceil_le.mpr hle
    omega
  refine ⟨Nat.le_of_lt (Nat.cast_lt.mp (lt_trans hk_lt hcut_lt_m)), hk_lt.le, fun k hk => ?_⟩
  have hck : c ≤ k := by omega
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hck)

/-- **Theorem 1.1 (Elementary 5-Line Supercritical Parseval Flattening)**:
In the supercritical regime `Δ = κ_ν + κ_σ - 1 > 0`, if `ν` and `σ` satisfy Frostman bounds
with exponents `κ_ν, κ_σ` (up to `ε m`) across all scales `k ≥ (η / 2) m` and
`‖ν‖₂² ≥ q^{-(1 - η) m}`, then **unconditionally**:
`∑ b, σ b * ‖ν ⊞ (b · ν)‖₂² ≤ (q^{-(η / 2) m} + q^{-(Δ η / 2) m + 2 ε m}) * ‖ν‖₂²`. -/
theorem parseval_asymmetric_l2_flattening_supercritical
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ)
    (η κ_ν κ_σ ε : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hΔ : 0 < κ_ν + κ_σ - 1)
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : TruncPoly F m, ν x ≤ 1)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : (TruncPoly F m)ˣ, σ b ≤ 1)
    (hν_l2 : (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν)
    (hν_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m),
      (η / 2) * (m : ℝ) ≤ (k : ℝ) →
      ∀ y : TruncPoly F k,
        pushProj hkm ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ)))
    (hσ_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m),
      (η / 2) * (m : ℝ) ≤ (k : ℝ) →
      ∀ y : (TruncPoly F k)ˣ,
        pushProjUnit hkm σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ))) :
    ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
      ((Fintype.card F : ℝ) ^ (-(η / 2) * (m : ℝ)) +
        (Fintype.card F : ℝ) ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ))) *
      l2NormSq ν := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    show (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  have hqm_pos : (0 : ℝ) < q ^ (m : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hcard_eq : (Fintype.card (TruncPoly F m) : ℝ) = q ^ (m : ℝ) := by
    rw [TruncPoly.card_truncPoly, Nat.cast_pow, Real.rpow_natCast]
  have hψ : IsNondegenerateChar (residueChar F m hm) := residueChar_nondegenerate F m hm
  let k_low : ℕ := Nat.ceil ((η / 2) * (m : ℝ)) - 1
  obtain ⟨hk_low_le_m, hk_low_le_cut, hk_high_cut⟩ := low_cutoff_spec hm hη0 hη1
  let Low : Finset (TruncPoly F m) :=
    Finset.univ.filter (fun ξ : TruncPoly F m => ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0)
  let High : Finset (TruncPoly F m) := Finset.univ \ Low
  let E : TruncPoly F m → ℝ := fun ξ =>
    ∑ b : (TruncPoly F m)ˣ,
      σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2
  set B : ℝ := q ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hq_pos.le _
  have hlhs_eq :
      q ^ (m : ℝ) *
          (∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν))) =
        ∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ := by
    rw [← hcard_eq]
    exact parseval_avg_addConv_unitMulPush hψ ν σ
  have hlow_bound :
      (∑ ξ ∈ Low, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) ≤
        q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * l2NormSq ν) := by
    have hterm (ξ : TruncPoly F m) :
        ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ ≤ 1 := by
      have h1 : ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 ≤ 1 := by
        have hle := norm_ringDFT_le_one hψ.1 hν0 hν1 ξ
        nlinarith [norm_nonneg (ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ)]
      have h2 : E ξ ≤ 1 := by
        calc
          E ξ ≤ ∑ b : (TruncPoly F m)ˣ, σ b * 1 := by
                refine Finset.sum_le_sum fun b _ => ?_
                have hle := norm_ringDFT_le_one hψ.1 hν0 hν1 (b.val * ξ)
                have hsq : ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 ≤ 1 := by
                  nlinarith [norm_nonneg (ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ))]
                exact mul_le_mul_of_nonneg_left hsq (hσ0 b)
          _ = ∑ b : (TruncPoly F m)ˣ, σ b := by simp
          _ ≤ 1 := hσ1
      have h2_nn : 0 ≤ E ξ := Finset.sum_nonneg fun b _ => mul_nonneg (hσ0 b) (sq_nonneg _)
      nlinarith [sq_nonneg ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖]
    have h1 :
        (∑ ξ ∈ Low, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) ≤
          q ^ ((η / 2) * (m : ℝ)) := by
      calc
        (∑ ξ ∈ Low, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ)
            ≤ ∑ _ξ ∈ Low, (1 : ℝ) := Finset.sum_le_sum fun ξ _ => hterm ξ
        _ = (Low.card : ℝ) := by simp
        _ = q ^ (k_low : ℝ) := by
              rw [card_lowFreq_filter F hk_low_le_m, Nat.cast_pow, ← Real.rpow_natCast]
        _ ≤ q ^ ((η / 2) * (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge_one hk_low_le_cut
    have hexp : q ^ ((η / 2) * (m : ℝ)) =
        q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * q ^ (-(1 - η) * (m : ℝ))) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    refine h1.trans ?_
    rw [hexp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hν_l2 (Real.rpow_nonneg hq_pos.le _)) hqm_pos.le
  have hhigh_pt : ∀ ξ ∈ High, E ξ ≤ B := by
    intro ξ hξ
    have hnotLow : ¬ ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0 := by
      intro hlow
      exact (Finset.mem_sdiff.mp hξ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩)
    obtain ⟨r, k, hrk, u, hk, hr_lt, hξ_eq⟩ :=
      exists_mulShift_unit_decomp (Nat.sub_le m k_low) hnotLow
    have hkm : k ≤ m := by omega
    have hk_cut : (η / 2) * (m : ℝ) ≤ (k : ℝ) := hk_high_cut k (by omega)
    show ∑ b : (TruncPoly F m)ˣ,
      σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 ≤ B
    rw [← hξ_eq]
    exact supercritical_high_freq_energy_bound F hm hk hrk hkm ν σ η κ_ν κ_σ ε hΔ hk_cut
      hν0 hν1 (hν_frost k hk hkm hk_cut) (hσ_frost k hk hkm hk_cut) u
  have hhigh_bound :
      (∑ ξ ∈ High, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) ≤
        q ^ (m : ℝ) * (B * l2NormSq ν) := by
    have hpars_full :
        ∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 =
          q ^ (m : ℝ) * l2NormSq ν := by
      rw [← hcard_eq]
      exact parseval_finite_ring_real hψ ν
    calc
      (∑ ξ ∈ High, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ)
          ≤ ∑ ξ ∈ High, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * B :=
            Finset.sum_le_sum fun ξ hξ =>
              mul_le_mul_of_nonneg_left (hhigh_pt ξ hξ) (sq_nonneg _)
      _ ≤ ∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ High)
              (fun _ _ _ => mul_nonneg (sq_nonneg _) hB_nn)
      _ = (∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2) * B :=
            (Finset.sum_mul _ _ _).symm
      _ = q ^ (m : ℝ) * (B * l2NormSq ν) := by rw [hpars_full]; ring
  have htotal :
      q ^ (m : ℝ) *
          (∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν))) ≤
        q ^ (m : ℝ) * ((q ^ (-(η / 2) * (m : ℝ)) + B) * l2NormSq ν) := by
    rw [hlhs_eq]
    have hsplit :
        (∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) =
          (∑ ξ ∈ Low, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) +
          (∑ ξ ∈ High, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ Low)]
    rw [hsplit]
    calc
      (∑ ξ ∈ Low, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ) +
          (∑ ξ ∈ High, ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) ξ‖ ^ 2 * E ξ)
          ≤ q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * l2NormSq ν) +
              q ^ (m : ℝ) * (B * l2NormSq ν) := add_le_add hlow_bound hhigh_bound
      _ = q ^ (m : ℝ) * ((q ^ (-(η / 2) * (m : ℝ)) + B) * l2NormSq ν) := by ring
  exact le_of_mul_le_mul_left htotal hqm_pos

/-- **Corollary (Supercritical `L²`-Flattening for `asymStep σ ν`)**:
Under the exact same hypotheses as `parseval_asymmetric_l2_flattening_supercritical`,
the symmetricized asymmetric flattening step `asymStep σ ν = (σ · ν) ⊞ -(σ · ν)` satisfies
`l2NormSq (asymStep σ ν) ≤ (q^{-(η / 2) m} + q^{-(Δ η / 2) m + 2 ε m}) * l2NormSq ν`. -/
theorem asymStep_l2_flattening_supercritical
    (F : Type*) {p : ℕ} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 0 < m)
    (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ)
    (η κ_ν κ_σ ε : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hΔ : 0 < κ_ν + κ_σ - 1)
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : TruncPoly F m, ν x ≤ 1)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : (TruncPoly F m)ˣ, σ b ≤ 1)
    (hν_l2 : (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν)
    (hν_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m),
      (η / 2) * (m : ℝ) ≤ (k : ℝ) →
      ∀ y : TruncPoly F k,
        pushProj hkm ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ)))
    (hσ_frost : ∀ (k : ℕ), 1 ≤ k → ∀ (hkm : k ≤ m),
      (η / 2) * (m : ℝ) ≤ (k : ℝ) →
      ∀ y : (TruncPoly F k)ˣ,
        pushProjUnit hkm σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ))) :
    l2NormSq (asymStep σ ν) ≤
      ((Fintype.card F : ℝ) ^ (-(η / 2) * (m : ℝ)) +
        (Fintype.card F : ℝ) ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ))) *
      l2NormSq ν := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge_one : (1 : ℝ) ≤ q := by
    show (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  have hqm_pos : (0 : ℝ) < q ^ (m : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hcard_eq : (Fintype.card (TruncPoly F m) : ℝ) = q ^ (m : ℝ) := by
    rw [TruncPoly.card_truncPoly, Nat.cast_pow, Real.rpow_natCast]
  have hψ : IsNondegenerateChar (residueChar F m hm) := residueChar_nondegenerate F m hm
  let k_low : ℕ := Nat.ceil ((η / 2) * (m : ℝ)) - 1
  obtain ⟨hk_low_le_m, hk_low_le_cut, hk_high_cut⟩ := low_cutoff_spec hm hη0 hη1
  let Low : Finset (TruncPoly F m) :=
    Finset.univ.filter (fun ξ : TruncPoly F m => ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0)
  let High : Finset (TruncPoly F m) := Finset.univ \ Low
  let E : TruncPoly F m → ℝ := fun ξ =>
    ∑ b : (TruncPoly F m)ˣ,
      σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2
  have hE_nn (ξ : TruncPoly F m) : 0 ≤ E ξ :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hσ0 b) (sq_nonneg _)
  set B : ℝ := q ^ (-((κ_ν + κ_σ - 1) * η / 2) * (m : ℝ) + 2 * ε * (m : ℝ))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hq_pos.le _
  have hlow_bound : ∑ ξ ∈ Low, (E ξ) ^ 2 ≤ q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * l2NormSq ν) := by
    have hE_le_one (ξ : TruncPoly F m) : E ξ ≤ 1 := by
      calc
        E ξ ≤ ∑ b : (TruncPoly F m)ˣ, σ b * 1 := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hle := norm_ringDFT_le_one hψ.1 hν0 hν1 (b.val * ξ)
              have hsq : ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 ≤ 1 := by
                nlinarith [norm_nonneg (ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ))]
              exact mul_le_mul_of_nonneg_left hsq (hσ0 b)
        _ = ∑ b : (TruncPoly F m)ˣ, σ b := by simp
        _ ≤ 1 := hσ1
    have h1 : ∑ ξ ∈ Low, (E ξ) ^ 2 ≤ q ^ ((η / 2) * (m : ℝ)) := by
      calc
        ∑ ξ ∈ Low, (E ξ) ^ 2 ≤ ∑ _ξ ∈ Low, (1 : ℝ) := by
              refine Finset.sum_le_sum fun ξ _ => ?_
              nlinarith [hE_nn ξ, hE_le_one ξ]
        _ = (Low.card : ℝ) := by simp
        _ = q ^ (k_low : ℝ) := by
              rw [card_lowFreq_filter F hk_low_le_m, Nat.cast_pow, ← Real.rpow_natCast]
        _ ≤ q ^ ((η / 2) * (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge_one hk_low_le_cut
    have hexp : q ^ ((η / 2) * (m : ℝ)) =
        q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * q ^ (-(1 - η) * (m : ℝ))) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    refine h1.trans ?_
    rw [hexp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hν_l2 (Real.rpow_nonneg hq_pos.le _)) hqm_pos.le
  have hhigh_pt : ∀ ξ ∈ High, E ξ ≤ B := by
    intro ξ hξ
    have hnotLow : ¬ ∀ i : Fin m, i.1 < m - k_low → ξ.coeff i = 0 := by
      intro hlow
      exact (Finset.mem_sdiff.mp hξ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩)
    obtain ⟨r, k, hrk, u, hk, hr_lt, hξ_eq⟩ :=
      exists_mulShift_unit_decomp (Nat.sub_le m k_low) hnotLow
    have hkm : k ≤ m := by omega
    have hk_cut : (η / 2) * (m : ℝ) ≤ (k : ℝ) := hk_high_cut k (by omega)
    show ∑ b : (TruncPoly F m)ˣ,
      σ b * ‖ringDFT (residueChar F m hm) (fun x => (ν x : ℂ)) (b.val * ξ)‖ ^ 2 ≤ B
    rw [← hξ_eq]
    exact supercritical_high_freq_energy_bound F hm hk hrk hkm ν σ η κ_ν κ_σ ε hΔ hk_cut
      hν0 hν1 (hν_frost k hk hkm hk_cut) (hσ_frost k hk hkm hk_cut) u
  have hhigh_bound : ∑ ξ ∈ High, (E ξ) ^ 2 ≤ q ^ (m : ℝ) * (B * l2NormSq ν) := by
    have hsum_E : ∑ ξ : TruncPoly F m, E ξ ≤ q ^ (m : ℝ) * l2NormSq ν := by
      rw [← hcard_eq]
      exact sum_unit_energy_le_parseval hψ ν hσ1
    calc
      ∑ ξ ∈ High, (E ξ) ^ 2
          = ∑ ξ ∈ High, E ξ * E ξ := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ ξ ∈ High, B * E ξ :=
            Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_right (hhigh_pt ξ hξ) (hE_nn ξ)
      _ ≤ ∑ ξ : TruncPoly F m, B * E ξ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ High)
              (fun ξ _ _ => mul_nonneg hB_nn (hE_nn ξ))
      _ = B * ∑ ξ : TruncPoly F m, E ξ := (Finset.mul_sum _ _ _).symm
      _ ≤ B * (q ^ (m : ℝ) * l2NormSq ν) := mul_le_mul_of_nonneg_left hsum_E hB_nn
      _ = q ^ (m : ℝ) * (B * l2NormSq ν) := by ring
  have hpars_asym :
      q ^ (m : ℝ) * l2NormSq (asymStep σ ν) =
        ∑ ξ : TruncPoly F m,
          ‖ringDFT (residueChar F m hm) (fun x => ((asymStep σ ν x : ℝ) : ℂ)) ξ‖ ^ 2 := by
    rw [← hcard_eq]
    exact (parseval_finite_ring_real hψ (asymStep σ ν)).symm
  have htotal :
      q ^ (m : ℝ) * l2NormSq (asymStep σ ν) ≤
        q ^ (m : ℝ) * ((q ^ (-(η / 2) * (m : ℝ)) + B) * l2NormSq ν) := by
    rw [hpars_asym]
    calc
      ∑ ξ : TruncPoly F m, ‖ringDFT (residueChar F m hm) (fun x => ((asymStep σ ν x : ℝ) : ℂ)) ξ‖ ^ 2
          ≤ ∑ ξ : TruncPoly F m, (E ξ) ^ 2 :=
            Finset.sum_le_sum fun ξ _ => norm_sq_ringDFT_asymStep_le hψ hσ0 hσ1 ξ
      _ = (∑ ξ ∈ Low, (E ξ) ^ 2) + (∑ ξ ∈ High, (E ξ) ^ 2) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ Low)]
      _ ≤ q ^ (m : ℝ) * (q ^ (-(η / 2) * (m : ℝ)) * l2NormSq ν) +
            q ^ (m : ℝ) * (B * l2NormSq ν) := add_le_add hlow_bound hhigh_bound
      _ = q ^ (m : ℝ) * ((q ^ (-(η / 2) * (m : ℝ)) + B) * l2NormSq ν) := by ring
  exact le_of_mul_le_mul_left htotal hqm_pos

end SupercriticalParseval

/-! ## Section 4: Proposition 1.2 — General Twisted Subring Sharpness Family `R^{(d, e, γ)}` -/

section TwistedSharpnessFamily

variable {F : Type*} {m : ℕ}

/-- Coordinatewise `E`-submodule `{x : TruncPoly F m | ∀ k, x.coeff k ∈ S k}`. -/
def coordSubmodule [Field F] (E : Subfield F) (S : Fin m → Submodule E F) :
    Submodule E (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ k : Fin m, x.coeff k ∈ S k}
  add_mem' ha hb k := (S k).add_mem (ha k) (hb k)
  zero_mem' k := (S k).zero_mem
  smul_mem' c _ ha k := (S k).smul_mem c (ha k)

/-- `E`-linear equivalence `coordSubmodule E S ≃ₗ[E] (∀ k : Fin m, S k)`. -/
def coordSubmoduleEquiv [Field F] (E : Subfield F) (S : Fin m → Submodule E F) :
    coordSubmodule E S ≃ₗ[E] (∀ k : Fin m, S k) where
  toFun x k := ⟨x.1.coeff k, x.2 k⟩
  invFun f := ⟨⟨fun k => (f k).1⟩, fun k => (f k).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_coordSubmodule [Field F] (E : Subfield F) [Module.Finite E F]
    (S : Fin m → Submodule E F) :
    Module.finrank E (coordSubmodule (m := m) E S) =
      ∑ k : Fin m, Module.finrank E (S k) := by
  rw [(coordSubmoduleEquiv E S).finrank_eq, Module.finrank_pi_fintype]

/-- Helper: for `d ∣ i` and `d ∣ j`, `(i + j) / d = i / d + j / d` for all `d : ℕ`. -/
private lemma nat_add_div_of_dvd {d i j : ℕ} (hi : d ∣ i) (hj : d ∣ j) :
    (i + j) / d = i / d + j / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases hi with ⟨q₁, rfl⟩
    rcases hj with ⟨q₂, rfl⟩
    rw [← mul_add, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd,
      Nat.mul_div_cancel_left _ hd]

/-- The twisted subring `R^{(d, e, γ)} = E[[γ t^d]] / (t^m)` as an `E`-submodule of
`TruncPoly F m`: elements supported on indices `d ∣ k` with `x.coeff k ∈ γ^{k/d} · E`. -/
def twistedSubring [Field F] (E : Subfield F) (d : ℕ) (γ : F) :
    Submodule E (TruncPoly F m) where
  carrier :=
    {x : TruncPoly F m |
      (∀ k : Fin m, ¬ (d ∣ k.1) → x.coeff k = 0) ∧
      (∀ k : Fin m, d ∣ k.1 → ∃ c : E, x.coeff k = (c : F) * γ ^ (k.1 / d))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun k hk => by simp [ha.1 k hk, hb.1 k hk], fun k hk => ?_⟩
    rcases ha.2 k hk with ⟨c₁, hc₁⟩
    rcases hb.2 k hk with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    simp only [TruncPoly.add_coeff, hc₁, hc₂, Subfield.coe_add, add_mul]
  smul_mem' c a ha := by
    refine ⟨fun k hk => by simp [ha.1 k hk], fun k hk => ?_⟩
    rcases ha.2 k hk with ⟨c₁, hc₁⟩
    refine ⟨c * c₁, ?_⟩
    change (c : F) * a.coeff k = ((c * c₁ : E) : F) * γ ^ (k.1 / d)
    rw [hc₁, Subfield.coe_mul, mul_assoc]

/-- `1` belongs to `twistedSubring E d γ`. -/
theorem one_mem_twistedSubring [Field F] (E : Subfield F) (d : ℕ) (γ : F) :
    (1 : TruncPoly F m) ∈ twistedSubring (m := m) E d γ := by
  refine ⟨fun k hk => ?_, fun k _ => ?_⟩
  · have hk0 : k.1 ≠ 0 := by
      intro h0
      exact hk (h0 ▸ dvd_zero d)
    simp [hk0]
  · by_cases hk0 : k.1 = 0
    · refine ⟨1, ?_⟩
      simp [hk0]
    · refine ⟨0, ?_⟩
      simp [hk0]

/-- `twistedSubring E d γ` is closed under multiplication (hence a subring of `TruncPoly F m`). -/
theorem mul_mem_twistedSubring [Field F] (E : Subfield F) (d : ℕ) (γ : F)
    {a b : TruncPoly F m}
    (ha : a ∈ twistedSubring (m := m) E d γ)
    (hb : b ∈ twistedSubring (m := m) E d γ) :
    a * b ∈ twistedSubring (m := m) E d γ := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · by_cases hi : d ∣ i.1
      · have hj : ¬ d ∣ j.1 := fun hjd => hk (hsum ▸ dvd_add hi hjd)
        rw [hb.1 j hj, mul_zero]
      · rw [ha.1 i hi, zero_mul]
    · rfl
  · classical
    let cA : Fin m → E := fun i =>
      if hi : d ∣ i.1 then Classical.choose (ha.2 i hi) else 0
    let cB : Fin m → E := fun j =>
      if hj : d ∣ j.1 then Classical.choose (hb.2 j hj) else 0
    have hcA (i : Fin m) (hi : d ∣ i.1) : a.coeff i = (cA i : F) * γ ^ (i.1 / d) := by
      simpa [cA, hi] using Classical.choose_spec (ha.2 i hi)
    have hcB (j : Fin m) (hj : d ∣ j.1) : b.coeff j = (cB j : F) * γ ^ (j.1 / d) := by
      simpa [cB, hj] using Classical.choose_spec (hb.2 j hj)
    refine ⟨∑ i : Fin m, ∑ j : Fin m,
        if i.1 + j.1 = k.1 ∧ d ∣ i.1 ∧ d ∣ j.1 then cA i * cB j else 0, ?_⟩
    rw [TruncPoly.mul_coeff]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hsum : i.1 + j.1 = k.1
    · by_cases hi : d ∣ i.1
      · have hj : d ∣ j.1 := (Nat.dvd_add_right hi).mp (hsum ▸ hk)
        have hdiv : i.1 / d + j.1 / d = k.1 / d := by
          rw [← nat_add_div_of_dvd hi hj, hsum]
        simp only [hsum, hi, hj, and_self, ↓reduceIte]
        rw [hcA i hi, hcB j hj]
        calc
          (cA i : F) * γ ^ (i.1 / d) * ((cB j : F) * γ ^ (j.1 / d))
              = ((cA i : F) * (cB j : F)) * (γ ^ (i.1 / d) * γ ^ (j.1 / d)) := by ring
          _ = ((cA i : F) * (cB j : F)) * γ ^ (k.1 / d) := by rw [← pow_add, hdiv]
      · simp [hsum, hi, ha.1 i hi]
    · simp [hsum]

/-- The complementary `twistedSubring E d γ`-module `M^{(d, e, γ)}_W`:
for a fixed `E`-subspace `W ≤ F` (taken to be an `E`-hyperplane `dim_E W = [F : E] - 1`),
elements whose `k`-th coefficient lies in `γ^{k/d} · W` whenever `d ∣ k`, and is
unrestricted whenever `¬ (d ∣ k)`. -/
def twistedSharpModule [Field F] (E : Subfield F) (W : Submodule E F) (d : ℕ) (γ : F) :
    Submodule E (TruncPoly F m) where
  carrier :=
    {x : TruncPoly F m |
      ∀ k : Fin m, d ∣ k.1 → ∃ w ∈ W, x.coeff k = w * γ ^ (k.1 / d)}
  zero_mem' _ _ := ⟨0, W.zero_mem, by simp⟩
  add_mem' {a b} ha hb k hk := by
    rcases ha k hk with ⟨w₁, hw₁, ha₁⟩
    rcases hb k hk with ⟨w₂, hw₂, hb₁⟩
    refine ⟨w₁ + w₂, W.add_mem hw₁ hw₂, ?_⟩
    simp only [TruncPoly.add_coeff, ha₁, hb₁, add_mul]
  smul_mem' c a ha k hk := by
    rcases ha k hk with ⟨w, hw, ha₁⟩
    refine ⟨c • w, W.smul_mem c hw, ?_⟩
    change (c : F) * a.coeff k = ((c : F) * w) * γ ^ (k.1 / d)
    rw [ha₁, mul_assoc]

/-- **Proposition 1.2 (Invariance)**: `twistedSharpModule E W d γ` is stable under
multiplication by every element of `twistedSubring E d γ`. -/
theorem twistedSharpModule_mul_invariant [Field F] (E : Subfield F) (W : Submodule E F)
    (d : ℕ) (γ : F) {b x : TruncPoly F m}
    (hb : b ∈ twistedSubring (m := m) E d γ)
    (hx : x ∈ twistedSharpModule (m := m) E W d γ) :
    b * x ∈ twistedSharpModule (m := m) E W d γ := by
  classical
  intro k hk
  let cB : Fin m → E := fun i =>
    if hi : d ∣ i.1 then Classical.choose (hb.2 i hi) else 0
  let wX : Fin m → F := fun j =>
    if hj : d ∣ j.1 then Classical.choose (hx j hj) else 0
  have hcB (i : Fin m) (hi : d ∣ i.1) : b.coeff i = (cB i : F) * γ ^ (i.1 / d) := by
    simpa [cB, hi] using Classical.choose_spec (hb.2 i hi)
  have hwX_mem (j : Fin m) (hj : d ∣ j.1) : wX j ∈ W := by
    simpa [wX, hj] using (Classical.choose_spec (hx j hj)).1
  have hwX_eq (j : Fin m) (hj : d ∣ j.1) : x.coeff j = wX j * γ ^ (j.1 / d) := by
    simpa [wX, hj] using (Classical.choose_spec (hx j hj)).2
  let wSum : F :=
    ∑ i : Fin m, ∑ j : Fin m,
      if i.1 + j.1 = k.1 ∧ d ∣ i.1 ∧ d ∣ j.1 then (cB i) • (wX j) else 0
  have hwSum_mem : wSum ∈ W := by
    refine W.sum_mem fun i _ => W.sum_mem fun j _ => ?_
    split_ifs with h
    · exact W.smul_mem (cB i) (hwX_mem j h.2.2)
    · exact W.zero_mem
  refine ⟨wSum, hwSum_mem, ?_⟩
  rw [TruncPoly.mul_coeff]
  dsimp only [wSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hsum : i.1 + j.1 = k.1
  · by_cases hi : d ∣ i.1
    · have hj : d ∣ j.1 := (Nat.dvd_add_right hi).mp (hsum ▸ hk)
      have hdiv : i.1 / d + j.1 / d = k.1 / d := by
        rw [← nat_add_div_of_dvd hi hj, hsum]
      simp only [hsum, hi, hj, and_self, ↓reduceIte]
      rw [hcB i hi, hwX_eq j hj]
      change (cB i : F) * γ ^ (i.1 / d) * (wX j * γ ^ (j.1 / d)) =
        ((cB i : F) * wX j) * γ ^ (k.1 / d)
      calc
        (cB i : F) * γ ^ (i.1 / d) * (wX j * γ ^ (j.1 / d))
            = ((cB i : F) * wX j) * (γ ^ (i.1 / d) * γ ^ (j.1 / d)) := by ring
        _ = ((cB i : F) * wX j) * γ ^ (k.1 / d) := by rw [← pow_add, hdiv]
    · simp [hsum, hi, hb.1 i hi]
  · simp [hsum]

/-- **Proposition 1.2 (Exact Unit Invariance)**: for any unit `b ∈ twistedSubring E d γ`
(i.e. `b.coeff 0 ≠ 0`), `b · twistedSharpModule E W d γ = twistedSharpModule E W d γ`. -/
theorem twistedSharpModule_unit_mul_eq [Field F] (E : Subfield F) [Module.Finite E F]
    (W : Submodule E F) (d : ℕ) (γ : F) (hm : 0 < m)
    {b : TruncPoly F m}
    (hb : b ∈ twistedSubring (m := m) E d γ)
    (hb0 : b.coeff ⟨0, hm⟩ ≠ 0) :
    mulSub b (twistedSharpModule (m := m) E W d γ) = twistedSharpModule (m := m) E W d γ := by
  have hle : mulSub b (twistedSharpModule (m := m) E W d γ) ≤
      twistedSharpModule (m := m) E W d γ := by
    rintro _ ⟨x, hx, rfl⟩
    exact twistedSharpModule_mul_invariant E W d γ hb hx
  have hinj : Function.Injective (LinearMap.mulLeft E b) :=
    TruncPoly.mulLeft_injective_of_coeff_zero_ne_zero hm hb0
  let f : twistedSharpModule (m := m) E W d γ →ₗ[E] TruncPoly F m :=
    (LinearMap.mulLeft E b).domRestrict (twistedSharpModule (m := m) E W d γ)
  have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (hinj h)
  have hrange : LinearMap.range f = mulSub b (twistedSharpModule (m := m) E W d γ) := by
    ext y
    simp [f, mulSub, Submodule.mem_map]
  have hker : Module.finrank E (LinearMap.ker f) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hf_inj, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, add_zero] at hrn
  exact Submodule.eq_of_le_of_finrank_le hle hrn.ge

/-- Every finite field extension `F / E` admits an `E`-hyperplane `W ≤ F`
with `finrank E W + 1 = finrank E F`. -/
theorem exists_hyperplane_submodule [Field F] (E : Subfield F) [Module.Finite E F] :
    ∃ W : Submodule E F, Module.finrank E W + 1 = Module.finrank E F := by
  have hpos : 0 < Module.finrank E F := Module.finrank_pos
  let b := Module.finBasis E F
  let φ : F →ₗ[E] E := b.coord ⟨0, hpos⟩
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨c • b ⟨0, hpos⟩, ?_⟩
    simp [φ, b.coord_apply]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self] at hrn
  exact ⟨LinearMap.ker φ, by omega⟩

private lemma twistedSubring_eq_coordSubmodule [Field F] (E : Subfield F) (d : ℕ) (γ : F) :
    twistedSubring (m := m) E d γ =
      coordSubmodule (m := m) E
        (fun k : Fin m => if d ∣ k.1 then Submodule.span E {γ ^ (k.1 / d)} else ⊥) := by
  ext x
  simp only [twistedSubring, coordSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hndiv, hdiv⟩ k
    split_ifs with hk
    · rcases hdiv k hk with ⟨c, hc⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨c, hc.symm⟩
    · exact hndiv k hk
  · intro hall
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h := hall k
      simpa [hk] using h
    · have h := hall k
      simp only [hk, ↓reduceIte, Submodule.mem_span_singleton] at h
      rcases h with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩

private lemma twistedSharpModule_eq_coordSubmodule [Field F] (E : Subfield F)
    (W : Submodule E F) (d : ℕ) (γ : F) :
    twistedSharpModule (m := m) E W d γ =
      coordSubmodule (m := m) E
        (fun k : Fin m => if d ∣ k.1 then W.map (LinearMap.mulRight E (γ ^ (k.1 / d))) else ⊤) := by
  ext x
  simp only [twistedSharpModule, coordSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hx k
    split_ifs with hk
    · rcases hx k hk with ⟨w, hw, hweq⟩
      exact ⟨w, hw, hweq.symm⟩
    · trivial
  · intro hall k hk
    have h := hall k
    simp only [hk, ↓reduceIte, Submodule.mem_map, LinearMap.mulRight_apply] at h
    rcases h with ⟨w, hw, hweq⟩
    exact ⟨w, hw, hweq.symm⟩

private lemma finrank_map_mulRight_of_ne_zero [Field F] (E : Subfield F) [Module.Finite E F]
    (W : Submodule E F) {a : F} (ha : a ≠ 0) :
    Module.finrank E (W.map (LinearMap.mulRight E a)) = Module.finrank E W := by
  have hinj : Function.Injective (LinearMap.mulRight E a) := fun x y h =>
    mul_right_cancel₀ ha h
  let f : W →ₗ[E] F := (LinearMap.mulRight E a).domRestrict W
  have hf_inj : Function.Injective f := fun _ _ h => Subtype.ext (hinj h)
  have hrange : LinearMap.range f = W.map (LinearMap.mulRight E a) := by
    ext y
    simp [f, Submodule.mem_map]
  have hker : Module.finrank E (LinearMap.ker f) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hf_inj, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, add_zero] at hrn
  exact hrn

private lemma finrank_ite_submodule {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (p : Prop) [Decidable p] (A B : Submodule K V) :
    Module.finrank K ↥(if p then A else B) =
      if p then Module.finrank K A else Module.finrank K B := by
  by_cases hp : p
  · have h1 : (if p then A else B) = A := by simp [hp]
    have h2 : (if p then Module.finrank K A else Module.finrank K B) = Module.finrank K A := by
      simp [hp]
    exact (congrArg (fun M : Submodule K V => Module.finrank K M) h1).trans h2.symm
  · have h1 : (if p then A else B) = B := by simp [hp]
    have h2 : (if p then Module.finrank K A else Module.finrank K B) = Module.finrank K B := by
      simp [hp]
    exact (congrArg (fun M : Submodule K V => Module.finrank K M) h1).trans h2.symm

/-- Exact `E`-dimension formula for `twistedSubring E d γ` for any `d : ℕ` and `γ ≠ 0`:
equals the number of coordinates `k < m` divisible by `d`. -/
lemma twistedSubring_finrank_eq_card_dvd [Field F] (E : Subfield F) [Module.Finite E F]
    (d : ℕ) {γ : F} (hγ : γ ≠ 0) :
    Module.finrank E (twistedSubring (m := m) E d γ) =
      (Finset.univ.filter (fun k : Fin m => d ∣ k.1)).card := by
  rw [twistedSubring_eq_coordSubmodule, finrank_coordSubmodule, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finrank_ite_submodule]
  by_cases hk : d ∣ k.1
  · simp only [hk, ↓reduceIte]
    exact finrank_span_singleton (pow_ne_zero _ hγ)
  · simp only [hk, ↓reduceIte]
    exact finrank_bot E F

/-- Exact `E`-dimension of `twistedSubring E d γ` when `1 ≤ d`, `d ∣ m`, and `γ ≠ 0`:
`dim_E(R^{(d, e, γ)}) = m / d` (density `e / (d · f)`). -/
theorem twistedSubring_finrank [Field F] (E : Subfield F) [Module.Finite E F]
    {d : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m) {γ : F} (hγ : γ ≠ 0) :
    Module.finrank E (twistedSubring (m := m) E d γ) = m / d := by
  rw [twistedSubring_finrank_eq_card_dvd E d hγ]
  have hd0 : 0 < d := by omega
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
  let e : {j : Fin m // d ∣ j.1} ≃ Fin (m / d) :=
    { toFun := fun j =>
        ⟨j.1.1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm, hmul]; exact j.1.2)⟩
      invFun := fun k =>
        ⟨⟨d * k.1, by
          calc
            d * k.1 < d * (m / d) := Nat.mul_lt_mul_of_pos_left k.2 hd0
            _ = m := hmul⟩, dvd_mul_right d k.1⟩
      left_inv := fun ⟨⟨j, hj⟩, hdj⟩ => by
        apply Subtype.ext
        ext
        exact Nat.mul_div_cancel' hdj
      right_inv := fun ⟨k, hk⟩ => by
        ext
        exact Nat.mul_div_cancel_left k hd0 }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- **Proposition 1.2 (Exact Critical Threshold `κ_ν + κ_σ = 1`)**:
for any subfield `E : Subfield F`, any `E`-hyperplane `W ≤ F` (`finrank E W + 1 = finrank E F`),
any `d : ℕ`, and any `γ ≠ 0`,
`finrank E (twistedSubring E d γ) + finrank E (twistedSharpModule E W d γ) = m * finrank E F`. -/
theorem twistedSubring_add_twistedSharpModule_finrank [Field F] (E : Subfield F)
    [Module.Finite E F] (W : Submodule E F)
    (hW : Module.finrank E W + 1 = Module.finrank E F)
    (d : ℕ) {γ : F} (hγ : γ ≠ 0) :
    Module.finrank E (twistedSubring (m := m) E d γ) +
      Module.finrank E (twistedSharpModule (m := m) E W d γ) =
      m * Module.finrank E F := by
  let S₁ : Fin m → Submodule E F :=
    fun k => if d ∣ k.1 then Submodule.span E {γ ^ (k.1 / d)} else ⊥
  let S₂ : Fin m → Submodule E F :=
    fun k => if d ∣ k.1 then W.map (LinearMap.mulRight E (γ ^ (k.1 / d))) else ⊤
  rw [twistedSubring_eq_coordSubmodule, twistedSharpModule_eq_coordSubmodule,
    finrank_coordSubmodule (S := S₁), finrank_coordSubmodule (S := S₂), ← Finset.sum_add_distrib]
  have hterm (k : Fin m) :
      Module.finrank E (S₁ k) + Module.finrank E (S₂ k) = Module.finrank E F := by
    change Module.finrank E ↥(if d ∣ k.1 then Submodule.span E {γ ^ (k.1 / d)} else (⊥ : Submodule E F)) +
        Module.finrank E ↥(if d ∣ k.1 then W.map (LinearMap.mulRight E (γ ^ (k.1 / d))) else (⊤ : Submodule E F)) =
      Module.finrank E F
    rw [finrank_ite_submodule, finrank_ite_submodule]
    by_cases hk : d ∣ k.1
    · simp only [hk, ↓reduceIte]
      rw [finrank_span_singleton (pow_ne_zero _ hγ),
        finrank_map_mulRight_of_ne_zero E W (pow_ne_zero _ hγ)]
      omega
    · simp only [hk, ↓reduceIte]
      rw [finrank_bot, finrank_top, zero_add]
  simp_rw [hterm]
  simp

/-- Exact `E`-dimension of `twistedSharpModule E W d γ` when `1 ≤ d`, `d ∣ m`, `γ ≠ 0`,
and `W` is an `E`-hyperplane: `dim_E(M) = m * [F : E] - m / d` (density `1 - e / (d · f)`). -/
theorem twistedSharpModule_finrank [Field F] (E : Subfield F) [Module.Finite E F]
    (W : Submodule E F) (hW : Module.finrank E W + 1 = Module.finrank E F)
    {d : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m) {γ : F} (hγ : γ ≠ 0) :
    Module.finrank E (twistedSharpModule (m := m) E W d γ) =
      m * Module.finrank E F - m / d := by
  have hsum := twistedSubring_add_twistedSharpModule_finrank (m := m) E W hW d hγ
  have hsub := twistedSubring_finrank (m := m) E hd hdm hγ
  omega

/-- **Proposition 1.2 (Zero `L²`-Flattening Witness on the Critical Line)**:
Let `M := twistedSharpModule E W d γ` and let `ν` be the uniform probability measure on `M`.
For any unit `b : (TruncPoly F m)ˣ` lying in `twistedSubring E d γ`,
`addConv ν (unitMulPush b ν) = ν`, hence `l2NormSq (addConv ν (unitMulPush b ν)) = l2NormSq ν`. -/
theorem twistedSharpModule_uniform_zero_flattening
    [Field F] [Fintype F] [DecidableEq F]
    (E : Subfield F) (W : Submodule E F) (d : ℕ) (γ : F) (hm : 0 < m)
    (b : (TruncPoly F m)ˣ)
    (hb : b.val ∈ twistedSubring (m := m) E d γ) :
    letI : DecidablePred (· ∈ twistedSharpModule (m := m) E W d γ) := Classical.decPred _
    let M := twistedSharpModule (m := m) E W d γ
    let cardM : ℝ := (Finset.univ.filter (fun x : TruncPoly F m => x ∈ M)).card
    let ν : TruncPoly F m → ℝ := fun x => if x ∈ M then cardM⁻¹ else 0
    addConv ν (unitMulPush b ν) = ν ∧
      l2NormSq (addConv ν (unitMulPush b ν)) = l2NormSq ν := by
  classical
  intro M cardM ν
  have hb0 : b.val.coeff ⟨0, hm⟩ ≠ 0 := by
    intro h0
    have h1 : (b.val * (b⁻¹ : (TruncPoly F m)ˣ).val).coeff ⟨0, hm⟩ = 1 := by
      rw [Units.mul_inv]
      simp
    have hzero : (b.val * (b⁻¹ : (TruncPoly F m)ˣ).val).coeff ⟨0, hm⟩ = 0 := by
      rw [TruncPoly.mul_coeff]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · have hsum0 : i.1 + j.1 = 0 := hsum
        have hi0 : i = ⟨0, hm⟩ := Fin.ext (by omega)
        rw [hi0, h0, zero_mul]
      · rfl
    exact zero_ne_one (hzero.symm.trans h1)
  have hmul_eq : mulSub b.val M = M :=
    twistedSharpModule_unit_mul_eq E W d γ hm hb hb0
  have hmem_inv (z : TruncPoly F m) : (b⁻¹ : (TruncPoly F m)ˣ).val * z ∈ M ↔ z ∈ M := by
    constructor
    · intro hz
      have hbz : b.val * ((b⁻¹ : (TruncPoly F m)ˣ).val * z) ∈ mulSub b.val M :=
        ⟨(b⁻¹ : (TruncPoly F m)ˣ).val * z, hz, rfl⟩
      rw [← mul_assoc, Units.mul_inv, one_mul, hmul_eq] at hbz
      exact hbz
    · intro hz
      rw [← hmul_eq] at hz
      rcases hz with ⟨w, hw, hbw⟩
      have hEq : (b⁻¹ : (TruncPoly F m)ˣ).val * z = w := by
        calc
          (b⁻¹ : (TruncPoly F m)ˣ).val * z
              = (b⁻¹ : (TruncPoly F m)ˣ).val * (b.val * w) := by rw [← hbw]; rfl
          _ = ((b⁻¹ : (TruncPoly F m)ˣ).val * b.val) * w := by rw [mul_assoc]
          _ = w := by rw [Units.inv_mul, one_mul]
      rwa [hEq]
  have hpush : unitMulPush b ν = ν := by
    funext z
    simp only [unitMulPush, ν, hmem_inv]
  have hcard_pos : (0 : ℝ) < cardM := by
    have hne : (Finset.univ.filter (fun x : TruncPoly F m => x ∈ M)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.zero_mem⟩⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hconv : addConv ν (unitMulPush b ν) = ν := by
    rw [hpush]
    funext x
    simp only [addConv, ν]
    by_cases hx : x ∈ M
    · simp only [hx, ↓reduceIte]
      have hterms :
          (∑ y : TruncPoly F m,
              (if y ∈ M then cardM⁻¹ else 0) * (if x - y ∈ M then cardM⁻¹ else 0)) =
            ∑ y ∈ Finset.univ.filter (fun y : TruncPoly F m => y ∈ M), cardM⁻¹ * cardM⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ M
        · have hxy : x - y ∈ M := M.sub_mem hx hy
          simp [hy, hxy]
        · simp [hy]
      rw [hterms, Finset.sum_const, nsmul_eq_mul]
      change cardM * (cardM⁻¹ * cardM⁻¹) = cardM⁻¹
      field_simp [hcard_pos.ne']
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ M
      · have hxy : x - y ∉ M := by
          intro hmem
          have hx' : y + (x - y) ∈ M := M.add_mem hy hmem
          rw [add_sub_cancel] at hx'
          exact hx hx'
        simp [hy, hxy]
      · simp [hy]
  exact ⟨hconv, by rw [hconv]⟩

end TwistedSharpnessFamily

end CharpSumProduct
