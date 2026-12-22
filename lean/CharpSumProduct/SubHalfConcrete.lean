module

public import CharpSumProduct.DirectSumFiber
public import CharpSumProduct.TruncPolyRing
public import CharpSumProduct.FiniteRingHarmonic
public import CharpSumProduct.SubHalfEngine

/-!
# Concrete Theorem 1.5 Upgrades and End-to-End Assembly on `TruncPoly F m`

This module provides five concrete, zero-`sorry`, zero-custom-axiom upgrades completing the
wiring of Theorem 1.5 onto the concrete truncated power series ring `TruncPoly F m`:

1. **Exact Unit-Inversion Invariance & Quotient-Set Submodularity**:
   - `mulUnitLinearEquiv`, `finrank_mulSub_unit_eq`
   - `finrank_add_mul_inv_eq`
   - `quotient_set_submodularity`
   - `quotient_set_submodularity_list_prod`
2. **Concrete Twisted Valuation Trees & Quotient Trees on `TruncPoly F m`**:
   - `isTwistedValuationTree`, `isUnitInvariantTwistedTree`, `isQuotientTwistedTree`
   - `isTwistedValuationTree_mono`
   - `isQuotientTwistedTree_unit_mul_iff`
   - `isQuotientTwistedTree_imp_unitInvariant`
3. **Concrete `TruncPoly F m` Wiring of Lemma 3.4 (Ratio-Subfield Descent + Full Basis Generation)**:
   - `genSet`, `activeValuations`, `pureProdSetBounded`, `leadProdCoeffSet`,
     `homLeadSubspace`, `ratioSubfield`, `subfieldUnits`
   - `concrete_truncPoly_ratio_descent_tree`
   - `concrete_truncPoly_ratio_descent_basis`
   - `concrete_truncPoly_ratio_descent`
   - `concrete_quotient_pureProd_dim_bound`, `concrete_quotient_pureProd_dim_bound_of_diff`
4. **Concrete Step 1 Bridge Consuming `GGMT_PFR_Prop`**:
   - `addSubgroupToZModSubmodule`, `pigeonhole_coset_subset`
   - `grassmann_unit_rescale_subspace_growth`
   - `step1_pfr_double_subspace_to_growth`
   - `step1_pfr_to_quotient_submodularity`
5. **End-to-End Concrete Steps 1–2–3 Assembly (`theorem1_5_subhalf_steps123_assembly`)**:
   - Chains `GGMT_PFR_Prop` → `step1_pfr_to_quotient_submodularity` → unconditional
     Kneser (1955) + Mann (1942) (`kneser_mann_interval_lift`) → `concrete_truncPoly_ratio_descent`
     → `concrete_quotient_pureProd_dim_bound_of_diff` → `graded_slice_basis_contradiction`
     to derive `(κ_ν * η ^ 2 / 64) * m ≤ r_tot * (8 * k₀')`.
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace CharpSumProduct

/-! ### Section 1: Exact Unit-Inversion Invariance & Quotient-Set Submodularity -/

section UnitInversionAndQuotientSubmodularity

/-- Left multiplication by a unit `u : Aˣ` as a `K`-linear equivalence `A ≃ₗ[K] A`. -/
def mulUnitLinearEquiv
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] (u : Aˣ) :
    A ≃ₗ[K] A where
  toFun x := (u : A) * x
  invFun x := ((u⁻¹ : Aˣ) : A) * x
  left_inv x := by
    change ((u⁻¹ : Aˣ) : A) * ((u : A) * x) = x
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    change (u : A) * (((u⁻¹ : Aˣ) : A) * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add (u : A) x y
  map_smul' c x := by
    change (u : A) * (c • x) = c • ((u : A) * x)
    exact mul_smul_comm c (u : A) x

/-- Left multiplication by a unit `u : Aˣ` preserves `K`-dimension of submodules. -/
lemma finrank_mulSub_unit_eq
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (u : Aˣ) :
    Module.finrank K (mulSub (u : A) H : Submodule K A) = Module.finrank K H := by
  let e := mulUnitLinearEquiv (K := K) u
  have hmap : H.map e.toLinearMap = mulSub (u : A) H := rfl
  rw [← hmap]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective H).finrank_eq.symm

/-- Helper: multiplying `mulSub w H` on the left by `v` equals `mulSub (v * w) H`. -/
lemma mulSub_mulSub
    {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (v w : A) (H : Submodule K A) :
    mulSub v (mulSub w H) = mulSub (v * w) H := by
  ext x
  simp only [mulSub, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, mul_assoc v w h⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨w * h, ⟨h, hh, rfl⟩, (mul_assoc v w h).symm⟩

/-- Exact unit-inversion invariance of dimension growth:
for any `K`-submodule `H ≤ A` and unit `u : Aˣ`,
`dim_K(H ⊔ u⁻¹ H) = dim_K(H ⊔ u H)`. -/
theorem finrank_add_mul_inv_eq
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (u : Aˣ) :
    Module.finrank K (H ⊔ mulSub ((u⁻¹ : Aˣ) : A) H : Submodule K A) =
      Module.finrank K (H ⊔ mulSub (u : A) H : Submodule K A) := by
  let e := mulUnitLinearEquiv (K := K) u
  have hmap :
      (H ⊔ mulSub ((u⁻¹ : Aˣ) : A) H).map e.toLinearMap = H ⊔ mulSub (u : A) H := by
    rw [Submodule.map_sup]
    have h1 : H.map e.toLinearMap = mulSub (u : A) H := rfl
    have h2 : (mulSub ((u⁻¹ : Aˣ) : A) H).map e.toLinearMap = H := by
      change mulSub (u : A) (mulSub ((u⁻¹ : Aˣ) : A) H) = H
      rw [mulSub_mulSub, Units.mul_inv, mulSub_one]
    rw [h1, h2, sup_comm]
  have heq := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (H ⊔ mulSub ((u⁻¹ : Aˣ) : A) H)).finrank_eq
  rw [hmap] at heq
  exact heq

/-- Quotient-set submodularity (`Q_{d,e,γ}(L)` upgrade):
if `bstar : Aˣ` and `dim(H ⊔ (bstar⁻¹ * b) H) - dim H ≤ k₀` for all `b ∈ Bstar`, then
1. for all `b₁ b₂ ∈ Bstar`, `dim(H ⊔ (b₁ * b₂⁻¹) H) - dim H ≤ 2 * k₀`, and
2. for all `b₁ b₂ b₃ b₄ ∈ Bstar`, `dim(H ⊔ (b₁ * b₂⁻¹ - b₃ * b₄⁻¹) H) - dim H ≤ 4 * k₀`. -/
theorem quotient_set_submodularity
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (Bstar : Set Aˣ) (bstar : Aˣ) (k₀ : ℕ)
    (hB : ∀ b ∈ Bstar,
      Module.finrank K (H ⊔ mulSub ((bstar⁻¹ * b : Aˣ) : A) H : Submodule K A) -
        Module.finrank K H ≤ k₀) :
    (∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar,
      Module.finrank K (H ⊔ mulSub ((b₁ * b₂⁻¹ : Aˣ) : A) H : Submodule K A) -
        Module.finrank K H ≤ 2 * k₀) ∧
    (∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar, ∀ b₃ ∈ Bstar, ∀ b₄ ∈ Bstar,
      Module.finrank K
        (H ⊔ mulSub (((b₁ * b₂⁻¹ : Aˣ) : A) - ((b₃ * b₄⁻¹ : Aˣ) : A)) H : Submodule K A) -
        Module.finrank K H ≤ 4 * k₀) := by
  have hquot : ∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar,
      Module.finrank K (H ⊔ mulSub ((b₁ * b₂⁻¹ : Aˣ) : A) H : Submodule K A) -
        Module.finrank K H ≤ 2 * k₀ := by
    intro b₁ hb₁ b₂ hb₂
    have hprod_unit : (b₁ * b₂⁻¹ : Aˣ) = (bstar⁻¹ * b₁) * (bstar⁻¹ * b₂)⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm bstar⁻¹ b₁, mul_assoc, ← mul_assoc bstar⁻¹,
        inv_mul_cancel, one_mul]
    have hprod_val :
        ((b₁ * b₂⁻¹ : Aˣ) : A) = ((bstar⁻¹ * b₁ : Aˣ) : A) * (((bstar⁻¹ * b₂)⁻¹ : Aˣ) : A) := by
      rw [hprod_unit, Units.val_mul]
    rw [hprod_val]
    have hsub := submodularity_mul_prod_finrank H
      ((bstar⁻¹ * b₁ : Aˣ) : A) (((bstar⁻¹ * b₂)⁻¹ : Aˣ) : A)
    have hinv := finrank_add_mul_inv_eq H (bstar⁻¹ * b₂)
    have h1 := hB b₁ hb₁
    have h2 := hB b₂ hb₂
    omega
  refine ⟨hquot, fun b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ => ?_⟩
  have hdiff := submodularity_mul_diff_finrank H
    ((b₁ * b₂⁻¹ : Aˣ) : A) ((b₃ * b₄⁻¹ : Aˣ) : A)
  have hq1 := hquot b₁ hb₁ b₂ hb₂
  have hq2 := hquot b₃ hb₃ b₄ hb₄
  omega

/-- Uniform product bound for arbitrary lists of elements from `{1} ∪ (Q - Q)` where
`Q = Bstar / Bstar`. -/
theorem quotient_set_submodularity_list_prod
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (Bstar : Set Aˣ) (bstar : Aˣ) (k₀ : ℕ)
    (hB : ∀ b ∈ Bstar,
      Module.finrank K (H ⊔ mulSub ((bstar⁻¹ * b : Aˣ) : A) H : Submodule K A) -
        Module.finrank K H ≤ k₀)
    (ws : List A)
    (hws : ∀ w ∈ ws, w = 1 ∨ ∃ b₁ ∈ Bstar, ∃ b₂ ∈ Bstar, ∃ b₃ ∈ Bstar, ∃ b₄ ∈ Bstar,
      w = ((b₁ * b₂⁻¹ : Aˣ) : A) - ((b₃ * b₄⁻¹ : Aˣ) : A)) :
    Module.finrank K (H ⊔ mulSub ws.prod H : Submodule K A) - Module.finrank K H ≤
      ws.length * (4 * k₀) := by
  have hq := (quotient_set_submodularity H Bstar bstar k₀ hB).2
  apply submodularity_mul_prod_uniform_bound H ws (4 * k₀)
  intro w hw
  rcases hws w hw with rfl | ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, rfl⟩
  · rw [mulSub_one, sup_idem, Nat.sub_self]
    exact Nat.zero_le _
  · exact hq b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄

end UnitInversionAndQuotientSubmodularity

/-! ### Section 2: Concrete Twisted Valuation Trees & Quotient Trees on `TruncPoly F m` -/

section ConcreteTwistedTrees

variable {F : Type*} {m : ℕ}

/-- Concrete twisted valuation tree predicate `T_{d, E, γ}(L)` on `TruncPoly F m`:
for all `x, y ∈ S` and every coordinate `v : Fin m` with `v.1 < L`, if `x - y` vanishes
strictly below `v` and is nonzero at `v`, then `d ∣ v.1` and
`(γ⁻¹)^(v.1 / d) * (x - y).coeff v ∈ E`. -/
def isTwistedValuationTree [Field F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ) (S : Finset (TruncPoly F m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ v : Fin m, v.1 < L →
    (∀ j : Fin m, j.1 < v.1 → (x - y).coeff j = 0) →
    (x - y).coeff v ≠ 0 →
    d ∣ v.1 ∧ ((γ⁻¹ : Fˣ) : F) ^ (v.1 / d) * (x - y).coeff v ∈ E

/-- Monotonicity (downward closure) of `isTwistedValuationTree` under subsets. -/
lemma isTwistedValuationTree_mono [Field F]
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {L : ℕ} {S₁ S₂ : Finset (TruncPoly F m)}
    (hsub : S₁ ⊆ S₂) (hT : isTwistedValuationTree d E γ L S₂) :
    isTwistedValuationTree d E γ L S₁ :=
  fun x hx y hy v hv hzero hne => hT x (hsub hx) y (hsub hy) v hv hzero hne

/-- Concrete unit-invariant twisted valuation tree predicate `T*_{d, E, γ}(L)` on `TruncPoly F m`:
there exists a unit `u : (TruncPoly F m)ˣ` such that `u • S` is a twisted valuation tree. -/
def isUnitInvariantTwistedTree [Field F] [DecidableEq F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ) (S : Finset (TruncPoly F m)) : Prop :=
  ∃ u : (TruncPoly F m)ˣ,
    isTwistedValuationTree d E γ L (S.image (fun x => (u : TruncPoly F m) * x))

/-- The concrete quotient set `S / S = { s₁ * s₂⁻¹ | s₁, s₂ ∈ S }` in `TruncPoly F m`
for a finite set of units `S : Finset (TruncPoly F m)ˣ`. -/
def unitQuotientFinset [CommRing F] [DecidableEq F]
    (S : Finset (TruncPoly F m)ˣ) : Finset (TruncPoly F m) :=
  (S ×ˢ S).image (fun p => ((p.1 * p.2⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m))

/-- Concrete quotient twisted tree predicate `Q_{d, E, γ}(L)` on `TruncPoly F m`:
the quotient set `S / S` is a twisted valuation tree `T_{d, E, γ}(L)`. -/
def isQuotientTwistedTree [Field F] [DecidableEq F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ) (S : Finset (TruncPoly F m)ˣ) : Prop :=
  isTwistedValuationTree d E γ L (unitQuotientFinset S)

/-- Multiplying a set of units `S` by any unit `u` leaves `unitQuotientFinset S` invariant. -/
lemma unitQuotientFinset_unit_mul [CommRing F] [DecidableEq F]
    (u : (TruncPoly F m)ˣ) (S : Finset (TruncPoly F m)ˣ) :
    unitQuotientFinset (S.image (fun s => u * s)) = unitQuotientFinset S := by
  ext z
  simp only [unitQuotientFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩, rfl⟩
    refine ⟨s₁, s₂, ⟨hs₁, hs₂⟩, ?_⟩
    congr 1
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  · rintro ⟨s₁, s₂, ⟨hs₁, hs₂⟩, rfl⟩
    refine ⟨u * s₁, u * s₂, ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩⟩, ?_⟩
    congr 1
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- Exact unit-multiplication invariance of `Q_{d, E, γ}(L)`:
`u * S ∈ Q_{d, E, γ}(L) ↔ S ∈ Q_{d, E, γ}(L)`. -/
theorem isQuotientTwistedTree_unit_mul_iff [Field F] [DecidableEq F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ)
    (u : (TruncPoly F m)ˣ) (S : Finset (TruncPoly F m)ˣ) :
    isQuotientTwistedTree d E γ L (S.image (fun s => u * s)) ↔
      isQuotientTwistedTree d E γ L S := by
  unfold isQuotientTwistedTree
  rw [unitQuotientFinset_unit_mul]

/-- Inclusion `Q_{d, E, γ}(L) ⊆ T*_{d, E, γ}(L)`:
every quotient twisted tree `S : Finset (TruncPoly F m)ˣ` yields a unit-invariant twisted tree
on `S.image Units.val`. -/
theorem isQuotientTwistedTree_imp_unitInvariant [Field F] [DecidableEq F]
    (d : ℕ) (E : Subfield F) (γ : Fˣ) (L : ℕ) (S : Finset (TruncPoly F m)ˣ)
    (hQ : isQuotientTwistedTree d E γ L S) :
    isUnitInvariantTwistedTree d E γ L (S.image Units.val) := by
  by_cases hne : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨s₀⁻¹, isTwistedValuationTree_mono ?_ hQ⟩
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [unitQuotientFinset, Finset.mem_image]
    refine ⟨(s, s₀), Finset.mem_product.mpr ⟨hs, hs₀⟩, ?_⟩
    change ((s * s₀⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) =
      ((s₀⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) * (s : TruncPoly F m)
    rw [Units.val_mul, mul_comm]
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, ?_⟩
    subst hS_empty
    intro x hx
    simp at hx

end ConcreteTwistedTrees

/-! ### Section 3: Concrete `TruncPoly F m` Wiring of Lemma 3.4 -/

section ConcreteLemma34

variable {K F : Type*} {m : ℕ}

/-- The concrete generator set `{1} ∪ (Q - Q)` inside `TruncPoly F m`. -/
def genSet [CommRing F] [DecidableEq F] (Q : Finset (TruncPoly F m)) : Finset (TruncPoly F m) :=
  insert 1 ((Q ×ˢ Q).image (fun p => p.1 - p.2))

lemma one_mem_genSet [CommRing F] [DecidableEq F] (Q : Finset (TruncPoly F m)) :
    (1 : TruncPoly F m) ∈ genSet Q :=
  Finset.mem_insert_self 1 _

lemma sub_mem_genSet [CommRing F] [DecidableEq F] {Q : Finset (TruncPoly F m)}
    {x y : TruncPoly F m} (hx : x ∈ Q) (hy : y ∈ Q) :
    x - y ∈ genSet Q :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)

/-- Active valuations `A₀ ⊆ [0, M_*]` of `Q : Finset (TruncPoly F m)`:
`0` together with all `a ≤ M_*` at which `leadDiffSet Q a` contains a nonzero element. -/
def activeValuations [Field F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star : ℕ) : Finset ℕ :=
  (Finset.Icc 0 M_star).filter fun a =>
    a = 0 ∨ ∃ ha : a < m, ∃ c ∈ leadDiffSet Q ⟨a, ha⟩, c ≠ 0

lemma zero_mem_activeValuations [Field F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star : ℕ) :
    0 ∈ activeValuations Q M_star := by
  simp [activeValuations]

lemma activeValuations_subset_Icc [Field F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star : ℕ) :
    activeValuations Q M_star ⊆ Finset.Icc 0 M_star :=
  Finset.filter_subset _ _

lemma exists_genSet_of_mem_activeValuations [Field F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star : ℕ} (hM_lt : M_star < m)
    {a : ℕ} (ha_mem : a ∈ activeValuations Q M_star) :
    ∃ ha : a < m, ∃ d ∈ genSet Q,
      (∀ j : Fin m, j.1 < a → d.coeff j = 0) ∧ d.coeff ⟨a, ha⟩ ≠ 0 := by
  rcases Finset.mem_filter.mp ha_mem with ⟨haI, ha_cond⟩
  have ha_le : a ≤ M_star := (Finset.mem_Icc.mp haI).2
  have ha_lt : a < m := lt_of_le_of_lt ha_le hM_lt
  rcases ha_cond with rfl | ⟨ha', c, hc_mem, hc_ne⟩
  · refine ⟨ha_lt, 1, one_mem_genSet Q, fun j hj => by omega, ?_⟩
    simp
  · unfold leadDiffSet at hc_mem
    rcases Finset.mem_image.mp hc_mem with ⟨⟨x, y⟩, hxy_filt, hc_eq⟩
    rcases Finset.mem_filter.mp hxy_filt with ⟨hxy_prod, hagree⟩
    rcases Finset.mem_product.mp hxy_prod with ⟨hx, hy⟩
    refine ⟨ha_lt, x - y, sub_mem_genSet hx hy, ?_, ?_⟩
    · intro j hj
      rw [TruncPoly.sub_coeff, hagree j hj, sub_self]
    · rw [TruncPoly.sub_coeff]
      have : (⟨a, ha_lt⟩ : Fin m) = ⟨a, ha'⟩ := rfl
      rw [this, hc_eq]
      exact hc_ne

lemma mem_activeValuations_of_sub [Field F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star : ℕ}
    {x y : TruncPoly F m} (hx : x ∈ Q) (hy : y ∈ Q)
    {v : Fin m} (hv : v.1 ≤ M_star)
    (hzero : ∀ j : Fin m, j.1 < v.1 → (x - y).coeff j = 0)
    (hne : (x - y).coeff v ≠ 0) :
    v.1 ∈ activeValuations Q M_star := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hv⟩, Or.inr ⟨v.2, (x - y).coeff v, ?_, hne⟩⟩
  unfold leadDiffSet
  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, rfl⟩
  intro j hj
  exact sub_eq_zero.mp (hzero j hj)

/-- Valuation and leading-coefficient formula for a `k`-fold product in `TruncPoly F m`. -/
lemma prod_coeff_eq_zero_and_lead [CommRing F] :
    ∀ (k : ℕ) (ds : Fin k → TruncPoly F m) (vs : Fin k → ℕ),
      (∀ i, ∀ j : Fin m, j.1 < vs i → (ds i).coeff j = 0) →
      (∀ j : Fin m, j.1 < ∑ i, vs i → (∏ i, ds i).coeff j = 0) ∧
      (∀ hu : ∑ i, vs i < m,
        (∏ i, ds i).coeff ⟨∑ i, vs i, hu⟩ =
          ∏ i, (ds i).coeff ⟨vs i, lt_of_le_of_lt
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hu⟩)
  | 0, ds, vs, _ => by
    constructor
    · intro j hj
      simp at hj
    · intro hu
      simp
  | k + 1, ds, vs, hzero => by
    have ih := prod_coeff_eq_zero_and_lead k (fun i => ds i.castSucc) (fun i => vs i.castSucc)
      (fun i => hzero i.castSucc)
    constructor
    · intro j hj
      rw [Fin.prod_univ_castSucc]
      rw [Fin.sum_univ_castSucc] at hj
      exact coeff_mul_eq_zero_of_lower_zero ih.1 (hzero (Fin.last k)) j hj
    · intro hu
      have hu' : (∑ i : Fin k, vs i.castSucc) + vs (Fin.last k) < m := by
        simpa [Fin.sum_univ_castSucc] using hu
      have hS_lt : ∑ i : Fin k, vs i.castSucc < m := by omega
      have hL_lt : vs (Fin.last k) < m := by omega
      have hidx : (⟨∑ i, vs i, hu⟩ : Fin m) =
          ⟨(∑ i : Fin k, vs i.castSucc) + vs (Fin.last k), hu'⟩ := by
        ext
        exact Fin.sum_univ_castSucc vs
      rw [hidx, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      rw [coeff_mul_lead_of_lower_zero (s := ⟨∑ i : Fin k, vs i.castSucc, hS_lt⟩)
        (k := ⟨vs (Fin.last k), hL_lt⟩) ih.1 (hzero (Fin.last k)) hu']
      rw [ih.2 hS_lt]

/-- Pure `k`-fold products from `genSet Q = {1} ∪ (Q - Q)` with factor valuations `≤ M_*`
summing to `u`, each factor having exact valuation `vs i`. -/
def pureProdSetBounded [CommRing F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star k u : ℕ) : Set (TruncPoly F m) :=
  { P : TruncPoly F m |
    ∃ (ds : Fin k → TruncPoly F m) (vs : Fin k → ℕ),
      (∀ i, ds i ∈ genSet Q) ∧
      (∀ i, vs i ≤ M_star) ∧
      (∀ i, ∀ j : Fin m, j.1 < vs i → (ds i).coeff j = 0) ∧
      (∀ i, ∃ hv : vs i < m, (ds i).coeff ⟨vs i, hv⟩ ≠ 0) ∧
      (∑ i, vs i = u) ∧
      (P = ∏ i, ds i) }

lemma pureProdSetBounded_coeff_zero [CommRing F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star k u : ℕ} {P : TruncPoly F m}
    (hP : P ∈ pureProdSetBounded Q M_star k u) :
    ∀ j : Fin m, j.1 < u → P.coeff j = 0 := by
  rcases hP with ⟨ds, vs, _, _, hzero, _, hsum, rfl⟩
  intro j hj
  rw [← hsum] at hj
  exact (prod_coeff_eq_zero_and_lead k ds vs hzero).1 j hj

lemma pureProdSetBounded_coeff_ne_zero [Field F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star k u : ℕ} {P : TruncPoly F m}
    (hP : P ∈ pureProdSetBounded Q M_star k u) (hu : u < m) :
    P.coeff ⟨u, hu⟩ ≠ 0 := by
  rcases hP with ⟨ds, vs, _, _, hzero, hne, hsum, rfl⟩
  have hu' : ∑ i, vs i < m := by omega
  have hidx : (⟨u, hu⟩ : Fin m) = ⟨∑ i, vs i, hu'⟩ := Fin.ext hsum.symm
  rw [hidx, (prod_coeff_eq_zero_and_lead k ds vs hzero).2 hu']
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rcases hne i with ⟨hv, hci⟩
  exact hci

lemma one_mem_pureProdSetBounded_zero [CommRing F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star : ℕ) :
    (1 : TruncPoly F m) ∈ pureProdSetBounded Q M_star 0 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl, rfl⟩

lemma pureProdSetBounded_mul [CommRing F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star k₁ k₂ u₁ u₂ : ℕ}
    {P₁ P₂ : TruncPoly F m}
    (hP₁ : P₁ ∈ pureProdSetBounded Q M_star k₁ u₁)
    (hP₂ : P₂ ∈ pureProdSetBounded Q M_star k₂ u₂) :
    P₁ * P₂ ∈ pureProdSetBounded Q M_star (k₁ + k₂) (u₁ + u₂) := by
  rcases hP₁ with ⟨ds₁, vs₁, hgen₁, hle₁, hzero₁, hne₁, hsum₁, rfl⟩
  rcases hP₂ with ⟨ds₂, vs₂, hgen₂, hle₂, hzero₂, hne₂, hsum₂, rfl⟩
  let ds : Fin (k₁ + k₂) → TruncPoly F m := Fin.append ds₁ ds₂
  let vs : Fin (k₁ + k₂) → ℕ := Fin.append vs₁ vs₂
  have h_elim : ∀ (i : Fin (k₁ + k₂)),
      (∃ j : Fin k₁, ds i = ds₁ j ∧ vs i = vs₁ j) ∨
      (∃ j : Fin k₂, ds i = ds₂ j ∧ vs i = vs₂ j) := by
    intro i
    refine Fin.addCases (fun j => Or.inl ⟨j, ?_, ?_⟩) (fun j => Or.inr ⟨j, ?_, ?_⟩) i
    · exact Fin.append_left ds₁ ds₂ j
    · exact Fin.append_left vs₁ vs₂ j
    · exact Fin.append_right ds₁ ds₂ j
    · exact Fin.append_right vs₁ vs₂ j
  refine ⟨ds, vs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases h_elim i with ⟨j, hd, _⟩ | ⟨j, hd, _⟩ <;> rw [hd]
    · exact hgen₁ j
    · exact hgen₂ j
  · intro i
    rcases h_elim i with ⟨j, _, hv⟩ | ⟨j, _, hv⟩ <;> rw [hv]
    · exact hle₁ j
    · exact hle₂ j
  · intro i
    rcases h_elim i with ⟨j, hd, hv⟩ | ⟨j, hd, hv⟩ <;> rw [hd, hv]
    · exact hzero₁ j
    · exact hzero₂ j
  · intro i
    rcases h_elim i with ⟨j, hd, hv⟩ | ⟨j, hd, hv⟩ <;> rw [hd, hv]
    · exact hne₁ j
    · exact hne₂ j
  · rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k₁, vs (Fin.castAdd k₂ i)) = ∑ i, vs₁ i :=
      Finset.sum_congr rfl fun i _ => Fin.append_left vs₁ vs₂ i
    have h2 : (∑ i : Fin k₂, vs (Fin.natAdd k₁ i)) = ∑ i, vs₂ i :=
      Finset.sum_congr rfl fun i _ => Fin.append_right vs₁ vs₂ i
    rw [h1, h2, hsum₁, hsum₂]
  · rw [Fin.prod_univ_add]
    have h1 : (∏ i : Fin k₁, ds (Fin.castAdd k₂ i)) = ∏ i, ds₁ i :=
      Finset.prod_congr rfl fun i _ => Fin.append_left ds₁ ds₂ i
    have h2 : (∏ i : Fin k₂, ds (Fin.natAdd k₁ i)) = ∏ i, ds₂ i :=
      Finset.prod_congr rfl fun i _ => Fin.append_right ds₁ ds₂ i
    rw [h1, h2]

lemma pureProdSetBounded_fin_prod [CommRing F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star k u : ℕ} :
    ∀ (n : ℕ) (Ps : Fin n → TruncPoly F m),
      (∀ i, Ps i ∈ pureProdSetBounded Q M_star k u) →
      (∏ i, Ps i) ∈ pureProdSetBounded Q M_star (n * k) (n * u)
  | 0, _, _ => by
    simpa using one_mem_pureProdSetBounded_zero Q M_star
  | n + 1, Ps, hPs => by
    rw [Fin.prod_univ_castSucc, Nat.succ_mul, Nat.succ_mul]
    exact pureProdSetBounded_mul
      (pureProdSetBounded_fin_prod n (fun i => Ps i.castSucc) (fun i => hPs i.castSucc))
      (hPs (Fin.last n))

lemma pureProdSetBounded_nonempty_of_mem_sumsetPow [Field F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M_star k u : ℕ} (hM_lt : M_star < m)
    (hu : u ∈ sumsetPow k (activeValuations Q M_star)) :
    (pureProdSetBounded Q M_star k u).Nonempty := by
  obtain ⟨vs, hvsA, hsum⟩ := mem_sumsetPow_iff.mp hu
  have hex : ∀ i : Fin k, ∃ d ∈ genSet Q,
      (∀ j : Fin m, j.1 < vs i → d.coeff j = 0) ∧
      ∃ hv : vs i < m, d.coeff ⟨vs i, hv⟩ ≠ 0 := by
    intro i
    obtain ⟨hv, d, hdgen, hdz, hdne⟩ := exists_genSet_of_mem_activeValuations hM_lt (hvsA i)
    exact ⟨d, hdgen, hdz, hv, hdne⟩
  choose ds hds_gen hds_zero hds_ne using hex
  refine ⟨∏ i, ds i, ds, vs, hds_gen, fun i => (Finset.mem_Icc.mp
    (activeValuations_subset_Icc Q M_star (hvsA i))).2, hds_zero, hds_ne, hsum, rfl⟩

/-- Concrete leading-coefficient set of pure `k`-fold products from `{1} ∪ (Q - Q)`
of exact valuation `u`. -/
def leadProdCoeffSet [CommRing F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star k u : ℕ) (hu : u < m) : Set F :=
  { c : F | ∃ P ∈ pureProdSetBounded Q M_star k u, P.coeff ⟨u, hu⟩ = c }

/-- Concrete homogeneous `k`-fold product leading-coefficient `K`-subspace `U_u^(k) ≤ F`. -/
def homLeadSubspace (K : Type*) [Field K] [Field F] [Algebra K F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star k u : ℕ) (hu : u < m) : Submodule K F :=
  Submodule.span K (leadProdCoeffSet Q M_star k u hu)

/-- Concrete ratio subfield generated by nonzero ratios `c₁ * c₂⁻¹` from a `K`-subspace `U ≤ F`. -/
def ratioSubfield {K F : Type*} [Field K] [Field F] [Algebra K F]
    (U : Submodule K F) : Subfield F :=
  Subfield.closure { r : F | ∃ c₁ ∈ U, ∃ c₂ ∈ U, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ r = c₁ * c₂⁻¹ }

/-- Multiplicative subgroup `Eˣ ≤ Fˣ` of nonzero elements of a subfield `E : Subfield F`. -/
def subfieldUnits {F : Type*} [Field F] (E : Subfield F) : Subgroup Fˣ where
  carrier := { u : Fˣ | (u : F) ∈ E }
  mul_mem' ha hb := E.mul_mem ha hb
  one_mem' := E.one_mem
  inv_mem' {a} ha := by
    change ((a⁻¹ : Fˣ) : F) ∈ E
    rw [Units.val_inv_eq_inv_val]
    exact E.inv_mem ha

/-- Doubling an interval cover from `2 * r₀` steps to `4 * r₀` steps. -/
lemma sumsetPow_four_mul_covers
    {A₀ : Finset ℕ} {M_star r₀ : ℕ}
    (hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star), u ∈ sumsetPow (2 * r₀) A₀) :
    ∀ u ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star), u ∈ sumsetPow (4 * r₀) A₀ := by
  intro u hu
  rcases Finset.mem_Icc.mp hu with ⟨hlo, hhi⟩
  have h4 : 4 * r₀ = 2 * r₀ + 2 * r₀ := by omega
  rw [h4, sumsetPow_add]
  by_cases hmid : u ≤ (2 * r₀ + 1) * M_star
  · have h1 : r₀ * M_star ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
      rw [Finset.mem_Icc, Nat.add_mul, one_mul]
      omega
    have h2 : u - r₀ * M_star ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
      rw [Finset.mem_Icc, Nat.add_mul, one_mul]
      have hmul1 : 2 * r₀ * M_star = r₀ * M_star + r₀ * M_star := by ring
      have hmul2 : (2 * r₀ + 1) * M_star = r₀ * M_star + (r₀ * M_star + M_star) := by ring
      omega
    refine Finset.mem_add.mpr ⟨r₀ * M_star, hcover _ h1, u - r₀ * M_star, hcover _ h2, ?_⟩
    have : 2 * r₀ * M_star = r₀ * M_star + r₀ * M_star := by ring
    omega
  · have h1 : (r₀ + 1) * M_star ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
      rw [Finset.mem_Icc, Nat.add_mul, one_mul]
      omega
    have h2 : u - (r₀ + 1) * M_star ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
      rw [Finset.mem_Icc]
      have hmul1 : (r₀ + 1) * M_star = r₀ * M_star + M_star := by ring
      have hmul2 : (2 * r₀ + 1) * M_star = (r₀ + 1) * M_star + r₀ * M_star := by ring
      have hmul3 : (2 * r₀ + 2) * M_star = (r₀ + 1) * M_star + (r₀ + 1) * M_star := by ring
      omega
    refine Finset.mem_add.mpr ⟨(r₀ + 1) * M_star, hcover _ h1, u - (r₀ + 1) * M_star, hcover _ h2, ?_⟩
    have : (2 * r₀ + 1) * M_star = (r₀ + 1) * M_star + r₀ * M_star := by ring
    omega

/-- Concrete Lemma 3.4(a) on `TruncPoly F m`:
applying `homogeneous_coset_descent_to_twisted_tree` directly to `G := Fˣ ⧸ subfieldUnits E`
produces `γ : Fˣ` such that `isTwistedValuationTree 1 E γ (M_star + 1) Q`. -/
theorem concrete_truncPoly_ratio_descent_tree
    [Field K] [Field F] [Algebra K F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star r₀ : ℕ)
    (hM : 1 ≤ M_star) (hw_star : (4 * r₀ + 2) * M_star < m)
    (hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star),
      u ∈ sumsetPow (2 * r₀) (activeValuations Q M_star)) :
    let w_star := (4 * r₀ + 2) * M_star
    let K_star := 8 * r₀ + 1
    let E := ratioSubfield (homLeadSubspace K Q M_star K_star w_star hw_star)
    ∃ γ : Fˣ, isTwistedValuationTree 1 E γ (M_star + 1) Q := by
  classical
  intro w_star K_star E
  have hM_lt : M_star < m :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left M_star (by omega)) hw_star
  set A₀ := activeValuations Q M_star
  set U_w := homLeadSubspace K Q M_star K_star w_star hw_star
  set E_u := subfieldUnits E
  let G := Fˣ ⧸ E_u
  let π : Fˣ →* G := QuotientGroup.mk' E_u
  have hπ_eq : ∀ x y : Fˣ, π x = π y ↔ (x : F) * (y : F)⁻¹ ∈ E := by
    intro x y
    change (QuotientGroup.mk x : Fˣ ⧸ E_u) = QuotientGroup.mk y ↔ (x : F) * (y : F)⁻¹ ∈ E
    rw [QuotientGroup.eq]
    constructor
    · intro h
      have hinv : (x⁻¹ * y)⁻¹ ∈ E_u := E_u.inv_mem h
      have hval : ((x⁻¹ * y)⁻¹ : Fˣ) = x * y⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
      rw [hval] at hinv
      simpa [E_u, subfieldUnits, Units.val_mul, Units.val_inv_eq_inv_val] using hinv
    · intro h
      have hmem : x * y⁻¹ ∈ E_u := by
        change ((x * y⁻¹ : Fˣ) : F) ∈ E
        simpa [Units.val_mul, Units.val_inv_eq_inv_val] using h
      have hinv : (x * y⁻¹)⁻¹ ∈ E_u := E_u.inv_mem hmem
      have hval : ((x * y⁻¹)⁻¹ : Fˣ) = x⁻¹ * y := by
        rw [mul_inv, inv_inv]
      rwa [hval] at hinv
  have hcover4 := sumsetPow_four_mul_covers hcover
  -- Concrete coset-valued leading-coefficient sets C a ⊆ G.
  let C : ℕ → Set G := fun a =>
    { g : G | ∃ u : Fˣ, π u = g ∧ ∃ ha : a < m, ∃ d ∈ genSet Q,
      (∀ j : Fin m, j.1 < a → d.coeff j = 0) ∧ d.coeff ⟨a, ha⟩ = (u : F) }
  have hC_ne : ∀ a ∈ A₀, (C a).Nonempty := by
    intro a ha
    obtain ⟨ha_lt, d, hd_gen, hd_zero, hd_ne⟩ := exists_genSet_of_mem_activeValuations hM_lt ha
    exact ⟨π (Units.mk0 (d.coeff ⟨a, ha_lt⟩) hd_ne),
      Units.mk0 (d.coeff ⟨a, ha_lt⟩) hd_ne, rfl, ha_lt, d, hd_gen, hd_zero, rfl⟩
  have h1C : (1 : G) ∈ C 0 := by
    have h0m : 0 < m := by omega
    refine ⟨1, map_one π, h0m, 1, one_mem_genSet Q, fun j hj => by omega, ?_⟩
    simp
  -- For every u in [2 r₀ M_*, (2 r₀ + 2) M_*], pick a reference (4 r₀ + 1)-fold product witness.
  have hex_ref : ∀ u : ℕ,
      u ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) →
      ∃ (P : TruncPoly F m), P ∈ pureProdSetBounded Q M_star (4 * r₀ + 1) u := by
    intro u hu
    have hu4 : u ∈ sumsetPow (4 * r₀) A₀ := hcover4 u hu
    have hu41 : u ∈ sumsetPow (4 * r₀ + 1) A₀ :=
      sumsetPow_mono_steps (zero_mem_activeValuations Q M_star) (Nat.le_succ _) hu4
    exact pureProdSetBounded_nonempty_of_mem_sumsetPow hM_lt hu41
  let lam : ℕ → G := fun u =>
    if hu : u ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) then
      let P := Classical.choose (hex_ref u hu)
      let hP := Classical.choose_spec (hex_ref u hu)
      have hu_lt : u < m := by
        have := (Finset.mem_Icc.mp hu).2
        have : (2 * r₀ + 2) * M_star ≤ (4 * r₀ + 2) * M_star :=
          Nat.mul_le_mul_right M_star (by omega)
        omega
      π (Units.mk0 (P.coeff ⟨u, hu_lt⟩) (pureProdSetBounded_coeff_ne_zero hP hu_lt))
    else 1
  -- Show any (4 r₀ + 1)-fold product with index sum u in the interval lands in lam u.
  have hlam : ∀ (a : Fin (4 * r₀ + 1) → ℕ) (c : Fin (4 * r₀ + 1) → G),
      (∀ i, a i ∈ A₀) → (∀ i, c i ∈ C (a i)) →
      (∑ i, a i) ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) →
      ∏ i, c i = lam (∑ i, a i) := by
    intro a c haA hcC huI
    set u := ∑ i, a i
    have hu_lt : u < m := by
      have := (Finset.mem_Icc.mp huI).2
      have : (2 * r₀ + 2) * M_star ≤ (4 * r₀ + 2) * M_star :=
        Nat.mul_le_mul_right M_star (by omega)
      omega
    have hex_i : ∀ i : Fin (4 * r₀ + 1), ∃ (u_i : Fˣ) (d_i : TruncPoly F m),
        π u_i = c i ∧ d_i ∈ genSet Q ∧
        (∀ j : Fin m, j.1 < a i → d_i.coeff j = 0) ∧
        ∃ ha_i : a i < m, d_i.coeff ⟨a i, ha_i⟩ = (u_i : F) := by
      intro i
      rcases hcC i with ⟨u_i, hπi, ha_i, d_i, hd_gen, hd_zero, hd_lead⟩
      exact ⟨u_i, d_i, hπi, hd_gen, hd_zero, ha_i, hd_lead⟩
    choose us ds hπ_us hds_gen hds_zero hds_lead using hex_i
    set P : TruncPoly F m := ∏ i, ds i
    have hP_mem : P ∈ pureProdSetBounded Q M_star (4 * r₀ + 1) u := by
      refine ⟨ds, a, hds_gen, fun i => (Finset.mem_Icc.mp
        (activeValuations_subset_Icc Q M_star (haA i))).2, hds_zero, ?_, rfl, rfl⟩
      intro i
      rcases hds_lead i with ⟨ha_i, hlead_i⟩
      exact ⟨ha_i, hlead_i ▸ (us i).ne_zero⟩
    have hP_lead : P.coeff ⟨u, hu_lt⟩ = ((∏ i, us i : Fˣ) : F) := by
      rw [(prod_coeff_eq_zero_and_lead (4 * r₀ + 1) ds a hds_zero).2 hu_lt]
      have hval_prod : ((∏ i, us i : Fˣ) : F) = ∏ i, (us i : F) :=
        map_prod (Units.coeHom F) us Finset.univ
      rw [hval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases hds_lead i with ⟨ha_i, hlead_i⟩
      exact hlead_i
    -- Unpack reference product P_ref at degree u.
    set P_ref : TruncPoly F m := Classical.choose (hex_ref u huI)
    have hP_ref_mem : P_ref ∈ pureProdSetBounded Q M_star (4 * r₀ + 1) u :=
      Classical.choose_spec (hex_ref u huI)
    let u_ref : Fˣ := Units.mk0 (P_ref.coeff ⟨u, hu_lt⟩)
      (pureProdSetBounded_coeff_ne_zero hP_ref_mem hu_lt)
    have hlam_eq : lam u = π u_ref := by
      simp only [lam, huI, ↓reduceDIte]
      rfl
    -- Shift both P and P_ref from degree u to w_star = (4 * r₀ + 2) * M_star.
    have hshift_mem : w_star - u ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) := by
      rcases Finset.mem_Icc.mp huI with ⟨hlo, hhi⟩
      rw [Finset.mem_Icc]
      have hw_split : w_star = 2 * r₀ * M_star + (2 * r₀ + 2) * M_star := by
        dsimp only [w_star]; ring
      omega
    obtain ⟨S_u, hS_u_mem⟩ :=
      pureProdSetBounded_nonempty_of_mem_sumsetPow hM_lt (hcover4 (w_star - u) hshift_mem)
    have hshift_lt : w_star - u < m := by omega
    have hu_le_w : u ≤ w_star := by
      rcases Finset.mem_Icc.mp huI with ⟨_, hhi⟩
      have : (2 * r₀ + 2) * M_star ≤ w_star := Nat.mul_le_mul_right M_star (by omega)
      omega
    have hsum_w : u + (w_star - u) = w_star := Nat.add_sub_cancel' hu_le_w
    have hK_eq : (4 * r₀ + 1) + 4 * r₀ = K_star := by dsimp only [K_star]; omega
    have hPS_mem : P * S_u ∈ pureProdSetBounded Q M_star K_star w_star := by
      rw [← hK_eq, ← hsum_w]
      exact pureProdSetBounded_mul hP_mem hS_u_mem
    have hPrefS_mem : P_ref * S_u ∈ pureProdSetBounded Q M_star K_star w_star := by
      rw [← hK_eq, ← hsum_w]
      exact pureProdSetBounded_mul hP_ref_mem hS_u_mem
    have hsum_lt : (⟨u, hu_lt⟩ : Fin m).1 + (⟨w_star - u, hshift_lt⟩ : Fin m).1 < m := by
      dsimp only
      omega
    have hPS_coeff : (P * S_u).coeff ⟨w_star, hw_star⟩ =
        P.coeff ⟨u, hu_lt⟩ * S_u.coeff ⟨w_star - u, hshift_lt⟩ := by
      have hidx : (⟨w_star, hw_star⟩ : Fin m) = ⟨u + (w_star - u), hsum_lt⟩ := Fin.ext hsum_w.symm
      rw [hidx]
      exact coeff_mul_lead_of_lower_zero (s := ⟨u, hu_lt⟩) (k := ⟨w_star - u, hshift_lt⟩)
        (pureProdSetBounded_coeff_zero hP_mem) (pureProdSetBounded_coeff_zero hS_u_mem) hsum_lt
    have hPrefS_coeff : (P_ref * S_u).coeff ⟨w_star, hw_star⟩ =
        P_ref.coeff ⟨u, hu_lt⟩ * S_u.coeff ⟨w_star - u, hshift_lt⟩ := by
      have hidx : (⟨w_star, hw_star⟩ : Fin m) = ⟨u + (w_star - u), hsum_lt⟩ := Fin.ext hsum_w.symm
      rw [hidx]
      exact coeff_mul_lead_of_lower_zero (s := ⟨u, hu_lt⟩) (k := ⟨w_star - u, hshift_lt⟩)
        (pureProdSetBounded_coeff_zero hP_ref_mem) (pureProdSetBounded_coeff_zero hS_u_mem) hsum_lt
    have hc1_mem : (P * S_u).coeff ⟨w_star, hw_star⟩ ∈ U_w :=
      Submodule.subset_span ⟨P * S_u, hPS_mem, rfl⟩
    have hc2_mem : (P_ref * S_u).coeff ⟨w_star, hw_star⟩ ∈ U_w :=
      Submodule.subset_span ⟨P_ref * S_u, hPrefS_mem, rfl⟩
    have hc1_ne : (P * S_u).coeff ⟨w_star, hw_star⟩ ≠ 0 :=
      pureProdSetBounded_coeff_ne_zero hPS_mem hw_star
    have hc2_ne : (P_ref * S_u).coeff ⟨w_star, hw_star⟩ ≠ 0 :=
      pureProdSetBounded_coeff_ne_zero hPrefS_mem hw_star
    have hratio_E :
        (P * S_u).coeff ⟨w_star, hw_star⟩ * ((P_ref * S_u).coeff ⟨w_star, hw_star⟩)⁻¹ ∈ E :=
      Subfield.subset_closure ⟨_, hc1_mem, _, hc2_mem, hc1_ne, hc2_ne, rfl⟩
    have hs_ne : S_u.coeff ⟨w_star - u, hshift_lt⟩ ≠ 0 :=
      pureProdSetBounded_coeff_ne_zero hS_u_mem hshift_lt
    have hcancel :
        (P * S_u).coeff ⟨w_star, hw_star⟩ * ((P_ref * S_u).coeff ⟨w_star, hw_star⟩)⁻¹ =
          ((∏ i, us i : Fˣ) : F) * (u_ref : F)⁻¹ := by
      rw [hPS_coeff, hPrefS_coeff, hP_lead]
      change (((∏ i, us i : Fˣ) : F) * S_u.coeff ⟨w_star - u, hshift_lt⟩) *
          ((u_ref : F) * S_u.coeff ⟨w_star - u, hshift_lt⟩)⁻¹ =
        ((∏ i, us i : Fˣ) : F) * (u_ref : F)⁻¹
      rw [mul_inv, mul_comm ((u_ref : F)⁻¹), ← mul_assoc, mul_assoc ((∏ i, us i : Fˣ) : F),
        mul_inv_cancel₀ hs_ne, mul_one]
    rw [hcancel] at hratio_E
    have hπ_prod : π (∏ i, us i) = π u_ref := (hπ_eq (∏ i, us i) u_ref).mpr hratio_E
    rw [hlam_eq, ← hπ_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hπ_us i).symm
  -- Apply homogeneous_coset_descent_to_twisted_tree on G = Fˣ ⧸ subfieldUnits E!
  obtain ⟨γ_bar, hγ_bar⟩ := homogeneous_coset_descent_to_twisted_tree
    M_star r₀ hM A₀ (zero_mem_activeValuations Q M_star)
    (activeValuations_subset_Icc Q M_star) hcover C hC_ne h1C lam hlam
  obtain ⟨γ, hγ_eq⟩ := QuotientGroup.mk'_surjective E_u γ_bar
  refine ⟨γ, fun x hx y hy v hv hzero hne => ?_⟩
  refine ⟨one_dvd v.1, ?_⟩
  rw [Nat.div_one]
  have hv_le : v.1 ≤ M_star := by omega
  have hvA : v.1 ∈ A₀ := mem_activeValuations_of_sub hx hy hv_le hzero hne
  let u_xy : Fˣ := Units.mk0 ((x - y).coeff v) hne
  have hu_mem : π u_xy ∈ C v.1 :=
    ⟨u_xy, rfl, v.2, x - y, sub_mem_genSet hx hy, hzero, rfl⟩
  have hcoset : π u_xy = γ_bar ^ v.1 := hγ_bar v.1 hvA (π u_xy) hu_mem
  have hπ_pow : π u_xy = π (γ ^ v.1) := by
    rw [map_pow]
    exact hcoset.trans (congrArg (· ^ v.1) hγ_eq.symm)
  have hrat : (u_xy : F) * ((γ ^ v.1 : Fˣ) : F)⁻¹ ∈ E := (hπ_eq u_xy (γ ^ v.1)).mp hπ_pow
  have hrew : ((γ⁻¹ : Fˣ) : F) ^ v.1 * (x - y).coeff v =
      (u_xy : F) * ((γ ^ v.1 : Fˣ) : F)⁻¹ := by
    change ((γ⁻¹ : Fˣ) : F) ^ v.1 * (x - y).coeff v =
      (x - y).coeff v * ((γ ^ v.1 : Fˣ) : F)⁻¹
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, mul_comm]
  rw [hrew]
  exact hrat

/-- Helper: `subspacePow (Submodule.span K S) n` is the `K`-span of `n`-fold products from `S`. -/
lemma subspacePow_span {K F : Type*} [Field K] [Field F] [Algebra K F]
    (S : Set F) :
    ∀ n : ℕ,
      subspacePow (Submodule.span K S) n =
        Submodule.span K { z : F | ∃ xs : Fin n → F, (∀ i, xs i ∈ S) ∧ z = ∏ i, xs i }
  | 0 => by
    unfold subspacePow
    congr 1
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  | n + 1 => by
    have ih := subspacePow_span (K := K) S n
    apply le_antisymm
    · unfold subspacePow
      rw [Submodule.span_le]
      rintro z ⟨a, ha, b, hb, rfl⟩
      rw [ih] at ha
      refine Submodule.span_induction
        (p := fun a _ => a * b ∈ Submodule.span K
          { w : F | ∃ xs : Fin (n + 1) → F, (∀ i, xs i ∈ S) ∧ w = ∏ i, xs i })
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨xs, hxs, rfl⟩
        refine Submodule.span_induction
          (p := fun b _ => (∏ i, xs i) * b ∈ Submodule.span K
            { w : F | ∃ xs : Fin (n + 1) → F, (∀ i, xs i ∈ S) ∧ w = ∏ i, xs i })
          ?_ ?_ ?_ ?_ hb
        · intro s hs
          apply Submodule.subset_span
          refine ⟨Fin.snoc xs s, fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ ?_ i
            · simpa using hs
            · intro j; simpa using hxs j
          · rw [Fin.prod_univ_castSucc]
            simp
        · simp
        · intro b₁ b₂ _ _ h₁ h₂
          rw [mul_add]
          exact Submodule.add_mem _ h₁ h₂
        · intro c b₁ _ h₁
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c h₁
      · simp
      · intro a₁ a₂ _ _ h₁ h₂
        rw [add_mul]
        exact Submodule.add_mem _ h₁ h₂
      · intro c a₁ _ h₁
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c h₁
    · rw [Submodule.span_le]
      rintro _ ⟨xs, hxs, rfl⟩
      rw [Fin.prod_univ_castSucc]
      apply subspacePow_mul_mem
      · rw [ih]
        exact Submodule.subset_span ⟨fun i => xs i.castSucc, fun i => hxs _, rfl⟩
      · exact Submodule.subset_span (hxs (Fin.last n))

/-- Concrete Lemma 3.4(b) on `TruncPoly F m`:
if `ratioSubfield U_wstar = ⊤`, applying `stabilizer_chain_field_generation` yields
`f = finrank K F` pure `K_field`-fold products from `{1} ∪ (Q - Q)`, all of exact valuation
`u_field`, whose `u_field`-th coefficients form a `K`-basis of `F`. -/
theorem concrete_truncPoly_ratio_descent_basis
    [Field K] [Field F] [Algebra K F] [Module.Finite K F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star r₀ : ℕ)
    (hw_star : (4 * r₀ + 2) * M_star < m)
    (hu_field : (Module.finrank K F - 1) * ((4 * r₀ + 2) * M_star) < m)
    (hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star),
      u ∈ sumsetPow (2 * r₀) (activeValuations Q M_star))
    (hE_top : ratioSubfield (homLeadSubspace K Q M_star (8 * r₀ + 1)
      ((4 * r₀ + 2) * M_star) hw_star) = ⊤) :
    let K_field := (Module.finrank K F - 1) * (8 * r₀ + 1)
    let u_field := (Module.finrank K F - 1) * ((4 * r₀ + 2) * M_star)
    ∃ (g : Fin (Module.finrank K F) → TruncPoly F m)
      (e : Module.Basis (Fin (Module.finrank K F)) K F),
      (∀ i, g i ∈ pureProdSetBounded Q M_star K_field u_field) ∧
      (∀ i, ∀ j : Fin m, j.1 < u_field → (g i).coeff j = 0) ∧
      (∀ i, (g i).coeff ⟨u_field, hu_field⟩ = e i) := by
  classical
  intro K_field u_field
  set f := Module.finrank K F
  set w_star := (4 * r₀ + 2) * M_star
  set K_star := 8 * r₀ + 1
  have hM_lt : M_star < m :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left M_star (by omega)) hw_star
  set A₀ := activeValuations Q M_star
  set L_star := leadProdCoeffSet Q M_star K_star w_star hw_star
  set U_w := homLeadSubspace K Q M_star K_star w_star hw_star
  -- Step 1: Produce a nonzero witness c₀ ∈ L_star ⊆ U_w.
  have hcover4 := sumsetPow_four_mul_covers hcover
  have hw_mem : w_star ∈ sumsetPow K_star A₀ := by
    have h1 : 2 * r₀ * M_star ∈ sumsetPow (4 * r₀) A₀ :=
      hcover4 (2 * r₀ * M_star) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_le_mul_right M_star (by omega)⟩)
    have h2 : (2 * r₀ + 2) * M_star ∈ sumsetPow (4 * r₀) A₀ :=
      hcover4 ((2 * r₀ + 2) * M_star) (Finset.mem_Icc.mpr ⟨Nat.mul_le_mul_right M_star (by omega), le_rfl⟩)
    have h8 : w_star ∈ sumsetPow (8 * r₀) A₀ := by
      have hk : 8 * r₀ = 4 * r₀ + 4 * r₀ := by omega
      have hsum : 2 * r₀ * M_star + (2 * r₀ + 2) * M_star = w_star := by
        dsimp only [w_star]; ring
      rw [hk, sumsetPow_add]
      exact Finset.mem_add.mpr ⟨2 * r₀ * M_star, h1, (2 * r₀ + 2) * M_star, h2, hsum⟩
    exact sumsetPow_mono_steps (zero_mem_activeValuations Q M_star) (by omega) h8
  obtain ⟨P₀, hP₀⟩ := pureProdSetBounded_nonempty_of_mem_sumsetPow hM_lt hw_mem
  set c₀ : F := P₀.coeff ⟨w_star, hw_star⟩
  have hc₀_ne : c₀ ≠ 0 := pureProdSetBounded_coeff_ne_zero hP₀ hw_star
  have hc₀_U : c₀ ∈ U_w := Submodule.subset_span ⟨P₀, hP₀, rfl⟩
  -- Step 2: Rescale V := c₀⁻¹ • U_w so 1 ∈ V, and verify no proper IntermediateField contains V.
  set V : Submodule K F := U_w.map (LinearMap.mulLeft K c₀⁻¹)
  have h1V : (1 : F) ∈ V := ⟨c₀, hc₀_U, inv_mul_cancel₀ hc₀_ne⟩
  have hno_sub : ∀ E' : IntermediateField K F, (∀ v ∈ V, v ∈ E') → E' = ⊤ := by
    intro E' hVE'
    have hE_le : ratioSubfield U_w ≤ E'.toSubfield := by
      unfold ratioSubfield
      rw [Subfield.closure_le]
      rintro _ ⟨c₁, hc₁, c₂, hc₂, _, hc₂_ne, rfl⟩
      have h1' : c₀⁻¹ * c₁ ∈ E'.toSubfield := hVE' (c₀⁻¹ * c₁) ⟨c₁, hc₁, rfl⟩
      have h2' : c₀⁻¹ * c₂ ∈ E'.toSubfield := hVE' (c₀⁻¹ * c₂) ⟨c₂, hc₂, rfl⟩
      have hdiv : (c₀⁻¹ * c₁) * (c₀⁻¹ * c₂)⁻¹ ∈ E'.toSubfield :=
        E'.toSubfield.mul_mem h1' (E'.toSubfield.inv_mem h2')
      have heq : (c₀⁻¹ * c₁) * (c₀⁻¹ * c₂)⁻¹ = c₁ * c₂⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm c₀⁻¹ c₁, mul_assoc, ← mul_assoc c₀⁻¹,
          inv_mul_cancel₀ hc₀_ne, one_mul]
      rwa [heq] at hdiv
    rw [hE_top] at hE_le
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    exact hE_le (Subfield.mem_top x)
  -- Step 3: Apply stabilizer_chain_field_generation to V!
  have hgenV : subspacePow V (f - 1) = ⊤ := stabilizer_chain_field_generation V h1V hno_sub
  -- Step 4: Unscale back to show leadProdCoeffSet Q M_star K_field u_field hu_field spans F.
  have hV_span : V = Submodule.span K ((fun x => c₀⁻¹ * x) '' L_star) := by
    change (Submodule.span K L_star).map (LinearMap.mulLeft K c₀⁻¹) = _
    rw [Submodule.map_span]
    rfl
  rw [hV_span, subspacePow_span] at hgenV
  have hspan_field : Submodule.span K (leadProdCoeffSet Q M_star K_field u_field hu_field) = ⊤ := by
    apply top_unique
    intro y _
    have hy_mem : (c₀⁻¹) ^ (f - 1) * y ∈
        Submodule.span K
          { z : F | ∃ xs : Fin (f - 1) → F, (∀ i, xs i ∈ (fun x => c₀⁻¹ * x) '' L_star) ∧
            z = ∏ i, xs i } := by
      rw [hgenV]
      trivial
    have hmul_top : c₀ ^ (f - 1) * ((c₀⁻¹) ^ (f - 1) * y) = y := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc₀_ne, one_pow, one_mul]
    rw [← hmul_top]
    refine Submodule.span_induction
      (p := fun z _ => c₀ ^ (f - 1) * z ∈
        Submodule.span K (leadProdCoeffSet Q M_star K_field u_field hu_field))
      ?_ ?_ ?_ ?_ hy_mem
    · rintro _ ⟨xs, hxs, rfl⟩
      have hex_y : ∀ i : Fin (f - 1), ∃ P : TruncPoly F m,
          P ∈ pureProdSetBounded Q M_star K_star w_star ∧ c₀⁻¹ * P.coeff ⟨w_star, hw_star⟩ = xs i := by
        intro i
        rcases hxs i with ⟨y_i, ⟨P_i, hP_i, rfl⟩, hEq⟩
        exact ⟨P_i, hP_i, hEq⟩
      choose Ps hPs hPs_eq using hex_y
      have hprod_eq : c₀ ^ (f - 1) * ∏ i : Fin (f - 1), xs i =
          (∏ i : Fin (f - 1), Ps i).coeff ⟨u_field, hu_field⟩ := by
        have hxs_prod : ∏ i : Fin (f - 1), xs i =
            (c₀⁻¹) ^ (f - 1) * ∏ i : Fin (f - 1), (Ps i).coeff ⟨w_star, hw_star⟩ := by
          have h1 : ∏ i : Fin (f - 1), xs i =
              ∏ i : Fin (f - 1), (c₀⁻¹ * (Ps i).coeff ⟨w_star, hw_star⟩) :=
            Finset.prod_congr rfl fun i _ => (hPs_eq i).symm
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hxs_prod, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc₀_ne, one_pow, one_mul]
        have hsum_w : (∑ _i : Fin (f - 1), w_star) = u_field := by
          simp [u_field, f, w_star, Finset.sum_const, smul_eq_mul]
        have hlead := (prod_coeff_eq_zero_and_lead (f - 1) Ps (fun _ => w_star)
          (fun i => pureProdSetBounded_coeff_zero (hPs i))).2 (by rw [hsum_w]; exact hu_field)
        have hidx : (⟨∑ _i : Fin (f - 1), w_star, by rw [hsum_w]; exact hu_field⟩ : Fin m) =
            ⟨u_field, hu_field⟩ := Fin.ext hsum_w
        rw [hidx] at hlead
        exact hlead.symm
      rw [hprod_eq]
      exact Submodule.subset_span ⟨∏ i, Ps i, pureProdSetBounded_fin_prod (f - 1) Ps hPs, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ha
  -- Step 5: Extract a K-basis e : Module.Basis (Fin f) K F from leadProdCoeffSet.
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ :=
    exists_linearIndependent K (leadProdCoeffSet Q M_star K_field u_field hu_field)
  have hB_top : Submodule.span K B = ⊤ := hB_span.trans hspan_field
  let b₀ : Module.Basis B K F := Module.Basis.mk hB_li (by rw [Subtype.range_coe_subtype]; exact hB_top.ge)
  have : Finite B := Module.Finite.finite_basis b₀
  have : Fintype B := Fintype.ofFinite B
  have hB_card : Fintype.card B = f := (Module.finrank_eq_card_basis b₀).symm
  let e_idx : B ≃ Fin f := Fintype.equivFinOfCardEq hB_card
  let e : Module.Basis (Fin f) K F := b₀.reindex e_idx
  have he_mem : ∀ i : Fin f, e i ∈ leadProdCoeffSet Q M_star K_field u_field hu_field := by
    intro i
    dsimp only [e]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hB_sub (e_idx.symm i).2
  choose g hg_mem hg_lead using he_mem
  exact ⟨g, e, hg_mem, fun i => pureProdSetBounded_coeff_zero (hg_mem i), hg_lead⟩

/-- Full concrete Lemma 3.4 dichotomy on `TruncPoly F m`:
either `E ≠ ⊤` and `Q` lies in a concrete twisted valuation tree `isTwistedValuationTree 1 E γ (M_* + 1) Q`,
or `E = ⊤` and there exist `f = finrank K F` pure `K_field`-fold products from `{1} ∪ (Q - Q)`
of exact valuation `u_field` whose `u_field`-th coefficients form a `K`-basis of `F`. -/
theorem concrete_truncPoly_ratio_descent
    [Field K] [Field F] [Algebra K F] [Module.Finite K F] [DecidableEq F]
    (Q : Finset (TruncPoly F m)) (M_star r₀ : ℕ)
    (hM : 1 ≤ M_star) (hw_star : (4 * r₀ + 2) * M_star < m)
    (hu_field : (Module.finrank K F - 1) * ((4 * r₀ + 2) * M_star) < m)
    (hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star),
      u ∈ sumsetPow (2 * r₀) (activeValuations Q M_star)) :
    let w_star := (4 * r₀ + 2) * M_star
    let K_star := 8 * r₀ + 1
    let E := ratioSubfield (homLeadSubspace K Q M_star K_star w_star hw_star)
    let K_field := (Module.finrank K F - 1) * K_star
    let u_field := (Module.finrank K F - 1) * w_star
    (E ≠ ⊤ ∧ ∃ γ : Fˣ, isTwistedValuationTree 1 E γ (M_star + 1) Q) ∨
    (E = ⊤ ∧
      ∃ (g : Fin (Module.finrank K F) → TruncPoly F m)
        (e : Module.Basis (Fin (Module.finrank K F)) K F),
        (∀ i, g i ∈ pureProdSetBounded Q M_star K_field u_field) ∧
        (∀ i, ∀ j : Fin m, j.1 < u_field → (g i).coeff j = 0) ∧
        (∀ i, (g i).coeff ⟨u_field, hu_field⟩ = e i)) := by
  intro w_star K_star E K_field u_field
  by_cases hE : E = ⊤
  · right
    exact ⟨hE, concrete_truncPoly_ratio_descent_basis Q M_star r₀ hw_star hu_field hcover hE⟩
  · left
    exact ⟨hE, concrete_truncPoly_ratio_descent_tree Q M_star r₀ hM hw_star hcover⟩

lemma pureProdSetBounded_mono_bound [CommRing F] [DecidableEq F]
    {Q : Finset (TruncPoly F m)} {M₁ M₂ k u : ℕ} (hM : M₁ ≤ M₂) :
    pureProdSetBounded Q M₁ k u ⊆ pureProdSetBounded Q M₂ k u := by
  rintro P ⟨ds, vs, hgen, hle, hzero, hne, hsum, rfl⟩
  exact ⟨ds, vs, hgen, fun i => le_trans (hle i) hM, hzero, hne, hsum, rfl⟩

/-- Pure `k`-fold product dimension bound directly from a uniform bound `B_diff` on
quotient differences `b₁ * b₂⁻¹ - b₃ * b₄⁻¹` (`bᵢ ∈ Bstar`). -/
theorem concrete_quotient_pureProd_dim_bound_of_diff
    [Field K] [Field F] [Algebra K F] [Module.Finite K F] [DecidableEq F]
    (H : Submodule K (TruncPoly F m))
    (Bstar : Finset (TruncPoly F m)ˣ) (B_diff M_star k u : ℕ)
    (hdiff : ∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar, ∀ b₃ ∈ Bstar, ∀ b₄ ∈ Bstar,
      Module.finrank K
        (H ⊔ mulSub
          (((b₁ * b₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) -
            ((b₃ * b₄⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)) H :
          Submodule K (TruncPoly F m)) -
        Module.finrank K H ≤ B_diff)
    {P : TruncPoly F m}
    (hP : P ∈ pureProdSetBounded (unitQuotientFinset Bstar) M_star k u) :
    Module.finrank K (H ⊔ mulSub P H : Submodule K (TruncPoly F m)) - Module.finrank K H ≤
      k * B_diff := by
  rcases hP with ⟨ds, _, hds_gen, _, _, _, _, rfl⟩
  have hprod : ∏ i : Fin k, ds i = (List.ofFn ds).prod := (List.prod_ofFn (f := ds)).symm
  rw [hprod]
  have hbound := submodularity_mul_prod_uniform_bound H (List.ofFn ds) B_diff (by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    have hmem := hds_gen i
    unfold genSet at hmem
    rcases Finset.mem_insert.mp hmem with h1 | hsub
    · rw [h1, mulSub_one, sup_idem, Nat.sub_self]
      exact Nat.zero_le _
    · rcases Finset.mem_image.mp hsub with ⟨⟨q₁, q₂⟩, hq_prod, hq_eq⟩
      rcases Finset.mem_product.mp hq_prod with ⟨hq₁, hq₂⟩
      rcases Finset.mem_image.mp hq₁ with ⟨⟨b₁, b₂⟩, hb₁₂, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨⟨b₃, b₄⟩, hb₃₄, rfl⟩
      rcases Finset.mem_product.mp hb₁₂ with ⟨hb₁, hb₂⟩
      rcases Finset.mem_product.mp hb₃₄ with ⟨hb₃, hb₄⟩
      rw [← hq_eq]
      exact hdiff b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄)
  simpa only [List.length_ofFn] using hbound

/-- Wiring Sections 1, 2, and 3 together: for any pure `k`-fold product `P ∈ pureProdSetBounded (unitQuotientFinset Bstar) M_star k u`,
its dimension growth on `H` is bounded by `k * (4 * k₀)` whenever `Bstar` has rescaled growth `≤ k₀`. -/
theorem concrete_quotient_pureProd_dim_bound
    [Field K] [Field F] [Algebra K F] [Module.Finite K F] [DecidableEq F]
    (H : Submodule K (TruncPoly F m))
    (Bstar : Finset (TruncPoly F m)ˣ) (bstar : (TruncPoly F m)ˣ) (k₀ M_star k u : ℕ)
    (hB : ∀ b ∈ Bstar,
      Module.finrank K
        (H ⊔ mulSub ((bstar⁻¹ * b : (TruncPoly F m)ˣ) : TruncPoly F m) H :
          Submodule K (TruncPoly F m)) -
        Module.finrank K H ≤ k₀)
    {P : TruncPoly F m}
    (hP : P ∈ pureProdSetBounded (unitQuotientFinset Bstar) M_star k u) :
    Module.finrank K (H ⊔ mulSub P H : Submodule K (TruncPoly F m)) - Module.finrank K H ≤
      k * (4 * k₀) :=
  concrete_quotient_pureProd_dim_bound_of_diff H Bstar (4 * k₀) M_star k u
    (quotient_set_submodularity H (Bstar : Set (TruncPoly F m)ˣ) bstar k₀ (fun b hb => hB b hb)).2 hP

end ConcreteLemma34

/-! ### Section 4: Concrete Step 1 Bridge Actually Consuming `GGMT_PFR_Prop` -/

section ConcreteStep1PFRBridge

/-- Scalar multiplication by `c : ZMod p` on `TruncPoly F m` coincides with `c.val`-fold
natural-number addition `c.val • x`, and `p • x = 0` via `truncPoly_nsmul_char_eq_zero`. -/
lemma zmod_smul_eq_val_nsmul
    {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p] [Algebra (ZMod p) F]
    {m : ℕ} (c : ZMod p) (x : TruncPoly F m) :
    c • x = c.val • x ∧ p • x = 0 := by
  refine ⟨?_, truncPoly_nsmul_char_eq_zero x⟩
  ext k
  rw [TruncPoly.smul_coeff, Algebra.smul_def]
  have hc : algebraMap (ZMod p) F c = (c.val : F) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact map_natCast (algebraMap (ZMod p) F) c.val
  rw [hc, ← nsmul_eq_mul]
  rfl

/-- Convert any additive subgroup `H : AddSubgroup (TruncPoly F m)` in characteristic `p`
into a `ZMod p`-submodule `Submodule (ZMod p) (TruncPoly F m)`. -/
def addSubgroupToZModSubmodule
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p] [Algebra (ZMod p) F]
    {m : ℕ} (H : AddSubgroup (TruncPoly F m)) :
    Submodule (ZMod p) (TruncPoly F m) where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    rw [(zmod_smul_eq_val_nsmul c x).1]
    exact H.nsmul_mem hx c.val

/-- Coset pigeonholing: if `X` is nonempty and covered by `T + H`, then some translate `t ∈ T`
captures a subset `D ⊆ H` with `t + D ⊆ X` and `|X| ≤ |T| * |D|`. -/
lemma pigeonhole_coset_subset
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (X T : Finset G) (hX : X.Nonempty)
    (hcov : ∀ x ∈ X, ∃ t ∈ T, ∃ h ∈ H, x = t + h) :
    ∃ t ∈ T, ∃ D : Finset G,
      (∀ d ∈ D, d ∈ H) ∧
      (∀ d ∈ D, t + d ∈ X) ∧
      X.card ≤ T.card * D.card := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨t₀, ht₀, _, _, _⟩ := hcov x₀ hx₀
  have hT_ne : T.Nonempty := ⟨t₀, ht₀⟩
  let f : G → ℕ := fun t => (X.filter (fun x => x - t ∈ H)).card
  have hsub : X ⊆ T.biUnion (fun t => X.filter (fun x => x - t ∈ H)) := by
    intro x hx
    obtain ⟨t, ht, h, hh, rfl⟩ := hcov x hx
    refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    simpa [add_sub_cancel_left] using hh
  have hsum_ge : X.card ≤ ∑ t ∈ T, f t :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  obtain ⟨t, htT, ht_max⟩ := Finset.exists_max_image T f hT_ne
  have hle_mul : X.card ≤ T.card * f t := by
    calc
      X.card ≤ ∑ t' ∈ T, f t' := hsum_ge
      _ ≤ ∑ _t' ∈ T, f t := Finset.sum_le_sum fun t' ht' => ht_max t' ht'
      _ = T.card * f t := by simp [Finset.sum_const, smul_eq_mul]
  let D : Finset G := (X.filter (fun x => x - t ∈ H)).image (fun x => x - t)
  have hD_card : D.card = f t :=
    Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  refine ⟨t, htT, D, ?_, ?_, hD_card ▸ hle_mul⟩
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rw [add_sub_cancel]
    exact (Finset.mem_filter.mp hx).1

/-- 3-line Grassmann triangle inequality for unit-rescaled subspace growth:
for any two `K`-submodules `H₁, H₂ ≤ A` and units `bstar, b : Aˣ`,
`dim(H₁ ⊔ (bstar⁻¹ * b) H₁) - dim H₁ ≤ (dim(H₁ ⊔ bstar H₂) - dim(bstar H₂)) + (dim(H₁ ⊔ b H₂) - dim H₁)`. -/
theorem grassmann_unit_rescale_subspace_growth
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H₁ H₂ : Submodule K A) (bstar b : Aˣ) :
    Module.finrank K (H₁ ⊔ mulSub ((bstar⁻¹ * b : Aˣ) : A) H₁ : Submodule K A) -
      Module.finrank K H₁ ≤
    (Module.finrank K (H₁ ⊔ mulSub (bstar : A) H₂ : Submodule K A) -
      Module.finrank K (mulSub (bstar : A) H₂ : Submodule K A)) +
    (Module.finrank K (H₁ ⊔ mulSub (b : A) H₂ : Submodule K A) -
      Module.finrank K H₁) := by
  let v : Aˣ := bstar * b⁻¹
  have hv_inv : v⁻¹ = bstar⁻¹ * b := by
    dsimp only [v]
    rw [mul_inv, inv_inv, mul_comm]
  have hinv_eq :
      Module.finrank K (H₁ ⊔ mulSub ((bstar⁻¹ * b : Aˣ) : A) H₁ : Submodule K A) =
        Module.finrank K (H₁ ⊔ mulSub (v : A) H₁ : Submodule K A) := by
    rw [← hv_inv]
    exact finrank_add_mul_inv_eq H₁ v
  set X₁ : Submodule K A := H₁ ⊔ mulSub (bstar : A) H₂
  set X₂ : Submodule K A := mulSub (v : A) H₁ ⊔ mulSub (bstar : A) H₂
  have hX₂_dim :
      Module.finrank K X₂ = Module.finrank K (H₁ ⊔ mulSub (b : A) H₂ : Submodule K A) := by
    let e := mulUnitLinearEquiv (K := K) (v⁻¹)
    have hmap : X₂.map e.toLinearMap = H₁ ⊔ mulSub (b : A) H₂ := by
      rw [Submodule.map_sup]
      have h1 : (mulSub (v : A) H₁).map e.toLinearMap = H₁ := by
        change mulSub ((v⁻¹ : Aˣ) : A) (mulSub (v : A) H₁) = H₁
        rw [mulSub_mulSub, Units.inv_mul, mulSub_one]
      have h2 : (mulSub (bstar : A) H₂).map e.toLinearMap = mulSub (b : A) H₂ := by
        change mulSub ((v⁻¹ : Aˣ) : A) (mulSub (bstar : A) H₂) = mulSub (b : A) H₂
        rw [mulSub_mulSub, ← Units.val_mul]
        have hvb : v⁻¹ * bstar = b := by
          rw [hv_inv, mul_comm bstar⁻¹ b, mul_assoc, inv_mul_cancel, mul_one]
        rw [hvb]
      rw [h1, h2]
    have heq := (Submodule.equivMapOfInjective e.toLinearMap e.injective X₂).finrank_eq
    rwa [hmap] at heq
  have hle_sup : H₁ ⊔ mulSub (v : A) H₁ ≤ X₁ ⊔ X₂ :=
    sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have hle_inf : mulSub (bstar : A) H₂ ≤ X₁ ⊓ X₂ := le_inf le_sup_right le_sup_right
  have h1 : Module.finrank K (H₁ ⊔ mulSub (v : A) H₁ : Submodule K A) ≤
      Module.finrank K (X₁ ⊔ X₂ : Submodule K A) := Submodule.finrank_mono hle_sup
  have h2 : Module.finrank K (mulSub (bstar : A) H₂ : Submodule K A) ≤
      Module.finrank K (X₁ ⊓ X₂ : Submodule K A) := Submodule.finrank_mono hle_inf
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq X₁ X₂
  have h4 : Module.finrank K (mulSub (bstar : A) H₂ : Submodule K A) ≤ Module.finrank K X₁ :=
    Submodule.finrank_mono le_sup_right
  have h5 : Module.finrank K H₁ ≤ Module.finrank K (H₁ ⊔ mulSub (b : A) H₂ : Submodule K A) :=
    Submodule.finrank_mono le_sup_left
  omega

/-- Concrete Step 1 bridge actually consuming `GGMT_PFR_Prop`:
invokes `hPFR` TWICE (on `A₁₀` and `A₂₁`), converts the resulting additive subgroups to
`ZMod p`-submodules via `addSubgroupToZModSubmodule` (using `truncPoly_nsmul_char_eq_zero`),
pigeonholes translates `D_b^(1) ⊆ H₁, D_b^(2) ⊆ H₂`, applies `direct_sum_fiber_card_bound`
(`DirectSumFiber.lean`) to bound both `dim(H₁ ⊔ b H₂) - dim H₁` and `dim(H₁ ⊔ b H₂) - dim(b H₂)`
by `k₀'`, and applies `grassmann_unit_rescale_subspace_growth` to conclude
`dim(H₁ ⊔ (bstar⁻¹ * b) H₁) - dim H₁ ≤ 2 * k₀'` for every `b ∈ Bstar`. -/
theorem step1_pfr_double_subspace_to_growth
    (hPFR : GGMT_PFR_Prop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
        [Algebra (ZMod p) F] (m : ℕ)
        (A₁₀ A₂₁ : Finset (TruncPoly F m)) (K M_int L_diff : ℝ),
        A₁₀.Nonempty → A₂₁.Nonempty → 1 ≤ K → 1 ≤ M_int → 1 ≤ L_diff →
        ((A₁₀ + A₁₀).card : ℝ) ≤ K * (A₁₀.card : ℝ) →
        ((A₂₁ + A₂₁).card : ℝ) ≤ K * (A₂₁.card : ℝ) →
        ∀ (Bstar : Finset (TruncPoly F m)ˣ) (bstar : (TruncPoly F m)ˣ),
          bstar ∈ Bstar →
          (∀ b ∈ Bstar, ∃ (A' A'' : Finset (TruncPoly F m)),
            (A' ∩ A₁₀).Nonempty ∧ (A'' ∩ A₂₁).Nonempty ∧
            (A₁₀.card : ℝ) ≤ M_int * ((A' ∩ A₁₀).card : ℝ) ∧
            (A₂₁.card : ℝ) ≤ M_int * ((A'' ∩ A₂₁).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A' ∩ A₁₀).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A'' ∩ A₂₁).card : ℝ)) →
          let k₀' : ℕ := Nat.floor
            (Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ))
          ∃ (H₁ H₂ : Submodule (ZMod p) (TruncPoly F m)),
            Nat.card H₁ ≤ A₁₀.card ∧
            Nat.card H₂ ≤ A₂₁.card ∧
            (∃ (x₀ : TruncPoly F m) (D₀ : Finset (TruncPoly F m)),
              (∀ d ∈ D₀, d ∈ H₁) ∧ (∀ d ∈ D₀, x₀ + d ∈ A₁₀) ∧
              (A₁₀.card : ℝ) ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) * (D₀.card : ℝ)) ∧
            (∀ b ∈ Bstar,
              Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
                Module.finrank (ZMod p) H₁ ≤ k₀' ∧
              Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
                Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) ≤ k₀') ∧
            (∀ b ∈ Bstar,
              Module.finrank (ZMod p)
                (H₁ ⊔ mulSub ((bstar⁻¹ * b : (TruncPoly F m)ˣ) : TruncPoly F m) H₁ :
                  Submodule (ZMod p) (TruncPoly F m)) -
                Module.finrank (ZMod p) H₁ ≤ 2 * k₀') := by
  classical
  obtain ⟨C, hC_pos, hPFR_apply⟩ := hPFR
  refine ⟨C, hC_pos, ?_⟩
  intro p hp F _ _ _ _ _ m A₁₀ A₂₁ K M_int L_diff
    hA₁₀_ne hA₂₁_ne hK hM_int hL_diff hA₁₀_doub hA₂₁_doub Bstar bstar hbstar hB_wit k₀'
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  -- Invoke GGMT PFR ONCE on A₁₀ and ONCE on A₂₁.
  obtain ⟨H₁_add, T₁, hH₁_card, hT₁_card, hA₁₀_cov⟩ :=
    hPFR_apply p F m A₁₀ K hA₁₀_ne hK hA₁₀_doub
  obtain ⟨H₂_add, T₂, hH₂_card, hT₂_card, hA₂₁_cov⟩ :=
    hPFR_apply p F m A₂₁ K hA₂₁_ne hK hA₂₁_doub
  let H₁ : Submodule (ZMod p) (TruncPoly F m) := addSubgroupToZModSubmodule p H₁_add
  let H₂ : Submodule (ZMod p) (TruncPoly F m) := addSubgroupToZModSubmodule p H₂_add
  have hH₁_le : Nat.card H₁ ≤ A₁₀.card := hH₁_card
  have hH₂_le : Nat.card H₂ ≤ A₂₁.card := hH₂_card
  -- Helper: from (p : ℝ) ^ d ≤ R_bound, deduce d ≤ k₀'.
  set R_bound : ℝ := (2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff
  have h2K_pos : (0 : ℝ) < 2 * K := by linarith
  have hR_pos : 0 < R_bound := by
    dsimp only [R_bound]
    positivity
  have hpow_to_floor : ∀ d : ℕ, (p : ℝ) ^ d ≤ R_bound → d ≤ k₀' := by
    intro d hd
    have hlog_le : Real.log ((p : ℝ) ^ d) ≤ Real.log R_bound :=
      Real.log_le_log (pow_pos (by linarith) d) hd
    rw [Real.log_pow] at hlog_le
    have hdiv_le : (d : ℝ) ≤ Real.log R_bound / Real.log (p : ℝ) :=
      (le_div_iff₀ hlogp_pos).mpr hlog_le
    exact Nat.le_floor hdiv_le
  -- Bound both dimension increments for every b ∈ Bstar via pigeonholing + direct_sum_fiber_card_bound.
  have hfiber_both : ∀ b ∈ Bstar,
      Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H₁ ≤ k₀' ∧
      Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) ≤ k₀' := by
    intro b hb
    obtain ⟨A', A'', hX_ne, hY_ne, hX_int, hY_int, hdiff_X, hdiff_Y⟩ := hB_wit b hb
    set X := A' ∩ A₁₀
    set Y := A'' ∩ A₂₁
    -- Pigeonhole translates t₁ ∈ T₁, t₂ ∈ T₂ yielding D₁ ⊆ H₁_add, D₂ ⊆ H₂_add.
    obtain ⟨t₁, _, D₁, hD₁_mem, hD₁_sub, hX_le⟩ :=
      pigeonhole_coset_subset H₁_add X T₁ hX_ne (fun x hx => hA₁₀_cov x (Finset.mem_inter.mp hx).2)
    obtain ⟨t₂, _, D₂, hD₂_mem, hD₂_sub, hY_le⟩ :=
      pigeonhole_coset_subset H₂_add Y T₂ hY_ne (fun y hy => hA₂₁_cov y (Finset.mem_inter.mp hy).2)
    -- Map D₂ to S₂ := (-b) • D₂ ⊆ b H₂.
    set bH₂_add : AddSubgroup (TruncPoly F m) := H₂_add.map (AddMonoidHom.mulLeft b.val)
    let S₂ : Finset (TruncPoly F m) := D₂.image (fun d => -(b.val * d))
    have hS₂_mem : ∀ y ∈ S₂, y ∈ bH₂_add := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      refine ⟨-d, H₂_add.neg_mem (hD₂_mem d hd), ?_⟩
      change b.val * (-d) = -(b.val * d)
      exact mul_neg b.val d
    have hS₂_card : S₂.card = D₂.card := by
      refine Finset.card_image_of_injective D₂ fun d₁ d₂ h => ?_
      have hmul : b.val * d₁ = b.val * d₂ := neg_inj.mp h
      exact (mulUnitLinearEquiv (K := ZMod p) b).injective hmul
    -- Embed D₁ + S₂ into A' - b • A'' via translation by (t₁ - b * t₂).
    have hsum_card : (D₁ + S₂).card ≤ (A' - A''.image (b.val * ·)).card := by
      let shift : TruncPoly F m → TruncPoly F m := fun z => (t₁ - b.val * t₂) + z
      have hshift_inj : Function.Injective shift := fun _ _ h => add_left_cancel h
      have hshift_sub : (D₁ + S₂).image shift ⊆ A' - A''.image (b.val * ·) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases Finset.mem_add.mp hz with ⟨d₁, hd₁, s₂, hs₂, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨d₂, hd₂, rfl⟩
        refine Finset.mem_sub.mpr ⟨t₁ + d₁, (Finset.mem_inter.mp (hD₁_sub d₁ hd₁)).1,
          b.val * (t₂ + d₂),
          Finset.mem_image.mpr ⟨t₂ + d₂, (Finset.mem_inter.mp (hD₂_sub d₂ hd₂)).1, rfl⟩, ?_⟩
        dsimp only [shift]
        ring
      calc
        (D₁ + S₂).card = ((D₁ + S₂).image shift).card :=
          (Finset.card_image_of_injective _ hshift_inj).symm
        _ ≤ (A' - A''.image (b.val * ·)).card := Finset.card_le_card hshift_sub
    -- Apply direct_sum_fiber_card_bound to (H₁_add, bH₂_add, D₁, S₂).
    have hfib := direct_sum_fiber_card_bound H₁_add bH₂_add D₁ S₂ hD₁_mem hS₂_mem
    -- Relate cardinalities to p ^ finrank.
    have hsup_eq :
        (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)).toAddSubgroup =
          H₁_add ⊔ bH₂_add := by
      rw [Submodule.sup_toAddSubgroup, toAddSubgroup_map_mulLeft]
      rfl
    have hcard_sup :
        Nat.card (H₁_add ⊔ bH₂_add : AddSubgroup (TruncPoly F m)) =
          p ^ Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) := by
      have h1 : Nat.card (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) =
          Nat.card (H₁_add ⊔ bH₂_add : AddSubgroup (TruncPoly F m)) := by
        rw [← hsup_eq]; rfl
      rw [← h1, natCard_submodule_eq_pow_finrank, ZMod.card p]
    have hcard_H₁ : Nat.card H₁_add = p ^ Module.finrank (ZMod p) H₁ := by
      have h1 : Nat.card H₁ = Nat.card H₁_add := rfl
      rw [← h1, natCard_submodule_eq_pow_finrank, ZMod.card p]
    have hcard_bH₂ :
        Nat.card bH₂_add =
          p ^ Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) := by
      have h1 : Nat.card (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) =
          Nat.card bH₂_add := by
        have hsub : (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)).toAddSubgroup = bH₂_add := by
          rw [toAddSubgroup_map_mulLeft]; rfl
        rw [← hsub]; rfl
      rw [← h1, natCard_submodule_eq_pow_finrank, ZMod.card p]
    have hcard_bH₂_eq_H₂ : Nat.card bH₂_add = Nat.card H₂_add := by
      rw [hcard_bH₂, finrank_mulSub_unit_eq H₂ b]
      have h1 : Nat.card H₂ = Nat.card H₂_add := rfl
      rw [← h1, natCard_submodule_eq_pow_finrank, ZMod.card p]
    -- Common real inequalities.
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX_ne)
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY_ne)
    have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hX_pos hY_pos
    have hX_real : (X.card : ℝ) ≤ (T₁.card : ℝ) * (D₁.card : ℝ) := by exact_mod_cast hX_le
    have hY_real : (Y.card : ℝ) ≤ (T₂.card : ℝ) * (D₂.card : ℝ) := by exact_mod_cast hY_le
    have hsum_real : ((D₁ + S₂).card : ℝ) ≤ ((A' - A''.image (b.val * ·)).card : ℝ) := by
      exact_mod_cast hsum_card
    have hT_prod : (T₁.card : ℝ) * (T₂.card : ℝ) ≤ (2 * K) ^ (2 * C * (p : ℝ) ^ 3) := by
      have hT₁_nn : (0 : ℝ) ≤ (T₁.card : ℝ) := Nat.cast_nonneg _
      have hT₂_nn : (0 : ℝ) ≤ (T₂.card : ℝ) := Nat.cast_nonneg _
      have hpow_nn : 0 ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) := Real.rpow_nonneg h2K_pos.le _
      calc
        (T₁.card : ℝ) * (T₂.card : ℝ)
            ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) * (2 * K) ^ (C * (p : ℝ) ^ 3) :=
              mul_le_mul hT₁_card hT₂_card hT₂_nn hpow_nn
        _ = (2 * K) ^ (C * (p : ℝ) ^ 3 + C * (p : ℝ) ^ 3) := (Real.rpow_add h2K_pos _ _).symm
        _ = (2 * K) ^ (2 * C * (p : ℝ) ^ 3) := by congr 1; ring
    have hT₁T₂_nn : 0 ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := by positivity
    rw [hS₂_card] at hfib
    -- Factor out |H₁| and |bH₂| respectively to bound both dimension increments.
    constructor
    · set d₁ := Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
          Module.finrank (ZMod p) H₁
      have hle_dim : Module.finrank (ZMod p) H₁ ≤
          Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) :=
        Submodule.finrank_mono le_sup_left
      have hpow_split :
          (Nat.card (H₁_add ⊔ bH₂_add : AddSubgroup (TruncPoly F m)) : ℝ) =
            (Nat.card H₁_add : ℝ) * (p : ℝ) ^ d₁ := by
        rw [hcard_sup, hcard_H₁]
        have hadd : Module.finrank (ZMod p) H₁ + d₁ =
            Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) :=
          Nat.add_sub_of_le hle_dim
        rw [← hadd, pow_add]
        push_cast
        rfl
      have hH₁_pos : (0 : ℝ) < (Nat.card H₁_add : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hstep1 :
          (D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₁ ≤
            (Nat.card H₂_add : ℝ) * ((D₁ + S₂).card : ℝ) := by
        have hmul :
            (Nat.card H₁_add : ℝ) * ((D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₁) ≤
              (Nat.card H₁_add : ℝ) * ((Nat.card H₂_add : ℝ) * ((D₁ + S₂).card : ℝ)) := by
          rw [hpow_split, hcard_bH₂_eq_H₂] at hfib
          linarith
        exact le_of_mul_le_mul_left hmul hH₁_pos
      have hH₂_real : (Nat.card H₂_add : ℝ) ≤ (A₂₁.card : ℝ) := by exact_mod_cast hH₂_card
      have hbound_prod :
          (X.card : ℝ) * (Y.card : ℝ) * (p : ℝ) ^ d₁ ≤ R_bound * ((X.card : ℝ) * (Y.card : ℝ)) := by
        calc
          (X.card : ℝ) * (Y.card : ℝ) * (p : ℝ) ^ d₁
              ≤ ((T₁.card : ℝ) * (D₁.card : ℝ)) * ((T₂.card : ℝ) * (D₂.card : ℝ)) * (p : ℝ) ^ d₁ := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) d₁)
                exact mul_le_mul hX_real hY_real hY_pos.le (by positivity)
          _ = ((T₁.card : ℝ) * (T₂.card : ℝ)) * ((D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₁) := by ring
          _ ≤ ((T₁.card : ℝ) * (T₂.card : ℝ)) * ((Nat.card H₂_add : ℝ) * ((D₁ + S₂).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep1 hT₁T₂_nn
          _ ≤ (2 * K) ^ (2 * C * (p : ℝ) ^ 3) *
                ((M_int * (Y.card : ℝ)) * (L_diff * (X.card : ℝ))) := by
                refine mul_le_mul hT_prod ?_ (by positivity) (Real.rpow_nonneg h2K_pos.le _)
                exact mul_le_mul (hH₂_real.trans hY_int) (hsum_real.trans hdiff_X)
                  (Nat.cast_nonneg _) (by positivity)
          _ = R_bound * ((X.card : ℝ) * (Y.card : ℝ)) := by dsimp only [R_bound]; ring
      have hpow_le : (p : ℝ) ^ d₁ ≤ R_bound := by
        rw [mul_comm R_bound] at hbound_prod
        exact le_of_mul_le_mul_left hbound_prod hXY_pos
      exact hpow_to_floor d₁ hpow_le
    · set d₂ := Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) -
          Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m))
      have hle_dim : Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) ≤
          Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) :=
        Submodule.finrank_mono le_sup_right
      have hpow_split :
          (Nat.card (H₁_add ⊔ bH₂_add : AddSubgroup (TruncPoly F m)) : ℝ) =
            (Nat.card bH₂_add : ℝ) * (p : ℝ) ^ d₂ := by
        rw [hcard_sup, hcard_bH₂]
        have hadd : Module.finrank (ZMod p) (mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) + d₂ =
            Module.finrank (ZMod p) (H₁ ⊔ mulSub b.val H₂ : Submodule (ZMod p) (TruncPoly F m)) :=
          Nat.add_sub_of_le hle_dim
        rw [← hadd, pow_add]
        push_cast
        rfl
      have hbH₂_pos : (0 : ℝ) < (Nat.card bH₂_add : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hstep2 :
          (D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₂ ≤
            (Nat.card H₁_add : ℝ) * ((D₁ + S₂).card : ℝ) := by
        have hmul :
            (Nat.card bH₂_add : ℝ) * ((D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₂) ≤
              (Nat.card bH₂_add : ℝ) * ((Nat.card H₁_add : ℝ) * ((D₁ + S₂).card : ℝ)) := by
          rw [hpow_split] at hfib
          linarith
        exact le_of_mul_le_mul_left hmul hbH₂_pos
      have hH₁_real : (Nat.card H₁_add : ℝ) ≤ (A₁₀.card : ℝ) := by exact_mod_cast hH₁_card
      have hbound_prod :
          (X.card : ℝ) * (Y.card : ℝ) * (p : ℝ) ^ d₂ ≤ R_bound * ((X.card : ℝ) * (Y.card : ℝ)) := by
        calc
          (X.card : ℝ) * (Y.card : ℝ) * (p : ℝ) ^ d₂
              ≤ ((T₁.card : ℝ) * (D₁.card : ℝ)) * ((T₂.card : ℝ) * (D₂.card : ℝ)) * (p : ℝ) ^ d₂ := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) d₂)
                exact mul_le_mul hX_real hY_real hY_pos.le (by positivity)
          _ = ((T₁.card : ℝ) * (T₂.card : ℝ)) * ((D₁.card : ℝ) * (D₂.card : ℝ) * (p : ℝ) ^ d₂) := by ring
          _ ≤ ((T₁.card : ℝ) * (T₂.card : ℝ)) * ((Nat.card H₁_add : ℝ) * ((D₁ + S₂).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep2 hT₁T₂_nn
          _ ≤ (2 * K) ^ (2 * C * (p : ℝ) ^ 3) *
                ((M_int * (X.card : ℝ)) * (L_diff * (Y.card : ℝ))) := by
                refine mul_le_mul hT_prod ?_ (by positivity) (Real.rpow_nonneg h2K_pos.le _)
                exact mul_le_mul (hH₁_real.trans hX_int) (hsum_real.trans hdiff_Y)
                  (Nat.cast_nonneg _) (by positivity)
          _ = R_bound * ((X.card : ℝ) * (Y.card : ℝ)) := by dsimp only [R_bound]; ring
      have hpow_le : (p : ℝ) ^ d₂ ≤ R_bound := by
        rw [mul_comm R_bound] at hbound_prod
        exact le_of_mul_le_mul_left hbound_prod hXY_pos
      exact hpow_to_floor d₂ hpow_le
  -- Pigeonhole a single coset x₀ + D₀ ⊆ A₁₀ with D₀ ⊆ H₁ for Step 3 prefix Frostman bounds.
  obtain ⟨x₀, _, D₀, hD₀_mem, hD₀_sub, hA₁₀_le⟩ :=
    pigeonhole_coset_subset H₁_add A₁₀ T₁ hA₁₀_ne hA₁₀_cov
  have hD₀_wit : ∃ (x₀ : TruncPoly F m) (D₀ : Finset (TruncPoly F m)),
      (∀ d ∈ D₀, d ∈ H₁) ∧ (∀ d ∈ D₀, x₀ + d ∈ A₁₀) ∧
      (A₁₀.card : ℝ) ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) * (D₀.card : ℝ) := by
    refine ⟨x₀, D₀, hD₀_mem, hD₀_sub, ?_⟩
    have hcast : (A₁₀.card : ℝ) ≤ (T₁.card : ℝ) * (D₀.card : ℝ) := by exact_mod_cast hA₁₀_le
    exact hcast.trans (mul_le_mul_of_nonneg_right hT₁_card (Nat.cast_nonneg _))
  -- Apply the 3-line Grassmann triangle inequality to finish Step 1!
  refine ⟨H₁, H₂, hH₁_le, hH₂_le, hD₀_wit, hfiber_both, fun b hb => ?_⟩
  have htri := grassmann_unit_rescale_subspace_growth H₁ H₂ bstar b
  have h1 := (hfiber_both bstar hbstar).2
  have h2 := (hfiber_both b hb).1
  omega

/-- Combined Step 1 + Section 1 corollary: directly from `GGMT_PFR_Prop`, every quotient
`b₁ * b₂⁻¹` and quotient-difference `b₁ * b₂⁻¹ - b₃ * b₄⁻¹` (`bᵢ ∈ Bstar`) has bounded
`ZMod p`-dimension growth on `H₁`, and `H₁` captures a dense translate `x₀ + D₀ ⊆ A₁₀`. -/
theorem step1_pfr_to_quotient_submodularity
    (hPFR : GGMT_PFR_Prop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
        [Algebra (ZMod p) F] (m : ℕ)
        (A₁₀ A₂₁ : Finset (TruncPoly F m)) (K M_int L_diff : ℝ),
        A₁₀.Nonempty → A₂₁.Nonempty → 1 ≤ K → 1 ≤ M_int → 1 ≤ L_diff →
        ((A₁₀ + A₁₀).card : ℝ) ≤ K * (A₁₀.card : ℝ) →
        ((A₂₁ + A₂₁).card : ℝ) ≤ K * (A₂₁.card : ℝ) →
        ∀ (Bstar : Finset (TruncPoly F m)ˣ) (bstar : (TruncPoly F m)ˣ),
          bstar ∈ Bstar →
          (∀ b ∈ Bstar, ∃ (A' A'' : Finset (TruncPoly F m)),
            (A' ∩ A₁₀).Nonempty ∧ (A'' ∩ A₂₁).Nonempty ∧
            (A₁₀.card : ℝ) ≤ M_int * ((A' ∩ A₁₀).card : ℝ) ∧
            (A₂₁.card : ℝ) ≤ M_int * ((A'' ∩ A₂₁).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A' ∩ A₁₀).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A'' ∩ A₂₁).card : ℝ)) →
          let k₀' : ℕ := Nat.floor
            (Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ))
          ∃ (H₁ : Submodule (ZMod p) (TruncPoly F m)),
            Nat.card H₁ ≤ A₁₀.card ∧
            (∃ (x₀ : TruncPoly F m) (D₀ : Finset (TruncPoly F m)),
              (∀ d ∈ D₀, d ∈ H₁) ∧ (∀ d ∈ D₀, x₀ + d ∈ A₁₀) ∧
              (A₁₀.card : ℝ) ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) * (D₀.card : ℝ)) ∧
            (∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar,
              Module.finrank (ZMod p)
                (H₁ ⊔ mulSub ((b₁ * b₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) H₁ :
                  Submodule (ZMod p) (TruncPoly F m)) -
                Module.finrank (ZMod p) H₁ ≤ 4 * k₀') ∧
            (∀ b₁ ∈ Bstar, ∀ b₂ ∈ Bstar, ∀ b₃ ∈ Bstar, ∀ b₄ ∈ Bstar,
              Module.finrank (ZMod p)
                (H₁ ⊔ mulSub
                  (((b₁ * b₂⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m) -
                    ((b₃ * b₄⁻¹ : (TruncPoly F m)ˣ) : TruncPoly F m)) H₁ :
                  Submodule (ZMod p) (TruncPoly F m)) -
                Module.finrank (ZMod p) H₁ ≤ 8 * k₀') := by
  obtain ⟨C, hC_pos, hstep1⟩ := step1_pfr_double_subspace_to_growth hPFR
  refine ⟨C, hC_pos, ?_⟩
  intro p hp F _ _ _ _ _ m A₁₀ A₂₁ K M_int L_diff
    hA₁₀_ne hA₂₁_ne hK hM_int hL_diff hA₁₀_doub hA₂₁_doub Bstar bstar hbstar hB_wit k₀'
  obtain ⟨H₁, _, hH₁_le, _, hD₀_wit, _, hgrowth⟩ := hstep1 p F m A₁₀ A₂₁ K M_int L_diff
    hA₁₀_ne hA₂₁_ne hK hM_int hL_diff hA₁₀_doub hA₂₁_doub Bstar bstar hbstar hB_wit
  have hquot := quotient_set_submodularity H₁ (Bstar : Set (TruncPoly F m)ˣ) bstar (2 * k₀')
    (fun b hb => hgrowth b hb)
  refine ⟨H₁, hH₁_le, hD₀_wit, fun b₁ hb₁ b₂ hb₂ => ?_, fun b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ => ?_⟩
  · have h := hquot.1 b₁ hb₁ b₂ hb₂
    omega
  · have h := hquot.2 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
    omega

end ConcreteStep1PFRBridge

/-! ### Section 5: Crowning End-to-End Theorem 1.5 Steps 1–2–3 Assembly on `TruncPoly F m` -/

section ConcreteTheorem15Assembly

/-- **End-to-End Concrete Theorem 1.5 Steps 1–2–3 Assembly on `TruncPoly F m`**:
taking `hPFR : GGMT_PFR_Prop` as its **ONLY** external classical hypothesis, chains:
1. **Step 1 (`step1_pfr_to_quotient_submodularity`)**: constructs the `ZMod p`-submodule
   `H₁ ≤ TruncPoly F m` with `|H₁| ≤ |A₁₀|`, dense translate `x₀ + D₀ ⊆ A₁₀` (`D₀ ⊆ H₁`),
   and quotient-difference growth `dim(H₁ ⊔ w H₁) - dim H₁ ≤ 8 * k₀'` for all `w ∈ Q - Q`
   (`Q = unitQuotientFinset Bstar`);
2. **Step 2 (Unconditional Kneser 1955 + Mann 1942 + Concrete Lemma 3.4)**: invokes
   unconditional `kneser_iterated_mod_covering` and `kneser_mann_interval_lift` (with `ε_B ≥ 0`
   and Mann's sharp `r₁ = ⌈3/α⌉₊`), feeds the base interval cover into
   `concrete_truncPoly_ratio_descent`, kills Case (a) via twisted quotient-tree avoidance
   (`¬ isQuotientTwistedTree 1 E γ (M_* + 1) Bstar`), and multiplies the resulting `K_field`-fold
   pure-product basis `g₁, ..., g_f` by one pure `(2 r₀ + 2 r₁)`-fold product `h_u` of exact
   valuation `u = u' - u_field` at every `u' ∈ [u_min, m)` with cost `≤ r_tot * (8 * k₀')`
   via `concrete_quotient_pureProd_dim_bound_of_diff`;
3. **Step 3 (Graded-Slice Double Counting)**: derives both the codimension lower bound and
   the prefix Frostman lower bound on `H₁` directly from `A₁₀`, and invokes
   `graded_slice_basis_contradiction` to conclude the exact contradiction inequality
   `(κ_ν * η ^ 2 / 64) * m ≤ r_tot * (8 * k₀')`. -/
theorem theorem1_5_subhalf_steps123_assembly
    (hPFR : GGMT_PFR_Prop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
        [Algebra (ZMod p) F] (m : ℕ), 0 < m →
        ∀ (A₁₀ A₂₁ : Finset (TruncPoly F m)) (K M_int L_diff : ℝ),
        A₁₀.Nonempty → A₂₁.Nonempty → 1 ≤ K → 1 ≤ M_int → 1 ≤ L_diff →
        ((A₁₀ + A₁₀).card : ℝ) ≤ K * (A₁₀.card : ℝ) →
        ((A₂₁ + A₂₁).card : ℝ) ≤ K * (A₂₁.card : ℝ) →
        ∀ (Bstar : Finset (TruncPoly F m)ˣ) (bstar : (TruncPoly F m)ˣ),
          bstar ∈ Bstar →
          (∀ b ∈ Bstar, ∃ (A' A'' : Finset (TruncPoly F m)),
            (A' ∩ A₁₀).Nonempty ∧ (A'' ∩ A₂₁).Nonempty ∧
            (A₁₀.card : ℝ) ≤ M_int * ((A' ∩ A₁₀).card : ℝ) ∧
            (A₂₁.card : ℝ) ≤ M_int * ((A'' ∩ A₂₁).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A' ∩ A₁₀).card : ℝ) ∧
            ((A' - A''.image (b.val * ·)).card : ℝ) ≤ L_diff * ((A'' ∩ A₂₁).card : ℝ)) →
          ∀ (M_star : ℕ) (α ε_B : ℝ),
            1 ≤ M_star → M_star ≤ m - 1 → 1 ≤ m / M_star - 1 → 0 < α →
            ε_B * (m : ℝ) / (M_star : ℝ) ≤ α / 10 →
            let Q : Finset (TruncPoly F m) := unitQuotientFinset Bstar
            let A₀ : Finset ℕ := activeValuations Q M_star
            let T₀ : Finset ℕ := activeValuations Q (m - 1)
            M_star ∈ A₀ →
            AddSubgroup.closure
              ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) :
                Set (ZMod M_star)) = ⊤ →
            (∀ J : ℕ, 1 ≤ J → J ≤ m / M_star - 1 →
              α * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
                ((T₀.filter (· < (J + 1) * M_star)).card : ℝ)) →
            (∀ (E : Subfield F), E ≠ ⊤ → ∀ γ : Fˣ,
              ¬ isQuotientTwistedTree 1 E γ (M_star + 1) Bstar) →
            ∀ (η κ_ν ε_F : ℝ),
              0 < η → 0 ≤ κ_ν →
              let f : ℕ := Module.finrank (ZMod p) F
              let r₀ : ℕ := 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card
              let r₁ : ℕ := Nat.ceil (3 / α)
              let K_field : ℕ := (f - 1) * (8 * r₀ + 1)
              let u_field : ℕ := (f - 1) * ((4 * r₀ + 2) * M_star)
              let u_min : ℕ := u_field + (r₀ + r₁) * M_star
              let r_tot : ℕ := (2 * r₀ + 2 * r₁) + K_field
              let k₀' : ℕ := Nat.floor
                (Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ))
              (4 * r₀ + 2) * M_star < m →
              u_field < m →
              (u_min : ℝ) ≤ (η / 8) * (m : ℝ) →
              (A₁₀.card : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η / 2) * (m : ℝ)) →
              (∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
                ∀ y : TruncPoly F r,
                  ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) *
                      (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
                    (A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) →
              ε_F + C * (p : ℝ) ^ 3 * Real.log (2 * K) /
                  ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ)) ≤ κ_ν * η / 16 →
              (κ_ν * η ^ 2 / 64) * (m : ℝ) ≤ ((r_tot * (8 * k₀') : ℕ) : ℝ) := by
  classical
  obtain ⟨C, hC_pos, hstep1⟩ := step1_pfr_to_quotient_submodularity hPFR
  refine ⟨C, hC_pos, ?_⟩
  intro p hp F _ _ _ _ _ m hm A₁₀ A₂₁ K M_int L_diff
    hA₁₀_ne hA₂₁_ne hK hM_int hL_diff hA₁₀_doub hA₂₁_doub
    Bstar bstar hbstar hB_wit
    M_star α ε_B hM hM_le hN hα0 hε_err Q A₀ T₀ hM_mem hgen hDens hAvoid
    η κ_ν ε_F hη hκ f r₀ r₁ K_field u_field u_min r_tot k₀'
    hw_star hu_field h_umin hA₁₀_codim hA₁₀_frostman hε_H
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero M_star := ⟨by omega⟩
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hf_pos : 0 < f := Module.finrank_pos
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcardF : Fintype.card F = p ^ f := by
    have h1 := natCard_submodule_eq_pow_finrank (⊤ : Submodule (ZMod p) F)
    rw [ZMod.card p, finrank_top] at h1
    have h2 : Nat.card (⊤ : Submodule (ZMod p) F) = Fintype.card F := by
      rw [Nat.card_congr (Submodule.topEquiv (R := ZMod p) (M := F)).toEquiv,
        Nat.card_eq_fintype_card]
    exact h2.symm.trans h1
  have hcardF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    rw [hcardF, Nat.cast_pow]
    exact pow_pos hp_pos f
  have hlogF : Real.log (Fintype.card F : ℝ) = (f : ℝ) * Real.log (p : ℝ) := by
    rw [hcardF, Nat.cast_pow, Real.log_pow]
  -- =========================================================================
  -- STEP 1: GGMT PFR + quotient-set submodularity on Q = Bstar / Bstar.
  -- =========================================================================
  obtain ⟨H₁, hH₁_le, ⟨x₀, D₀, hD₀_mem, hD₀_sub, hA₁₀_D₀⟩, _, hQ_diff⟩ :=
    hstep1 p F m A₁₀ A₂₁ K M_int L_diff
      hA₁₀_ne hA₂₁_ne hK hM_int hL_diff hA₁₀_doub hA₂₁_doub Bstar bstar hbstar hB_wit
  -- =========================================================================
  -- STEP 2: Unconditional Kneser (1955) + Mann (1942) + Concrete Lemma 3.4.
  -- =========================================================================
  have h0A₀ : 0 ∈ A₀ := zero_mem_activeValuations Q M_star
  have hA₀_le : ∀ a ∈ A₀, a ≤ M_star := fun a ha => (Finset.mem_Icc.mp (activeValuations_subset_Icc Q M_star ha)).2
  have hA₀_sub_T₀ : A₀ ⊆ T₀ := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haI, ha_cond⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha0, haM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha0, le_trans haM hM_le⟩, ha_cond⟩
  have hAmod_pos : 0 < (A₀.image (fun a : ℕ => (a : ZMod M_star))).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0A₀, Nat.cast_zero⟩⟩
  have hAmod_le : (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ M_star := by
    calc
      (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ Fintype.card (ZMod M_star) :=
        Finset.card_le_univ _
      _ = M_star := ZMod.card M_star
  have hr₀_pos : 1 ≤ r₀ := (Nat.le_div_iff_mul_le hAmod_pos).mpr (by omega)
  -- Step 2a: Unconditional Kneser base interval cover for Lemma 3.4.
  have hmod := kneser_iterated_mod_covering A₀ M_star hM h0A₀ hgen
  have hcover_raw := cyclic_full_to_contiguous_interval A₀ M_star r₀ 0 hM hr₀_pos h0A₀ hM_mem hA₀_le hmod
  have hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star), u ∈ sumsetPow (2 * r₀) A₀ := by
    intro u hu
    have hu' : u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 0 + 1) * M_star) := by simpa only [add_zero] using hu
    simpa only [add_zero] using hcover_raw hu'
  -- Step 2b: Unconditional Kneser-Mann full upper interval cover [(r₀ + r₁) * M_*, m).
  have hKM := kneser_mann_interval_lift A₀ T₀ M_star m α ε_B hM hN hα0 hε_err
    hA₀_sub_T₀ h0A₀ hM_mem hA₀_le hgen hDens
  -- Step 2c: Concrete Lemma 3.4 dichotomy, killing Case (a) via twisted-tree avoidance.
  have hL34 := concrete_truncPoly_ratio_descent (K := ZMod p) Q M_star r₀ hM hw_star hu_field hcover
  dsimp only at hL34
  have ⟨g_base, e_base, hg_base_mem, hg_base_zero, hg_base_lead⟩ :
      ∃ (g : Fin f → TruncPoly F m) (e : Module.Basis (Fin f) (ZMod p) F),
        (∀ i, g i ∈ pureProdSetBounded Q M_star K_field u_field) ∧
        (∀ i, ∀ j : Fin m, j.1 < u_field → (g i).coeff j = 0) ∧
        (∀ i, (g i).coeff ⟨u_field, hu_field⟩ = e i) := by
    rcases hL34 with ⟨hE_ne, γ, htree⟩ | ⟨_, hbasis⟩
    · exact absurd htree (hAvoid _ hE_ne γ)
    · exact hbasis
  -- Step 2d: Multiply the pure K_field-fold basis by one pure (2 r₀ + 2 r₁)-fold shift h_u
  -- for every u' ∈ [u_min, m), bounding dimension growth by r_tot * (8 * k₀').
  have hg_all : ∀ u' : ℕ, (hu' : u' ∈ Finset.Ico u_min m) →
      ∃ (g : Fin f → TruncPoly F m) (e : Module.Basis (Fin f) (ZMod p) F),
        (∀ i, ∀ j : Fin m, j.1 < u' → (g i).coeff j = 0) ∧
        (∀ i, (g i).coeff ⟨u', (Finset.mem_Ico.mp hu').2⟩ = e i) ∧
        (∀ i, Module.finrank (ZMod p) (H₁ ⊔ mulSub (g i) H₁ : Submodule (ZMod p) (TruncPoly F m)) -
          Module.finrank (ZMod p) H₁ ≤ r_tot * (8 * k₀')) := by
    intro u' hu'
    rcases Finset.mem_Ico.mp hu' with ⟨hu'_lo, hu'_lt⟩
    set u : ℕ := u' - u_field
    have hu_lo : (r₀ + r₁) * M_star ≤ u := by dsimp only [u, u_min] at *; omega
    have hu_lt : u < m := by omega
    have hu_add : u + u_field = u' := by dsimp only [u, u_min] at *; omega
    have hu_sumset : u ∈ sumsetPow (2 * r₀ + 2 * r₁) T₀ := hKM u hu_lo hu_lt
    have hm1_lt : m - 1 < m := by omega
    obtain ⟨h_u, hh_u_mem⟩ := pureProdSetBounded_nonempty_of_mem_sumsetPow hm1_lt hu_sumset
    have hh_u_zero : ∀ j : Fin m, j.1 < u → h_u.coeff j = 0 := pureProdSetBounded_coeff_zero hh_u_mem
    have hα_ne : h_u.coeff ⟨u, hu_lt⟩ ≠ 0 := pureProdSetBounded_coeff_ne_zero hh_u_mem hu_lt
    let α_u : Fˣ := Units.mk0 (h_u.coeff ⟨u, hu_lt⟩) hα_ne
    let e' : Module.Basis (Fin f) (ZMod p) F := e_base.map (mulUnitLinearEquiv (K := ZMod p) α_u)
    refine ⟨fun i => h_u * g_base i, e', ?_, ?_, ?_⟩
    · intro i j hj
      rw [← hu_add] at hj
      exact coeff_mul_eq_zero_of_lower_zero hh_u_zero (hg_base_zero i) j hj
    · intro i
      have hsum_lt : (⟨u, hu_lt⟩ : Fin m).1 + (⟨u_field, hu_field⟩ : Fin m).1 < m := by
        dsimp only; omega
      have hidx : (⟨u', hu'_lt⟩ : Fin m) = ⟨u + u_field, hsum_lt⟩ := Fin.ext hu_add.symm
      rw [hidx]
      have hlead := coeff_mul_lead_of_lower_zero (s := ⟨u, hu_lt⟩) (k := ⟨u_field, hu_field⟩)
        hh_u_zero (hg_base_zero i) hsum_lt
      rw [hlead, hg_base_lead i]
      rfl
    · intro i
      have hgi_m1 : g_base i ∈ pureProdSetBounded Q (m - 1) K_field u_field :=
        pureProdSetBounded_mono_bound hM_le (hg_base_mem i)
      have hprod_mem : h_u * g_base i ∈ pureProdSetBounded Q (m - 1) r_tot u' := by
        rw [← hu_add]
        exact pureProdSetBounded_mul hh_u_mem hgi_m1
      exact concrete_quotient_pureProd_dim_bound_of_diff H₁ Bstar (8 * k₀') (m - 1) r_tot u'
        hQ_diff hprod_mem
  -- =========================================================================
  -- STEP 3: Derive codimension & prefix Frostman bounds on H₁, then conclude!
  -- =========================================================================
  -- Step 3a: Codimension lower bound on H₁ from |H₁| ≤ |A₁₀| ≤ |F|^((1 - η/2) * m).
  have h_codim : (η / 2) * (f : ℝ) * (m : ℝ) ≤
      ∑ t : Fin m, ((f - Module.finrank (ZMod p) (sliceSub H₁ t) : ℕ) : ℝ) := by
    have hcardH₁ : Nat.card H₁ = p ^ Module.finrank (ZMod p) H₁ := by
      rw [natCard_submodule_eq_pow_finrank, ZMod.card p]
    have hpow_le : (p : ℝ) ^ Module.finrank (ZMod p) H₁ ≤
        (Fintype.card F : ℝ) ^ ((1 - η / 2) * (m : ℝ)) := by
      have h1 : ((p ^ Module.finrank (ZMod p) H₁ : ℕ) : ℝ) ≤ (A₁₀.card : ℝ) := by
        rw [← hcardH₁]
        exact_mod_cast hH₁_le
      push_cast at h1
      exact h1.trans hA₁₀_codim
    have hlog_le : Real.log ((p : ℝ) ^ Module.finrank (ZMod p) H₁) ≤
        Real.log ((Fintype.card F : ℝ) ^ ((1 - η / 2) * (m : ℝ))) :=
      Real.log_le_log (pow_pos hp_pos _) hpow_le
    rw [Real.log_pow, Real.log_rpow hcardF_pos, hlogF] at hlog_le
    have hdim_le : (Module.finrank (ZMod p) H₁ : ℝ) ≤ (1 - η / 2) * (f : ℝ) * (m : ℝ) := by
      have hmul : (Module.finrank (ZMod p) H₁ : ℝ) * Real.log (p : ℝ) ≤
          ((1 - η / 2) * (f : ℝ) * (m : ℝ)) * Real.log (p : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hlogp_pos
    have hsum_eq :
        ∑ t : Fin m, ((f - Module.finrank (ZMod p) (sliceSub H₁ t) : ℕ) : ℝ) =
          (m : ℝ) * (f : ℝ) - (Module.finrank (ZMod p) H₁ : ℝ) := by
      have hcast_each : ∀ t : Fin m,
          ((f - Module.finrank (ZMod p) (sliceSub H₁ t) : ℕ) : ℝ) =
            (f : ℝ) - (Module.finrank (ZMod p) (sliceSub H₁ t) : ℝ) := fun t =>
        Nat.cast_sub (Submodule.finrank_le (sliceSub H₁ t))
      simp_rw [hcast_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      have htel := finrank_eq_sum_slice_finrank H₁
      have htel_real : (Module.finrank (ZMod p) H₁ : ℝ) =
          ((∑ t : Fin m, Module.finrank (ZMod p) (sliceSub H₁ t) : ℕ) : ℝ) := by
        exact_mod_cast htel
      rw [Nat.cast_sum] at htel_real
      exact htel_real.symm
    rw [hsum_eq]
    linarith
  -- Step 3b: Prefix Frostman lower bound on H₁ from x₀ + D₀ ⊆ A₁₀ and fiber bound on A₁₀.
  set ε_H : ℝ := ε_F + C * (p : ℝ) ^ 3 * Real.log (2 * K) / ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ))
  have h2K_pos : (0 : ℝ) < 2 * K := by linarith
  have hD₀_pos : (0 : ℝ) < (D₀.card : ℝ) := by
    have hA_pos : (0 : ℝ) < (A₁₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁₀_ne)
    by_contra hle
    push Not at hle
    have h0 : (D₀.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hA₁₀_D₀
    linarith
  have h_frostman : ∀ r : ℕ, r ≤ m → (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ_ν * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r),
          (Module.finrank (ZMod p) (sliceSub H₁ s) : ℝ) := by
    intro r hr hr_ge
    set X : Finset (TruncPoly F m) := D₀.image (fun d => x₀ + d)
    have hX_sub : X ⊆ A₁₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      exact hD₀_sub d hd
    have hX_card : X.card = D₀.card :=
      Finset.card_image_of_injective D₀ (fun _ _ h => add_left_cancel h)
    set P : Finset (TruncPoly F r) := X.image (truncMap hr)
    have hfib_sum :
        (D₀.card : ℝ) * (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
          (P.card : ℝ) * ((A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) := by
      have hdecomp : X.card = ∑ y ∈ P, (X.filter (fun x => truncMap hr x = y)).card :=
        Finset.card_eq_sum_card_image (truncMap hr) X
      have hdecomp_real : (D₀.card : ℝ) =
          ∑ y ∈ P, ((X.filter (fun x => truncMap hr x = y)).card : ℝ) := by
        rw [← hX_card]
        exact_mod_cast hdecomp
      rw [hdecomp_real, Finset.sum_mul]
      calc
        ∑ y ∈ P, ((X.filter (fun x => truncMap hr x = y)).card : ℝ) *
            (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ))
            ≤ ∑ _y ∈ P, (A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ)) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hle_fib : ((X.filter (fun x => truncMap hr x = y)).card : ℝ) ≤
                  ((A₁₀.filter (fun x => truncMap hr x = y)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hX_sub)
              exact (mul_le_mul_of_nonneg_right hle_fib
                (Real.rpow_nonneg hcardF_pos.le _)).trans (hA₁₀_frostman r hr hr_ge y)
        _ = (P.card : ℝ) * ((A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    -- Bound P.card ≤ Nat.card (H₁.map (projTrunc hr)) = p ^ S.
    set S : ℕ := ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r),
      Module.finrank (ZMod p) (sliceSub H₁ s)
    have hP_le_pow : P.card ≤ p ^ S := by
      have hP_shift : P = (D₀.image (truncMap hr)).image (fun z => truncMap hr x₀ + z) := by
        ext z
        simp only [P, X, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact ⟨truncMap hr d, ⟨d, hd, rfl⟩,
            ((projTrunc (K := ZMod p) hr).map_add x₀ d).symm⟩
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact ⟨x₀ + d, ⟨d, hd, rfl⟩, (projTrunc (K := ZMod p) hr).map_add x₀ d⟩
      have hP_card_eq : P.card = (D₀.image (truncMap hr)).card := by
        rw [hP_shift]
        exact Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
      let ι : (D₀.image (truncMap hr)) → (H₁.map (projTrunc (K := ZMod p) hr)) :=
        fun z => ⟨z.1, by
          rcases Finset.mem_image.mp z.2 with ⟨d, hd, hdz⟩
          exact ⟨d, hD₀_mem d hd, hdz⟩⟩
      have hι_inj : Function.Injective ι := fun _ _ h => Subtype.ext (congrArg (fun x => x.1) h)
      have hcard_le : (D₀.image (truncMap hr)).card ≤
          Nat.card (H₁.map (projTrunc (K := ZMod p) hr)) := by
        have hle := Nat.card_le_card_of_injective ι hι_inj
        have hlhs : Nat.card (D₀.image (truncMap hr)) = (D₀.image (truncMap hr)).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        rwa [hlhs] at hle
      have hnat_eq : Nat.card (H₁.map (projTrunc (K := ZMod p) hr)) = p ^ S := by
        rw [natCard_submodule_eq_pow_finrank, ZMod.card p, finrank_proj_eq_sum_slice_finrank H₁ r hr]
        congr 1
        refine Finset.sum_bij (fun j _ => (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (fun x : Fin m => x.1) h)
        · intro s hs
          exact ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _
          rfl
      omega
    have hP_real : (P.card : ℝ) ≤ (p : ℝ) ^ S := by
      have h : (P.card : ℝ) ≤ ((p ^ S : ℕ) : ℝ) := by exact_mod_cast hP_le_pow
      simpa [Nat.cast_pow] using h
    have hq_le : (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
        (p : ℝ) ^ S * ((2 * K) ^ (C * (p : ℝ) ^ 3) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) := by
      have hcomb : (D₀.card : ℝ) * (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ)) ≤
          (D₀.card : ℝ) * ((p : ℝ) ^ S *
            ((2 * K) ^ (C * (p : ℝ) ^ 3) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ)))) := by
        calc
          (D₀.card : ℝ) * (Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ))
              ≤ (P.card : ℝ) * ((A₁₀.card : ℝ) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) := hfib_sum
          _ ≤ (p : ℝ) ^ S *
                (((2 * K) ^ (C * (p : ℝ) ^ 3) * (D₀.card : ℝ)) *
                  (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ))) := by
                refine mul_le_mul hP_real ?_ (by positivity) (pow_nonneg hp_pos.le S)
                exact mul_le_mul_of_nonneg_right hA₁₀_D₀ (Real.rpow_nonneg hcardF_pos.le _)
          _ = (D₀.card : ℝ) * ((p : ℝ) ^ S *
                ((2 * K) ^ (C * (p : ℝ) ^ 3) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ)))) := by ring
      exact le_of_mul_le_mul_left hcomb hD₀_pos
    have hlog_q : Real.log ((Fintype.card F : ℝ) ^ (κ_ν * (r : ℝ))) ≤
        Real.log ((p : ℝ) ^ S *
          ((2 * K) ^ (C * (p : ℝ) ^ 3) * (Fintype.card F : ℝ) ^ (ε_F * (m : ℝ)))) :=
      Real.log_le_log (Real.rpow_pos_of_pos hcardF_pos _) hq_le
    rw [Real.log_rpow hcardF_pos, hlogF,
      Real.log_mul (ne_of_gt (pow_pos hp_pos S))
        (ne_of_gt (mul_pos (Real.rpow_pos_of_pos h2K_pos _) (Real.rpow_pos_of_pos hcardF_pos _))),
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h2K_pos _))
        (ne_of_gt (Real.rpow_pos_of_pos hcardF_pos _)),
      Real.log_pow, Real.log_rpow h2K_pos, Real.log_rpow hcardF_pos, hlogF] at hlog_q
    have hden_ne : (f : ℝ) * (m : ℝ) * Real.log (p : ℝ) ≠ 0 := by positivity
    have hε_expand :
        ε_H * (f : ℝ) * (m : ℝ) * Real.log (p : ℝ) =
          ε_F * (f : ℝ) * (m : ℝ) * Real.log (p : ℝ) + C * (p : ℝ) ^ 3 * Real.log (2 * K) := by
      dsimp only [ε_H]
      rw [add_mul, add_mul, add_mul]
      congr 1
      have hre : C * (p : ℝ) ^ 3 * Real.log (2 * K) / ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ)) *
            (f : ℝ) * (m : ℝ) * Real.log (p : ℝ) =
          C * (p : ℝ) ^ 3 * Real.log (2 * K) / ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ)) *
            ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ)) := by ring
      rw [hre, div_mul_cancel₀ _ hden_ne]
    have hS_mul : (κ_ν * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ)) * Real.log (p : ℝ) ≤
        (S : ℝ) * Real.log (p : ℝ) := by
      linarith
    have hS_real : κ_ν * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤ (S : ℝ) :=
      le_of_mul_le_mul_right hS_mul hlogp_pos
    simpa [S, Nat.cast_sum] using hS_real
  -- Step 3c: Conclude the exact Step 3 contradiction inequality via graded_slice_basis_contradiction!
  exact graded_slice_basis_contradiction H₁ u_min (r_tot * (8 * k₀')) hm η κ_ν ε_H
    hη hκ hε_H h_umin h_codim h_frostman hg_all

end ConcreteTheorem15Assembly

end CharpSumProduct
