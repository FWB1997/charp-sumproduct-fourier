module

public import CharpSumProduct.DirectSumFiber
public import CharpSumProduct.TruncPolyRing
public import CharpSumProduct.Kneser
public import CharpSumProduct.Mann
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sub-Half Shattering Engine over `R_m = F[[t]]/(t^m)`

This module formalizes the core algebraic, additive-combinatorial, and graded-slice
pillars of the Sub-Half (`κ_ν, κ_σ ∈ (0, 1)`) shattering engine (Theorem 1.5):

1. **Zero-Divisor-Safe Product-of-Differences Submodularity**:
   - `submodularity_mul_prod_finrank`
   - `submodularity_mul_list_prod_finrank`
   - `submodularity_mul_prod_uniform_bound`
2. **Finite-Field Stabilizer-Chain Generation & Ratio-Subfield Homomorphism Descent**:
   - `subspacePow`, `subspacePow_eq_top_of_stable`, `stabilizer_chain_field_generation`
   - `homogeneous_coset_descent_to_twisted_tree`
3. **Unconditional Exact Quantitative Finite-Scale Kneser–Mann Lift**:
   - `sumsetPow`
   - `cyclic_full_to_contiguous_interval` (unconditional Step 1b)
   - `coarseBlockSet`, `coarse_block_schnirelmann_density`,
     `coarse_block_schnirelmann_density_with_error` (unconditional Step 2a with error budget `ε_B`)
   - `schnirelmann_sumset_density`, `schnirelmann_double_covers_of_half`,
     `schnirelmann_basis_covering`, `coarse_block_cover_of_schnirelmann`
     (unconditional Schnirelmann 1930 basis theorem)
   - `mann_sumsetPow_eq_sumsetPow`, `coarse_block_cover_of_mann`
     (unconditional Step 2b via Mann 1942 with exact `r₁ = ⌈3 / α⌉₊`)
   - `coarse_grained_lift_to_full_interval` (unconditional Step 3)
   - `kneser_iterated_mod_covering` (unconditional via `Kneser.finiteCyclicKneser_proved`)
     and unconditional end-to-end `kneser_mann_interval_lift`
4. **Graded Slice Basis-Span Contradiction**:
   - `sum_slice_growth_basis_ge`
   - `graded_slice_full_interval_contradiction`
   - `subhalf_counting_bound`
   - `graded_slice_basis_contradiction`
5. **Faithful Statement of GGMT Polynomial Freiman–Ruzsa (`arXiv:2404.02244`, Theorem 1.1)**:
   - `truncPoly_nsmul_char_eq_zero`
   - `GGMT_PFR_Prop`
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace CharpSumProduct

/-! ### Section 1: Zero-Divisor-Safe Product-of-Differences Submodularity -/

section ProductSubmodularity

lemma mulSub_one {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (H : Submodule K A) :
    mulSub (1 : A) H = H := by
  ext x
  simp [mulSub]

/-- 2-line product-of-differences submodularity lemma, valid for arbitrary
(possibly zero-divisor) elements `w₁, w₂` of any finite-dimensional commutative
`K`-algebra `A`:
`dim(H ⊔ w₁ w₂ H) - dim H ≤ (dim(H ⊔ w₁ H) - dim H) + (dim(H ⊔ w₂ H) - dim H)`. -/
theorem submodularity_mul_prod_finrank
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (w₁ w₂ : A) :
    Module.finrank K (H ⊔ mulSub (w₁ * w₂) H : Submodule K A) - Module.finrank K H ≤
      (Module.finrank K (H ⊔ mulSub w₁ H : Submodule K A) - Module.finrank K H) +
      (Module.finrank K (H ⊔ mulSub w₂ H : Submodule K A) - Module.finrank K H) := by
  set H₁ : Submodule K A := H ⊔ mulSub w₁ H
  set H₂ : Submodule K A := H ⊔ mulSub w₂ H
  set U : Submodule K A := H₁ ⊔ mulSub (w₁ * w₂) H
  -- Step 1: H ⊔ (w₁ * w₂) H ≤ U = H₁ ⊔ (w₁ * w₂) H.
  have hle_U : H ⊔ mulSub (w₁ * w₂) H ≤ U := sup_le_sup_right le_sup_left _
  have hH_le_H₁ : H ≤ H₁ := le_sup_left
  have hH_le_H₂ : H ≤ H₂ := le_sup_left
  have hH₁_le_U : H₁ ≤ U := le_sup_left
  -- Step 2: K-linear map φ : H₂ →ₗ[K] A ⧸ H₁, x ↦ [w₁ * x] mod H₁.
  let φ : H₂ →ₗ[K] (A ⧸ H₁) := (H₁.mkQ.comp (LinearMap.mulLeft K w₁)).comp H₂.subtype
  -- Its range equals U.map H₁.mkQ.
  have hrange : LinearMap.range φ = U.map H₁.mkQ := by
    ext q
    simp only [LinearMap.mem_range, Submodule.mem_map, φ, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      refine ⟨w₁ * x, ?_, rfl⟩
      rcases Submodule.mem_sup.mp hx with ⟨h, hh, y, hy, rfl⟩
      rcases hy with ⟨h', hh', rfl⟩
      rw [mul_add]
      refine U.add_mem ?_ ?_
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨h, hh, rfl⟩)
      · refine Submodule.mem_sup_right ⟨h', hh', ?_⟩
        change (w₁ * w₂) * h' = w₁ * (w₂ * h')
        rw [mul_assoc]
    · rintro ⟨u, hu, rfl⟩
      rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases hu₂ with ⟨h, hh, rfl⟩
      refine ⟨⟨w₂ * h, Submodule.mem_sup_right ⟨h, hh, rfl⟩⟩, ?_⟩
      change H₁.mkQ (w₁ * (w₂ * h)) = H₁.mkQ (u₁ + (w₁ * w₂) * h)
      simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H₁).mpr hu₁,
        zero_add, mul_assoc]
  -- Step 3: Compute finrank(U.map H₁.mkQ) + finrank H₁ = finrank U via rank-nullity.
  let ψ : U →ₗ[K] (A ⧸ H₁) := H₁.mkQ.domRestrict U
  have hψ_range : LinearMap.range ψ = U.map H₁.mkQ := by
    ext q
    simp [ψ, Submodule.mem_map]
  let eKerψ : LinearMap.ker ψ ≃ₗ[K] H₁ :=
    { toFun := fun ⟨⟨u, _⟩, hu⟩ => ⟨u, (Submodule.Quotient.mk_eq_zero H₁).mp hu⟩
      invFun := fun ⟨u, hu⟩ => ⟨⟨u, hH₁_le_U hu⟩, (Submodule.Quotient.mk_eq_zero H₁).mpr hu⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hψ_range, eKerψ.finrank_eq] at hψ_rn
  -- Step 4: H embeds into ker φ (since w₁ * H ≤ H₁), so finrank H ≤ finrank (ker φ).
  let ιH : H →ₗ[K] LinearMap.ker φ :=
    { toFun := fun ⟨h, hh⟩ =>
        ⟨⟨h, hH_le_H₂ hh⟩, by
          change H₁.mkQ (w₁ * h) = 0
          exact (Submodule.Quotient.mk_eq_zero H₁).mpr (Submodule.mem_sup_right ⟨h, hh, rfl⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hιH_inj : Function.Injective ιH := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (congrArg (fun z => z.1.1) h)
  have hH_le_ker : Module.finrank K H ≤ Module.finrank K (LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective hιH_inj
  -- Step 5: Rank-nullity on φ finishes the inequality.
  have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at hφ_rn
  have hmon1 : Module.finrank K (H ⊔ mulSub (w₁ * w₂) H : Submodule K A) ≤ Module.finrank K U :=
    Submodule.finrank_mono hle_U
  have hmon2 : Module.finrank K H ≤ Module.finrank K H₁ := Submodule.finrank_mono hH_le_H₁
  have hmon3 : Module.finrank K H ≤ Module.finrank K H₂ := Submodule.finrank_mono hH_le_H₂
  omega

/-- Iterated product submodularity over any list `ws : List A`. -/
theorem submodularity_mul_list_prod_finrank
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (ws : List A) :
    Module.finrank K (H ⊔ mulSub ws.prod H : Submodule K A) - Module.finrank K H ≤
      (ws.map fun w => Module.finrank K (H ⊔ mulSub w H : Submodule K A) - Module.finrank K H).sum := by
  induction ws with
  | nil =>
    rw [List.prod_nil, mulSub_one, sup_idem, Nat.sub_self]
    exact Nat.zero_le _
  | cons w ws ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact le_trans (submodularity_mul_prod_finrank H w ws.prod) (Nat.add_le_add_left ih _)

/-- Uniform bound corollary of `submodularity_mul_list_prod_finrank`:
if every `w ∈ ws` satisfies `dim(H ⊔ wH) - dim H ≤ B`, then
`dim(H ⊔ ws.prod · H) - dim H ≤ ws.length * B`. -/
theorem submodularity_mul_prod_uniform_bound
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (H : Submodule K A) (ws : List A) (B : ℕ)
    (hB : ∀ w ∈ ws,
      Module.finrank K (H ⊔ mulSub w H : Submodule K A) - Module.finrank K H ≤ B) :
    Module.finrank K (H ⊔ mulSub ws.prod H : Submodule K A) - Module.finrank K H ≤
      ws.length * B := by
  have hlist := submodularity_mul_list_prod_finrank H ws
  suffices hsum :
      (ws.map fun w =>
        Module.finrank K (H ⊔ mulSub w H : Submodule K A) - Module.finrank K H).sum ≤
        ws.length * B from le_trans hlist hsum
  clear hlist
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hw := hB w (by simp)
    have hrest := ih (fun x hx => hB x (by simp [hx]))
    have hmul : (ws.length + 1) * B = ws.length * B + B := by ring
    omega

end ProductSubmodularity

/-! ### Section 2: Iterated Sumsets on `Finset ℕ` -/

section IteratedSumsets

/-- The `k`-fold pointwise sumset `k · A` in `Finset ℕ`:
`sumsetPow 0 A = {0}` and `sumsetPow (k + 1) A = sumsetPow k A + A`. -/
def sumsetPow : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => {0}
  | k + 1, A => sumsetPow k A + A

@[simp] lemma sumsetPow_zero (A : Finset ℕ) : sumsetPow 0 A = {0} := rfl

@[simp] lemma sumsetPow_succ (k : ℕ) (A : Finset ℕ) :
    sumsetPow (k + 1) A = sumsetPow k A + A := rfl

lemma sumsetPow_one (A : Finset ℕ) : sumsetPow 1 A = A := by
  ext x
  simp [sumsetPow, Finset.mem_add]

lemma sumsetPow_add (k₁ k₂ : ℕ) (A : Finset ℕ) :
    sumsetPow (k₁ + k₂) A = sumsetPow k₁ A + sumsetPow k₂ A := by
  induction k₂ with
  | zero =>
    ext x
    simp [sumsetPow, Finset.mem_add]
  | succ k₂ ih =>
    rw [Nat.add_succ, sumsetPow_succ, sumsetPow_succ, ih, add_assoc]

lemma sumsetPow_mono {A B : Finset ℕ} (hAB : A ⊆ B) (k : ℕ) :
    sumsetPow k A ⊆ sumsetPow k B := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact Finset.add_subset_add ih hAB

lemma zero_mem_sumsetPow {A : Finset ℕ} (h0 : 0 ∈ A) (k : ℕ) :
    0 ∈ sumsetPow k A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sumsetPow_succ]
    exact Finset.mem_add.mpr ⟨0, ih, 0, h0, add_zero 0⟩

lemma sumsetPow_mono_steps {A : Finset ℕ} (h0 : 0 ∈ A) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sumsetPow k₁ A ⊆ sumsetPow k₂ A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sumsetPow_add]
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_sumsetPow h0 d, add_zero x⟩

lemma mul_mem_sumsetPow {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (h0 : 0 ∈ A)
    {j k : ℕ} (hjk : j ≤ k) :
    j * a ∈ sumsetPow k A := by
  have hj : j * a ∈ sumsetPow j A := by
    clear hjk
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sumsetPow_succ, Nat.succ_mul]
      exact Finset.mem_add.mpr ⟨j * a, ih, a, ha, rfl⟩
  exact sumsetPow_mono_steps h0 hjk hj

lemma le_mul_of_mem_sumsetPow {A : Finset ℕ} {M : ℕ} (hle : ∀ a ∈ A, a ≤ M)
    {k x : ℕ} (hx : x ∈ sumsetPow k A) :
    x ≤ k * M := by
  induction k generalizing x with
  | zero =>
    simp only [sumsetPow_zero, Finset.mem_singleton] at hx
    omega
  | succ k ih =>
    rw [sumsetPow_succ] at hx
    rcases Finset.mem_add.mp hx with ⟨u, hu, a, ha, rfl⟩
    have hu' := ih hu
    have ha' := hle a ha
    rw [Nat.succ_mul]
    omega

lemma mem_sumsetPow_iff {A : Finset ℕ} {k x : ℕ} :
    x ∈ sumsetPow k A ↔ ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  induction k generalizing x with
  | zero =>
    simp only [sumsetPow_zero, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨_, _, h⟩
      exact h.symm
  | succ k ih =>
    rw [sumsetPow_succ, Finset.mem_add]
    constructor
    · rintro ⟨u, hu, a, ha, rfl⟩
      obtain ⟨f, hfA, hfsum⟩ := ih.mp hu
      refine ⟨Fin.snoc f a, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using ha
        · intro j
          simpa using hfA j
      · rw [Fin.sum_univ_castSucc]
        simp [hfsum]
    · rintro ⟨f, hfA, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, ih.mpr ⟨fun i => f i.castSucc, fun i => hfA _, rfl⟩,
        f (Fin.last k), hfA _, ?_⟩
      rw [Fin.sum_univ_castSucc]

end IteratedSumsets

/-! ### Section 3: Finite-Field Stabilizer-Chain Generation & Homomorphism Descent -/

section StabilizerChainAndDescent

/-- Iterated product `K`-subspaces `V^(n)` of a `K`-subspace `V ≤ F`:
`subspacePow V 0 = K · 1` and `subspacePow V (n + 1) = span_K {a * b | a ∈ subspacePow V n, b ∈ V}`. -/
def subspacePow {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) : ℕ → Submodule K F
  | 0 => Submodule.span K {(1 : F)}
  | n + 1 => Submodule.span K {z : F | ∃ a ∈ subspacePow V n, ∃ b ∈ V, z = a * b}

lemma one_mem_subspacePow_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) :
    (1 : F) ∈ subspacePow V 0 :=
  Submodule.subset_span (Set.mem_singleton 1)

lemma subspacePow_mul_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (n : ℕ) {a b : F}
    (ha : a ∈ subspacePow V n) (hb : b ∈ V) :
    a * b ∈ subspacePow V (n + 1) :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

lemma subspacePow_mono_step {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (h1 : (1 : F) ∈ V) (n : ℕ) :
    subspacePow V n ≤ subspacePow V (n + 1) := by
  intro x hx
  have hmul : x * 1 ∈ subspacePow V (n + 1) := subspacePow_mul_mem V n hx h1
  simpa using hmul

lemma subspacePow_mono {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (h1 : (1 : F) ∈ V) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    subspacePow V n₁ ≤ subspacePow V n₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (subspacePow_mono_step V h1 _)

lemma one_mem_subspacePow {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (h1 : (1 : F) ∈ V) (n : ℕ) :
    (1 : F) ∈ subspacePow V n :=
  subspacePow_mono V h1 (Nat.zero_le n) (one_mem_subspacePow_zero V)

lemma le_subspacePow_one {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) :
    V ≤ subspacePow V 1 := by
  intro v hv
  have hmul : (1 : F) * v ∈ subspacePow V 1 :=
    subspacePow_mul_mem V 0 (one_mem_subspacePow_zero V) hv
  simpa using hmul

/-- Stabilization lemma: if `1 ∈ V`, `V` is not contained in any proper intermediate field
`E : IntermediateField K F`, and `subspacePow V n = subspacePow V (n + 1)`, then
`subspacePow V n = ⊤`. -/
theorem subspacePow_eq_top_of_stable
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K F) (h1 : (1 : F) ∈ V)
    (hno_sub : ∀ E : IntermediateField K F, (∀ v ∈ V, v ∈ E) → E = ⊤)
    (n : ℕ) (hstab : subspacePow V n = subspacePow V (n + 1)) :
    subspacePow V n = ⊤ := by
  set S : Submodule K F := subspacePow V n
  have h1S : (1 : F) ∈ S := one_mem_subspacePow V h1 n
  have hV_le_S : V ≤ S := by
    cases n with
    | zero =>
      calc
        V ≤ subspacePow V 1 := le_subspacePow_one V
        _ = subspacePow V 0 := hstab.symm
    | succ k =>
      exact (le_subspacePow_one V).trans (subspacePow_mono V h1 (Nat.succ_le_succ (Nat.zero_le k)))
  have hmul_V : ∀ x ∈ S, ∀ v ∈ V, x * v ∈ S := by
    intro x hx v hv
    have hmem : x * v ∈ subspacePow V (n + 1) := subspacePow_mul_mem V n hx hv
    rwa [← hstab] at hmem
  have hmul_pow : ∀ k : ℕ, ∀ x ∈ S, ∀ y ∈ subspacePow V k, x * y ∈ S := by
    intro k
    induction k with
    | zero =>
      intro x hx y hy
      refine Submodule.span_induction (p := fun y _ => x * y ∈ S) ?_ ?_ ?_ ?_ hy
      · rintro _ rfl
        simpa using hx
      · simp
      · intro a b _ _ ha hb
        rw [mul_add]
        exact S.add_mem ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact S.smul_mem c ha
    | succ k ih =>
      intro x hx y hy
      refine Submodule.span_induction (p := fun y _ => x * y ∈ S) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [← mul_assoc]
        exact hmul_V (x * a) (ih x hx a ha) b hb
      · simp
      · intro a b _ _ ha hb
        rw [mul_add]
        exact S.add_mem ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact S.smul_mem c ha
  have hmul_S : ∀ {x y : F}, x ∈ S → y ∈ S → x * y ∈ S :=
    fun hx hy => hmul_pow n _ hx _ hy
  -- Every finite-dimensional K-subalgebra of a field F is closed under inverses.
  have hinv_S : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0, S.zero_mem]
    · let f : S →ₗ[K] S :=
        { toFun := fun y => ⟨x * y.1, hmul_S hx y.2⟩
          map_add' := fun y₁ y₂ => by
            apply Subtype.ext
            exact mul_add x y₁.1 y₂.1
          map_smul' := fun c y => by
            apply Subtype.ext
            exact mul_smul_comm c x y.1 }
      have hf_inj : Function.Injective f := by
        intro y₁ y₂ h
        apply Subtype.ext
        exact mul_left_cancel₀ hx0 (congrArg Subtype.val h)
      have hker : Module.finrank K (LinearMap.ker f) = 0 := by
        rw [LinearMap.ker_eq_bot.mpr hf_inj, finrank_bot]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hker, add_zero] at hrn
      have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq hrn
      have h1_range : (⟨1, h1S⟩ : S) ∈ LinearMap.range f := by
        rw [htop]
        trivial
      rcases h1_range with ⟨⟨y, hyS⟩, hxy⟩
      have hmul1 : x * y = 1 := congrArg Subtype.val hxy
      have hyinv : x⁻¹ = y := (eq_inv_of_mul_eq_one_right hmul1).symm
      rw [hyinv]
      exact hyS
  let SAlg : Subalgebra K F :=
    { carrier := S
      mul_mem' := fun hx hy => hmul_S hx hy
      one_mem' := h1S
      add_mem' := fun hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c h1S }
  let E : IntermediateField K F :=
    { toSubalgebra := SAlg
      inv_mem' := fun x hx => hinv_S x hx }
  have hE_top : E = ⊤ := hno_sub E (fun v hv => hV_le_S hv)
  ext x
  simp only [Submodule.mem_top, iff_true]
  have hxE : x ∈ E := by rw [hE_top]; exact IntermediateField.mem_top
  exact hxE

/-- Exact finite-field stabilizer-chain generation theorem:
if `V ≤ F` is a `K`-subspace containing `1` that is not contained in any proper
intermediate field `E : IntermediateField K F`, then `subspacePow V (finrank K F - 1) = ⊤`. -/
theorem stabilizer_chain_field_generation
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    (V : Submodule K F) (h1 : (1 : F) ∈ V)
    (hno_sub : ∀ E : IntermediateField K F, (∀ v ∈ V, v ∈ E) → E = ⊤) :
    subspacePow V (Module.finrank K F - 1) = ⊤ := by
  have hstep : ∀ n : ℕ,
      subspacePow V n = ⊤ ∨ n + 1 ≤ Module.finrank K (subspacePow V n) := by
    intro n
    induction n with
    | zero =>
      right
      have hpos : 0 < Module.finrank K (subspacePow V 0) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨1, one_mem_subspacePow_zero V⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
      exact Nat.succ_le_of_lt hpos
    | succ n ih =>
      rcases ih with htop | hdim
      · left
        exact top_unique (htop ▸ subspacePow_mono_step V h1 n)
      · by_cases htop' : subspacePow V n = ⊤
        · left
          exact top_unique (htop' ▸ subspacePow_mono_step V h1 n)
        · right
          have hne : subspacePow V n ≠ subspacePow V (n + 1) := fun hstab =>
            htop' (subspacePow_eq_top_of_stable V h1 hno_sub n hstab)
          have hlt : subspacePow V n < subspacePow V (n + 1) :=
            lt_of_le_of_ne (subspacePow_mono_step V h1 n) hne
          have hfl : Module.finrank K (subspacePow V n) <
              Module.finrank K (subspacePow V (n + 1)) :=
            Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hf_pos : 0 < Module.finrank K F := Module.finrank_pos
  rcases hstep (Module.finrank K F - 1) with htop | hdim
  · exact htop
  · have hle : Module.finrank K (subspacePow V (Module.finrank K F - 1)) ≤ Module.finrank K F :=
      Submodule.finrank_le _
    have heq : Module.finrank K (subspacePow V (Module.finrank K F - 1)) = Module.finrank K F := by
      omega
    exact Submodule.eq_top_of_finrank_eq heq

/-- Helper: concatenate two `(2 * r₀)`-tuples and one extra element into a `(4 * r₀ + 1)`-tuple. -/
private def packTuple {α : Type*} {r₀ : ℕ}
    (x y : Fin (2 * r₀) → α) (b : α) : Fin (4 * r₀ + 1) → α :=
  fun i =>
    if h1 : i.1 < 2 * r₀ then x ⟨i.1, h1⟩
    else if h2 : i.1 < 4 * r₀ then y ⟨i.1 - 2 * r₀, by omega⟩
    else b

private lemma sum_packTuple {r₀ : ℕ} (x y : Fin (2 * r₀) → ℕ) (b : ℕ) :
    ∑ i : Fin (4 * r₀ + 1), packTuple x y b i = (∑ i, x i) + (∑ i, y i) + b := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ¬ (4 * r₀ < 2 * r₀) := by omega
  have hlast : packTuple x y b (Fin.last (4 * r₀)) = b := by
    simp [packTuple, h1]
  rw [hlast]
  congr 1
  let e : Fin (4 * r₀) ≃ Fin (2 * r₀) ⊕ Fin (2 * r₀) :=
    { toFun := fun i =>
        if h : i.1 < 2 * r₀ then Sum.inl ⟨i.1, h⟩
        else Sum.inr ⟨i.1 - 2 * r₀, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl j => ⟨j.1, by omega⟩
        | Sum.inr j => ⟨2 * r₀ + j.1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.1 < 2 * r₀
        · simp [h]
        · simp only [h, ↓reduceDIte]
          ext
          dsimp only
          omega
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : ¬ (2 * r₀ + j.1 < 2 * r₀) := by omega
          simp [hnot] }
  rw [Fintype.sum_equiv e _ (fun s => match s with | Sum.inl j => x j | Sum.inr j => y j)]
  · rw [Fintype.sum_sum_type]
  · intro i
    dsimp only [e, packTuple, Fin.val_castSucc]
    by_cases h1 : i.1 < 2 * r₀
    · simp [h1]
    · have h2 : i.1 < 4 * r₀ := i.2
      simp [h1, h2]

private lemma prod_packTuple {G : Type*} [CommGroup G] {r₀ : ℕ}
    (x y : Fin (2 * r₀) → G) (b : G) :
    ∏ i : Fin (4 * r₀ + 1), packTuple x y b i = (∏ i, x i) * (∏ i, y i) * b := by
  rw [Fin.prod_univ_castSucc]
  have h1 : ¬ (4 * r₀ < 2 * r₀) := by omega
  have hlast : packTuple x y b (Fin.last (4 * r₀)) = b := by
    simp [packTuple, h1]
  rw [hlast]
  congr 1
  let e : Fin (4 * r₀) ≃ Fin (2 * r₀) ⊕ Fin (2 * r₀) :=
    { toFun := fun i =>
        if h : i.1 < 2 * r₀ then Sum.inl ⟨i.1, h⟩
        else Sum.inr ⟨i.1 - 2 * r₀, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl j => ⟨j.1, by omega⟩
        | Sum.inr j => ⟨2 * r₀ + j.1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.1 < 2 * r₀
        · simp [h]
        · simp only [h, ↓reduceDIte]
          ext
          dsimp only
          omega
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : ¬ (2 * r₀ + j.1 < 2 * r₀) := by omega
          simp [hnot] }
  rw [Fintype.prod_equiv e _ (fun s => match s with | Sum.inl j => x j | Sum.inr j => y j)]
  · rw [Fintype.prod_sum_type]
  · intro i
    dsimp only [e, packTuple, Fin.val_castSucc]
    by_cases h1 : i.1 < 2 * r₀
    · simp [h1]
    · have h2 : i.1 < 4 * r₀ := i.2
      simp [h1, h2]

private lemma packTuple_mem {α : Type*} {r₀ : ℕ} {P : α → Prop}
    {x y : Fin (2 * r₀) → α} {b : α}
    (hx : ∀ i, P (x i)) (hy : ∀ i, P (y i)) (hb : P b) :
    ∀ i : Fin (4 * r₀ + 1), P (packTuple x y b i) := by
  intro i
  unfold packTuple
  split_ifs
  · exact hx _
  · exact hy _
  · exact hb

private lemma packTuple_mem_C {G : Type*} {r₀ : ℕ} {C : ℕ → Set G}
    {x y : Fin (2 * r₀) → ℕ} {b : ℕ}
    {cx cy : Fin (2 * r₀) → G} {cb : G}
    (hx : ∀ i, cx i ∈ C (x i)) (hy : ∀ i, cy i ∈ C (y i)) (hb : cb ∈ C b) :
    ∀ i : Fin (4 * r₀ + 1), packTuple cx cy cb i ∈ C (packTuple x y b i) := by
  intro i
  unfold packTuple
  split_ifs
  · exact hx _
  · exact hy _
  · exact hb

/-- 4-Line Ratio-Subfield Homomorphism Descent Lemma (Lemma 3.4 / Theorem 1.5):
if `A₀ ⊆ [0, M_*]` contains `0`, `sumsetPow (2 * r₀) A₀` covers the interval
`[r₀ * M_*, (r₀ + 1) * M_*]`, and every `(4 * r₀ + 1)`-fold product from `C` with index sum
`u ∈ [2 r₀ M_*, (2 r₀ + 2) M_*]` depends only on `u` (equaling `lam u`), then there is a
single group element `γ : G` such that `∀ a ∈ A₀, ∀ c ∈ C a, c = γ ^ a`. -/
theorem homogeneous_coset_descent_to_twisted_tree
    {G : Type*} [CommGroup G]
    (M_star r₀ : ℕ) (hM : 1 ≤ M_star)
    (A₀ : Finset ℕ) (h0 : 0 ∈ A₀) (hA₀ : A₀ ⊆ Finset.Icc 0 M_star)
    (hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star), u ∈ sumsetPow (2 * r₀) A₀)
    (C : ℕ → Set G) (hC_ne : ∀ a ∈ A₀, (C a).Nonempty) (h1C : (1 : G) ∈ C 0)
    (lam : ℕ → G)
    (hlam : ∀ (a : Fin (4 * r₀ + 1) → ℕ) (c : Fin (4 * r₀ + 1) → G),
      (∀ i, a i ∈ A₀) → (∀ i, c i ∈ C (a i)) →
      (∑ i, a i) ∈ Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) →
      ∏ i, c i = lam (∑ i, a i)) :
    ∃ γ : G, ∀ a ∈ A₀, ∀ c ∈ C a, c = γ ^ a := by
  classical
  -- Step 1: Pick (2 * r₀)-tuple witnesses for w₀ = r₀ * M_* and w₁ = r₀ * M_* + 1.
  have hw₀_mem : r₀ * M_star ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.mul_le_mul_right M_star (Nat.le_succ r₀)⟩
  have hw₁_mem : r₀ * M_star + 1 ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
    rw [Finset.mem_Icc, Nat.add_mul, one_mul]
    omega
  obtain ⟨x₀, hx₀A, hx₀sum⟩ := mem_sumsetPow_iff.mp (hcover _ hw₀_mem)
  obtain ⟨x₁, hx₁A, hx₁sum⟩ := mem_sumsetPow_iff.mp (hcover _ hw₁_mem)
  choose cpick hcpick using hC_ne
  let cx₀ : Fin (2 * r₀) → G := fun i => cpick (x₀ i) (hx₀A i)
  let cx₁ : Fin (2 * r₀) → G := fun i => cpick (x₁ i) (hx₁A i)
  have hcx₀ : ∀ i, cx₀ i ∈ C (x₀ i) := fun i => hcpick (x₀ i) (hx₀A i)
  have hcx₁ : ∀ i, cx₁ i ∈ C (x₁ i) := fun i => hcpick (x₁ i) (hx₁A i)
  set P₀ : G := ∏ i, cx₀ i
  set P₁ : G := ∏ i, cx₁ i
  refine ⟨P₁ * P₀⁻¹, ?_⟩
  -- Step 2: Show lam(2 r₀ M_* + k + 1) = (P₁ * P₀⁻¹) * lam(2 r₀ M_* + k) for every k < M_*.
  have hstep : ∀ k < M_star,
      lam (2 * r₀ * M_star + k + 1) = (P₁ * P₀⁻¹) * lam (2 * r₀ * M_star + k) := by
    intro k hk
    have hwk_mem : r₀ * M_star + k ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star) := by
      rw [Finset.mem_Icc, Nat.add_mul, one_mul]
      omega
    obtain ⟨y, hyA, hysum⟩ := mem_sumsetPow_iff.mp (hcover _ hwk_mem)
    let cy : Fin (2 * r₀) → G := fun i => cpick (y i) (hyA i)
    have hcy : ∀ i, cy i ∈ C (y i) := fun i => hcpick (y i) (hyA i)
    set Q : G := ∏ i, cy i
    have heq0 : P₀ * Q * 1 = lam (2 * r₀ * M_star + k) := by
      have hsum : ∑ i, packTuple x₀ y 0 i = 2 * r₀ * M_star + k := by
        rw [sum_packTuple, hx₀sum, hysum]
        ring
      have hmem : (∑ i, packTuple x₀ y 0 i) ∈
          Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) := by
        rw [hsum, Finset.mem_Icc, Nat.add_mul]
        omega
      have h := hlam (packTuple x₀ y 0) (packTuple cx₀ cy 1)
        (packTuple_mem hx₀A hyA h0) (packTuple_mem_C hcx₀ hcy h1C) hmem
      rwa [prod_packTuple, hsum] at h
    have heq1 : P₁ * Q * 1 = lam (2 * r₀ * M_star + k + 1) := by
      have hsum : ∑ i, packTuple x₁ y 0 i = 2 * r₀ * M_star + k + 1 := by
        rw [sum_packTuple, hx₁sum, hysum]
        ring
      have hmem : (∑ i, packTuple x₁ y 0 i) ∈
          Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) := by
        rw [hsum, Finset.mem_Icc, Nat.add_mul]
        omega
      have h := hlam (packTuple x₁ y 0) (packTuple cx₁ cy 1)
        (packTuple_mem hx₁A hyA h0) (packTuple_mem_C hcx₁ hcy h1C) hmem
      rwa [prod_packTuple, hsum] at h
    rw [mul_one] at heq0 heq1
    rw [← heq1, ← heq0]
    group
  -- Step 3: Induction gives lam(2 r₀ M_* + a) = (P₁ * P₀⁻¹)^a * lam(2 r₀ M_*) for all a ≤ M_*.
  have hpow : ∀ a ≤ M_star,
      lam (2 * r₀ * M_star + a) = (P₁ * P₀⁻¹) ^ a * lam (2 * r₀ * M_star) := by
    intro a
    induction a with
    | zero =>
      intro _
      simp
    | succ a ih =>
      intro ha
      have ha_lt : a < M_star := Nat.lt_of_succ_le ha
      have h1 := hstep a ha_lt
      have h2 := ih (Nat.le_of_lt ha_lt)
      have hidx : 2 * r₀ * M_star + (a + 1) = 2 * r₀ * M_star + a + 1 := by omega
      rw [hidx, h1, h2, ← mul_assoc, ← pow_succ']
  -- Step 4: Compare packTuple x₀ x₀ a with packTuple x₀ x₀ 0 to cancel P₀ * P₀.
  have hbase : P₀ * P₀ = lam (2 * r₀ * M_star) := by
    have hsum : ∑ i, packTuple x₀ x₀ 0 i = 2 * r₀ * M_star := by
      rw [sum_packTuple, hx₀sum]
      ring
    have hmem : (∑ i, packTuple x₀ x₀ 0 i) ∈
        Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) := by
      rw [hsum, Finset.mem_Icc, Nat.add_mul]
      omega
    have h := hlam (packTuple x₀ x₀ 0) (packTuple cx₀ cx₀ 1)
      (packTuple_mem hx₀A hx₀A h0) (packTuple_mem_C hcx₀ hcx₀ h1C) hmem
    rw [prod_packTuple, mul_one, hsum] at h
    exact h
  intro a haA c hcC
  have ha_le : a ≤ M_star := (Finset.mem_Icc.mp (hA₀ haA)).2
  have ha_eq : P₀ * P₀ * c = lam (2 * r₀ * M_star + a) := by
    have hsum : ∑ i, packTuple x₀ x₀ a i = 2 * r₀ * M_star + a := by
      rw [sum_packTuple, hx₀sum]
      ring
    have hmem : (∑ i, packTuple x₀ x₀ a i) ∈
        Finset.Icc (2 * r₀ * M_star) ((2 * r₀ + 2) * M_star) := by
      rw [hsum, Finset.mem_Icc, Nat.add_mul]
      omega
    have h := hlam (packTuple x₀ x₀ a) (packTuple cx₀ cx₀ c)
      (packTuple_mem hx₀A hx₀A haA) (packTuple_mem_C hcx₀ hcx₀ hcC) hmem
    rwa [prod_packTuple, hsum] at h
  have hcancel : (P₀ * P₀) * c = (P₀ * P₀) * (P₁ * P₀⁻¹) ^ a := by
    calc
      (P₀ * P₀) * c = lam (2 * r₀ * M_star + a) := ha_eq
      _ = (P₁ * P₀⁻¹) ^ a * lam (2 * r₀ * M_star) := hpow a ha_le
      _ = (P₁ * P₀⁻¹) ^ a * (P₀ * P₀) := by rw [← hbase]
      _ = (P₀ * P₀) * (P₁ * P₀⁻¹) ^ a := mul_comm _ _
  exact mul_left_cancel hcancel

end StabilizerChainAndDescent

/-! ### Section 4: Exact Quantitative Finite-Scale Kneser–Mann Lift -/

section KneserMannLift

/-- Step 1 (Interval Lifting): if `0 ∈ A₀`, `M_* ∈ A₀`, `A₀ ⊆ [0, M_*]`, `1 ≤ r₀`, and
`sumsetPow r₀ A₀` hits every residue class modulo `M_*`, then `sumsetPow (2 * r₀ + r₁) A₀`
contains the entire contiguous integer interval `[r₀ * M_*, (r₀ + r₁ + 1) * M_*]`. -/
theorem cyclic_full_to_contiguous_interval
    (A₀ : Finset ℕ) (M_star r₀ r₁ : ℕ)
    (hM : 1 ≤ M_star) (hr₀ : 1 ≤ r₀)
    (h0 : 0 ∈ A₀) (hM_mem : M_star ∈ A₀) (hle : ∀ a ∈ A₀, a ≤ M_star)
    (hmod : ∀ j < M_star, ∃ x ∈ sumsetPow r₀ A₀, x % M_star = j) :
    Finset.Icc (r₀ * M_star) ((r₀ + r₁ + 1) * M_star) ⊆ sumsetPow (2 * r₀ + r₁) A₀ := by
  intro z hz
  rw [Finset.mem_Icc] at hz
  rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
  · exact mul_mem_sumsetPow hM_mem h0 (by omega)
  · have hj_lt : z % M_star < M_star := Nat.mod_lt z (by omega)
    obtain ⟨x, hx_mem, hx_mod⟩ := hmod (z % M_star) hj_lt
    have hx_le : x ≤ r₀ * M_star := le_mul_of_mem_sumsetPow hle hx_mem
    have hxz : x ≤ z := le_trans hx_le hz.1
    have hdvd : M_star ∣ z - x := by
      have hmod0 : (z - x) % M_star = 0 := by
        have h1 : z = M_star * (z / M_star) + z % M_star := (Nat.div_add_mod z M_star).symm
        have h2 : x = M_star * (x / M_star) + x % M_star := (Nat.div_add_mod x M_star).symm
        have hdiv_le : x / M_star ≤ z / M_star := Nat.div_le_div_right hxz
        have hsub : z - x = M_star * (z / M_star - x / M_star) := by
          rw [Nat.mul_sub]
          omega
        rw [hsub, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hmod0
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ r₀ + r₁ := by
      have hqm : q * M_star < (r₀ + r₁ + 1) * M_star := by
        calc
          q * M_star = M_star * q := mul_comm _ _
          _ = z - x := hq.symm
          _ ≤ z := Nat.sub_le z x
          _ < (r₀ + r₁ + 1) * M_star := hz_lt
      have hq_lt : q < r₀ + r₁ + 1 := Nat.lt_of_mul_lt_mul_right hqm
      omega
    have hq_mem : q * M_star ∈ sumsetPow (r₀ + r₁) A₀ := mul_mem_sumsetPow hM_mem h0 hq_le
    have hsum_eq : 2 * r₀ + r₁ = r₀ + (r₀ + r₁) := by omega
    rw [hsum_eq, sumsetPow_add]
    refine Finset.mem_add.mpr ⟨x, hx_mem, q * M_star, hq_mem, ?_⟩
    have : M_star * q = q * M_star := mul_comm _ _
    omega

/-- Coarse-grained block indicator set `B = {j ≤ N | ∃ x ∈ T₀, j * M_* ≤ x < (j + 1) * M_*}`. -/
def coarseBlockSet (T₀ : Finset ℕ) (M_star N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun j => ∃ x ∈ T₀, j * M_star ≤ x ∧ x < (j + 1) * M_star)

/-- Step 2a (Coarse-Grained Block Schnirelmann Density):
if `0 ∈ T₀`, `M_* ∈ T₀`, and `|T₀ ∩ [0, J * M_*)| ≥ α * J * M_*` for all `1 ≤ J ≤ N`,
then `B = coarseBlockSet T₀ M_* N` satisfies `0 ∈ B`, `1 ∈ B`, and
`|B ∩ [1, J]| ≥ (α / 3) * J` for all `1 ≤ J ≤ N`. -/
theorem coarse_block_schnirelmann_density
    (T₀ : Finset ℕ) (M_star N : ℕ) (α : ℝ)
    (hM : 1 ≤ M_star) (hN : 1 ≤ N)
    (h0 : 0 ∈ T₀) (hM_mem : M_star ∈ T₀)
    (hDens : ∀ J : ℕ, 1 ≤ J → J ≤ N →
      α * ((J * M_star : ℕ) : ℝ) ≤ ((T₀.filter (· < J * M_star)).card : ℝ)) :
    0 ∈ coarseBlockSet T₀ M_star N ∧
    1 ∈ coarseBlockSet T₀ M_star N ∧
    ∀ J : ℕ, 1 ≤ J → J ≤ N →
      (α / 3) * (J : ℝ) ≤ ((coarseBlockSet T₀ M_star N ∩ Finset.Icc 1 J).card : ℝ) := by
  set B := coarseBlockSet T₀ M_star N
  have h0B : 0 ∈ B := by
    simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos N, 0, h0, by simp, by omega⟩
  have h1B : 1 ∈ B := by
    simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, M_star, hM_mem, by simp, by omega⟩
  refine ⟨h0B, h1B, fun J hJ1 hJN => ?_⟩
  -- Map each x ∈ T₀ with x < J * M_* to its block j = x / M_* ∈ B ∩ [0, J].
  set S : Finset ℕ := T₀.filter (· < J * M_star)
  set BJ0 : Finset ℕ := B ∩ Finset.Icc 0 J
  set BJ1 : Finset ℕ := B ∩ Finset.Icc 1 J
  have himg_sub : S.image (· / M_star) ⊆ BJ0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨x, hxS, rfl⟩
    rcases Finset.mem_filter.mp hxS with ⟨hxT, hxlt⟩
    have hj_lt_J : x / M_star < J := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxlt
    rw [Finset.mem_inter, Finset.mem_Icc]
    refine ⟨?_, Nat.zero_le _, le_of_lt hj_lt_J⟩
    simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, x, hxT, ?_, ?_⟩
    · have := Nat.div_mul_le_self x M_star
      exact this
    · have := Nat.lt_mul_div_succ x (by omega : 0 < M_star)
      rw [mul_comm] at this
      exact this
  have hS_le : S.card ≤ BJ0.card * M_star := by
    rw [Finset.card_eq_sum_card_image (· / M_star) S]
    calc
      ∑ j ∈ S.image (· / M_star), (S.filter (fun x => x / M_star = j)).card
          ≤ ∑ _j ∈ S.image (· / M_star), M_star := by
            apply Finset.sum_le_sum
            intro j _hj
            have hsub : S.filter (fun x => x / M_star = j) ⊆
                Finset.Ico (j * M_star) ((j + 1) * M_star) := by
              intro x hx
              have hdiv : x / M_star = j := (Finset.mem_filter.mp hx).2
              rw [Finset.mem_Ico]
              constructor
              · rw [← hdiv]
                exact Nat.div_mul_le_self x M_star
              · rw [← hdiv, mul_comm]
                have := Nat.lt_mul_div_succ x (by omega : 0 < M_star)
                simpa [mul_comm] using this
            calc
              (S.filter (fun x => x / M_star = j)).card
                  ≤ (Finset.Ico (j * M_star) ((j + 1) * M_star)).card := Finset.card_le_card hsub
              _ = (j + 1) * M_star - j * M_star := Nat.card_Ico _ _
              _ = M_star := by
                rw [Nat.add_mul, one_mul]
                omega
      _ = (S.image (· / M_star)).card * M_star := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ BJ0.card * M_star := Nat.mul_le_mul_right M_star (Finset.card_le_card himg_sub)
  have hBJ0_eq : BJ0 = insert 0 BJ1 := by
    ext j
    simp only [BJ0, BJ1, Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨hjB, _, hjJ⟩
      by_cases hj0 : j = 0
      · left; exact hj0
      · right; exact ⟨hjB, by omega, hjJ⟩
    · rintro (rfl | ⟨hjB, _, hjJ⟩)
      · exact ⟨h0B, le_rfl, Nat.zero_le J⟩
      · exact ⟨hjB, Nat.zero_le j, hjJ⟩
  have h0_not_BJ1 : 0 ∉ BJ1 := by
    simp [BJ1, Finset.mem_Icc]
  have hBJ0_card : BJ0.card = BJ1.card + 1 := by
    rw [hBJ0_eq, Finset.card_insert_of_notMem h0_not_BJ1]
  have h1_mem_BJ1 : 1 ∈ BJ1 := by
    simp [BJ1, h1B, hJ1]
  have hBJ1_pos : 1 ≤ BJ1.card := Finset.card_pos.mpr ⟨1, h1_mem_BJ1⟩
  have hBJ0_le_2 : BJ0.card ≤ 2 * BJ1.card := by omega
  have hS_real : (S.card : ℝ) ≤ 2 * (BJ1.card : ℝ) * (M_star : ℝ) := by
    have hnat : S.card ≤ 2 * BJ1.card * M_star :=
      le_trans hS_le (Nat.mul_le_mul_right M_star hBJ0_le_2)
    exact_mod_cast hnat
  have hd := hDens J hJ1 hJN
  have hMpos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJnonneg : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hprod : α * (J : ℝ) * (M_star : ℝ) ≤ 2 * (BJ1.card : ℝ) * (M_star : ℝ) := by
    have hcast : ((J * M_star : ℕ) : ℝ) = (J : ℝ) * (M_star : ℝ) := Nat.cast_mul J M_star
    rw [hcast, ← mul_assoc] at hd
    exact le_trans hd hS_real
  have hhalf : α * (J : ℝ) ≤ 2 * (BJ1.card : ℝ) := le_of_mul_le_mul_right hprod hMpos
  nlinarith

/-- Step 2a (Coarse-Grained Block Schnirelmann Density with Error Budget `ε_B`):
matching Theorem 3.3 Step 2 verbatim, if `0 ∈ T₀`, `M_* ∈ T₀`, `0 < α`,
`ε_B * m / M_* ≤ α / 10`, and
`|T₀ ∩ [0, (J + 1) * M_*)| ≥ α * (J + 1) * M_* - ε_B * m` for all `1 ≤ J ≤ N`,
then `B = coarseBlockSet T₀ M_* N` satisfies `0 ∈ B`, `1 ∈ B`, and
`|B ∩ [1, J]| ≥ (α / 3) * J` for all `1 ≤ J ≤ N`. -/
theorem coarse_block_schnirelmann_density_with_error
    (T₀ : Finset ℕ) (M_star N m : ℕ) (α ε_B : ℝ)
    (hM : 1 ≤ M_star) (hN : 1 ≤ N) (hα0 : 0 < α)
    (hε_err : ε_B * (m : ℝ) / (M_star : ℝ) ≤ α / 10)
    (h0 : 0 ∈ T₀) (hM_mem : M_star ∈ T₀)
    (hDens : ∀ J : ℕ, 1 ≤ J → J ≤ N →
      α * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
        ((T₀.filter (· < (J + 1) * M_star)).card : ℝ)) :
    0 ∈ coarseBlockSet T₀ M_star N ∧
    1 ∈ coarseBlockSet T₀ M_star N ∧
    ∀ J : ℕ, 1 ≤ J → J ≤ N →
      (α / 3) * (J : ℝ) ≤ ((coarseBlockSet T₀ M_star N ∩ Finset.Icc 1 J).card : ℝ) := by
  set B := coarseBlockSet T₀ M_star N
  have h0B : 0 ∈ B := by
    simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos N, 0, h0, by simp, by omega⟩
  have h1B : 1 ∈ B := by
    simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, M_star, hM_mem, by simp, by omega⟩
  refine ⟨h0B, h1B, fun J hJ1 hJN => ?_⟩
  set BJ0 : Finset ℕ := B ∩ Finset.Icc 0 J
  set BJ1 : Finset ℕ := B ∩ Finset.Icc 1 J
  have h1_mem_BJ1 : 1 ∈ BJ1 := by
    simp [BJ1, h1B, hJ1]
  have hBJ1_pos : 1 ≤ BJ1.card := Finset.card_pos.mpr ⟨1, h1_mem_BJ1⟩
  by_cases hJsmall : (J : ℝ) ≤ 3 / α
  · have h1 : (α / 3) * (J : ℝ) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hJsmall (by linarith : 0 ≤ α / 3)
      have hcancel : (α / 3) * (3 / α) = 1 := by
        rw [div_mul_div_comm, mul_comm α 3]
        exact div_self (by positivity)
      linarith
    have hBJ1_real : (1 : ℝ) ≤ (BJ1.card : ℝ) := by exact_mod_cast hBJ1_pos
    linarith
  · push Not at hJsmall
    have hJbig : 1 < (α / 3) * (J : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hJsmall (by linarith : 0 < α / 3)
      have hcancel : (α / 3) * (3 / α) = 1 := by
        rw [div_mul_div_comm, mul_comm α 3]
        exact div_self (by positivity)
      linarith
    set S : Finset ℕ := T₀.filter (· < (J + 1) * M_star)
    have himg_sub : S.image (· / M_star) ⊆ BJ0 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨x, hxS, rfl⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxT, hxlt⟩
      have hj_lt : x / M_star < J + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxlt
      rw [Finset.mem_inter, Finset.mem_Icc]
      refine ⟨?_, Nat.zero_le _, by omega⟩
      simp only [B, coarseBlockSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, x, hxT, Nat.div_mul_le_self x M_star, ?_⟩
      have := Nat.lt_mul_div_succ x (by omega : 0 < M_star)
      rw [mul_comm] at this
      exact this
    have hS_le : S.card ≤ BJ0.card * M_star := by
      rw [Finset.card_eq_sum_card_image (· / M_star) S]
      calc
        ∑ j ∈ S.image (· / M_star), (S.filter (fun x => x / M_star = j)).card
            ≤ ∑ _j ∈ S.image (· / M_star), M_star := by
              apply Finset.sum_le_sum
              intro j _hj
              have hsub : S.filter (fun x => x / M_star = j) ⊆
                  Finset.Ico (j * M_star) ((j + 1) * M_star) := by
                intro x hx
                have hdiv : x / M_star = j := (Finset.mem_filter.mp hx).2
                rw [Finset.mem_Ico]
                constructor
                · rw [← hdiv]
                  exact Nat.div_mul_le_self x M_star
                · rw [← hdiv, mul_comm]
                  have := Nat.lt_mul_div_succ x (by omega : 0 < M_star)
                  simpa [mul_comm] using this
              calc
                (S.filter (fun x => x / M_star = j)).card
                    ≤ (Finset.Ico (j * M_star) ((j + 1) * M_star)).card := Finset.card_le_card hsub
                _ = (j + 1) * M_star - j * M_star := Nat.card_Ico _ _
                _ = M_star := by
                  rw [Nat.add_mul, one_mul]
                  omega
        _ = (S.image (· / M_star)).card * M_star := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ BJ0.card * M_star := Nat.mul_le_mul_right M_star (Finset.card_le_card himg_sub)
    have hBJ0_eq : BJ0 = insert 0 BJ1 := by
      ext j
      simp only [BJ0, BJ1, Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨hjB, _, hjJ⟩
        by_cases hj0 : j = 0
        · left; exact hj0
        · right; exact ⟨hjB, by omega, hjJ⟩
      · rintro (rfl | ⟨hjB, _, hjJ⟩)
        · exact ⟨h0B, le_rfl, Nat.zero_le J⟩
        · exact ⟨hjB, Nat.zero_le j, hjJ⟩
    have h0_not_BJ1 : 0 ∉ BJ1 := by
      simp [BJ1, Finset.mem_Icc]
    have hBJ0_card : BJ0.card = BJ1.card + 1 := by
      rw [hBJ0_eq, Finset.card_insert_of_notMem h0_not_BJ1]
    have hS_real : (S.card : ℝ) ≤ ((BJ1.card : ℝ) + 1) * (M_star : ℝ) := by
      have hnat : S.card ≤ (BJ1.card + 1) * M_star := hBJ0_card ▸ hS_le
      have hcast : (S.card : ℝ) ≤ (((BJ1.card + 1) * M_star : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hd := hDens J hJ1 hJN
    have hMpos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_cast : α * (((J : ℝ) + 1) * (M_star : ℝ)) - ε_B * (m : ℝ) ≤
        ((BJ1.card : ℝ) + 1) * (M_star : ℝ) := by
      have h1 := le_trans hd hS_real
      push_cast at h1
      exact h1
    have hε_mul : ε_B * (m : ℝ) ≤ (α / 10) * (M_star : ℝ) :=
      (div_le_iff₀ hMpos).mp hε_err
    have hprod : (α * (J : ℝ) + (9 / 10) * α) * (M_star : ℝ) ≤
        ((BJ1.card : ℝ) + 1) * (M_star : ℝ) := by
      nlinarith
    have hdiv : α * (J : ℝ) + (9 / 10) * α ≤ (BJ1.card : ℝ) + 1 :=
      le_of_mul_le_mul_right hprod hMpos
    linarith

/-- Unconditional Schnirelmann's Theorem (1930) on a finite scale `[1, N]`:
if `0 ∈ A`, `0 ∈ B`, `|A ∩ [1, n]| ≥ α * n` and `|B ∩ [1, n]| ≥ β * n` for all `1 ≤ n ≤ N`
(with `0 ≤ β ≤ 1`), then `|(A + B) ∩ [1, n]| ≥ (α + β - α * β) * n` for all `1 ≤ n ≤ N`. -/
theorem schnirelmann_sumset_density
    (A B : Finset ℕ) (N : ℕ) (α β : ℝ)
    (hβ1 : β ≤ 1)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA : ∀ n : ℕ, 1 ≤ n → n ≤ N → α * (n : ℝ) ≤ ((A ∩ Finset.Icc 1 n).card : ℝ))
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ N → β * (n : ℝ) ≤ ((B ∩ Finset.Icc 1 n).card : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N →
      (α + β - α * β) * (n : ℝ) ≤ (((A + B) ∩ Finset.Icc 1 n).card : ℝ) := by
  -- Strong induction proves the stronger gap-filling inequality for all n ≤ N:
  -- |(A + B) ∩ [1, n]| ≥ |A ∩ [1, n]| + β * (n - |A ∩ [1, n]|).
  have hgap : ∀ n : ℕ, n ≤ N →
      ((A ∩ Finset.Icc 1 n).card : ℝ) +
        β * ((n : ℝ) - ((A ∩ Finset.Icc 1 n).card : ℝ)) ≤
      (((A + B) ∩ Finset.Icc 1 n).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      by_cases hne : (A ∩ Finset.Icc 1 n).Nonempty
      · set a := (A ∩ Finset.Icc 1 n).max' hne
        have ha_mem : a ∈ A ∩ Finset.Icc 1 n := Finset.max'_mem _ hne
        have haA : a ∈ A := (Finset.mem_inter.mp ha_mem).1
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_inter.mp ha_mem).2).1
        have han : a ≤ n := (Finset.mem_Icc.mp (Finset.mem_inter.mp ha_mem).2).2
        have hA_split : A ∩ Finset.Icc 1 n = insert a (A ∩ Finset.Icc 1 (a - 1)) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨hxA, hx1, hxn⟩
            have hxa : x ≤ a := Finset.le_max' (A ∩ Finset.Icc 1 n) x
              (Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨hx1, hxn⟩⟩)
            rcases eq_or_lt_of_le hxa with rfl | hlt
            · left; rfl
            · right; exact ⟨hxA, hx1, by omega⟩
          · rintro (rfl | ⟨hxA, hx1, hxa⟩)
            · exact ⟨haA, ha1, han⟩
            · exact ⟨hxA, hx1, by omega⟩
        have ha_not : a ∉ A ∩ Finset.Icc 1 (a - 1) := by
          simp only [Finset.mem_inter, Finset.mem_Icc]
          omega
        have hA_card : (A ∩ Finset.Icc 1 n).card = (A ∩ Finset.Icc 1 (a - 1)).card + 1 := by
          rw [hA_split, Finset.card_insert_of_notMem ha_not]
        -- Partition three disjoint subsets inside (A + B) ∩ [1, n].
        set P1 : Finset ℕ := (A + B) ∩ Finset.Icc 1 (a - 1)
        set P2 : Finset ℕ := {a}
        set P3 : Finset ℕ := (B ∩ Finset.Icc 1 (n - a)).image (a + ·)
        have hP1_sub : P1 ⊆ (A + B) ∩ Finset.Icc 1 n := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxAB, hxI⟩
          rcases Finset.mem_Icc.mp hxI with ⟨hx1, hxa⟩
          exact Finset.mem_inter.mpr ⟨hxAB, Finset.mem_Icc.mpr ⟨hx1, by omega⟩⟩
        have hP2_sub : P2 ⊆ (A + B) ∩ Finset.Icc 1 n := by
          intro x hx
          rcases Finset.mem_singleton.mp hx with rfl
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_add.mpr ⟨a, haA, 0, h0B, add_zero a⟩, Finset.mem_Icc.mpr ⟨ha1, han⟩⟩
        have hP3_sub : P3 ⊆ (A + B) ∩ Finset.Icc 1 n := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          rcases Finset.mem_inter.mp hb with ⟨hbB, hbI⟩
          rcases Finset.mem_Icc.mp hbI with ⟨hb1, hbna⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_add.mpr ⟨a, haA, b, hbB, rfl⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hdisj12 : Disjoint P1 P2 := by
          rw [Finset.disjoint_singleton_right]
          simp only [P1, Finset.mem_inter, Finset.mem_Icc]
          omega
        have hdisj12_3 : Disjoint (P1 ∪ P2) P3 := by
          rw [Finset.disjoint_left]
          intro x hx12 hx3
          rcases Finset.mem_image.mp hx3 with ⟨b, hb, rfl⟩
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_inter.mp hb).2).1
          rcases Finset.mem_union.mp hx12 with hx1 | hx2
          · have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx1).2).2
            omega
          · have := Finset.mem_singleton.mp hx2
            omega
        have hP3_card : P3.card = (B ∩ Finset.Icc 1 (n - a)).card :=
          Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
        have hcard_union : P1.card + 1 + (B ∩ Finset.Icc 1 (n - a)).card ≤
            ((A + B) ∩ Finset.Icc 1 n).card := by
          have hunion_sub : (P1 ∪ P2) ∪ P3 ⊆ (A + B) ∩ Finset.Icc 1 n :=
            Finset.union_subset (Finset.union_subset hP1_sub hP2_sub) hP3_sub
          have hle := Finset.card_le_card hunion_sub
          rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
            Finset.card_singleton, hP3_card] at hle
          exact hle
        have hIH := ih (a - 1) (by omega) (by omega)
        have hB_gap : β * ((n - a : ℕ) : ℝ) ≤ ((B ∩ Finset.Icc 1 (n - a)).card : ℝ) := by
          by_cases hna : n = a
          · simp [hna]
          · exact hB (n - a) (by omega) (by omega)
        have hcard_real : (P1.card : ℝ) + 1 + ((B ∩ Finset.Icc 1 (n - a)).card : ℝ) ≤
            (((A + B) ∩ Finset.Icc 1 n).card : ℝ) := by
          exact_mod_cast hcard_union
        have hA_card_real : ((A ∩ Finset.Icc 1 n).card : ℝ) =
            ((A ∩ Finset.Icc 1 (a - 1)).card : ℝ) + 1 := by
          exact_mod_cast hA_card
        have ha_sub_real : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          simpa using (Nat.cast_sub ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - ((1 : ℕ) : ℝ))
        have hna_sub_real : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) :=
          Nat.cast_sub han
        rw [hA_card_real]
        rw [ha_sub_real] at hIH
        rw [hna_sub_real] at hB_gap
        linarith
      · have hAempty : A ∩ Finset.Icc 1 n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hAempty, Finset.card_empty, Nat.cast_zero, zero_add, sub_zero]
        have hsub : B ∩ Finset.Icc 1 n ⊆ (A + B) ∩ Finset.Icc 1 n := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hb, hxI⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨0, h0A, x, hb, zero_add x⟩, hxI⟩
        have hcard : ((B ∩ Finset.Icc 1 n).card : ℝ) ≤ (((A + B) ∩ Finset.Icc 1 n).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        by_cases hn0 : n = 0
        · simp [hn0]
        · exact le_trans (hB n (by omega) hnN) hcard
  intro n hn1 hnN
  have hg := hgap n hnN
  have ha := hA n hn1 hnN
  have h1β : 0 ≤ 1 - β := by linarith
  have hcomb : (1 - β) * (α * (n : ℝ)) ≤ (1 - β) * ((A ∩ Finset.Icc 1 n).card : ℝ) :=
    mul_le_mul_of_nonneg_left ha h1β
  nlinarith

/-- Pigeonhole completion: if `0 ∈ S` and `|S ∩ [1, m]| ≥ m / 2` for all `1 ≤ m ≤ N`,
then `S + S` covers the entire interval `[0, N]`. -/
theorem schnirelmann_double_covers_of_half
    (S : Finset ℕ) (N : ℕ) (h0 : 0 ∈ S)
    (hS : ∀ m : ℕ, 1 ≤ m → m ≤ N → (m : ℝ) / 2 ≤ ((S ∩ Finset.Icc 1 m).card : ℝ)) :
    Finset.Icc 0 N ⊆ S + S := by
  intro m hm
  rcases Finset.mem_Icc.mp hm with ⟨_, hmN⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact Finset.mem_add.mpr ⟨0, h0, 0, h0, rfl⟩
  by_cases hmS : m ∈ S
  · exact Finset.mem_add.mpr ⟨m, hmS, 0, h0, add_zero m⟩
  set X : Finset ℕ := S ∩ Finset.Icc 1 (m - 1)
  have hXeq : X = S ∩ Finset.Icc 1 m := by
    ext x
    simp only [X, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hxS, hx1, hxm⟩
      exact ⟨hxS, hx1, by omega⟩
    · rintro ⟨hxS, hx1, hxm⟩
      have hne : x ≠ m := fun h => hmS (h ▸ hxS)
      exact ⟨hxS, hx1, by omega⟩
  have hXcard : m ≤ 2 * X.card := by
    have hr := hS m (by omega) hmN
    rw [← hXeq] at hr
    have hr2 : (m : ℝ) ≤ ((2 * X.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr2
  set Y : Finset ℕ := X.image (fun x => m - x)
  have hYcard : Y.card = X.card := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h => ?_
    have h1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx₁).2).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx₂).2).2
    omega
  have hXsub : X ⊆ Finset.Icc 1 (m - 1) := Finset.inter_subset_right
  have hYsub : Y ⊆ Finset.Icc 1 (m - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2 with ⟨hx1, hxm⟩
    rw [Finset.mem_Icc]
    omega
  have hnot_disj : ¬ Disjoint X Y := by
    intro hdisj
    have hcard := Finset.card_le_card (Finset.union_subset hXsub hYsub)
    rw [Finset.card_union_of_disjoint hdisj, hYcard, Nat.card_Icc] at hcard
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzX, hzY⟩
  rcases Finset.mem_image.mp hzY with ⟨x, hxX, hxz⟩
  have hxS : x ∈ S := (Finset.mem_inter.mp hxX).1
  have hzS : z ∈ S := (Finset.mem_inter.mp hzX).1
  have hxm : x ≤ m := by
    have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hxX).2).2
    omega
  exact Finset.mem_add.mpr ⟨x, hxS, z, hzS, by omega⟩

private lemma one_sub_pow_mul_le_one {β : ℝ} (hβ1 : β ≤ 1) (k : ℕ) :
    (1 - β) ^ k * (1 + (k : ℝ) * β) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_nn : 0 ≤ (1 - β) ^ k := pow_nonneg (by linarith) k
    have hstep : (1 - β) * (1 + ((k + 1 : ℕ) : ℝ) * β) ≤ 1 + (k : ℝ) * β := by
      push_cast
      nlinarith [sq_nonneg β]
    calc
      (1 - β) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * β)
          = (1 - β) ^ k * ((1 - β) * (1 + ((k + 1 : ℕ) : ℝ) * β)) := by ring
      _ ≤ (1 - β) ^ k * (1 + (k : ℝ) * β) := mul_le_mul_of_nonneg_left hstep hpow_nn
      _ ≤ 1 := ih

/-- Unconditional Schnirelmann finite-scale basis covering theorem:
if `0 ∈ B`, `0 < β ≤ 1`, and `|B ∩ [1, J]| ≥ β * J` for all `1 ≤ J ≤ N`,
then for `r = 2 * ⌈1 / β⌉₊`, `sumsetPow r B` covers the entire interval `[0, N]`. -/
theorem schnirelmann_basis_covering
    (B : Finset ℕ) (N : ℕ) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (h0 : 0 ∈ B)
    (hB : ∀ J : ℕ, 1 ≤ J → J ≤ N → β * (J : ℝ) ≤ ((B ∩ Finset.Icc 1 J).card : ℝ)) :
    Finset.Icc 0 N ⊆ sumsetPow (2 * Nat.ceil (1 / β)) B := by
  have hiter : ∀ k : ℕ, 1 ≤ k →
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        (1 - (1 - β) ^ k) * (n : ℝ) ≤ ((sumsetPow k B ∩ Finset.Icc 1 n).card : ℝ) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        intro n hn1 hnN
        rw [sumsetPow_one]
        simpa using hB n hn1 hnN
      | succ k =>
        have hprev := ih (Nat.succ_pos k)
        have h0_prev : 0 ∈ sumsetPow (k + 1) B := zero_mem_sumsetPow h0 (k + 1)
        have hstep := schnirelmann_sumset_density (sumsetPow (k + 1) B) B N
          (1 - (1 - β) ^ (k + 1)) β hβ1 h0_prev h0 hprev hB
        intro n hn1 hnN
        have heq : (1 - (1 - β) ^ (k + 1)) + β - (1 - (1 - β) ^ (k + 1)) * β =
            1 - (1 - β) ^ (k + 2) := by ring
        rw [sumsetPow_succ]
        rw [heq] at hstep
        exact hstep n hn1 hnN
  set k := Nat.ceil (1 / β)
  have hk_pos : 1 ≤ k := by
    have h1 : (0 : ℝ) < 1 / β := div_pos zero_lt_one hβ0
    have hk_gt : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    have : 0 < k := Nat.cast_pos.mp hk_gt
    omega
  have hkβ : 1 ≤ (k : ℝ) * β := by
    have hceil : 1 / β ≤ (k : ℝ) := Nat.le_ceil (1 / β)
    have := mul_le_mul_of_nonneg_right hceil (le_of_lt hβ0)
    rwa [div_mul_cancel₀ _ (ne_of_gt hβ0)] at this
  have hpow_half : (1 - β) ^ k ≤ 1 / 2 := by
    have hmul := one_sub_pow_mul_le_one hβ1 k
    have h2 : (2 : ℝ) ≤ 1 + (k : ℝ) * β := by linarith
    have hnn : 0 ≤ (1 - β) ^ k := pow_nonneg (by linarith) k
    nlinarith
  have hhalf : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      (m : ℝ) / 2 ≤ ((sumsetPow k B ∩ Finset.Icc 1 m).card : ℝ) := by
    intro m hm1 hmN
    have hi := hiter k hk_pos m hm1 hmN
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hdouble := schnirelmann_double_covers_of_half (sumsetPow k B) N
    (zero_mem_sumsetPow h0 k) hhalf
  have h2k : 2 * k = k + k := by omega
  rw [h2k, sumsetPow_add]
  exact hdouble

/-- Unconditional coarse-grained block covering via Schnirelmann's theorem:
under the density hypothesis of `coarse_block_schnirelmann_density`, setting
`r₁ = 2 * ⌈3 / α⌉₊` yields a witness `y ∈ sumsetPow r₁ T₀` in `[k * M_*, (k + r₁) * M_*)`
for every `k ≤ N`. -/
theorem coarse_block_cover_of_schnirelmann
    (T₀ : Finset ℕ) (M_star N : ℕ) (α : ℝ)
    (hM : 1 ≤ M_star) (hN : 1 ≤ N) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h0 : 0 ∈ T₀) (hM_mem : M_star ∈ T₀)
    (hDens : ∀ J : ℕ, 1 ≤ J → J ≤ N →
      α * ((J * M_star : ℕ) : ℝ) ≤ ((T₀.filter (· < J * M_star)).card : ℝ)) :
    ∀ k ≤ N, ∃ y ∈ sumsetPow (2 * Nat.ceil (3 / α)) T₀,
      k * M_star ≤ y ∧ y < (k + 2 * Nat.ceil (3 / α)) * M_star := by
  have ⟨h0B, _, hBdens⟩ := coarse_block_schnirelmann_density T₀ M_star N α hM hN
    h0 hM_mem hDens
  have hdiv : 1 / (α / 3) = 3 / α := by ring
  have hcov := schnirelmann_basis_covering (coarseBlockSet T₀ M_star N) N (α / 3)
    (by linarith) (by linarith) h0B hBdens
  rw [hdiv] at hcov
  set r₁ := 2 * Nat.ceil (3 / α)
  intro k hkN
  have hk_mem : k ∈ sumsetPow r₁ (coarseBlockSet T₀ M_star N) :=
    hcov (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkN⟩)
  obtain ⟨f, hfB, hfsum⟩ := mem_sumsetPow_iff.mp hk_mem
  have hpick : ∀ i : Fin r₁, ∃ x ∈ T₀, f i * M_star ≤ x ∧ x < (f i + 1) * M_star := by
    intro i
    exact (Finset.mem_filter.mp (hfB i)).2
  choose g hgT hg_lo hg_hi using hpick
  refine ⟨∑ i : Fin r₁, g i, mem_sumsetPow_iff.mpr ⟨g, hgT, rfl⟩, ?_, ?_⟩
  · calc
      k * M_star = (∑ i : Fin r₁, f i) * M_star := by rw [hfsum]
      _ = ∑ i : Fin r₁, f i * M_star := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin r₁, g i := Finset.sum_le_sum fun i _ => hg_lo i
  · have hr₁_pos : 0 < r₁ := by
      have hpos : (0 : ℝ) < 3 / α := div_pos (by norm_num) hα0
      have hceil_pos : 0 < Nat.ceil (3 / α) := Nat.cast_pos.mp (lt_of_lt_of_le hpos (Nat.le_ceil _))
      omega
    have hstrict : ∑ i : Fin r₁, g i < ∑ i : Fin r₁, (f i + 1) * M_star :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hg_hi i))
        ⟨⟨0, hr₁_pos⟩, Finset.mem_univ _, hg_hi ⟨0, hr₁_pos⟩⟩
    have hrhs : ∑ i : Fin r₁, (f i + 1) * M_star = (k + r₁) * M_star := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hfsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- Bridge lemma identifying `Mann.sumsetPow` with `SubHalfEngine.sumsetPow`. -/
lemma mann_sumsetPow_eq_sumsetPow (k : ℕ) (A : Finset ℕ) :
    Mann.sumsetPow k A = sumsetPow k A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Mann.sumsetPow_succ, sumsetPow_succ, ih]

/-- Unconditional sharp coarse-grained block covering via **Mann's Theorem (1942)**:
under the `ε_B`-density hypothesis of `coarse_block_schnirelmann_density_with_error`,
setting Mann's exact sharp `r₁ = ⌈3 / α⌉₊` yields a witness `y ∈ sumsetPow r₁ T₀` in
`[k * M_*, (k + r₁) * M_*)` for every `k ≤ N`. -/
theorem coarse_block_cover_of_mann
    (T₀ : Finset ℕ) (M_star N m : ℕ) (α ε_B : ℝ)
    (hM : 1 ≤ M_star) (hN : 1 ≤ N) (hα0 : 0 < α)
    (hε_err : ε_B * (m : ℝ) / (M_star : ℝ) ≤ α / 10)
    (h0 : 0 ∈ T₀) (hM_mem : M_star ∈ T₀)
    (hDens : ∀ J : ℕ, 1 ≤ J → J ≤ N →
      α * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
        ((T₀.filter (· < (J + 1) * M_star)).card : ℝ)) :
    ∀ k ≤ N, ∃ y ∈ sumsetPow (Nat.ceil (3 / α)) T₀,
      k * M_star ≤ y ∧ y < (k + Nat.ceil (3 / α)) * M_star := by
  have ⟨h0B, _, hBdens⟩ := coarse_block_schnirelmann_density_with_error T₀ M_star N m α ε_B
    hM hN hα0 hε_err h0 hM_mem hDens
  have hdiv : 1 / (α / 3) = 3 / α := by ring
  have hcov_mann := Mann.mann_iterated_covering (coarseBlockSet T₀ M_star N) N (α / 3)
    (by linarith) h0B hBdens
  dsimp only at hcov_mann
  rw [hdiv, mann_sumsetPow_eq_sumsetPow] at hcov_mann
  set r₁ := Nat.ceil (3 / α)
  intro k hkN
  have hk_mem : k ∈ sumsetPow r₁ (coarseBlockSet T₀ M_star N) :=
    hcov_mann (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkN⟩)
  obtain ⟨f, hfB, hfsum⟩ := mem_sumsetPow_iff.mp hk_mem
  have hpick : ∀ i : Fin r₁, ∃ x ∈ T₀, f i * M_star ≤ x ∧ x < (f i + 1) * M_star := by
    intro i
    exact (Finset.mem_filter.mp (hfB i)).2
  choose g hgT hg_lo hg_hi using hpick
  refine ⟨∑ i : Fin r₁, g i, mem_sumsetPow_iff.mpr ⟨g, hgT, rfl⟩, ?_, ?_⟩
  · calc
      k * M_star = (∑ i : Fin r₁, f i) * M_star := by rw [hfsum]
      _ = ∑ i : Fin r₁, f i * M_star := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin r₁, g i := Finset.sum_le_sum fun i _ => hg_lo i
  · have hr₁_pos : 0 < r₁ := by
      have hpos : (0 : ℝ) < 3 / α := div_pos (by norm_num) hα0
      exact Nat.cast_pos.mp (lt_of_lt_of_le hpos (Nat.le_ceil _))
    have hstrict : ∑ i : Fin r₁, g i < ∑ i : Fin r₁, (f i + 1) * M_star :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hg_hi i))
        ⟨⟨0, hr₁_pos⟩, Finset.mem_univ _, hg_hi ⟨0, hr₁_pos⟩⟩
    have hrhs : ∑ i : Fin r₁, (f i + 1) * M_star = (k + r₁) * M_star := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hfsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- Step 3 (Exact Lift from Coarse-Grained Block Covering):
combining a contiguous interval `[r₀ * M_*, (r₀ + r₁ + 1) * M_*] ⊆ sumsetPow (2 * r₀ + r₁) T₀`
with coarse-grained block covering up to `N = m / M_* - 1` yields EVERY integer
`z ∈ [(r₀ + r₁) * M_*, m)` in `sumsetPow (2 * r₀ + 2 * r₁) T₀`. -/
theorem coarse_grained_lift_to_full_interval
    (T₀ : Finset ℕ) (M_star m r₀ r₁ : ℕ)
    (hM : 1 ≤ M_star) (hr : 1 ≤ r₀ + r₁)
    (hInt : Finset.Icc (r₀ * M_star) ((r₀ + r₁ + 1) * M_star) ⊆ sumsetPow (2 * r₀ + r₁) T₀)
    (hCoarse : ∀ k ≤ m / M_star - 1, ∃ y ∈ sumsetPow r₁ T₀,
      k * M_star ≤ y ∧ y < (k + r₁) * M_star) :
    ∀ z : ℕ, (r₀ + r₁) * M_star ≤ z → z < m → z ∈ sumsetPow (2 * r₀ + 2 * r₁) T₀ := by
  intro z hz_lo hz_hi
  have hdiv_ge : r₀ + r₁ ≤ z / M_star := (Nat.le_div_iff_mul_le (by omega)).mpr hz_lo
  have hdiv_le : z / M_star ≤ m / M_star := Nat.div_le_div_right (le_of_lt hz_hi)
  set k : ℕ := z / M_star - (r₀ + r₁)
  have hk_add : k + (r₀ + r₁) = z / M_star := Nat.sub_add_cancel hdiv_ge
  have hk_le : k ≤ m / M_star - 1 := by omega
  obtain ⟨y, hy_mem, hy_lo, hy_hi⟩ := hCoarse k hk_le
  have hz_ge_mul : (k + (r₀ + r₁)) * M_star ≤ z := by
    rw [hk_add]
    exact Nat.div_mul_le_self z M_star
  have hz_lt_mul : z < (k + (r₀ + r₁) + 1) * M_star := by
    rw [hk_add, mul_comm]
    have := Nat.lt_mul_div_succ z (by omega : 0 < M_star)
    simpa [mul_comm] using this
  have hy_le_z : y ≤ z := by
    have h1 : (k + r₁) * M_star ≤ (k + (r₀ + r₁)) * M_star :=
      Nat.mul_le_mul_right M_star (by omega)
    omega
  have hsub_mem : z - y ∈ Finset.Icc (r₀ * M_star) ((r₀ + r₁ + 1) * M_star) := by
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (k + (r₀ + r₁)) * M_star = (k + r₁) * M_star + r₀ * M_star := by ring
      omega
    · have h2 : (k + (r₀ + r₁) + 1) * M_star = k * M_star + (r₀ + r₁ + 1) * M_star := by ring
      omega
  have hx_mem : z - y ∈ sumsetPow (2 * r₀ + r₁) T₀ := hInt hsub_mem
  have hsteps : 2 * r₀ + 2 * r₁ = (2 * r₀ + r₁) + r₁ := by omega
  rw [hsteps, sumsetPow_add]
  exact Finset.mem_add.mpr ⟨z - y, hx_mem, y, hy_mem, Nat.sub_add_cancel hy_le_z⟩

/-- Unconditional iterated residue-class covering in `ZMod M` via **Kneser's Addition
Theorem (1955)** (`Kneser.finiteCyclicKneser_proved`):
if `0 ∈ A₀`, the residues of `A₀` mod `M` generate all of `ZMod M`, and
`|(A₀ mod M)| = d`, then `sumsetPow (2 * M / d) A₀` hits every residue class mod `M`. -/
theorem kneser_iterated_mod_covering
    (A₀ : Finset ℕ) (M : ℕ) (hM : 1 ≤ M) (h0 : 0 ∈ A₀)
    (hgen : AddSubgroup.closure
      ((A₀.image (fun a : ℕ => (a : ZMod M)) : Finset (ZMod M)) : Set (ZMod M)) = ⊤) :
    let Amod : Finset (ZMod M) := A₀.image (fun a : ℕ => (a : ZMod M))
    ∀ j < M, ∃ x ∈ sumsetPow (2 * M / Amod.card) A₀, x % M = j := by
  have : NeZero M := ⟨by omega⟩
  intro Amod
  have h0Amod : (0 : ZMod M) ∈ Amod := Finset.mem_image.mpr ⟨0, h0, Nat.cast_zero⟩
  have hAmod_ne : Amod.Nonempty := ⟨0, h0Amod⟩
  have hAmod_pos : 0 < Amod.card := Finset.card_pos.mpr hAmod_ne
  -- Image of sumsetPow k A₀ in ZMod M.
  let S : ℕ → Finset (ZMod M) := fun k => (sumsetPow k A₀).image (fun a : ℕ => (a : ZMod M))
  have hS_succ : ∀ k, S (k + 1) = S k + Amod := by
    intro k
    ext z
    simp only [S, Amod, sumsetPow_succ, Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, a, ha, rfl⟩, rfl⟩
      exact ⟨(u : ZMod M), ⟨u, hu, rfl⟩, (a : ZMod M), ⟨a, ha, rfl⟩, (Nat.cast_add u a).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨u + a, ⟨u, hu, a, ha, rfl⟩, Nat.cast_add u a⟩
  have hS_one : S 1 = Amod := by
    simp only [S, Amod]
    rw [sumsetPow_one]
  have hS_ne : ∀ k, (S k).Nonempty := fun k =>
    ⟨0, Finset.mem_image.mpr ⟨0, zero_mem_sumsetPow h0 k, Nat.cast_zero⟩⟩
  -- Key Kneser growth step: if S(k + 1) ≠ univ, then 2 * |S(k + 1)| ≥ 2 * |S k| + |Amod|.
  have hgrow : ∀ k, S (k + 1) = Finset.univ ∨ 2 * (S k).card + Amod.card ≤ 2 * (S (k + 1)).card := by
    intro k
    rw [hS_succ k]
    obtain ⟨H, hHstab, Hfin, hHfin, hHcard⟩ :=
      Kneser.finiteCyclicKneser_proved M (S k) Amod (hS_ne k) hAmod_ne
    by_cases hHtop : H = ⊤
    · left
      ext z
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := (hS_ne k).add hAmod_ne
      have hmem : z - w ∈ H := by rw [hHtop]; trivial
      have h := (hHstab (z - w) hmem w).mp hw
      simpa using h
    · right
      have hnot_sub : ¬ (Amod : Set (ZMod M)) ⊆ H := by
        intro hsub
        have hcl : AddSubgroup.closure (Amod : Set (ZMod M)) ≤ H := by
          rw [AddSubgroup.closure_le]
          exact hsub
        rw [hgen] at hcl
        exact hHtop (top_unique hcl)
      obtain ⟨a₀, ha₀_mem, ha₀_notH⟩ := Set.not_subset.mp hnot_sub
      have h0H : (0 : ZMod M) ∈ Hfin := (hHfin 0).mpr H.zero_mem
      have hSk_le : (S k).card ≤ (S k + Hfin).card := by
        refine Finset.card_le_card fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0H, add_zero x⟩
      have hA_le : Amod.card ≤ (Amod + Hfin).card := by
        refine Finset.card_le_card fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0H, add_zero x⟩
      -- Two disjoint H-cosets Hfin and (a₀ + Hfin) lie inside Amod + Hfin.
      have hcoset0 : Hfin ⊆ Amod + Hfin := fun h hh =>
        Finset.mem_add.mpr ⟨0, h0Amod, h, hh, zero_add h⟩
      have hcoset1 : Hfin.image (a₀ + ·) ⊆ Amod + Hfin := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨h, hh, rfl⟩
        exact Finset.mem_add.mpr ⟨a₀, ha₀_mem, h, hh, rfl⟩
      have hdisj : Disjoint Hfin (Hfin.image (a₀ + ·)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz2 with ⟨h, hh, rfl⟩
        have hzH : a₀ + h ∈ H := (hHfin _).mp hz1
        have hhH : h ∈ H := (hHfin _).mp hh
        have ha₀H : a₀ ∈ H := by
          have := H.sub_mem hzH hhH
          simpa using this
        exact ha₀_notH ha₀H
      have h2H_le : 2 * Hfin.card ≤ (Amod + Hfin).card := by
        have hle := Finset.card_le_card (Finset.union_subset hcoset0 hcoset1)
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)] at hle
        omega
      omega
  -- Induct to show S k = univ or (k + 1) * |Amod| ≤ 2 * |S k| for all k ≥ 1.
  have hlin : ∀ k, 1 ≤ k → S k = Finset.univ ∨ (k + 1) * Amod.card ≤ 2 * (S k).card := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        right
        rw [hS_one]
      | succ k =>
        rcases ih (Nat.succ_pos k) with htop | hdim
        · left
          ext z
          simp only [Finset.mem_univ, iff_true]
          rw [hS_succ (k + 1)]
          exact Finset.mem_add.mpr ⟨z, by rw [htop]; exact Finset.mem_univ z, 0, h0Amod, add_zero z⟩
        · rcases hgrow (k + 1) with htop | hstep
          · left; exact htop
          · right
            have hmul : (k + 1 + 1 + 1) * Amod.card = (k + 1 + 1) * Amod.card + Amod.card := by ring
            omega
  set r₀ := 2 * M / Amod.card
  have hAmod_le_M : Amod.card ≤ M := by
    calc
      Amod.card ≤ Fintype.card (ZMod M) := Finset.card_le_univ _
      _ = M := ZMod.card M
  have hr₀_pos : 1 ≤ r₀ := by
    have h1 : Amod.card ≤ 2 * M := by omega
    exact (Nat.le_div_iff_mul_le hAmod_pos).mpr (by omega)
  have hfull : S r₀ = Finset.univ := by
    rcases hlin r₀ hr₀_pos with htop | hdim
    · exact htop
    · exfalso
      have hSr₀_le : (S r₀).card ≤ M := by
        calc
          (S r₀).card ≤ Fintype.card (ZMod M) := Finset.card_le_univ _
          _ = M := ZMod.card M
      have hgt : 2 * M < (r₀ + 1) * Amod.card := by
        have := Nat.lt_mul_div_succ (2 * M) hAmod_pos
        simpa [r₀, mul_comm] using this
      omega
  intro j hj
  have hj_mem : (j : ZMod M) ∈ S r₀ := by
    rw [hfull]
    exact Finset.mem_univ _
  rcases Finset.mem_image.mp hj_mem with ⟨x, hx, hxeq⟩
  refine ⟨x, hx, ?_⟩
  have hval := congrArg ZMod.val hxeq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at hval
  exact hval

/-- Unconditional End-to-End Quantitative Finite-Scale Kneser–Mann Lift (`kneser_mann_interval_lift`):
combines unconditional Kneser (1955) (`kneser_iterated_mod_covering`, Step 1a),
`cyclic_full_to_contiguous_interval` (Step 1b), unconditional Mann (1942) with exact `r₁ = ⌈3/α⌉₊`
and error budget `ε_B` (`coarse_block_cover_of_mann`, Step 2), and
`coarse_grained_lift_to_full_interval` (Step 3) to conclude that every integer
`z ∈ [(r₀ + r₁) * M_*, m)` lies in `sumsetPow (2 * r₀ + 2 * r₁) T₀`. -/
theorem kneser_mann_interval_lift
    (A₀ T₀ : Finset ℕ) (M_star m : ℕ) (α ε_B : ℝ)
    (hM : 1 ≤ M_star) (hN : 1 ≤ m / M_star - 1)
    (hα0 : 0 < α)
    (hε_err : ε_B * (m : ℝ) / (M_star : ℝ) ≤ α / 10)
    (hsub : A₀ ⊆ T₀)
    (h0 : 0 ∈ A₀) (hM_mem : M_star ∈ A₀) (hle : ∀ a ∈ A₀, a ≤ M_star)
    (hgen : AddSubgroup.closure
      ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) : Set (ZMod M_star)) = ⊤)
    (hDens : ∀ J : ℕ, 1 ≤ J → J ≤ m / M_star - 1 →
      α * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
        ((T₀.filter (· < (J + 1) * M_star)).card : ℝ)) :
    let r₀ := 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card
    let r₁ := Nat.ceil (3 / α)
    ∀ z : ℕ, (r₀ + r₁) * M_star ≤ z → z < m → z ∈ sumsetPow (2 * r₀ + 2 * r₁) T₀ := by
  have : NeZero M_star := ⟨by omega⟩
  intro r₀ r₁
  have hAmod_pos : 0 < (A₀.image (fun a : ℕ => (a : ZMod M_star))).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0, Nat.cast_zero⟩⟩
  have hAmod_le : (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ M_star := by
    calc
      (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ Fintype.card (ZMod M_star) :=
        Finset.card_le_univ _
      _ = M_star := ZMod.card M_star
  have hr₀_pos : 1 ≤ r₀ := (Nat.le_div_iff_mul_le hAmod_pos).mpr (by omega)
  have hmod := kneser_iterated_mod_covering A₀ M_star hM h0 hgen
  have hIntA := cyclic_full_to_contiguous_interval A₀ M_star r₀ r₁ hM hr₀_pos h0 hM_mem hle hmod
  have hIntT : Finset.Icc (r₀ * M_star) ((r₀ + r₁ + 1) * M_star) ⊆
      sumsetPow (2 * r₀ + r₁) T₀ :=
    hIntA.trans (sumsetPow_mono hsub _)
  have hCoarse := coarse_block_cover_of_mann T₀ M_star (m / M_star - 1) m α ε_B
    hM hN hα0 hε_err (hsub h0) (hsub hM_mem) hDens
  exact coarse_grained_lift_to_full_interval T₀ M_star m r₀ r₁ hM (by omega) hIntT hCoarse

end KneserMannLift

/-! ### Section 5: Graded Slice Basis-Span Contradiction -/

section GradedSliceContradiction

/-- Finite submodularity of `finrank` over any `Finset` of submodules containing `V`. -/
lemma finrank_sup_finset_sub_le
    {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (V : Submodule K E) (U : ι → Submodule K E) (hVU : ∀ i, V ≤ U i) (s : Finset ι) :
    Module.finrank K (V ⊔ s.sup U : Submodule K E) - Module.finrank K V ≤
      ∑ i ∈ s, (Module.finrank K (U i) - Module.finrank K V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq, Nat.sub_self, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    set W : Submodule K E := V ⊔ s.sup U
    have hV_le_W : V ≤ W := le_sup_left
    have hV_le_Ua : V ≤ U a := hVU a
    have hV_le_inf : V ≤ W ⊓ U a := le_inf hV_le_W hV_le_Ua
    have hfin_inf : Module.finrank K V ≤ Module.finrank K (W ⊓ U a : Submodule K E) :=
      Submodule.finrank_mono hV_le_inf
    have hfin_W : Module.finrank K V ≤ Module.finrank K W := Submodule.finrank_mono hV_le_W
    have hfin_Ua : Module.finrank K V ≤ Module.finrank K (U a) := Submodule.finrank_mono hV_le_Ua
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (U a)
    have hsup_eq : V ⊔ (U a ⊔ s.sup U) = W ⊔ U a := by
      simp only [W]
      ac_rfl
    rw [hsup_eq]
    omega

/-- 1-line subadditivity basis lemma: if `e : Module.Basis (Fin f) K F` is a `K`-basis of `F`
and `1 ≤ dim_K(V_s)`, then
`f - dim_K(V_t) ≤ ∑ i : Fin f, (dim_K(V_t ⊔ e_i · V_s) - dim_K(V_t))`. -/
theorem sum_slice_growth_basis_ge
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    {f : ℕ} (e : Module.Basis (Fin f) K F)
    (V_s V_t : Submodule K F) (hVs : 1 ≤ Module.finrank K V_s) :
    f - Module.finrank K V_t ≤
      ∑ i : Fin f,
        (Module.finrank K (V_t ⊔ V_s.map (LinearMap.mulLeft K (e i)) : Submodule K F) -
          Module.finrank K V_t) := by
  obtain ⟨⟨v, hv⟩, hv0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank K V_s)
  have hv_ne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  set U : Fin f → Submodule K F := fun i => V_t ⊔ V_s.map (LinearMap.mulLeft K (e i))
  have htop : V_t ⊔ Finset.univ.sup U = ⊤ := by
    apply top_unique
    intro y _
    -- Write y * v⁻¹ as a K-linear combination of the basis e, then multiply by v.
    have hrepr := e.sum_repr (y * v⁻¹)
    have hy : y = ∑ i : Fin f, e.repr (y * v⁻¹) i • (e i * v) := by
      calc
        y = (y * v⁻¹) * v := (inv_mul_cancel_right₀ hv_ne y).symm
        _ = (∑ i : Fin f, e.repr (y * v⁻¹) i • e i) * v := by rw [hrepr]
        _ = ∑ i : Fin f, (e.repr (y * v⁻¹) i • e i) * v := Finset.sum_mul _ _ _
        _ = ∑ i : Fin f, e.repr (y * v⁻¹) i • (e i * v) :=
              Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    rw [hy]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have heiv : e i * v ∈ U i := Submodule.mem_sup_right ⟨v, hv, rfl⟩
    exact Submodule.mem_sup_right (Finset.le_sup (f := U) (Finset.mem_univ i) heiv)
  have hsub := finrank_sup_finset_sub_le V_t U (fun _ => le_sup_left) Finset.univ
  have hf_eq : Module.finrank K F = f := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  rw [htop, finrank_top, hf_eq] at hsub
  exact hsub

/-- Graded-slice full-interval double-counting bound:
if for every `u ∈ [u_min, m)` there are `f` elements `g i ∈ TruncPoly F m` of valuation `≥ u`
whose `u`-th coefficients form a `K`-basis of `F` and each satisfies
`dim(H ⊔ (g i) H) - dim H ≤ C_step`, then
`∑ t : Fin m, (f - d_t) * #{s : Fin m | s + u_min ≤ t ∧ 1 ≤ d_s} ≤ f * (m - u_min) * C_step`. -/
theorem graded_slice_full_interval_contradiction
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    {m f : ℕ} (H : Submodule K (TruncPoly F m))
    (u_min C_step : ℕ)
    (hg : ∀ u : ℕ, (hu : u ∈ Finset.Ico u_min m) →
      ∃ (g : Fin f → TruncPoly F m) (e : Module.Basis (Fin f) K F),
        (∀ i : Fin f, ∀ j : Fin m, j.1 < u → (g i).coeff j = 0) ∧
        (∀ i : Fin f, (g i).coeff ⟨u, (Finset.mem_Ico.mp hu).2⟩ = e i) ∧
        (∀ i : Fin f, Module.finrank K (H ⊔ mulSub (g i) H : Submodule K (TruncPoly F m)) -
          Module.finrank K H ≤ C_step)) :
    ∑ t : Fin m,
      (f - Module.finrank K (sliceSub H t)) *
        (Finset.univ.filter fun s : Fin m =>
          s.1 + u_min ≤ t.1 ∧ 1 ≤ Module.finrank K (sliceSub H s)).card ≤
      f * (m - u_min) * C_step := by
  -- Step 1: For each u ∈ Ico u_min m, summing slice_mul_growth_lower_bound over i : Fin f
  -- and applying sum_slice_growth_basis_ge yields a bound of f * C_step.
  have hper_u : ∀ u : ℕ, (hu : u ∈ Finset.Ico u_min m) →
      ∑ s ∈ Finset.univ.filter (fun s : Fin m => u + s.1 < m ∧ 1 ≤ Module.finrank K (sliceSub H s)),
        (if h : u + s.1 < m then f - Module.finrank K (sliceSub H ⟨u + s.1, h⟩) else 0) ≤
        f * C_step := by
    intro u hu
    obtain ⟨g, e, hzero, hlead, hC⟩ := hg u hu
    have hu_lt : u < m := (Finset.mem_Ico.mp hu).2
    let uFin : Fin m := ⟨u, hu_lt⟩
    have hsum_i :
        (∑ i : Fin f, ∑ s : Fin m,
          if hs : u + s.1 < m then
            Module.finrank K
              (sliceSub H ⟨u + s.1, hs⟩ ⊔
                (sliceSub H s).map (LinearMap.mulLeft K (e i)) : Submodule K F) -
              Module.finrank K (sliceSub H ⟨u + s.1, hs⟩)
          else 0) ≤ f * C_step := by
      calc
        (∑ i : Fin f, ∑ s : Fin m,
            if hs : u + s.1 < m then
              Module.finrank K
                (sliceSub H ⟨u + s.1, hs⟩ ⊔
                  (sliceSub H s).map (LinearMap.mulLeft K (e i)) : Submodule K F) -
                Module.finrank K (sliceSub H ⟨u + s.1, hs⟩)
            else 0)
            ≤ ∑ _i : Fin f, C_step := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hgrow := slice_mul_growth_lower_bound H (g i) uFin (hzero i)
              have hlead_i : (g i).coeff uFin = e i := hlead i
              rw [hlead_i] at hgrow
              exact le_trans hgrow (hC i)
        _ = f * C_step := by simp [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_comm] at hsum_i
    refine le_trans ?_ hsum_i
    refine le_trans ?_
      (Finset.sum_le_sum_of_subset
        (Finset.filter_subset
          (fun s : Fin m => u + s.1 < m ∧ 1 ≤ Module.finrank K (sliceSub H s)) Finset.univ))
    refine Finset.sum_le_sum fun s hs => ?_
    rcases (Finset.mem_filter.mp hs).2 with ⟨hus, hds⟩
    simp only [hus, ↓reduceDIte]
    exact sum_slice_growth_basis_ge e (sliceSub H s) (sliceSub H ⟨u + s.1, hus⟩) hds
  -- Step 2: Sum over u ∈ Ico u_min m and reindex pairs (u, s) ↦ (t = u + s, s).
  have hsum_u :
      ∑ u ∈ Finset.Ico u_min m,
        ∑ s ∈ Finset.univ.filter
          (fun s : Fin m => u + s.1 < m ∧ 1 ≤ Module.finrank K (sliceSub H s)),
          (if h : u + s.1 < m then f - Module.finrank K (sliceSub H ⟨u + s.1, h⟩) else 0) ≤
        f * (m - u_min) * C_step := by
    calc
      _ ≤ ∑ _u ∈ Finset.Ico u_min m, f * C_step := Finset.sum_le_sum hper_u
      _ = (m - u_min) * (f * C_step) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ = f * (m - u_min) * C_step := by ring
  -- Reindex both sides as sums over pairs in Finset.sigma.
  let Lset : Finset (Σ _ : Fin m, Fin m) :=
    Finset.univ.sigma fun t : Fin m =>
      Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ Module.finrank K (sliceSub H s)
  let Rset : Finset (Σ _ : ℕ, Fin m) :=
    (Finset.Ico u_min m).sigma fun u : ℕ =>
      Finset.univ.filter fun s : Fin m => u + s.1 < m ∧ 1 ≤ Module.finrank K (sliceSub H s)
  have hLHS :
      (∑ t : Fin m,
        (f - Module.finrank K (sliceSub H t)) *
          (Finset.univ.filter fun s : Fin m =>
            s.1 + u_min ≤ t.1 ∧ 1 ≤ Module.finrank K (sliceSub H s)).card) =
      ∑ p ∈ Lset, (f - Module.finrank K (sliceSub H p.1)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  have hRHS :
      (∑ u ∈ Finset.Ico u_min m,
        ∑ s ∈ Finset.univ.filter
          (fun s : Fin m => u + s.1 < m ∧ 1 ≤ Module.finrank K (sliceSub H s)),
          (if h : u + s.1 < m then f - Module.finrank K (sliceSub H ⟨u + s.1, h⟩) else 0)) =
      ∑ q ∈ Rset,
        (if h : q.1 + q.2.1 < m then f - Module.finrank K (sliceSub H ⟨q.1 + q.2.1, h⟩) else 0) := by
    rw [Finset.sum_sigma]
  have hbij :
      (∑ p ∈ Lset, (f - Module.finrank K (sliceSub H p.1))) =
      ∑ q ∈ Rset,
        (if h : q.1 + q.2.1 < m then f - Module.finrank K (sliceSub H ⟨q.1 + q.2.1, h⟩) else 0) := by
    refine Finset.sum_bij (fun p _ => ⟨p.1.1 - p.2.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hs⟩
      rcases (Finset.mem_filter.mp hs).2 with ⟨hsu, hds⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hds⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hs₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hs₂⟩
      have hsu₁ := (Finset.mem_filter.mp hs₁).2.1
      have hsu₂ := (Finset.mem_filter.mp hs₂).2.1
      have h2 : p₁.2 = p₂.2 := by
        simpa using congrArg Sigma.snd heq
      have h1_val : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := by
        simpa using congrArg Sigma.fst heq
      have h1 : p₁.1 = p₂.1 := Fin.ext (by rw [h2] at h1_val hsu₁; omega)
      cases p₁; cases p₂
      dsimp only at h1 h2
      subst h1; subst h2; rfl
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hu, hs⟩
      rcases Finset.mem_Ico.mp hu with ⟨hu_lo, _⟩
      rcases (Finset.mem_filter.mp hs).2 with ⟨hus, hds⟩
      refine ⟨⟨⟨q.1 + q.2.1, hus⟩, q.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hds⟩⟩
      · cases q with
        | mk u s =>
          dsimp only
          have : u + s.1 - s.1 = u := by omega
          simp [this]
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hs⟩
      have hsu := (Finset.mem_filter.mp hs).2.1
      have hlt : p.1.1 - p.2.1 + p.2.1 < m := by omega
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨p.1.1 - p.2.1 + p.2.1, hlt⟩ : Fin m) = p.1 := Fin.ext (by dsimp; omega)
      rw [hfin]
  rw [hLHS, hbij, ← hRHS]
  exact hsum_u

/-- Explicit Sub-Half Contradiction Inequality (`subhalf_counting_bound`):
combining total codimension `∑ (f - d_t) ≥ (η/2) * f * m`, `u_min ≤ (η/8) * m`, and
prefix Frostman lower bound `∀ r ≥ (η/8) * m, ∑_{s < r} d_s ≥ κ_ν * f * r - ε_H * f * m`
(with `ε_H ≤ κ_ν * η / 16`) forces `(κ_ν * η ^ 2 / 64) * m ≤ C_step` with `f` canceling cleanly. -/
theorem subhalf_counting_bound
    {m f u_min C_step : ℕ} (d : Fin m → ℕ)
    (hf : 0 < f) (hm : 0 < m)
    (hd_le : ∀ t : Fin m, d t ≤ f)
    (η κ_ν ε_H : ℝ) (hη : 0 < η) (hκ : 0 ≤ κ_ν) (hε : ε_H ≤ κ_ν * η / 16)
    (h_umin : (u_min : ℝ) ≤ (η / 8) * (m : ℝ))
    (h_codim : (η / 2) * (f : ℝ) * (m : ℝ) ≤ ∑ t : Fin m, ((f - d t : ℕ) : ℝ))
    (h_frostman : ∀ r : ℕ, r ≤ m → (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ_ν * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r), (d s : ℝ))
    (h_main : ∑ t : Fin m,
      (f - d t) * (Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card ≤
        f * (m - u_min) * C_step) :
    (κ_ν * η ^ 2 / 64) * (m : ℝ) ≤ (C_step : ℝ) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set T : ℕ := Nat.floor ((η / 4) * (m : ℝ))
  have hT_le : (T : ℝ) ≤ (η / 4) * (m : ℝ) := Nat.floor_le (by positivity)
  have hT_gt : (η / 4) * (m : ℝ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Step 1: Tail codimension sum over t ≥ T is at least (η / 4) * f * m.
  set Tail : Finset (Fin m) := Finset.univ.filter (fun t : Fin m => T ≤ t.1)
  set Head : Finset (Fin m) := Finset.univ.filter (fun t : Fin m => t.1 < T)
  have hhead_card : Head.card ≤ T := by
    let φ : Head → Fin T := fun t => ⟨t.1.1, (Finset.mem_filter.mp t.2).2⟩
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h =>
      Subtype.ext (Fin.ext (congrArg (Fin.val (n := T)) h))
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hhead_sum : ∑ t ∈ Head, ((f - d t : ℕ) : ℝ) ≤ (η / 4) * (f : ℝ) * (m : ℝ) := by
    calc
      ∑ t ∈ Head, ((f - d t : ℕ) : ℝ)
          ≤ ∑ _t ∈ Head, (f : ℝ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            exact_mod_cast Nat.sub_le f (d t)
      _ = (Head.card : ℝ) * (f : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (f : ℝ) := by
            have hT' : (Head.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hhead_card
            exact mul_le_mul_of_nonneg_right hT' (le_of_lt hf_pos)
      _ ≤ ((η / 4) * (m : ℝ)) * (f : ℝ) := mul_le_mul_of_nonneg_right hT_le (le_of_lt hf_pos)
      _ = (η / 4) * (f : ℝ) * (m : ℝ) := by ring
  have hsplit : ∑ t : Fin m, ((f - d t : ℕ) : ℝ) =
      (∑ t ∈ Tail, ((f - d t : ℕ) : ℝ)) + (∑ t ∈ Head, ((f - d t : ℕ) : ℝ)) := by
    have hunion : Tail ∪ Head = Finset.univ := by
      ext t
      simp only [Tail, Head, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt T t.1
    have hdisj : Disjoint Tail Head := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have htail_codim : (η / 4) * (f : ℝ) * (m : ℝ) ≤ ∑ t ∈ Tail, ((f - d t : ℕ) : ℝ) := by
    linarith
  -- Step 2: For every t ∈ Tail, the count of nonzero slices s with s + u_min ≤ t
  -- is at least (κ_ν * η / 16) * m.
  have hcount_lb : ∀ t ∈ Tail,
      (κ_ν * η / 16) * (m : ℝ) ≤
        ((Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℝ) := by
    intro t ht
    have htT : T ≤ t.1 := (Finset.mem_filter.mp ht).2
    have ht1_gt : (η / 4) * (m : ℝ) < ((t.1 + 1 : ℕ) : ℝ) := by
      have hT_le_t : (T : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast htT
      push_cast
      linarith
    have hu_le_t : u_min ≤ t.1 := by
      have hlt_real : (u_min : ℝ) < ((t.1 + 1 : ℕ) : ℝ) := by nlinarith
      have hlt_nat : u_min < t.1 + 1 := by exact_mod_cast hlt_real
      omega
    set r : ℕ := t.1 + 1 - u_min
    have hr_le_m : r ≤ m := by omega
    have hr_ge : (η / 8) * (m : ℝ) ≤ (r : ℝ) := by
      have hr_cast : (r : ℝ) = ((t.1 + 1 : ℕ) : ℝ) - (u_min : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : u_min ≤ t.1 + 1)
      linarith
    have hfrost := h_frostman r hr_le_m hr_ge
    set Spos : Finset (Fin m) :=
      Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s
    have hsum_d_le :
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r), (d s : ℝ) ≤
          (f : ℝ) * (Spos.card : ℝ) := by
      have h1 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r), (d s : ℝ) =
          ∑ s ∈ Spos, (d s : ℝ) := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro s hs
          rcases (Finset.mem_filter.mp hs).2 with ⟨hsu, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro s hs hsnot
          have hsr : s.1 < r := (Finset.mem_filter.mp hs).2
          have hsu : s.1 + u_min ≤ t.1 := by omega
          have hds0 : d s = 0 := by
            by_contra hne
            apply hsnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsu, by omega⟩
          simp [hds0]
      rw [h1]
      calc
        ∑ s ∈ Spos, (d s : ℝ) ≤ ∑ _s ∈ Spos, (f : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact_mod_cast hd_le s
        _ = (Spos.card : ℝ) * (f : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (f : ℝ) * (Spos.card : ℝ) := mul_comm _ _
    have hprod_lb : (f : ℝ) * ((κ_ν * η / 16) * (m : ℝ)) ≤ (f : ℝ) * (Spos.card : ℝ) := by
      have h1 : κ_ν * (f : ℝ) * ((η / 8) * (m : ℝ)) ≤ κ_ν * (f : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hr_ge (by positivity)
      have h2 : ε_H * (f : ℝ) * (m : ℝ) ≤ (κ_ν * η / 16) * (f : ℝ) * (m : ℝ) := by
        have hfm : 0 ≤ (f : ℝ) * (m : ℝ) := by positivity
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left hprod_lb hf_pos
  -- Step 3: Combine Steps 1 & 2 with h_main and cancel f * m > 0.
  have hmain_real :
      ∑ t : Fin m,
        ((f - d t : ℕ) : ℝ) *
          ((Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℝ) ≤
        (f : ℝ) * (m : ℝ) * (C_step : ℝ) := by
    have hle_nat :
        ∑ t : Fin m,
          (f - d t) * (Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card ≤
          f * m * C_step :=
      le_trans h_main (Nat.mul_le_mul_right C_step (Nat.mul_le_mul_left f (Nat.sub_le m u_min)))
    have hcast :
        ((∑ t : Fin m,
            (f - d t) * (Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℕ) : ℝ) ≤
        ((f * m * C_step : ℕ) : ℝ) := by exact_mod_cast hle_nat
    simpa [Nat.cast_sum, Nat.cast_mul] using hcast
  have hlower :
      ((κ_ν * η ^ 2 / 64) * (m : ℝ)) * ((f : ℝ) * (m : ℝ)) ≤
        ∑ t : Fin m,
          ((f - d t : ℕ) : ℝ) *
            ((Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℝ) := by
    calc
      ((κ_ν * η ^ 2 / 64) * (m : ℝ)) * ((f : ℝ) * (m : ℝ))
          = ((κ_ν * η / 16) * (m : ℝ)) * ((η / 4) * (f : ℝ) * (m : ℝ)) := by ring
      _ ≤ ((κ_ν * η / 16) * (m : ℝ)) * (∑ t ∈ Tail, ((f - d t : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left htail_codim (by positivity)
      _ = ∑ t ∈ Tail, ((f - d t : ℕ) : ℝ) * ((κ_ν * η / 16) * (m : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ ≤ ∑ t ∈ Tail,
            ((f - d t : ℕ) : ℝ) *
              ((Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℝ) := by
            refine Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left (hcount_lb t ht) (Nat.cast_nonneg _)
      _ ≤ ∑ t : Fin m,
            ((f - d t : ℕ) : ℝ) *
              ((Finset.univ.filter fun s : Fin m => s.1 + u_min ≤ t.1 ∧ 1 ≤ d s).card : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Tail) ?_
            intro t _ _
            positivity
  have hcombined :
      ((κ_ν * η ^ 2 / 64) * (m : ℝ)) * ((f : ℝ) * (m : ℝ)) ≤
        (C_step : ℝ) * ((f : ℝ) * (m : ℝ)) := by
    calc
      _ ≤ _ := hlower
      _ ≤ (f : ℝ) * (m : ℝ) * (C_step : ℝ) := hmain_real
      _ = (C_step : ℝ) * ((f : ℝ) * (m : ℝ)) := by ring
  exact le_of_mul_le_mul_right hcombined (mul_pos hf_pos hm_pos)

/-- End-to-End Graded Slice Basis-Span Contradiction (`graded_slice_basis_contradiction`):
combining `graded_slice_full_interval_contradiction` and `subhalf_counting_bound` directly
on a `K`-submodule `H ≤ TruncPoly F m` with `f = Module.finrank K F`. -/
theorem graded_slice_basis_contradiction
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Module.Finite K F]
    {m : ℕ} (H : Submodule K (TruncPoly F m))
    (u_min C_step : ℕ) (hm : 0 < m)
    (η κ_ν ε_H : ℝ) (hη : 0 < η) (hκ : 0 ≤ κ_ν) (hε : ε_H ≤ κ_ν * η / 16)
    (h_umin : (u_min : ℝ) ≤ (η / 8) * (m : ℝ))
    (h_codim : (η / 2) * (Module.finrank K F : ℝ) * (m : ℝ) ≤
      ∑ t : Fin m, ((Module.finrank K F - Module.finrank K (sliceSub H t) : ℕ) : ℝ))
    (h_frostman : ∀ r : ℕ, r ≤ m → (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ_ν * (Module.finrank K F : ℝ) * (r : ℝ) - ε_H * (Module.finrank K F : ℝ) * (m : ℝ) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r),
          (Module.finrank K (sliceSub H s) : ℝ))
    (hg : ∀ u : ℕ, (hu : u ∈ Finset.Ico u_min m) →
      ∃ (g : Fin (Module.finrank K F) → TruncPoly F m)
        (e : Module.Basis (Fin (Module.finrank K F)) K F),
        (∀ i, ∀ j : Fin m, j.1 < u → (g i).coeff j = 0) ∧
        (∀ i, (g i).coeff ⟨u, (Finset.mem_Ico.mp hu).2⟩ = e i) ∧
        (∀ i, Module.finrank K (H ⊔ mulSub (g i) H : Submodule K (TruncPoly F m)) -
          Module.finrank K H ≤ C_step)) :
    (κ_ν * η ^ 2 / 64) * (m : ℝ) ≤ (C_step : ℝ) := by
  have hmain := graded_slice_full_interval_contradiction H u_min C_step hg
  exact subhalf_counting_bound
    (fun t : Fin m => Module.finrank K (sliceSub H t))
    Module.finrank_pos hm
    (fun t => Submodule.finrank_le (sliceSub H t))
    η κ_ν ε_H hη hκ hε h_umin h_codim h_frostman hmain

end GradedSliceContradiction

/-! ### Section 6: Faithful Statement of GGMT PFR (`arXiv:2404.02244`, Theorem 1.1) -/

section GGMTPFR

/-- In characteristic `p`, `TruncPoly F m` is an elementary abelian `p`-group
(`p • x = 0` for all `x`). -/
lemma truncPoly_nsmul_char_eq_zero
    {F : Type*} [CommRing F] {p : ℕ} [CharP F p] {m : ℕ} (x : TruncPoly F m) :
    p • x = 0 := by
  ext k
  change p • x.coeff k = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Faithful statement of the Gowers–Green–Manners–Tao Polynomial Freiman–Ruzsa
theorem (`arXiv:2404.02244`, Theorem 1.1) specialized to the elementary abelian
`p`-groups `TruncPoly F m` over finite fields `F` of prime characteristic `p`:
there exists an absolute constant `C > 0` such that if `A ⊆ TruncPoly F m` is
nonempty with `|A + A| ≤ K * |A|` (`1 ≤ K`), then there exist an additive subgroup
`H ≤ TruncPoly F m` with `|H| ≤ |A|` and a set of translates `T ⊆ TruncPoly F m`
of cardinality `|T| ≤ (2 * K) ^ (C * p ^ 3)` such that `A ⊆ T + H`. -/
def GGMT_PFR_Prop : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
      (m : ℕ) (A : Finset (TruncPoly F m)) (K : ℝ),
      A.Nonempty → 1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ (H : AddSubgroup (TruncPoly F m)) (T : Finset (TruncPoly F m)),
        Nat.card H ≤ A.card ∧
        (T.card : ℝ) ≤ (2 * K) ^ (C * (p : ℝ) ^ 3) ∧
        ∀ a ∈ A, ∃ t ∈ T, ∃ h ∈ H, a = t + h

end GGMTPFR

end CharpSumProduct
