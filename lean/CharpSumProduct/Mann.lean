module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Mann's Theorem (1942) on Finite Scales `[1, N]`

This standalone module provides a complete, unconditional proof of **Mann's Theorem (1942)**
(the $\alpha + \beta$ theorem) on finite scales `[1, N]`, together with its sharp iterated
covering corollary, using Dyson's $e$-transform (1945) with minimal escaping witness:

1. **`dyson_mann_finite_scale`**:
   If `0 ∈ A`, `0 ∈ B`, `γ ≤ 1`, and `γ * m ≤ |A ∩ [1, m]| + |B ∩ [1, m]|` for all
   `1 ≤ m ≤ N`, then `γ * m ≤ |(A + B) ∩ [1, m]|` for all `1 ≤ m ≤ N`.
   Proved by outer strong induction on `N` and inner strong induction on `|B ∩ [1, N]|` via
   the truncated Dyson $e$-transform at the smallest `e ∈ A` for which `e + B ⊈ A`.

2. **`mann_finite_scale_theorem`**:
   If `0 ∈ A`, `0 ∈ B`, `0 ≤ α`, `0 ≤ β`, `|A ∩ [1, n]| ≥ α * n` and `|B ∩ [1, n]| ≥ β * n`
   for all `1 ≤ n ≤ N`, then `|(A + B) ∩ [1, n]| ≥ min 1 (α + β) * n` for all `1 ≤ n ≤ N`.

3. **`mann_iterated_covering`**:
   If `0 < γ`, `0 ∈ B`, and `|B ∩ [1, n]| ≥ γ * n` for all `1 ≤ n ≤ N`, then for
   `r = ⌈1 / γ⌉₊`, the `r`-fold sumset `sumsetPow r B` covers the entire interval `[0, N]`.
-/

@[expose] public section

namespace CharpSumProduct.Mann

open scoped Pointwise

/-! ### Section 1: Iterated Pointwise Sumsets -/

/-- The `k`-fold iterated pointwise sumset of `A : Finset ℕ`, with `sumsetPow 0 A = {0}`. -/
def sumsetPow : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => {0}
  | k + 1, A => sumsetPow k A + A

lemma sumsetPow_zero (A : Finset ℕ) : sumsetPow 0 A = {0} := rfl

lemma sumsetPow_succ (k : ℕ) (A : Finset ℕ) :
    sumsetPow (k + 1) A = sumsetPow k A + A := rfl

lemma sumsetPow_one (A : Finset ℕ) : sumsetPow 1 A = A := by
  ext x
  simp [sumsetPow, Finset.mem_add]

lemma zero_mem_sumsetPow {A : Finset ℕ} (h0 : 0 ∈ A) :
    ∀ k : ℕ, 0 ∈ sumsetPow k A
  | 0 => Finset.mem_singleton_self 0
  | k + 1 => Finset.mem_add.mpr ⟨0, zero_mem_sumsetPow h0 k, 0, h0, add_zero 0⟩

/-! ### Section 2: Dyson–Mann Finite-Scale Theorem via Minimal-`e` Dyson Transform -/

private lemma card_inter_Icc_zero (A : Finset ℕ) :
    (A ∩ Finset.Icc 1 0).card = 0 := by
  simp

private lemma card_inter_Icc_split (A : Finset ℕ) {b m : ℕ} (hb : 1 ≤ b) (hbm : b ≤ m) :
    (A ∩ Finset.Icc 1 m).card =
      (A ∩ Finset.Icc 1 (b - 1)).card + (A ∩ Finset.Icc b m).card := by
  have hunion : A ∩ Finset.Icc 1 m =
      (A ∩ Finset.Icc 1 (b - 1)) ∪ (A ∩ Finset.Icc b m) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨hxA, hx1, hxm⟩
      by_cases hxb : x < b
      · left; exact ⟨hxA, hx1, by omega⟩
      · right; exact ⟨hxA, by omega, hxm⟩
    · rintro (⟨hxA, hx1, hxb⟩ | ⟨hxA, hxb, hxm⟩)
      · exact ⟨hxA, hx1, by omega⟩
      · exact ⟨hxA, by omega, hxm⟩
  have hdisj : Disjoint (A ∩ Finset.Icc 1 (b - 1)) (A ∩ Finset.Icc b m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx1).2).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx2).2).1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_inter_Icc_zero_eq_succ {A : Finset ℕ} (h0 : 0 ∈ A) (k : ℕ) :
    (A ∩ Finset.Icc 0 k).card = (A ∩ Finset.Icc 1 k).card + 1 := by
  have hsplit : A ∩ Finset.Icc 0 k = insert 0 (A ∩ Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨hxA, _, hxk⟩
      by_cases hx0 : x = 0
      · left; exact hx0
      · right; exact ⟨hxA, by omega, hxk⟩
    · rintro (rfl | ⟨hxA, _, hxk⟩)
      · exact ⟨h0, Nat.zero_le 0, Nat.zero_le k⟩
      · exact ⟨hxA, Nat.zero_le x, hxk⟩
  have h0_not : 0 ∉ A ∩ Finset.Icc 1 k := by
    simp only [Finset.mem_inter, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.card_insert_of_notMem h0_not]

/-- **Dyson–Mann Theorem (1942/1945) on Finite Scales `[1, N]`**:
if `0 ∈ A`, `0 ∈ B`, `γ ≤ 1`, and `γ * m ≤ |A ∩ [1, m]| + |B ∩ [1, m]|` for all `1 ≤ m ≤ N`,
then `γ * m ≤ |(A + B) ∩ [1, m]|` for all `1 ≤ m ≤ N`. -/
theorem dyson_mann_finite_scale
    (N : ℕ) (γ : ℝ) (hγ1 : γ ≤ 1)
    (A B : Finset ℕ) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hAB : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      γ * (m : ℝ) ≤ ((A ∩ Finset.Icc 1 m).card : ℝ) + ((B ∩ Finset.Icc 1 m).card : ℝ)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      γ * (m : ℝ) ≤ (((A + B) ∩ Finset.Icc 1 m).card : ℝ) := by
  -- Outer strong induction on the scale N.
  induction N using Nat.strong_induction_on generalizing A B with
  | ind N ihN =>
    -- Inner strong induction on |B ∩ [1, N]| for sets restricted to [0, N].
    have h_restr : ∀ t : ℕ, ∀ (X Y : Finset ℕ),
        (Y ∩ Finset.Icc 1 N).card = t →
        X ⊆ Finset.Icc 0 N → Y ⊆ Finset.Icc 0 N →
        0 ∈ X → 0 ∈ Y →
        (∀ m : ℕ, 1 ≤ m → m ≤ N →
          γ * (m : ℝ) ≤ ((X ∩ Finset.Icc 1 m).card : ℝ) + ((Y ∩ Finset.Icc 1 m).card : ℝ)) →
        ∀ m : ℕ, 1 ≤ m → m ≤ N →
          γ * (m : ℝ) ≤ (((X + Y) ∩ Finset.Icc 1 m).card : ℝ) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro X Y ht hXN hYN h0X h0Y hXY
        -- Base case t = 0: Y has no elements in [1, N], so X(m) ≥ γ * m directly.
        by_cases ht0 : t = 0
        · intro m hm1 hmN
          have hY0 : (Y ∩ Finset.Icc 1 m).card = 0 := by
            have hsub : Y ∩ Finset.Icc 1 m ⊆ Y ∩ Finset.Icc 1 N :=
              Finset.inter_subset_inter_left (Finset.Icc_subset_Icc_right hmN)
            have hle := Finset.card_le_card hsub
            omega
          have hXm : γ * (m : ℝ) ≤ ((X ∩ Finset.Icc 1 m).card : ℝ) := by
            have h := hXY m hm1 hmN
            rw [hY0, Nat.cast_zero, add_zero] at h
            exact h
          have hsub : X ∩ Finset.Icc 1 m ⊆ (X + Y) ∩ Finset.Icc 1 m := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxX, hxI⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨x, hxX, 0, h0Y, add_zero x⟩, hxI⟩
          have hcard : ((X ∩ Finset.Icc 1 m).card : ℝ) ≤
              (((X + Y) ∩ Finset.Icc 1 m).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact le_trans hXm hcard
        · -- Inductive step t > 0: pick the smallest escaping element e ∈ X.
          have hYpos : 0 < (Y ∩ Finset.Icc 1 N).card := by omega
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hYpos
          have hy₀Y : y₀ ∈ Y := (Finset.mem_inter.mp hy₀).1
          have hy₀1 : 1 ≤ y₀ := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy₀).2).1
          -- S = {a ∈ X : ∃ b ∈ Y, a + b ∉ X}.
          set S : Finset ℕ := X.filter (fun a => ∃ b ∈ Y, a + b ∉ X)
          have hS_ne : S.Nonempty := by
            have hXne : X.Nonempty := ⟨0, h0X⟩
            set aMax := X.max' hXne
            have haMax_mem : aMax ∈ X := Finset.max'_mem X hXne
            refine ⟨aMax, Finset.mem_filter.mpr ⟨haMax_mem, y₀, hy₀Y, ?_⟩⟩
            intro hmem
            have hle : aMax + y₀ ≤ aMax := Finset.le_max' X (aMax + y₀) hmem
            omega
          set e : ℕ := S.min' hS_ne
          have heS : e ∈ S := Finset.min'_mem S hS_ne
          have heX : e ∈ X := (Finset.mem_filter.mp heS).1
          have he_esc : ∃ b ∈ Y, e + b ∉ X := (Finset.mem_filter.mp heS).2
          have heN : e ≤ N := (Finset.mem_Icc.mp (hXN heX)).2
          -- Minimality of e: every a ∈ X with a < e satisfies a + b ∈ X for all b ∈ Y.
          have he_min : ∀ a ∈ X, a < e → ∀ b ∈ Y, a + b ∈ X := by
            intro a haX hale b hbY
            by_contra hnot
            have haS : a ∈ S := Finset.mem_filter.mpr ⟨haX, b, hbY, hnot⟩
            have hle : e ≤ a := Finset.min'_le S a haS
            omega
          -- Truncated Dyson e-transform: X' = (X ∪ (e + Y)) ∩ [0, N], Y' = {b ∈ Y : e + b ∈ X}.
          set X' : Finset ℕ := (X ∪ Y.image (fun b => e + b)) ∩ Finset.Icc 0 N
          set Y' : Finset ℕ := Y.filter (fun b => e + b ∈ X)
          set D : Finset ℕ := Y \ Y'
          have hX'N : X' ⊆ Finset.Icc 0 N := Finset.inter_subset_right
          have hY'Y : Y' ⊆ Y := Finset.filter_subset _ Y
          have hY'N : Y' ⊆ Finset.Icc 0 N := Finset.Subset.trans hY'Y hYN
          have h0X' : 0 ∈ X' :=
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h0X, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
          have h0Y' : 0 ∈ Y' :=
            Finset.mem_filter.mpr ⟨h0Y, by simpa using heX⟩
          -- Sumset inclusion X' + Y' ⊆ X + Y.
          have hsum_sub : X' + Y' ⊆ X + Y := by
            intro z hz
            rcases Finset.mem_add.mp hz with ⟨x, hxX', y, hyY', rfl⟩
            have hyY : y ∈ Y := (Finset.mem_filter.mp hyY').1
            have heyX : e + y ∈ X := (Finset.mem_filter.mp hyY').2
            rcases Finset.mem_union.mp (Finset.mem_inter.mp hxX').1 with hxX | hximg
            · exact Finset.mem_add.mpr ⟨x, hxX, y, hyY, rfl⟩
            · rcases Finset.mem_image.mp hximg with ⟨b, hbY, rfl⟩
              exact Finset.mem_add.mpr ⟨e + y, heyX, b, hbY, by omega⟩
          -- Strict drop: |Y' ∩ [1, N]| < |Y ∩ [1, N]| = t.
          have hY'_lt : (Y' ∩ Finset.Icc 1 N).card < t := by
            rw [← ht]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset (Finset.inter_subset_inter_right hY'Y)]
            rcases he_esc with ⟨b₀, hb₀Y, heb₀⟩
            have hb₀_ne : b₀ ≠ 0 := by
              intro h0
              subst h0
              exact heb₀ (by simpa using heX)
            have hb₀N : b₀ ≤ N := (Finset.mem_Icc.mp (hYN hb₀Y)).2
            refine ⟨b₀, Finset.mem_inter.mpr ⟨hb₀Y, Finset.mem_Icc.mpr ⟨by omega, hb₀N⟩⟩, ?_⟩
            simp only [Y', Finset.mem_inter, Finset.mem_filter]
            rintro ⟨⟨_, hmem⟩, _⟩
            exact heb₀ hmem
          -- Characterization of D = Y \ Y'.
          have hD_mem : ∀ b, b ∈ D ↔ b ∈ Y ∧ e + b ∉ X := by
            intro b
            simp only [D, Y', Finset.mem_sdiff, Finset.mem_filter]
            tauto
          have hD_pos : ∀ b ∈ D, 1 ≤ b := by
            intro b hbD
            have hb0 : b ≠ 0 := by
              intro h0
              subst h0
              exact (hD_mem 0).mp hbD |>.2 (by simpa using heX)
            omega
          -- Key invariant: γ * m ≤ X'(m) + Y'(m) for every 1 ≤ m ≤ N.
          have hX'Y' : ∀ m : ℕ, 1 ≤ m → m ≤ N →
              γ * (m : ℝ) ≤ ((X' ∩ Finset.Icc 1 m).card : ℝ) + ((Y' ∩ Finset.Icc 1 m).card : ℝ) := by
            intro m hm1 hmN
            -- Lower bound on X'(m): X ∩ [1, m] and {e + b : b ∈ D, e + b ≤ m} are disjoint inside X' ∩ [1, m].
            set Sh : Finset ℕ := (D.filter (fun b => e + b ≤ m)).image (fun b => e + b)
            have hX_sub : X ∩ Finset.Icc 1 m ⊆ X' ∩ Finset.Icc 1 m := by
              intro x hx
              rcases Finset.mem_inter.mp hx with ⟨hxX, hxI⟩
              rcases Finset.mem_Icc.mp hxI with ⟨hx1, hxm⟩
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxX,
                  Finset.mem_Icc.mpr ⟨Nat.zero_le x, by omega⟩⟩, hxI⟩
            have hSh_sub : Sh ⊆ X' ∩ Finset.Icc 1 m := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
              rcases Finset.mem_filter.mp hb with ⟨hbD, heb_le⟩
              have hbY : b ∈ Y := ((hD_mem b).mp hbD).1
              have hb1 : 1 ≤ b := hD_pos b hbD
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr
                  ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbY, rfl⟩),
                    Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩,
                  Finset.mem_Icc.mpr ⟨by omega, heb_le⟩⟩
            have hX_Sh_disj : Disjoint (X ∩ Finset.Icc 1 m) Sh := by
              rw [Finset.disjoint_left]
              intro x hxX hxSh
              rcases Finset.mem_image.mp hxSh with ⟨b, hb, rfl⟩
              have hbD : b ∈ D := (Finset.mem_filter.mp hb).1
              exact ((hD_mem b).mp hbD).2 (Finset.mem_inter.mp hxX).1
            have hSh_card : Sh.card = (D.filter (fun b => e + b ≤ m)).card :=
              Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
            have hX'_ge : (X ∩ Finset.Icc 1 m).card + (D.filter (fun b => e + b ≤ m)).card ≤
                (X' ∩ Finset.Icc 1 m).card := by
              have hle := Finset.card_le_card (Finset.union_subset hX_sub hSh_sub)
              rwa [Finset.card_union_of_disjoint hX_Sh_disj, hSh_card] at hle
            -- Partition of Y ∩ [1, r] into Y' ∩ [1, r] and D ∩ [1, r].
            have hY_part : ∀ r : ℕ,
                (Y' ∩ Finset.Icc 1 r).card + (D ∩ Finset.Icc 1 r).card =
                  (Y ∩ Finset.Icc 1 r).card := by
              intro r
              have hunion : (Y' ∩ Finset.Icc 1 r) ∪ (D ∩ Finset.Icc 1 r) = Y ∩ Finset.Icc 1 r := by
                ext b
                simp only [Finset.mem_union, Finset.mem_inter, D, Finset.mem_sdiff]
                constructor
                · rintro (⟨hbY', hbI⟩ | ⟨⟨hbY, _⟩, hbI⟩)
                  · exact ⟨hY'Y hbY', hbI⟩
                  · exact ⟨hbY, hbI⟩
                · rintro ⟨hbY, hbI⟩
                  by_cases hbY' : b ∈ Y'
                  · left; exact ⟨hbY', hbI⟩
                  · right; exact ⟨⟨hbY, hbY'⟩, hbI⟩
              have hdisj : Disjoint (Y' ∩ Finset.Icc 1 r) (D ∩ Finset.Icc 1 r) := by
                rw [Finset.disjoint_left]
                intro b hb1 hb2
                have hbY' : b ∈ Y' := (Finset.mem_inter.mp hb1).1
                have hbnot : b ∉ Y' := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb2).1).2
                exact hbnot hbY'
              rw [← Finset.card_union_of_disjoint hdisj, hunion]
            -- Set R of elements in D ∩ [1, m] pushed strictly past m by + e.
            set R : Finset ℕ := D.filter (fun b => b ≤ m ∧ m < e + b)
            by_cases hR : R.Nonempty
            · -- Subcase B: R is nonempty; let b₁ = min R.
              set b₁ : ℕ := R.min' hR
              have hb₁R : b₁ ∈ R := Finset.min'_mem R hR
              have hb₁D : b₁ ∈ D := (Finset.mem_filter.mp hb₁R).1
              have hb₁Y : b₁ ∈ Y := ((hD_mem b₁).mp hb₁D).1
              have hb₁1 : 1 ≤ b₁ := hD_pos b₁ hb₁D
              have hb₁m : b₁ ≤ m := (Finset.mem_filter.mp hb₁R).2.1
              have hm_lt : m < e + b₁ := (Finset.mem_filter.mp hb₁R).2.2
              -- Every b ∈ D ∩ [1, b₁ - 1] satisfies e + b ≤ m (by minimality of b₁).
              have hD_sub : D ∩ Finset.Icc 1 (b₁ - 1) ⊆ D.filter (fun b => e + b ≤ m) := by
                intro b hb
                rcases Finset.mem_inter.mp hb with ⟨hbD, hbI⟩
                rcases Finset.mem_Icc.mp hbI with ⟨_, hbb₁⟩
                refine Finset.mem_filter.mpr ⟨hbD, ?_⟩
                by_contra hgt
                have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hbD, by omega, by omega⟩
                have hle : b₁ ≤ b := Finset.min'_le R b hbR
                omega
              have hD_card_le : (D ∩ Finset.Icc 1 (b₁ - 1)).card ≤
                  (D.filter (fun b => e + b ≤ m)).card := Finset.card_le_card hD_sub
              have hY'_mono : (Y' ∩ Finset.Icc 1 (b₁ - 1)).card ≤ (Y' ∩ Finset.Icc 1 m).card :=
                Finset.card_le_card
                  (Finset.inter_subset_inter_left (Finset.Icc_subset_Icc_right (by omega)))
              have hYp := hY_part (b₁ - 1)
              have hcomb_nat : (X ∩ Finset.Icc 1 m).card + (Y ∩ Finset.Icc 1 (b₁ - 1)).card ≤
                  (X' ∩ Finset.Icc 1 m).card + (Y' ∩ Finset.Icc 1 m).card := by
                omega
              -- Split X ∩ [1, m] at b₁ into [1, b₁ - 1] and [b₁, m].
              have hXsplit := card_inter_Icc_split X hb₁1 hb₁m
              -- Bound |X ∩ [b₁, m]| ≥ |X ∩ [0, k]| = |X ∩ [1, k]| + 1 where k = m - b₁ < e ≤ N.
              set k : ℕ := m - b₁
              have hke : k < e := by omega
              have hkN : k < N := by omega
              have hshift_sub : (X ∩ Finset.Icc 0 k).image (fun a => a + b₁) ⊆
                  X ∩ Finset.Icc b₁ m := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
                rcases Finset.mem_inter.mp ha with ⟨haX, haI⟩
                have hak : a ≤ k := (Finset.mem_Icc.mp haI).2
                have habX : a + b₁ ∈ X := he_min a haX (by omega) b₁ hb₁Y
                exact Finset.mem_inter.mpr ⟨habX, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
              have hX_tail : (X ∩ Finset.Icc 1 k).card + 1 ≤ (X ∩ Finset.Icc b₁ m).card := by
                have hle := Finset.card_le_card hshift_sub
                rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
                  card_inter_Icc_zero_eq_succ h0X k] at hle
                exact hle
              -- Bound X(b₁ - 1) + Y(b₁ - 1) ≥ γ * (b₁ - 1).
              have hhead : γ * ((b₁ - 1 : ℕ) : ℝ) ≤
                  ((X ∩ Finset.Icc 1 (b₁ - 1)).card : ℝ) + ((Y ∩ Finset.Icc 1 (b₁ - 1)).card : ℝ) := by
                by_cases hb1_eq : b₁ = 1
                · simp [hb1_eq]
                · exact hXY (b₁ - 1) (by omega) (by omega)
              -- Bound X(k) + 1 ≥ γ * (k + 1) using outer IH at k < N and (X + Y) ∩ [1, k] ⊆ X ∩ [1, k].
              have htail_real : γ * ((k + 1 : ℕ) : ℝ) ≤
                  (((X ∩ Finset.Icc 1 k).card + 1 : ℕ) : ℝ) := by
                by_cases hk0 : k = 0
                · rw [hk0]
                  simp only [zero_add, Nat.cast_one, mul_one, card_inter_Icc_zero]
                  linarith
                · have hXY_sub_X : (X + Y) ∩ Finset.Icc 1 k ⊆ X ∩ Finset.Icc 1 k := by
                    intro z hz
                    rcases Finset.mem_inter.mp hz with ⟨hzXY, hzI⟩
                    rcases Finset.mem_Icc.mp hzI with ⟨_, hzk⟩
                    rcases Finset.mem_add.mp hzXY with ⟨a, haX, b, hbY, rfl⟩
                    exact Finset.mem_inter.mpr ⟨he_min a haX (by omega) b hbY, hzI⟩
                  have hXY_k_le : (((X + Y) ∩ Finset.Icc 1 k).card : ℝ) ≤
                      ((X ∩ Finset.Icc 1 k).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card hXY_sub_X
                  have hXY_k_ge : γ * (k : ℝ) ≤ (((X + Y) ∩ Finset.Icc 1 k).card : ℝ) :=
                    ihN k hkN X Y h0X h0Y (fun j hj1 hjk => hXY j hj1 (by omega)) k (by omega) le_rfl
                  push_cast
                  linarith
              -- Combine all bounds to get γ * m ≤ X'(m) + Y'(m).
              have hcomb_real :
                  ((X ∩ Finset.Icc 1 m).card : ℝ) + ((Y ∩ Finset.Icc 1 (b₁ - 1)).card : ℝ) ≤
                    ((X' ∩ Finset.Icc 1 m).card : ℝ) + ((Y' ∩ Finset.Icc 1 m).card : ℝ) := by
                exact_mod_cast hcomb_nat
              have hXsplit_real :
                  ((X ∩ Finset.Icc 1 m).card : ℝ) =
                    ((X ∩ Finset.Icc 1 (b₁ - 1)).card : ℝ) + ((X ∩ Finset.Icc b₁ m).card : ℝ) := by
                exact_mod_cast hXsplit
              have hX_tail_real :
                  (((X ∩ Finset.Icc 1 k).card + 1 : ℕ) : ℝ) ≤
                    ((X ∩ Finset.Icc b₁ m).card : ℝ) := by
                exact_mod_cast hX_tail
              have hm_eq : ((b₁ - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (m : ℝ) := by
                have hm_nat : (b₁ - 1) + (k + 1) = m := by omega
                exact_mod_cast hm_nat
              nlinarith
            · -- Subcase A: R is empty, so every b ∈ D ∩ [1, m] has e + b ≤ m.
              have hD_sub : D ∩ Finset.Icc 1 m ⊆ D.filter (fun b => e + b ≤ m) := by
                intro b hb
                rcases Finset.mem_inter.mp hb with ⟨hbD, hbI⟩
                have hbm : b ≤ m := (Finset.mem_Icc.mp hbI).2
                refine Finset.mem_filter.mpr ⟨hbD, ?_⟩
                by_contra hgt
                exact hR ⟨b, Finset.mem_filter.mpr ⟨hbD, hbm, by omega⟩⟩
              have hD_card_le : (D ∩ Finset.Icc 1 m).card ≤
                  (D.filter (fun b => e + b ≤ m)).card := Finset.card_le_card hD_sub
              have hYp := hY_part m
              have hcomb_nat : (X ∩ Finset.Icc 1 m).card + (Y ∩ Finset.Icc 1 m).card ≤
                  (X' ∩ Finset.Icc 1 m).card + (Y' ∩ Finset.Icc 1 m).card := by
                omega
              have hcomb_real :
                  ((X ∩ Finset.Icc 1 m).card : ℝ) + ((Y ∩ Finset.Icc 1 m).card : ℝ) ≤
                    ((X' ∩ Finset.Icc 1 m).card : ℝ) + ((Y' ∩ Finset.Icc 1 m).card : ℝ) := by
                exact_mod_cast hcomb_nat
              exact le_trans (hXY m hm1 hmN) hcomb_real
          -- Apply inner induction hypothesis to (X', Y') and use X' + Y' ⊆ X + Y.
          have hIH := iht (Y' ∩ Finset.Icc 1 N).card hY'_lt X' Y' rfl hX'N hY'N h0X' h0Y' hX'Y'
          intro m hm1 hmN
          have hsub : (X' + Y') ∩ Finset.Icc 1 m ⊆ (X + Y) ∩ Finset.Icc 1 m :=
            Finset.inter_subset_inter_right hsum_sub
          have hcard : (((X' + Y') ∩ Finset.Icc 1 m).card : ℝ) ≤
              (((X + Y) ∩ Finset.Icc 1 m).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact le_trans (hIH m hm1 hmN) hcard
    -- Reduce general (A, B) to A₀ = A ∩ [0, N], B₀ = B ∩ [0, N].
    set A₀ : Finset ℕ := A ∩ Finset.Icc 0 N
    set B₀ : Finset ℕ := B ∩ Finset.Icc 0 N
    have h0A₀ : 0 ∈ A₀ :=
      Finset.mem_inter.mpr ⟨h0A, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
    have h0B₀ : 0 ∈ B₀ :=
      Finset.mem_inter.mpr ⟨h0B, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
    have hA₀_eq : ∀ m ≤ N, A₀ ∩ Finset.Icc 1 m = A ∩ Finset.Icc 1 m := by
      intro m hmN
      ext x
      simp only [A₀, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hxA, _, _⟩, hx1, hxm⟩
        exact ⟨hxA, hx1, hxm⟩
      · rintro ⟨hxA, hx1, hxm⟩
        exact ⟨⟨hxA, Nat.zero_le x, by omega⟩, hx1, hxm⟩
    have hB₀_eq : ∀ m ≤ N, B₀ ∩ Finset.Icc 1 m = B ∩ Finset.Icc 1 m := by
      intro m hmN
      ext x
      simp only [B₀, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hxB, _, _⟩, hx1, hxm⟩
        exact ⟨hxB, hx1, hxm⟩
      · rintro ⟨hxB, hx1, hxm⟩
        exact ⟨⟨hxB, Nat.zero_le x, by omega⟩, hx1, hxm⟩
    have hA₀B₀ : ∀ m : ℕ, 1 ≤ m → m ≤ N →
        γ * (m : ℝ) ≤ ((A₀ ∩ Finset.Icc 1 m).card : ℝ) + ((B₀ ∩ Finset.Icc 1 m).card : ℝ) := by
      intro m hm1 hmN
      rw [hA₀_eq m hmN, hB₀_eq m hmN]
      exact hAB m hm1 hmN
    have hres := h_restr (B₀ ∩ Finset.Icc 1 N).card A₀ B₀ rfl
      Finset.inter_subset_right Finset.inter_subset_right h0A₀ h0B₀ hA₀B₀
    intro m hm1 hmN
    have hsum_sub : A₀ + B₀ ⊆ A + B :=
      Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left
    have hcard : (((A₀ + B₀) ∩ Finset.Icc 1 m).card : ℝ) ≤
        (((A + B) ∩ Finset.Icc 1 m).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsum_sub)
    exact le_trans (hres m hm1 hmN) hcard

/-! ### Section 3: Mann's Finite-Scale Theorem & Sharp Iterated Covering Corollary -/

/-- **Mann's Theorem (1942) on Finite Scales `[1, N]`**:
if `0 ∈ A`, `0 ∈ B`, `0 ≤ α`, `0 ≤ β`, `|A ∩ [1, n]| ≥ α * n`, and `|B ∩ [1, n]| ≥ β * n`
for all `1 ≤ n ≤ N`, then `|(A + B) ∩ [1, n]| ≥ min 1 (α + β) * n` for all `1 ≤ n ≤ N`. -/
theorem mann_finite_scale_theorem
    (A B : Finset ℕ) (N : ℕ) (α β : ℝ)
    (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA : ∀ n : ℕ, 1 ≤ n → n ≤ N → α * (n : ℝ) ≤ ((A ∩ Finset.Icc 1 n).card : ℝ))
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ N → β * (n : ℝ) ≤ ((B ∩ Finset.Icc 1 n).card : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N →
      min 1 (α + β) * (n : ℝ) ≤ (((A + B) ∩ Finset.Icc 1 n).card : ℝ) := by
  refine dyson_mann_finite_scale N (min 1 (α + β)) (min_le_left 1 (α + β)) A B h0A h0B ?_
  intro m hm1 hmN
  have h1 := hA m hm1 hmN
  have h2 := hB m hm1 hmN
  have hmin : min 1 (α + β) * (m : ℝ) ≤ (α + β) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right 1 (α + β)) (Nat.cast_nonneg m)
  linarith

/-- Iterated Mann density growth: if `0 < γ`, `0 ∈ B`, and `|B ∩ [1, n]| ≥ γ * n` for all
`1 ≤ n ≤ N`, then for every `k ≥ 1`, `|(sumsetPow k B) ∩ [1, n]| ≥ min 1 (k * γ) * n`. -/
theorem mann_iterated_density
    (B : Finset ℕ) (N : ℕ) (γ : ℝ)
    (hγ : 0 < γ) (h0B : 0 ∈ B)
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ N → γ * (n : ℝ) ≤ ((B ∩ Finset.Icc 1 n).card : ℝ)) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        min 1 ((k : ℝ) * γ) * (n : ℝ) ≤ ((sumsetPow k B ∩ Finset.Icc 1 n).card : ℝ) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      intro n hn1 hnN
      rw [sumsetPow_one]
      have hmin : min 1 (((1 : ℕ) : ℝ) * γ) * (n : ℝ) ≤ γ * (n : ℝ) := by
        have hle : min 1 (((1 : ℕ) : ℝ) * γ) ≤ γ := by
          simp
        exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
      exact le_trans hmin (hB n hn1 hnN)
    | succ k =>
      have hprev := ih (Nat.succ_pos k)
      have hα_nn : 0 ≤ min 1 (((k + 1 : ℕ) : ℝ) * γ) := by
        refine le_min zero_le_one ?_
        exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hγ)
      have hstep := mann_finite_scale_theorem (sumsetPow (k + 1) B) B N
        (min 1 (((k + 1 : ℕ) : ℝ) * γ)) γ hα_nn (le_of_lt hγ)
        (zero_mem_sumsetPow h0B (k + 1)) h0B hprev hB
      have hmin_eq :
          min 1 (min 1 (((k + 1 : ℕ) : ℝ) * γ) + γ) = min 1 (((k + 2 : ℕ) : ℝ) * γ) := by
        by_cases hle : ((k + 1 : ℕ) : ℝ) * γ ≤ 1
        · rw [min_eq_right hle]
          congr 1
          push_cast
          ring
        · have hlt : 1 < ((k + 1 : ℕ) : ℝ) * γ := lt_of_not_ge hle
          rw [min_eq_left (le_of_lt hlt)]
          have hgt : 1 ≤ ((k + 2 : ℕ) : ℝ) * γ := by
            push_cast at hlt ⊢
            linarith
          rw [min_eq_left (by linarith), min_eq_left hgt]
      intro n hn1 hnN
      rw [sumsetPow_succ]
      have h := hstep n hn1 hnN
      rwa [hmin_eq] at h

/-- **Sharp Iterated Mann Covering Corollary**:
if `0 < γ`, `0 ∈ B`, and `|B ∩ [1, n]| ≥ γ * n` for all `1 ≤ n ≤ N`, then for
`r = ⌈1 / γ⌉₊`, the `r`-fold sumset `sumsetPow r B` covers the entire interval `[0, N]`. -/
theorem mann_iterated_covering
    (B : Finset ℕ) (N : ℕ) (γ : ℝ)
    (hγ : 0 < γ) (h0B : 0 ∈ B)
    (hB : ∀ n : ℕ, 1 ≤ n → n ≤ N → γ * (n : ℝ) ≤ ((B ∩ Finset.Icc 1 n).card : ℝ)) :
    let r := Nat.ceil (1 / γ)
    Finset.Icc 0 N ⊆ sumsetPow r B := by
  intro r
  have hr_pos : 1 ≤ r := by
    have hpos : (0 : ℝ) < 1 / γ := div_pos zero_lt_one hγ
    have hr_gt : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hpos (Nat.le_ceil _)
    have : 0 < r := Nat.cast_pos.mp hr_gt
    omega
  have hrγ : 1 ≤ (r : ℝ) * γ := by
    have hceil : 1 / γ ≤ (r : ℝ) := Nat.le_ceil (1 / γ)
    have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hγ)
    rwa [div_mul_cancel₀ _ (ne_of_gt hγ)] at hmul
  have h0r : 0 ∈ sumsetPow r B := zero_mem_sumsetPow h0B r
  intro x hx
  rcases Finset.mem_Icc.mp hx with ⟨_, hxN⟩
  by_cases hx0 : x = 0
  · subst hx0
    exact h0r
  · have hN1 : 1 ≤ N := by omega
    have hdens := mann_iterated_density B N γ hγ h0B hB r hr_pos N hN1 le_rfl
    rw [min_eq_left hrγ, one_mul] at hdens
    have hcard_ge : N ≤ (sumsetPow r B ∩ Finset.Icc 1 N).card := by
      exact_mod_cast hdens
    have hIcc_card : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    have heq : sumsetPow r B ∩ Finset.Icc 1 N = Finset.Icc 1 N :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hx_inter : x ∈ sumsetPow r B ∩ Finset.Icc 1 N := by
      rw [heq]
      exact Finset.mem_Icc.mpr ⟨by omega, hxN⟩
    exact (Finset.mem_inter.mp hx_inter).1

end CharpSumProduct.Mann
