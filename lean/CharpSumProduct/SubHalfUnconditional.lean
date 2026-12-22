module

public import CharpSumProduct.SubHalfStep1Measure
public import CharpSumProduct.SubHalfTreeBridge
public import CharpSumProduct.SubHalfConcrete
public import CharpSumProduct.DrinfeldAndTreePruning

/-!
# Unconditional Sub-Half `L²`-Flattening, Automatic Corollaries 1.7(a)–(b), and Multilinear Decay

This crowning module proves **100% unconditionally** (ZERO `sorry`, ZERO custom axioms,
ZERO `native_decide`, ZERO warnings — depending strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. **Theorem 1.5 (`theorem1_5_subhalf_asymmetric_l2_flattening`)**:
   Full measure-theoretic sub-half asymmetric `L²`-flattening on `TruncPoly F m ≅ 𝔽_q[[t]]/(t^m)`
   for arbitrary `κ_ν, κ_σ, η ∈ (0, 1)` and `ε_T > 0`, wiring:
   - `measure_flattening_failure_to_step1_sets` (dyadic truncation, pigeonhole, two-set BSG,
     double Cauchy–Schwarz);
   - `ggmt_pfr_proved` (unconditional bounded-torsion PFR via `PFR.TorsionEndgame.torsion_PFR`);
   - `frostman_sigma_imp_activeVal_density` and `frostman_sigma_imp_M_star_lower_bound`;
   - `quotientTree_avoidance_imp_addSubgroup_closure_top`;
   - `theorem1_5_subhalf_steps123_assembly` (unconditional Kneser + Mann + concrete Lemma 3.4 +
     graded-slice double counting).

2. **Corollary 1.7(a) (`corollary1_7a_unconditional_subhalf_flattening`)**:
   Unconditional asymmetric sub-half flattening whenever `κ_σ > τ ≥ 1/2` (where every proper
   subfield `E < F` has `[E : 𝔽_p] / [F : 𝔽_p] ≤ τ`) and `κ_ν ∈ (0, 1)` is arbitrarily small,
   with **ZERO tree-avoidance assumption**.

3. **Corollary 1.7(b) (`corollary1_7b_regular_branching_subhalf_flattening`)**:
   Unconditional sub-half flattening over prime fields `𝔽_p` (`[F : 𝔽_p] = 1`) for regularly
   branching measures (`β < 2 * κ_σ`) of arbitrarily small dimension `κ_σ, κ_ν ∈ (0, 1)`,
   with **ZERO tree-avoidance assumption**.

4. **Theorem 1.8 (`theorem1_8_subhalf_multilinear_expSum_decay`)**:
   Unconditional sub-half multilinear exponential-sum power decay at every unit frequency
   `ξ : (TruncPoly F m)ˣ` with `δ_ml = κ₀ / 2 ^ (k + 2)`, combining Theorem 1.5, unit-shift
   invariance of `Q_{d,E,γ}`, `asymStep` convexity, zero-loss ideal-coset Frostman preservation
   (`asymStep_preserves_ideal_bound`), and `FiniteRingHarmonic.multilinear_expSum_power_decay_from_gain`.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Finset

namespace CharpSumProduct

open FiniteRingHarmonic (IsNondegenerateChar addConv negMeasure unitMulPush unitMulConv
  asymStep iterAsymStep l2NormSq multiExpSum biMultiExpSum truncPolyIdeal
  l2NormSq_nonneg l2NormSq_unitMulPush asymStep_nonneg asymStep_sum asymStep_l2_contraction
  asymStep_preserves_ideal_bound multiExpSum_eq_biMultiExpSum
  multilinear_expSum_power_decay_from_gain)

/-! ## Section 1: Elementary Asymptotic, Modular, and Cardinality Helpers -/

section ElementaryHelpers

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 2 * Real.sqrt y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.le
  calc
    Real.log y = Real.log ((Real.sqrt y) ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt y - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos hs_pos
    _ ≤ 2 * Real.sqrt y := by linarith

/-- Purely algebraic sublinear-log threshold: for any `q ≥ 2` and `γ > 0`, there exists `m₁`
such that for all `m ≥ m₁`, both `2 * J_max ^ 4 ≤ q ^ (γ * m)` and `2 ^ 160 ≤ q ^ (γ * m)`. -/
private lemma exists_m_for_dyadic_pow_bound (q γ : ℝ) (hq : (2 : ℝ) ≤ q) (hγ : 0 < γ) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      let J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) + 2
      2 * (J_max : ℝ) ^ 4 ≤ q ^ (γ * (m : ℝ)) ∧ (2 : ℝ) ^ 160 ≤ q ^ (γ * (m : ℝ)) := by
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  set A : ℝ := 3 * Real.log q / Real.log 2
  have hA_pos : 0 < A := by positivity
  set θ : ℝ := γ * Real.log q / 8
  have hθ_pos : 0 < θ := by positivity
  let m₁ : ℕ := max (Nat.ceil (160 / γ) + 1)
    (max (Nat.ceil (3 / A) + 1)
      (max (Nat.ceil (8 * A / θ ^ 2) + 1)
        (Nat.ceil (2 * Real.log 2 / (γ * Real.log q)) + 1)))
  refine ⟨m₁, fun m hm => ?_⟩
  intro J_max
  have hm_160 : 160 / γ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (160 / γ) ≤ m := le_trans (by omega) (le_trans (le_max_left _ _) hm)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_3A : 3 / A ≤ (m : ℝ) := by
    have h1 : Nat.ceil (3 / A) ≤ m :=
      le_trans (by omega) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_8A : 8 * A / θ ^ 2 ≤ (m : ℝ) := by
    have h1 : Nat.ceil (8 * A / θ ^ 2) ≤ m :=
      le_trans (by omega)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_log2 : 2 * Real.log 2 / (γ * Real.log q) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2 * Real.log 2 / (γ * Real.log q)) ≤ m :=
      le_trans (by omega)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_160
  have h160_le : (160 : ℝ) ≤ γ * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_160 hγ.le
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  have hpow160 : (2 : ℝ) ^ 160 ≤ q ^ (γ * (m : ℝ)) := by
    calc
      (2 : ℝ) ^ 160 = (2 : ℝ) ^ (160 : ℝ) := (Real.rpow_natCast 2 160).symm
      _ ≤ q ^ (160 : ℝ) := Real.rpow_le_rpow (by norm_num) hq (by norm_num)
      _ ≤ q ^ (γ * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_gt1.le h160_le
  have hJ_le : (J_max : ℝ) ≤ 2 * A * (m : ℝ) := by
    have hceil_lt : (Nat.ceil (A * (m : ℝ)) : ℝ) < A * (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hA_pos.le hm_pos.le)
    have h3_le : (3 : ℝ) ≤ A * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_3A hA_pos.le
      rwa [mul_div_cancel₀ _ hA_pos.ne'] at this
    have hJ_eq : (J_max : ℝ) = (Nat.ceil (A * (m : ℝ)) : ℝ) + 2 := by
      dsimp only [J_max, A]
      push_cast
      have : 3 * (m : ℝ) * Real.log q / Real.log 2 = 3 * Real.log q / Real.log 2 * (m : ℝ) := by
        ring
      rw [this]
    linarith
  have hJ_pos : (0 : ℝ) < (J_max : ℝ) := by
    dsimp only [J_max]
    positivity
  have hlogJ : Real.log (J_max : ℝ) ≤ θ * (m : ℝ) := by
    have h1 : Real.log (J_max : ℝ) ≤ 2 * Real.sqrt (2 * A * (m : ℝ)) := by
      calc
        Real.log (J_max : ℝ) ≤ Real.log (2 * A * (m : ℝ)) :=
          Real.log_le_log hJ_pos hJ_le
        _ ≤ 2 * Real.sqrt (2 * A * (m : ℝ)) := log_le_two_sqrt (by positivity)
    have hsq_le : 4 * (2 * A * (m : ℝ)) ≤ (θ * (m : ℝ)) ^ 2 := by
      have h8 : 8 * A ≤ θ ^ 2 * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm_8A (sq_nonneg θ)
        rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hθ_pos.ne')] at this
      nlinarith
    have h2 : 2 * Real.sqrt (2 * A * (m : ℝ)) ≤ θ * (m : ℝ) := by
      have h4eq : 2 * Real.sqrt (2 * A * (m : ℝ)) = Real.sqrt (4 * (2 * A * (m : ℝ))) := by
        symm
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4]
      rw [h4eq]
      calc
        Real.sqrt (4 * (2 * A * (m : ℝ))) ≤ Real.sqrt ((θ * (m : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
        _ = θ * (m : ℝ) := Real.sqrt_sq (mul_nonneg hθ_pos.le hm_pos.le)
    exact h1.trans h2
  have hlog2_le : Real.log 2 ≤ (γ * Real.log q / 2) * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_log2 (by positivity : (0 : ℝ) ≤ γ * Real.log q)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    have hrew : (γ * Real.log q / 2) * (m : ℝ) = (γ * Real.log q * (m : ℝ)) / 2 := by ring
    linarith
  have hlog_lhs : Real.log (2 * (J_max : ℝ) ^ 4) ≤ γ * (m : ℝ) * Real.log q := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hJ_pos.ne'), Real.log_pow]
    push_cast
    have h4 : (4 : ℝ) * Real.log (J_max : ℝ) ≤ (4 * θ) * (m : ℝ) := by nlinarith
    have h4θ : (4 * θ) * (m : ℝ) = (γ * Real.log q / 2) * (m : ℝ) := by dsimp only [θ]; ring
    have hsum : (γ * Real.log q / 2) * (m : ℝ) + (γ * Real.log q / 2) * (m : ℝ) =
        γ * (m : ℝ) * Real.log q := by ring
    linarith
  have hdyad : 2 * (J_max : ℝ) ^ 4 ≤ q ^ (γ * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    have hexp := Real.exp_le_exp.mpr hlog_lhs
    rw [Real.exp_log (by positivity)] at hexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp
  exact ⟨hdyad, hpow160⟩

/-- Casting `A₀ ⊆ [0, M_*]` (with `M_* ∈ A₀`, `1 ≤ M_*`) into `ZMod M_*` is injective on
`A₀.erase M_*`, so `|(A₀ mod M_*)| ≥ |A₀| - 1`. -/
private lemma card_image_zmod_ge_sub_one {M_star : ℕ} (hM_pos : 1 ≤ M_star)
    (A₀ : Finset ℕ) (hM_mem : M_star ∈ A₀) (hA₀_le : ∀ a ∈ A₀, a ≤ M_star) :
    (A₀.card : ℝ) - 1 ≤ ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) := by
  have : NeZero M_star := ⟨Nat.pos_iff_ne_zero.mp hM_pos⟩
  have hsub : (A₀.erase M_star).image (fun a : ℕ => (a : ZMod M_star)) ⊆
      A₀.image (fun a : ℕ => (a : ZMod M_star)) :=
    Finset.image_subset_image (Finset.erase_subset M_star A₀)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod M_star)) (A₀.erase M_star : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < M_star := by
      have hne := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
      have hle := hA₀_le a (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).2
      omega
    have hb_lt : b < M_star := by
      have hne := (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
      have hle := hA₀_le b (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).2
      omega
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  have hcard_eq : ((A₀.erase M_star).image (fun a : ℕ => (a : ZMod M_star))).card =
      (A₀.erase M_star).card :=
    Finset.card_image_of_injOn hinj
  have hcard_erase : (A₀.erase M_star).card = A₀.card - 1 :=
    Finset.card_erase_of_mem hM_mem
  have hnat : A₀.card - 1 ≤ (A₀.image (fun a : ℕ => (a : ZMod M_star))).card := by
    rw [← hcard_erase, ← hcard_eq]
    exact Finset.card_le_card hsub
  have hA₀_pos : 1 ≤ A₀.card := Finset.one_le_card.mpr ⟨M_star, hM_mem⟩
  have hcast : ((A₀.card - 1 : ℕ) : ℝ) = (A₀.card : ℝ) - 1 := by
    rw [Nat.cast_sub hA₀_pos, Nat.cast_one]
  rw [← hcast]
  exact_mod_cast hnat

/-- `Real.log (Fintype.card F : ℝ) = (Module.finrank (ZMod p) F : ℝ) * Real.log (p : ℝ)`. -/
private lemma log_card_field_eq_finrank_mul_log (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] :
    Real.log (Fintype.card F : ℝ) = (Module.finrank (ZMod p) F : ℝ) * Real.log (p : ℝ) := by
  rw [card_field_eq_pow_finrank p, Nat.cast_pow, Real.log_pow]

/-- If `0 < x ≤ q ^ (e * m)` with `1 < q` and `0 < m`, then `log x / (m * log q) ≤ e`. -/
private lemma log_div_mul_log_le_of_le_rpow {x q e m : ℝ}
    (hx : 0 < x) (hq : 1 < q) (hm : 0 < m) (hle : x ≤ q ^ (e * m)) :
    Real.log x / (m * Real.log q) ≤ e := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlog_le : Real.log x ≤ e * m * Real.log q := by
    have h1 := Real.log_le_log hx hle
    rwa [Real.log_rpow (by linarith)] at h1
  rw [div_le_iff₀ (mul_pos hm hlogq)]
  linarith

end ElementaryHelpers

/-! ## Section 2: Theorem 1.5 — Unconditional Sub-Half Asymmetric `L²`-Flattening -/

section Theorem15Unconditional

/-- **Theorem 1.5 (Unconditional Sub-Half Asymmetric `L²`-Flattening on `TruncPoly F m`)**:
Zero external classical hypotheses (`GGMT_PFR_Prop`, `FiniteCyclicKneserProp`, Mann's theorem,
dyadic BSG/double-CS, active-valuation density, and quotient twisted-tree avoidance are all
proved unconditionally inside the library). -/
theorem theorem1_5_subhalf_asymmetric_l2_flattening :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ_ν κ_σ η ε_T : ℝ),
        0 < κ_ν → κ_ν < 1 → 0 < κ_σ → κ_σ < 1 → 0 < η → η < 1 → 0 < ε_T →
        let f : ℕ := Module.finrank (ZMod p) F
        let r₀ : ℕ := Nat.ceil (6 / κ_σ)
        let r₁ : ℕ := Nat.ceil (3 / κ_σ)
        let δ₀ : ℝ := η / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_flat : ℝ :=
          min (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ_σ ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          c₀ * min (κ_ν * η / (p : ℝ) ^ 3) (min (κ_σ ^ 2 * δ₀) ε_T)
        ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ),
            (∀ x, 0 ≤ ν x) → (∑ x, ν x ≤ 1) →
            (∀ b, 0 ≤ σ b) → (∑ b, σ b ≤ 1) →
            (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν →
            (∀ (k : ℕ) (hk : k ≤ m), (η / 8) * (m : ℝ) ≤ (k : ℝ) →
              ∀ y : TruncPoly F k,
                pushProj hk ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ))) →
            (∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
              ∀ y : (TruncPoly F k)ˣ,
                pushProjUnit hk σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ))) →
            (∀ (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
              ∀ (B : Finset (TruncPoly F m)ˣ),
                isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                ∑ b ∈ B, σ b ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) →
            ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
              (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
  obtain ⟨C, hC_pos, hasm⟩ := theorem1_5_subhalf_steps123_assembly ggmt_pfr_proved
  set c₁ : ℝ := 1 / (10 ^ 7 * (C + 1))
  set c₂ : ℝ := 1 / 10 ^ 5
  set c₃ : ℝ := 1 / 20
  set c₀ : ℝ := 1 / (10 ^ 4 * (C + 1))
  refine ⟨c₁, c₂, c₃, c₀, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro p hp F _ _ _ _ _ κ_ν κ_σ η ε_T hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1 hεT_pos
    f r₀ r₁ δ₀ ε_flat ε₀
  have hp_ge2_nat : 2 ≤ p := hp.out.two_le
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp3_ge8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp_ge2 3
    norm_num at h
    exact h
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hf_pos_nat : 0 < f := Module.finrank_pos
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf_pos_nat
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have hlogq_eq : Real.log q = (f : ℝ) * Real.log (p : ℝ) :=
    log_card_field_eq_finrank_mul_log p F
  -- Explicit bounds on r₀, r₁, and δ₀
  have hr₀_ge : 6 / κ_σ ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_lt : (r₀ : ℝ) < 7 / κ_σ := by
    have hlt : (r₀ : ℝ) < 6 / κ_σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) < 1 / κ_σ := (one_lt_div hκσ_pos).mpr hκσ_lt1
    have hadd : 6 / κ_σ + 1 / κ_σ = 7 / κ_σ := by ring
    linarith
  have hr₁_ge : 3 / κ_σ ≤ (r₁ : ℝ) := Nat.le_ceil _
  have hr₁_lt : (r₁ : ℝ) < 4 / κ_σ := by
    have hlt : (r₁ : ℝ) < 3 / κ_σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) < 1 / κ_σ := (one_lt_div hκσ_pos).mpr hκσ_lt1
    have hadd : 3 / κ_σ + 1 / κ_σ = 4 / κ_σ := by ring
    linarith
  have hdenom_pos : 0 < 4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ) := by
    have : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) hr₀_ge
    positivity
  have hdenom_ge : (29 : ℝ) ≤ 4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ) := by
    have hr0_ge6 : (6 : ℝ) ≤ (r₀ : ℝ) := by
      have : (6 : ℝ) ≤ 6 / κ_σ := (le_div_iff₀ hκσ_pos).mpr (by nlinarith)
      linarith
    have hr1_ge3 : (3 : ℝ) ≤ (r₁ : ℝ) := by
      have : (3 : ℝ) ≤ 3 / κ_σ := (le_div_iff₀ hκσ_pos).mpr (by nlinarith)
      linarith
    have h4fr : (24 : ℝ) ≤ 4 * (f : ℝ) * (r₀ : ℝ) := by
      calc
        (24 : ℝ) = 4 * 1 * 6 := by norm_num
        _ ≤ 4 * (f : ℝ) * (r₀ : ℝ) := by gcongr
    linarith
  have hdenom_le : 4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ) ≤ 34 * (f : ℝ) / κ_σ := by
    have h1 : (1 : ℝ) ≤ 1 / κ_σ := (one_le_div hκσ_pos).mpr hκσ_lt1.le
    have h4f : 4 * (f : ℝ) * (r₀ : ℝ) ≤ 4 * (f : ℝ) * (7 / κ_σ) :=
      mul_le_mul_of_nonneg_left hr₀_lt.le (by positivity)
    have h2f : 2 * (f : ℝ) ≤ 2 * (f : ℝ) * (1 / κ_σ) := by
      simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (f : ℝ))
    have h4div : (4 : ℝ) / κ_σ ≤ 4 * (f : ℝ) / κ_σ := by
      have hmul := mul_le_mul_of_nonneg_right hf_ge1 (by positivity : (0 : ℝ) ≤ 4 / κ_σ)
      have heq : (f : ℝ) * (4 / κ_σ) = 4 * (f : ℝ) / κ_σ := by ring
      linarith
    have hcomb : 4 * (f : ℝ) * (7 / κ_σ) + 4 * (f : ℝ) / κ_σ + 2 * (f : ℝ) * (1 / κ_σ) =
        34 * (f : ℝ) / κ_σ := by ring
    linarith
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le_half : δ₀ ≤ 1 / 400 := by
    dsimp only [δ₀]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ₀_lb : κ_σ * η / (544 * (f : ℝ)) ≤ δ₀ := by
    dsimp only [δ₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : κ_σ * (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ))) ≤
        544 * (f : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdenom_le (by positivity : (0 : ℝ) ≤ 16 * κ_σ)
      have h2 : 16 * κ_σ * (34 * (f : ℝ) / κ_σ) = 544 * (f : ℝ) := by field_simp; norm_num
      linarith
    have hmul_eta := mul_le_mul_of_nonneg_right hmul hη_pos.le
    linarith
  have hκσ3_le_δ₀ : κ_σ ^ 3 * η / (f : ℝ) ≤ 544 * κ_σ ^ 2 * δ₀ := by
    have hmul := mul_le_mul_of_nonneg_left hδ₀_lb (by positivity : (0 : ℝ) ≤ 544 * κ_σ ^ 2)
    have hsimp : 544 * κ_σ ^ 2 * (κ_σ * η / (544 * (f : ℝ))) = κ_σ ^ 3 * η / (f : ℝ) := by
      field_simp
    linarith
  -- Bounds on ε_flat and ε₀
  have hεflat_pos : 0 < ε_flat := by
    dsimp only [ε_flat]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεflat_1 : ε_flat ≤ c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3) :=
    min_le_left _ _
  have hεflat_2 : ε_flat ≤ c₂ * κ_σ ^ 3 * η / (f : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεflat_3 : ε_flat ≤ c₃ * ε_T :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hεflat_le1 : ε_flat ≤ 1 := by
    have hnum : c₂ * κ_σ ^ 3 * η ≤ c₂ := by
      have h1 : κ_σ ^ 3 ≤ 1 := pow_le_one₀ hκσ_pos.le hκσ_lt1.le
      calc
        c₂ * κ_σ ^ 3 * η ≤ c₂ * 1 * 1 := by gcongr
        _ = c₂ := by ring
    have hdiv : c₂ * κ_σ ^ 3 * η / (f : ℝ) ≤ c₂ :=
      (div_le_self (by positivity) hf_ge1).trans hnum
    have hc2_le1 : c₂ ≤ 1 := by dsimp only [c₂]; norm_num
    linarith
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    exact mul_pos (by positivity) (lt_min (by positivity) (lt_min (by positivity) hεT_pos))
  -- Choose tiny slack γ > 0 depending only on (p, F, κ_ν, κ_σ, η, ε_T, C)
  set γ : ℝ := min ε_flat
    (min (κ_ν * η / (10 ^ 4 * (C + 1) * (p : ℝ) ^ 3))
      (min (κ_σ ^ 2 * δ₀ / 1000) (ε_T / 1000)))
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    exact lt_min hεflat_pos
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hγ_flat : γ ≤ ε_flat := min_le_left _ _
  have hγ_kn : γ ≤ κ_ν * η / (10 ^ 4 * (C + 1) * (p : ℝ) ^ 3) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hγ_ks : γ ≤ κ_σ ^ 2 * δ₀ / 1000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_T : γ ≤ ε_T / 1000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m₁, hm₁⟩ := exists_m_for_dyadic_pow_bound q γ hq_ge2 hγ_pos
  let m₀ : ℕ := max (max m₁ 10) (Nat.ceil (12 / (κ_σ * δ₀)) + 1)
  refine ⟨m₀, fun m hm ε hε_pos hε_le ν σ hν_nn hν_sum hσ_nn hσ_sum h_l2
    hν_frost hσ_frost htree => ?_⟩
  -- Proof by contradiction
  by_contra hnot
  have h_fail : q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν ≤
      ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) :=
    le_of_lt (not_le.mp hnot)
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_ge10 : 10 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm_large : 12 / κ_σ ≤ δ₀ * (m : ℝ) := by
    have h1 : Nat.ceil (12 / (κ_σ * δ₀)) ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm)
    have h2 : 12 / (κ_σ * δ₀) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have h3 := mul_le_mul_of_nonneg_left h2 hδ₀_pos.le
    have h4 : δ₀ * (12 / (κ_σ * δ₀)) = 12 / κ_σ := by field_simp
    linarith
  obtain ⟨hJ_pow, h2_160_pow⟩ := hm₁ m hm_m1
  set J_max : ℕ := Nat.ceil (3 * (m : ℝ) * Real.log q / Real.log 2) + 2
  set D : ℝ := 2 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ))
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : (0 : ℝ) < (J_max : ℝ) := by dsimp only [J_max]; positivity
    have : (0 : ℝ) < q ^ (ε_flat * (m : ℝ)) := Real.rpow_pos_of_pos hq_pos _
    positivity
  -- Pure q-power upper bounds for D, 16*D, 2*K, M_int, L_diff, 2^59*D^9, 2^13*D^2
  have hD_le : D ≤ q ^ ((ε_flat + γ) * (m : ℝ)) := by
    calc
      D = 2 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ)) := rfl
      _ ≤ q ^ (γ * (m : ℝ)) * q ^ (ε_flat * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ_pow (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ ((ε_flat + γ) * (m : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hpow2_le : ∀ n : ℕ, n ≤ 160 → (2 : ℝ) ^ n ≤ q ^ (γ * (m : ℝ)) := fun n hn =>
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans h2_160_pow
  have hD_pow_le : ∀ n : ℕ, D ^ n ≤ q ^ ((n : ℝ) * (ε_flat + γ) * (m : ℝ)) := fun n => by
    calc
      D ^ n ≤ (q ^ ((ε_flat + γ) * (m : ℝ))) ^ n := pow_le_pow_left₀ hD_pos.le hD_le n
      _ = q ^ ((n : ℝ) * (ε_flat + γ) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  have h2pow_mul_Dpow : ∀ a b : ℕ, a ≤ 160 →
      (2 : ℝ) ^ a * D ^ b ≤ q ^ (((b : ℝ) * ε_flat + ((b : ℝ) + 1) * γ) * (m : ℝ)) := by
    intro a b ha
    calc
      (2 : ℝ) ^ a * D ^ b
          ≤ q ^ (γ * (m : ℝ)) * q ^ ((b : ℝ) * (ε_flat + γ) * (m : ℝ)) :=
            mul_le_mul (hpow2_le a ha) (hD_pow_le b) (by positivity) (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (((b : ℝ) * ε_flat + ((b : ℝ) + 1) * γ) * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 1; ring
  -- Verify h_codim_thresh for Step 1 front-half
  have h_codim_thresh :
      32 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ)) ≤ q ^ ((η / 2) * (m : ℝ)) := by
    have h1 : 32 * (J_max : ℝ) ^ 4 * q ^ (ε_flat * (m : ℝ)) = (2 : ℝ) ^ 4 * D ^ 1 := by
      dsimp only [D]; ring
    rw [h1]
    refine (h2pow_mul_Dpow 4 1 (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_)
    have hε_eta : ε_flat ≤ (1 / 10 ^ 5) * η := by
      have h1 : κ_σ ^ 3 ≤ 1 := pow_le_one₀ hκσ_pos.le hκσ_lt1.le
      have h2 : c₂ * κ_σ ^ 3 * η / (f : ℝ) ≤ c₂ * η := by
        calc
          c₂ * κ_σ ^ 3 * η / (f : ℝ) ≤ c₂ * κ_σ ^ 3 * η := div_le_self (by positivity) hf_ge1
          _ ≤ c₂ * 1 * η := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by positivity)) hη_pos.le
          _ = c₂ * η := by ring
      have hc2_eq : c₂ = 1 / 10 ^ 5 := rfl
      rw [hc2_eq] at h2
      linarith [hεflat_2, h2]
    have hexp_le : ((1 : ℕ) : ℝ) * ε_flat + (((1 : ℕ) : ℝ) + 1) * γ ≤ η / 2 := by
      push_cast
      linarith [hε_eta, hγ_flat, hη_pos]
    exact mul_le_mul_of_nonneg_right hexp_le hm_pos.le
  -- =========================================================================
  -- STEP 1 FRONT-HALF: Dyadic truncation + BSG + double CS -> (A₁₀, A₂₁, Bstar)
  -- =========================================================================
  obtain ⟨A₁₀, A₂₁, Bstar, bstar, hA₁₀_ne, hA₂₁_ne, hK_ge1, hM_int_ge1, hL_diff_ge1,
      hA₁₀_doub, hA₂₁_doub, hbstar_mem, hBstar_mass_D, hBstar_wit, hA₁₀_codim, hA₁₀_frost⟩ :=
    measure_flattening_failure_to_step1_sets F m hm_ge2 ν hν_nn hν_sum σ hσ_nn hσ_sum
      η ε_flat κ_ν ε hη_pos hεflat_pos.le hεflat_le1 h_l2 hν_frost h_fail h_codim_thresh
  set K : ℝ := (2 : ℝ) ^ 152 * D ^ 28
  set M_int : ℝ := (2 : ℝ) ^ 35 * D ^ 6
  set L_diff : ℝ := (2 : ℝ) ^ 111 * D ^ 20
  set ε_F' : ℝ := ε + Real.log ((2 : ℝ) ^ 13 * D ^ 2) / ((m : ℝ) * Real.log q)
  set ε_mass : ℝ := 9 * ε_flat + 10 * γ
  have hBstar_ne : Bstar.Nonempty := ⟨bstar, hbstar_mem⟩
  have hBstar_mass : q ^ (-ε_mass * (m : ℝ)) ≤ ∑ b ∈ Bstar, σ b := by
    have h59 : (2 : ℝ) ^ 59 * D ^ 9 ≤ q ^ (ε_mass * (m : ℝ)) := by
      have h := h2pow_mul_Dpow 59 9 (by norm_num)
      push_cast at h
      have hexp : ((9 : ℝ) * ε_flat + ((9 : ℝ) + 1) * γ) * (m : ℝ) = ε_mass * (m : ℝ) := by
        dsimp only [ε_mass]; ring
      rwa [hexp] at h
    have hinv : q ^ (-ε_mass * (m : ℝ)) ≤ 1 / ((2 : ℝ) ^ 59 * D ^ 9) := by
      rw [neg_mul, Real.rpow_neg hq_pos.le, one_div]
      exact inv_anti₀ (by positivity) h59
    exact hinv.trans hBstar_mass_D
  -- =========================================================================
  -- STEP 2A: Tree avoidance on Bstar & Frostman active-valuation density
  -- =========================================================================
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hL₀_le_m : L₀ ≤ m := by
    have hlt : (L₀ : ℝ) < δ₀ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδm : δ₀ * (m : ℝ) ≤ (1 / 400) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hδ₀_le_half hm_pos.le
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
    have hlt_m : (L₀ : ℝ) < (m : ℝ) := by linarith [hlt, hδm, hm10]
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_m)
  have hL₀_pos : 1 ≤ L₀ := Nat.ceil_pos.mpr (by positivity)
  have hε_mass_lt_T : ε_mass < ε_T := by
    have hflat_T : ε_flat ≤ (1 / 20) * ε_T := hεflat_3
    have hdef : ε_mass = 9 * ε_flat + 10 * γ := rfl
    linarith [hdef, hflat_T, hγ_T, hεT_pos]
  have hAvoid_L₀ : ∀ (d : ℕ) (E : Subfield F) (γ_tw : Fˣ),
      isAdmissibleTreeParam d E → ¬ isQuotientTwistedTree d E γ_tw L₀ Bstar := by
    intro d E γ_tw hadm hQ_tree
    have hupper := htree d E γ_tw hadm Bstar hQ_tree
    have hcomb : q ^ (-ε_mass * (m : ℝ)) ≤ q ^ (-ε_T * (m : ℝ)) := hBstar_mass.trans hupper
    have hexp := (Real.rpow_le_rpow_left_iff hq_gt1).mp hcomb
    nlinarith only [hexp, hε_mass_lt_T, hm_pos]
  -- Extend σ-Frostman to all k ≤ m (including k = 0)
  have hσ_filter : ∀ (k : ℕ) (hk : k ≤ m) (y : TruncPoly F k),
      (∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b) ≤
        q ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ)) := by
    intro k hk y
    by_cases hk0 : k = 0
    · subst hk0
      calc
        ∑ b ∈ Bstar.filter (fun b => truncMap hk b.val = y), σ b
            ≤ ∑ b : (TruncPoly F m)ˣ, σ b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hσ_nn b
        _ ≤ 1 := hσ_sum
        _ ≤ q ^ (-(κ_σ * (0 : ℝ)) + ε * (m : ℝ)) := by
              simpa using Real.one_le_rpow hq_gt1.le (by positivity : (0 : ℝ) ≤ ε * (m : ℝ))
        _ = q ^ (-κ_σ * ((0 : ℕ) : ℝ) + ε * (m : ℝ)) := by simp
    · exact pushProjUnit_frostman_imp_filter_bound σ hσ_nn Bstar hk
        (Real.rpow_nonneg hq_pos.le _) (hσ_frost k hk (by omega)) y
  -- Bound ε_B := ε_mass + ε ≤ κ_σ^2 * δ₀ / 12
  set ε_B : ℝ := ε_mass + ε
  have hc0_le : c₀ ≤ 1 / 10 ^ 4 := by
    dsimp only [c₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hC_pos]
  have hε_le_ks : ε ≤ κ_σ ^ 2 * δ₀ / 10 ^ 4 := by
    have h1 : ε₀ ≤ c₀ * (κ_σ ^ 2 * δ₀) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    have h2 : c₀ * (κ_σ ^ 2 * δ₀) ≤ (1 / 10 ^ 4) * (κ_σ ^ 2 * δ₀) :=
      mul_le_mul_of_nonneg_right hc0_le (by positivity)
    linarith only [hε_le, h1, h2]
  have hεB_le_sq : ε_B ≤ κ_σ ^ 2 * δ₀ / 12 := by
    have h9flat : 9 * ε_flat ≤ (9 * 544 / 10 ^ 5) * (κ_σ ^ 2 * δ₀) := by
      have h1 : ε_flat ≤ c₂ * (544 * κ_σ ^ 2 * δ₀) := by
        calc
          ε_flat ≤ c₂ * κ_σ ^ 3 * η / (f : ℝ) := hεflat_2
          _ = c₂ * (κ_σ ^ 3 * η / (f : ℝ)) := by ring
          _ ≤ c₂ * (544 * κ_σ ^ 2 * δ₀) := mul_le_mul_of_nonneg_left hκσ3_le_δ₀ (by positivity)
      have hc2_eq : c₂ = 1 / 10 ^ 5 := rfl
      rw [hc2_eq] at h1
      linarith only [h1]
    have hdef : ε_B = 9 * ε_flat + 10 * γ + ε := rfl
    have hks_pos : 0 < κ_σ ^ 2 * δ₀ := by positivity
    linarith only [hdef, h9flat, hγ_ks, hε_le_ks, hks_pos]
  have hεB_le_lin : ε_B ≤ κ_σ * δ₀ / 12 := by
    have h1 : κ_σ ^ 2 ≤ κ_σ := by nlinarith only [hκσ_pos, hκσ_lt1]
    have h2 : κ_σ ^ 2 * δ₀ ≤ κ_σ * δ₀ := mul_le_mul_of_nonneg_right h1 hδ₀_pos.le
    linarith only [hεB_le_sq, h2]
  set Q : Finset (TruncPoly F m) := unitQuotientFinset Bstar
  set T₀ : Finset ℕ := activeValuations Q (m - 1)
  have hdens_all := frostman_sigma_imp_activeVal_density σ Bstar hBstar_ne κ_σ ε ε_mass
    hσ_filter hBstar_mass
  have hM_all := frostman_sigma_imp_M_star_lower_bound σ Bstar hBstar_ne κ_σ ε ε_mass δ₀
    hκσ_pos hσ_filter hBstar_mass hL₀_le_m hεB_le_lin hm_large
  set M_star : ℕ := (activeValuations Q (L₀ - 1)).max' ⟨0, zero_mem_activeValuations Q (L₀ - 1)⟩
  rcases hM_all with ⟨hM_pos, hM_lt_L₀, hM_mem_A₀, hA₀_eq, hM_lb⟩
  set A₀ : Finset ℕ := activeValuations Q M_star
  change 1 ≤ M_star at hM_pos
  change M_star < L₀ at hM_lt_L₀
  change M_star ∈ A₀ at hM_mem_A₀
  change A₀ = activeValuations Q (L₀ - 1) at hA₀_eq
  change (5 / 6 : ℝ) * κ_σ * δ₀ * (m : ℝ) ≤ (M_star : ℝ) at hM_lb
  have hM_le_m1 : M_star ≤ m - 1 := by omega
  have hM_lt_δ₀m : (M_star : ℝ) < δ₀ * (m : ℝ) := by
    have hM_le_sub : M_star ≤ L₀ - 1 := by omega
    have hsub_lt : ((L₀ - 1 : ℕ) : ℝ) < δ₀ * (m : ℝ) := by
      by_contra hge
      push Not at hge
      have hceil : L₀ ≤ L₀ - 1 := Nat.ceil_le.mpr hge
      omega
    exact lt_of_le_of_lt (Nat.cast_le.mpr hM_le_sub) hsub_lt
  have hN_ge1 : 1 ≤ m / M_star - 1 := by
    have h2M_le : 2 * M_star ≤ m := by
      have hδm : δ₀ * (m : ℝ) ≤ (1 / 400) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hδ₀_le_half hm_pos.le
      have h2M_real : (2 * (M_star : ℝ)) < (m : ℝ) := by linarith only [hM_lt_δ₀m, hδm, hm_pos]
      have hnat : 2 * M_star < m := by exact_mod_cast h2M_real
      omega
    have hdiv : 2 ≤ m / M_star := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hεB_ratio : ε_B * (m : ℝ) / (M_star : ℝ) ≤ κ_σ / 10 := by
    have hM_real_pos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hM_real_pos]
    calc
      ε_B * (m : ℝ) ≤ (κ_σ ^ 2 * δ₀ / 12) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hεB_le_sq hm_pos.le
      _ = (κ_σ / 10) * ((5 / 6) * κ_σ * δ₀ * (m : ℝ)) := by ring
      _ ≤ (κ_σ / 10) * (M_star : ℝ) := mul_le_mul_of_nonneg_left hM_lb (by positivity)
  have hmax_M : ∀ a ∈ activeValuations Q (L₀ - 1), a ≤ M_star := fun a ha =>
    Finset.le_max' _ a ha
  obtain ⟨hgen, hAvoid_M⟩ :=
    quotientTree_avoidance_imp_addSubgroup_closure_top Bstar L₀ M_star hM_pos hM_lt_L₀
      hmax_M hAvoid_L₀
  have hDens : ∀ J : ℕ, 1 ≤ J → J ≤ m / M_star - 1 →
      κ_σ * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
        ((T₀.filter (· < (J + 1) * M_star)).card : ℝ) := by
    intro J _ hJ_le
    have hk_le : (J + 1) * M_star ≤ m := by
      have h1 : J + 1 ≤ m / M_star := by omega
      calc
        (J + 1) * M_star ≤ (m / M_star) * M_star := Nat.mul_le_mul_right M_star h1
        _ ≤ m := Nat.div_mul_le_self m M_star
    exact hdens_all.2.1 ((J + 1) * M_star) hk_le
  -- =========================================================================
  -- STEP 2B: Verify r₀_actual ≤ r₀, u_min ≤ (η/8) m, and hε_H
  -- =========================================================================
  set r₀_act : ℕ := 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card
  have hr₀_act_le : r₀_act ≤ r₀ := by
    have hA₀_filt : T₀.filter (· < L₀) = A₀ := by
      rw [hA₀_eq]
      exact activeValuations_filter_lt_eq Q hL₀_pos hL₀_le_m
    have hA₀_card_lb : κ_σ * (L₀ : ℝ) - ε_B * (m : ℝ) ≤ (A₀.card : ℝ) := by
      have h := hdens_all.2.1 L₀ hL₀_le_m
      rwa [hA₀_filt] at h
    have hA₀_le_M : ∀ a ∈ A₀, a ≤ M_star := fun a ha =>
      (Finset.mem_Icc.mp (activeValuations_subset_Icc Q M_star ha)).2
    have himg_lb : (A₀.card : ℝ) - 1 ≤
        ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) :=
      card_image_zmod_ge_sub_one hM_pos A₀ hM_mem_A₀ hA₀_le_M
    have hL₀_ge_δm : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
    have h1_le : (1 : ℝ) ≤ (1 / 12) * κ_σ * (L₀ : ℝ) := by
      have h12 : (12 : ℝ) ≤ κ_σ * (δ₀ * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm_large hκσ_pos.le
        rwa [mul_div_cancel₀ _ hκσ_pos.ne'] at this
      have hκL : κ_σ * (δ₀ * (m : ℝ)) ≤ κ_σ * (L₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hL₀_ge_δm hκσ_pos.le
      linarith only [h12, hκL]
    have hεB_L₀ : ε_B * (m : ℝ) ≤ (1 / 12) * κ_σ * (L₀ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hεB_le_lin hm_pos.le
      have h2 : κ_σ * (δ₀ * (m : ℝ)) ≤ κ_σ * (L₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hL₀_ge_δm hκσ_pos.le
      linarith only [h1, h2]
    have himg_ge_M : (1 / 3) * κ_σ * (M_star : ℝ) ≤
        ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) := by
      have hML_real : (M_star : ℝ) ≤ (L₀ : ℝ) := Nat.cast_le.mpr hM_lt_L₀.le
      have hκML : κ_σ * (M_star : ℝ) ≤ κ_σ * (L₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hML_real hκσ_pos.le
      have hκM_nn : (0 : ℝ) ≤ κ_σ * (M_star : ℝ) :=
        mul_nonneg hκσ_pos.le (Nat.cast_nonneg _)
      linarith only [hA₀_card_lb, himg_lb, h1_le, hεB_L₀, hκML, hκM_nn]
    have hdiv_nat : r₀_act * (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ 2 * M_star :=
      Nat.div_mul_le_self (2 * M_star) _
    have hdiv_real : (r₀_act : ℝ) * ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) ≤
        2 * (M_star : ℝ) := by exact_mod_cast hdiv_nat
    have hM_real_pos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr₀_real : (r₀_act : ℝ) ≤ 6 / κ_σ := by
      have h1 : (r₀_act : ℝ) * ((1 / 3) * κ_σ * (M_star : ℝ)) ≤ 2 * (M_star : ℝ) :=
        (mul_le_mul_of_nonneg_left himg_ge_M (Nat.cast_nonneg _)).trans hdiv_real
      rw [le_div_iff₀ hκσ_pos]
      have h2 : ((r₀_act : ℝ) * κ_σ) * (M_star : ℝ) ≤ 6 * (M_star : ℝ) := by
        linarith only [h1]
      exact le_of_mul_le_mul_right h2 hM_real_pos
    exact_mod_cast (hr₀_real.trans hr₀_ge)
  set K_field : ℕ := (f - 1) * (8 * r₀_act + 1)
  set u_field : ℕ := (f - 1) * ((4 * r₀_act + 2) * M_star)
  set u_min : ℕ := u_field + (r₀_act + r₁) * M_star
  set r_tot : ℕ := (2 * r₀_act + 2 * r₁) + K_field
  have hprod_eq : (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) * (δ₀ * (m : ℝ)) =
      (η / 16) * (m : ℝ) := by
    dsimp only [δ₀]
    field_simp [hdenom_pos.ne']
  have hu_min_le : (u_min : ℝ) ≤ (η / 8) * (m : ℝ) := by
    have hcoeff_nat : (f - 1) * (4 * r₀_act + 2) + (r₀_act + r₁) ≤ 4 * f * r₀ + r₁ + 2 * f := by
      have h1 : (f - 1) * (4 * r₀_act + 2) ≤ (f - 1) * (4 * r₀ + 2) :=
        Nat.mul_le_mul_left (f - 1) (by omega)
      have h2 : (f - 1) * (4 * r₀ + 2) + 1 * (4 * r₀ + 2) = f * (4 * r₀ + 2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hf_pos_nat]
      have h3 : f * (4 * r₀ + 2) = 4 * f * r₀ + 2 * f := by ring
      omega
    have hu_eq : u_min = ((f - 1) * (4 * r₀_act + 2) + (r₀_act + r₁)) * M_star := by
      dsimp only [u_min, u_field]; ring
    have hu_le_nat : u_min ≤ (4 * f * r₀ + r₁ + 2 * f) * M_star := by
      rw [hu_eq]
      exact Nat.mul_le_mul_right M_star hcoeff_nat
    have hu_le_real : (u_min : ℝ) ≤ (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) * (M_star : ℝ) := by
      exact_mod_cast hu_le_nat
    have hηm_pos : 0 < η * (m : ℝ) := mul_pos hη_pos hm_pos
    calc
      (u_min : ℝ)
          ≤ (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) * (M_star : ℝ) := hu_le_real
      _ ≤ (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) * (δ₀ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_lt_δ₀m.le hdenom_pos.le
      _ = (η / 16) * (m : ℝ) := hprod_eq
      _ ≤ (η / 8) * (m : ℝ) := by linarith only [hηm_pos]
  have hu_field_lt : u_field < m := by
    have h1 : (u_field : ℝ) ≤ (u_min : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
    have hηm : (η / 8) * (m : ℝ) < (m : ℝ) := by nlinarith only [hη_lt1, hm_pos]
    have h2 : (u_field : ℝ) < (m : ℝ) := lt_of_le_of_lt (h1.trans hu_min_le) hηm
    exact_mod_cast h2
  have hw_star_lt : (4 * r₀_act + 2) * M_star < m := by
    have hcoeff : 4 * r₀_act + 2 ≤ 4 * f * r₀ + r₁ + 2 * f := by
      have h1 : 4 * r₀_act ≤ 4 * f * r₀ := by
        calc
          4 * r₀_act ≤ 4 * r₀ := Nat.mul_le_mul_left 4 hr₀_act_le
          _ = 4 * 1 * r₀ := by ring
          _ ≤ 4 * f * r₀ := Nat.mul_le_mul_right r₀ (Nat.mul_le_mul_left 4 hf_pos_nat)
      have h2 : 2 ≤ 2 * f := by omega
      omega
    have hprod_real : (((4 * r₀_act + 2) * M_star : ℕ) : ℝ) ≤
        (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)) * (M_star : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right M_star hcoeff
    have h1 := mul_le_mul_of_nonneg_left hM_lt_δ₀m.le hdenom_pos.le
    have hηm : (η / 16) * (m : ℝ) < (m : ℝ) := by nlinarith only [hη_lt1, hm_pos]
    have hlt_m : (((4 * r₀_act + 2) * M_star : ℕ) : ℝ) < (m : ℝ) := by
      linarith only [hprod_real, h1, hprod_eq, hηm]
    exact_mod_cast hlt_m
  -- Log bounds for 2 * K and 2^13 * D^2
  have h2K_le : 2 * K ≤ q ^ ((28 * ε_flat + 29 * γ) * (m : ℝ)) := by
    have h2K_eq : 2 * K = (2 : ℝ) ^ 153 * D ^ 28 := by dsimp only [K]; ring
    rw [h2K_eq]
    have h := h2pow_mul_Dpow 153 28 (by norm_num)
    push_cast at h
    have hexp : ((28 : ℝ) * ε_flat + ((28 : ℝ) + 1) * γ) * (m : ℝ) =
        (28 * ε_flat + 29 * γ) * (m : ℝ) := by ring
    rwa [hexp] at h
  have hlog2K : Real.log (2 * K) / ((m : ℝ) * Real.log q) ≤ 28 * ε_flat + 29 * γ :=
    log_div_mul_log_le_of_le_rpow (by positivity) hq_gt1 hm_pos h2K_le
  have hlog13 : Real.log ((2 : ℝ) ^ 13 * D ^ 2) / ((m : ℝ) * Real.log q) ≤ 2 * ε_flat + 3 * γ := by
    refine log_div_mul_log_le_of_le_rpow (by positivity) hq_gt1 hm_pos ?_
    have h := h2pow_mul_Dpow 13 2 (by norm_num)
    push_cast at h
    have hexp : ((2 : ℝ) * ε_flat + ((2 : ℝ) + 1) * γ) * (m : ℝ) =
        (2 * ε_flat + 3 * γ) * (m : ℝ) := by ring
    rwa [hexp] at h
  have hε_H : ε_F' + C * (p : ℝ) ^ 3 * Real.log (2 * K) /
      ((f : ℝ) * (m : ℝ) * Real.log (p : ℝ)) ≤ κ_ν * η / 16 := by
    have hden_eq : (f : ℝ) * (m : ℝ) * Real.log (p : ℝ) = (m : ℝ) * Real.log q := by
      rw [hlogq_eq]; ring
    rw [hden_eq, mul_div_assoc]
    have hε_kn : ε ≤ κ_ν * η / 10 ^ 4 := by
      have h1 : ε₀ ≤ c₀ * (κ_ν * η / (p : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have h2 : κ_ν * η / (p : ℝ) ^ 3 ≤ κ_ν * η :=
        div_le_self (by positivity) (by linarith only [hp3_ge8])
      have h3 : c₀ * (κ_ν * η / (p : ℝ) ^ 3) ≤ (1 / 10 ^ 4) * (κ_ν * η) :=
        mul_le_mul hc0_le h2 (by positivity) (by positivity)
      linarith only [hε_le, h1, h3]
    have hflat_kn : (2 + 28 * C * (p : ℝ) ^ 3) * ε_flat ≤ (30 / 10 ^ 7) * (κ_ν * η) := by
      have h1 : ε_flat ≤ c₁ * κ_ν * η / (p : ℝ) ^ 3 := by
        have hnum : c₁ * κ_ν * κ_σ * η ^ 2 ≤ c₁ * κ_ν * η := by
          have hκη : κ_σ * η ≤ 1 := by nlinarith only [hκσ_pos, hκσ_lt1, hη_pos, hη_lt1]
          calc
            c₁ * κ_ν * κ_σ * η ^ 2 = (c₁ * κ_ν * η) * (κ_σ * η) := by ring
            _ ≤ (c₁ * κ_ν * η) * 1 := mul_le_mul_of_nonneg_left hκη (by positivity)
            _ = c₁ * κ_ν * η := mul_one _
        have hf2 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := by nlinarith only [hf_ge1]
        have hden : (p : ℝ) ^ 3 ≤ (f : ℝ) ^ 2 * (p : ℝ) ^ 3 := by
          simpa using mul_le_mul_of_nonneg_right hf2 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3)
        calc
          ε_flat ≤ c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3) := hεflat_1
          _ ≤ c₁ * κ_ν * η / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ c₁ * κ_ν * η / (p : ℝ) ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h2 : 2 + 28 * C * (p : ℝ) ^ 3 ≤ 30 * (C + 1) * (p : ℝ) ^ 3 := by
        nlinarith only [hC_pos, hp3_ge8]
      have h3 : 30 * (C + 1) * (p : ℝ) ^ 3 * (c₁ * κ_ν * η / (p : ℝ) ^ 3) =
          (30 / 10 ^ 7) * (κ_ν * η) := by
        dsimp only [c₁]; field_simp [hp_pos.ne', (by positivity : (C + 1) ≠ 0)]
      calc
        (2 + 28 * C * (p : ℝ) ^ 3) * ε_flat
            ≤ 30 * (C + 1) * (p : ℝ) ^ 3 * (c₁ * κ_ν * η / (p : ℝ) ^ 3) :=
              mul_le_mul h2 h1 hεflat_pos.le (by positivity)
        _ = (30 / 10 ^ 7) * (κ_ν * η) := h3
    have hγ_term : (3 + 29 * C * (p : ℝ) ^ 3) * γ ≤ (32 / 10 ^ 4) * (κ_ν * η) := by
      have h1 : 3 + 29 * C * (p : ℝ) ^ 3 ≤ 32 * (C + 1) * (p : ℝ) ^ 3 := by
        nlinarith only [hC_pos, hp3_ge8]
      have h2 : 32 * (C + 1) * (p : ℝ) ^ 3 * (κ_ν * η / (10 ^ 4 * (C + 1) * (p : ℝ) ^ 3)) =
          (32 / 10 ^ 4) * (κ_ν * η) := by
        field_simp [hp_pos.ne', (by positivity : (C + 1) ≠ 0)]
      calc
        (3 + 29 * C * (p : ℝ) ^ 3) * γ
            ≤ 32 * (C + 1) * (p : ℝ) ^ 3 * (κ_ν * η / (10 ^ 4 * (C + 1) * (p : ℝ) ^ 3)) :=
              mul_le_mul h1 hγ_kn hγ_pos.le (by positivity)
        _ = (32 / 10 ^ 4) * (κ_ν * η) := h2
    have hCterm : C * (p : ℝ) ^ 3 * (Real.log (2 * K) / ((m : ℝ) * Real.log q)) ≤
        C * (p : ℝ) ^ 3 * (28 * ε_flat + 29 * γ) :=
      mul_le_mul_of_nonneg_left hlog2K (by positivity)
    have hrearr :
        2 * ε_flat + 3 * γ + C * (p : ℝ) ^ 3 * (28 * ε_flat + 29 * γ) =
          (2 + 28 * C * (p : ℝ) ^ 3) * ε_flat + (3 + 29 * C * (p : ℝ) ^ 3) * γ := by ring
    have hkn_pos : 0 < κ_ν * η := mul_pos hκν_pos hη_pos
    have hdefF : ε_F' = ε + Real.log ((2 : ℝ) ^ 13 * D ^ 2) / ((m : ℝ) * Real.log q) := rfl
    linarith only [hdefF, hε_kn, hlog13, hCterm, hrearr, hflat_kn, hγ_term, hkn_pos]
  -- =========================================================================
  -- STEP 3: Invoke theorem1_5_subhalf_steps123_assembly and derive contradiction
  -- =========================================================================
  have hcontra_lb := hasm p F m hm_pos_nat A₁₀ A₂₁ K M_int L_diff
    hA₁₀_ne hA₂₁_ne hK_ge1 hM_int_ge1 hL_diff_ge1 hA₁₀_doub hA₂₁_doub
    Bstar bstar hbstar_mem hBstar_wit
    M_star κ_σ ε_B hM_pos hM_le_m1 hN_ge1 hκσ_pos hεB_ratio
    hM_mem_A₀ hgen hDens hAvoid_M
    η κ_ν ε_F' hη_pos hκν_pos.le hw_star_lt hu_field_lt hu_min_le
    hA₁₀_codim hA₁₀_frost hε_H
  set k₀' : ℕ := Nat.floor
    (Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ))
  -- Upper bound r_tot ≤ 79 * f / κ_σ
  have hr_tot_ub : (r_tot : ℝ) ≤ 79 * (f : ℝ) / κ_σ := by
    have hnat : r_tot ≤ 2 * r₀ + 2 * r₁ + f * (8 * r₀ + 1) := by
      dsimp only [r_tot, K_field]
      have h1 : (f - 1) * (8 * r₀_act + 1) ≤ f * (8 * r₀ + 1) :=
        Nat.mul_le_mul (Nat.sub_le f 1) (by omega)
      omega
    have hreal : (r_tot : ℝ) ≤ 2 * (r₀ : ℝ) + 2 * (r₁ : ℝ) + (f : ℝ) * (8 * (r₀ : ℝ) + 1) := by
      exact_mod_cast hnat
    have h1 : (1 : ℝ) ≤ 1 / κ_σ := (one_le_div hκσ_pos).mpr hκσ_lt1.le
    have hfr : (f : ℝ) * (8 * (r₀ : ℝ) + 1) ≤ (f : ℝ) * (8 * (7 / κ_σ) + 1 / κ_σ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr₀_lt, h1]) hf_pos.le
    have h22 : 22 / κ_σ ≤ 22 * (f : ℝ) / κ_σ := by
      have hmul := mul_le_mul_of_nonneg_right hf_ge1 (by positivity : (0 : ℝ) ≤ 22 / κ_σ)
      have heq : (f : ℝ) * (22 / κ_σ) = 22 * (f : ℝ) / κ_σ := by ring
      linarith only [hmul, heq]
    have h2r : 2 * (7 / κ_σ) + 2 * (4 / κ_σ) = 22 / κ_σ := by ring
    have hcomb : 22 * (f : ℝ) / κ_σ + (f : ℝ) * (8 * (7 / κ_σ) + 1 / κ_σ) =
        79 * (f : ℝ) / κ_σ := by ring
    linarith only [hreal, hr₀_lt, hr₁_lt, h2r, h22, hfr, hcomb]
  -- Upper bound k₀' ≤ 62 * (C + 1) * f * p^3 * (ε_flat + γ) * m
  have hk₀'_ub : (k₀' : ℝ) ≤ 62 * (C + 1) * (f : ℝ) * (p : ℝ) ^ 3 * (ε_flat + γ) * (m : ℝ) := by
    have hM_int_le : M_int ≤ q ^ ((6 * ε_flat + 7 * γ) * (m : ℝ)) := by
      have h := h2pow_mul_Dpow 35 6 (by norm_num)
      push_cast at h
      have hexp : ((6 : ℝ) * ε_flat + ((6 : ℝ) + 1) * γ) * (m : ℝ) =
          (6 * ε_flat + 7 * γ) * (m : ℝ) := by ring
      rwa [hexp] at h
    have hL_diff_le : L_diff ≤ q ^ ((20 * ε_flat + 21 * γ) * (m : ℝ)) := by
      have h := h2pow_mul_Dpow 111 20 (by norm_num)
      push_cast at h
      have hexp : ((20 : ℝ) * ε_flat + ((20 : ℝ) + 1) * γ) * (m : ℝ) =
          (20 * ε_flat + 21 * γ) * (m : ℝ) := by ring
      rwa [hexp] at h
    have h2K_pow_le : (2 * K) ^ (2 * C * (p : ℝ) ^ 3) ≤
        q ^ ((2 * C * (p : ℝ) ^ 3 * (28 * ε_flat + 29 * γ)) * (m : ℝ)) := by
      calc
        (2 * K) ^ (2 * C * (p : ℝ) ^ 3)
            ≤ (q ^ ((28 * ε_flat + 29 * γ) * (m : ℝ))) ^ (2 * C * (p : ℝ) ^ 3) :=
              Real.rpow_le_rpow (by positivity) h2K_le (by positivity)
        _ = q ^ ((2 * C * (p : ℝ) ^ 3 * (28 * ε_flat + 29 * γ)) * (m : ℝ)) := by
              rw [← Real.rpow_mul hq_pos.le]; congr 1; ring
    set E_k : ℝ := (56 * C * (p : ℝ) ^ 3 + 26) * ε_flat + (58 * C * (p : ℝ) ^ 3 + 28) * γ
    have hprod_le : (2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff ≤ q ^ (E_k * (m : ℝ)) := by
      calc
        (2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff
            ≤ q ^ ((2 * C * (p : ℝ) ^ 3 * (28 * ε_flat + 29 * γ)) * (m : ℝ)) *
                q ^ ((6 * ε_flat + 7 * γ) * (m : ℝ)) * q ^ ((20 * ε_flat + 21 * γ) * (m : ℝ)) := by
              gcongr
        _ = q ^ (E_k * (m : ℝ)) := by
              rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
              congr 1; dsimp only [E_k]; ring
    have hprod_ge1 : 1 ≤ (2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff := by
      have h1 : 1 ≤ (2 * K) ^ (2 * C * (p : ℝ) ^ 3) :=
        Real.one_le_rpow (by linarith only [hK_ge1]) (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hM_int_ge1) hL_diff_ge1
    have hfloor_le : (k₀' : ℝ) ≤
        Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hprod_ge1) hlogp_pos.le)
    have hlog_div : Real.log ((2 * K) ^ (2 * C * (p : ℝ) ^ 3) * M_int * L_diff) / Real.log (p : ℝ) ≤
        (f : ℝ) * E_k * (m : ℝ) := by
      have h1 := Real.log_le_log (by linarith only [hprod_ge1]) hprod_le
      rw [Real.log_rpow hq_pos, hlogq_eq] at h1
      rw [div_le_iff₀ hlogp_pos]
      have hrew : (f : ℝ) * E_k * (m : ℝ) * Real.log (p : ℝ) =
          E_k * (m : ℝ) * ((f : ℝ) * Real.log (p : ℝ)) := by ring
      linarith only [h1, hrew]
    have hEk_le : E_k ≤ 62 * (C + 1) * (p : ℝ) ^ 3 * (ε_flat + γ) := by
      have hdefE : E_k = (56 * C * (p : ℝ) ^ 3 + 26) * ε_flat + (58 * C * (p : ℝ) ^ 3 + 28) * γ := rfl
      have h1 : 56 * C * (p : ℝ) ^ 3 + 26 ≤ 62 * (C + 1) * (p : ℝ) ^ 3 := by
        nlinarith only [hC_pos, hp3_ge8]
      have h2 : 58 * C * (p : ℝ) ^ 3 + 28 ≤ 62 * (C + 1) * (p : ℝ) ^ 3 := by
        nlinarith only [hC_pos, hp3_ge8]
      have h3 := mul_le_mul_of_nonneg_right h1 hεflat_pos.le
      have h4 := mul_le_mul_of_nonneg_right h2 hγ_pos.le
      linarith only [hdefE, h3, h4]
    calc
      (k₀' : ℝ) ≤ (f : ℝ) * E_k * (m : ℝ) := hfloor_le.trans hlog_div
      _ ≤ (f : ℝ) * (62 * (C + 1) * (p : ℝ) ^ 3 * (ε_flat + γ)) * (m : ℝ) := by gcongr
      _ = 62 * (C + 1) * (f : ℝ) * (p : ℝ) ^ 3 * (ε_flat + γ) * (m : ℝ) := by ring
  -- Combine to contradict (κ_ν * η^2 / 64) * m ≤ r_tot * (8 * k₀')
  have hrhs_ub : ((r_tot * (8 * k₀') : ℕ) : ℝ) ≤ (78368 / 10 ^ 7) * (κ_ν * η ^ 2 * (m : ℝ)) := by
    have hcast : ((r_tot * (8 * k₀') : ℕ) : ℝ) = (r_tot : ℝ) * (8 * (k₀' : ℝ)) := by
      push_cast; ring
    rw [hcast]
    have hflat_sum : ε_flat + γ ≤
        2 * (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3)) := by
      linarith only [hεflat_1, hγ_flat]
    calc
      (r_tot : ℝ) * (8 * (k₀' : ℝ))
          ≤ (79 * (f : ℝ) / κ_σ) *
              (8 * (62 * (C + 1) * (f : ℝ) * (p : ℝ) ^ 3 *
                (2 * (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))) * (m : ℝ))) := by
            have hk₀_ub2 : (k₀' : ℝ) ≤
                62 * (C + 1) * (f : ℝ) * (p : ℝ) ^ 3 *
                  (2 * (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))) * (m : ℝ) := by
              refine hk₀'_ub.trans ?_
              gcongr
            exact mul_le_mul hr_tot_ub (mul_le_mul_of_nonneg_left hk₀_ub2 (by norm_num))
              (by positivity) (by positivity)
      _ = (78368 / 10 ^ 7) * (κ_ν * η ^ 2 * (m : ℝ)) := by
            dsimp only [c₁]
            field_simp [hκσ_pos.ne', hf_pos.ne', hp_pos.ne', (by positivity : (C + 1) ≠ 0)]
            ring
  have hstrict : (78368 / 10 ^ 7) * (κ_ν * η ^ 2 * (m : ℝ)) <
      (κ_ν * η ^ 2 / 64) * (m : ℝ) := by
    have hpos : 0 < κ_ν * η ^ 2 * (m : ℝ) := by positivity
    linarith only [hpos]
  linarith only [hcontra_lb, hrhs_ub, hstrict]

end Theorem15Unconditional

/-! ## Section 3: Unconditional Corollaries 1.7(a) & 1.7(b) (Zero Tree Assumption) -/

section Corollaries17Unconditional

/-- **Corollary 1.7(a) (Unconditional Asymmetric Sub-Half Flattening — Zero Tree Assumption)**:
Whenever `κ_σ > τ ≥ 1/2` (where every proper subfield `E < F` satisfies
`[E : 𝔽_p] / [F : 𝔽_p] ≤ τ`) and `κ_ν ∈ (0, 1)` is arbitrarily small, `L²`-flattening holds
unconditionally with ZERO quotient-tree hypothesis. -/
theorem corollary1_7a_unconditional_subhalf_flattening :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ_ν κ_σ η τ : ℝ),
        0 < κ_ν → κ_ν < 1 → 0 < κ_σ → κ_σ < 1 → 0 < η → η < 1 →
        (1 / 2 : ℝ) ≤ τ → τ < κ_σ →
        (∀ E : Subfield F, E ≠ ⊤ →
          ((Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
            (Module.finrank (ZMod p) F : ℝ)) ≤ τ) →
        let f : ℕ := Module.finrank (ZMod p) F
        let r₀ : ℕ := Nat.ceil (6 / κ_σ)
        let r₁ : ℕ := Nat.ceil (3 / κ_σ)
        let δ₀ : ℝ := η / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_T : ℝ := (1 / 2) * (κ_σ - τ) * δ₀
        let ε_flat : ℝ :=
          min (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ_σ ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ_ν * η / (p : ℝ) ^ 3) (min (κ_σ ^ 2 * δ₀) ε_T))
            ((1 / 4) * (κ_σ - τ) * δ₀)
        ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ),
            (∀ x, 0 ≤ ν x) → (∑ x, ν x ≤ 1) →
            (∀ b, 0 ≤ σ b) → (∑ b, σ b ≤ 1) →
            (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν →
            (∀ (k : ℕ) (hk : k ≤ m), (η / 8) * (m : ℝ) ≤ (k : ℝ) →
              ∀ y : TruncPoly F k,
                pushProj hk ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ))) →
            (∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
              ∀ y : (TruncPoly F k)ˣ,
                pushProjUnit hk σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ))) →
            ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
              (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm⟩ := theorem1_5_subhalf_asymmetric_l2_flattening
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ_ν κ_σ η τ hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1
    hτ_half hτ_lt _hsub f r₀ r₁ δ₀ ε_T ε_flat ε₀
  have hgap_pos : 0 < κ_σ - τ := by linarith
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < f)
  have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    dsimp only [δ₀]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hεT_pos : 0 < ε_T := by dsimp only [ε_T]; positivity
  obtain ⟨m₁, hm₁⟩ :=
    hthm p F κ_ν κ_σ η ε_T hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1 hεT_pos
  let m₀ : ℕ := max (max m₁ 4) (Nat.ceil (4 / ((κ_σ - τ) * δ₀)) + 1)
  refine ⟨m₀, fun m hm ε hε_pos hε_le ν σ hν_nn hν_sum hσ_nn hσ_sum h_l2 hν_frost hσ_frost => ?_⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_gap : 4 / ((κ_σ - τ) * δ₀) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (4 / ((κ_σ - τ) * δ₀)) ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F).le
  refine hm₁ m hm_m1 ε hε_pos (hε_le.trans (min_le_left _ _)) ν σ
    hν_nn hν_sum hσ_nn hσ_sum h_l2 hν_frost hσ_frost ?_
  intro d E γ hadm B hQ
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hL₀_pos : 1 ≤ L₀ := Nat.ceil_pos.mpr (by positivity)
  have hL₀_le : L₀ ≤ m := by
    have hlt : (L₀ : ℝ) < δ₀ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδm : δ₀ * (m : ℝ) ≤ (1 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hδ₀_le hm_pos.le
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    have hlt_m : (L₀ : ℝ) < (m : ℝ) := by linarith [hlt, hδm, hm4]
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_m)
  have hcor := cor1_7a_quotientTree_mass_bound p σ hσ_nn hL₀_le κ_σ ε τ hτ_half
    (hσ_frost L₀ hL₀_le hL₀_pos) hadm γ B hQ
  refine hcor.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_)
  have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have h1_le : (1 : ℝ) ≤ (1 / 4) * (κ_σ - τ) * δ₀ * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_gap (by positivity : (0 : ℝ) ≤ (κ_σ - τ) * δ₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hε_bound : ε ≤ (1 / 4) * (κ_σ - τ) * δ₀ := hε_le.trans (min_le_right _ _)
  dsimp only [ε_T]
  nlinarith

/-- **Corollary 1.7(b) (Unconditional Regularly Branching Prime-Field Sub-Half Flattening —
Zero Tree Assumption)**:
Over a prime field `F` (`Module.finrank (ZMod p) F = 1`), if `supp : Finset (TruncPoly F m)ˣ`
contains `{b | σ b ≠ 0}` and has level-wise branching factor `≤ p ^ β` with `0 ≤ β < 2 * κ_σ`,
then `L²`-flattening holds unconditionally at arbitrarily small `κ_ν, κ_σ ∈ (0, 1)` with ZERO
quotient-tree hypothesis. -/
theorem corollary1_7b_regular_branching_subhalf_flattening :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F],
        Module.finrank (ZMod p) F = 1 →
        ∀ (κ_ν κ_σ η β : ℝ),
        0 < κ_ν → κ_ν < 1 → 0 < κ_σ → κ_σ < 1 → 0 < η → η < 1 →
        0 ≤ β → β < 2 * κ_σ →
        let f : ℕ := Module.finrank (ZMod p) F
        let r₀ : ℕ := Nat.ceil (6 / κ_σ)
        let r₁ : ℕ := Nat.ceil (3 / κ_σ)
        let δ₀ : ℝ := η / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_T : ℝ := (1 / 2) * (κ_σ - β / 2) * δ₀
        let ε_flat : ℝ :=
          min (c₁ * κ_ν * κ_σ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ_σ ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ_ν * η / (p : ℝ) ^ 3) (min (κ_σ ^ 2 * δ₀) ε_T))
            ((1 / 4) * (κ_σ - β / 2) * δ₀)
        ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (ν : TruncPoly F m → ℝ) (σ : (TruncPoly F m)ˣ → ℝ)
            (supp : Finset (TruncPoly F m)ˣ),
            (∀ x, 0 ≤ ν x) → (∑ x, ν x ≤ 1) →
            (∀ b, 0 ≤ σ b) → (∑ b, σ b ≤ 1) →
            (∀ b, σ b ≠ 0 → b ∈ supp) →
            (∀ (k : ℕ) (hk : k + 1 ≤ m) (y : TruncPoly F k),
              (((supp.image (fun b => truncMap hk b.val)).filter
                (fun z => truncMap (Nat.le_succ k) z = y)).card : ℝ) ≤ (p : ℝ) ^ β) →
            (Fintype.card F : ℝ) ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν →
            (∀ (k : ℕ) (hk : k ≤ m), (η / 8) * (m : ℝ) ≤ (k : ℝ) →
              ∀ y : TruncPoly F k,
                pushProj hk ν y ≤ (Fintype.card F : ℝ) ^ (-κ_ν * (k : ℝ) + ε * (m : ℝ))) →
            (∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
              ∀ y : (TruncPoly F k)ˣ,
                pushProjUnit hk σ y ≤ (Fintype.card F : ℝ) ^ (-κ_σ * (k : ℝ) + ε * (m : ℝ))) →
            ∑ b : (TruncPoly F m)ˣ, σ b * l2NormSq (addConv ν (unitMulPush b ν)) ≤
              (Fintype.card F : ℝ) ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm⟩ := theorem1_5_subhalf_asymmetric_l2_flattening
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ hf1 κ_ν κ_σ η β hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1
    hβ_nn hβ_lt f r₀ r₁ δ₀ ε_T ε_flat ε₀
  have hgap_pos : 0 < κ_σ - β / 2 := by linarith
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < f)
  have hr0_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    dsimp only [δ₀]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hεT_pos : 0 < ε_T := by dsimp only [ε_T]; positivity
  have hcardF_eq_p : Fintype.card F = p := by
    rw [card_field_eq_pow_finrank p, hf1, pow_one]
  have hcardF_real : (Fintype.card F : ℝ) = (p : ℝ) := by exact_mod_cast hcardF_eq_p
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  -- Over a prime field (`f = 1`), every subfield equals `⊤`
  have hsubfield_top : ∀ E : Subfield F, E = ⊤ := by
    intro E
    by_contra hne
    have h2 : 2 ≤ Module.finrank E F := (subfield_ne_top_iff_two_le_finrank E).mp hne
    have htower := finrank_subfield_mul_finrank_eq p E
    rw [hf1] at htower
    have he_pos : 1 ≤ Module.finrank (ZMod p) (subfieldSubalgebra p E) := Module.finrank_pos
    have : 2 ≤ Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F := by
      calc
        2 = 1 * 2 := by norm_num
        _ ≤ Module.finrank (ZMod p) (subfieldSubalgebra p E) * Module.finrank E F :=
            Nat.mul_le_mul he_pos h2
    omega
  obtain ⟨m₁, hm₁⟩ :=
    hthm p F κ_ν κ_σ η ε_T hκν_pos hκν_lt1 hκσ_pos hκσ_lt1 hη_pos hη_lt1 hεT_pos
  let m₀ : ℕ := max (max m₁ 4) (Nat.ceil (4 * β / ((κ_σ - β / 2) * δ₀)) + 1)
  refine ⟨m₀, fun m hm ε hε_pos hε_le ν σ supp hν_nn hν_sum hσ_nn hσ_sum hsupp hbranch
    h_l2 hν_frost hσ_frost => ?_⟩
  have hm_m1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_gap : 4 * β / ((κ_σ - β / 2) * δ₀) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (4 * β / ((κ_σ - β / 2) * δ₀)) ≤ m :=
      le_trans (by omega) (le_trans (le_max_right _ _) hm)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine hm₁ m hm_m1 ε hε_pos (hε_le.trans (min_le_left _ _)) ν σ
    hν_nn hν_sum hσ_nn hσ_sum h_l2 hν_frost hσ_frost ?_
  intro d E γ hadm B hQ
  have hE_top : E = ⊤ := hsubfield_top E
  have hd2 : 2 ≤ d := by
    rcases hadm with hd | ⟨_, hne⟩
    · exact hd
    · exact absurd hE_top hne
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hL₀_pos : 1 ≤ L₀ := Nat.ceil_pos.mpr (by positivity)
  have hL₀_le : L₀ ≤ m := by
    have hlt : (L₀ : ℝ) < δ₀ * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hδm : δ₀ * (m : ℝ) ≤ (1 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hδ₀_le hm_pos.le
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    have hlt_m : (L₀ : ℝ) < (m : ℝ) := by linarith [hlt, hδm, hm4]
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_m)
  -- Restrict B to B ∩ supp without changing ∑ σ or quotient-tree property
  have hsum_eq : ∑ b ∈ B, σ b = ∑ b ∈ B ∩ supp, σ b := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_
    by_contra hne0
    exact hnot (Finset.mem_inter.mpr ⟨hb, hsupp b hne0⟩)
  have hQ_inter : isQuotientTwistedTree d ⊤ 1 L₀ (B ∩ supp) := by
    have hQ_sub : isQuotientTwistedTree d E γ L₀ (B ∩ supp) := by
      refine isTwistedValuationTree_mono ?_ hQ
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨b₁, b₂⟩, h12, rfl⟩
      rcases Finset.mem_product.mp h12 with ⟨hb₁, hb₂⟩
      exact Finset.mem_image.mpr ⟨(b₁, b₂),
        Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hb₁).1, (Finset.mem_inter.mp hb₂).1⟩, rfl⟩
    intro x hx y hy v hv hzero hne
    exact ⟨(hQ_sub x hx y hy v hv hzero hne).1, Subfield.mem_top _⟩
  have hσ_L_p : ∀ y : (TruncPoly F L₀)ˣ,
      pushProjUnit hL₀_le σ y ≤ (p : ℝ) ^ (-κ_σ * (L₀ : ℝ) + ε * (m : ℝ)) := by
    intro y
    simpa [hcardF_real] using hσ_frost L₀ hL₀_le hL₀_pos y
  have hbranch_L₀ : ∀ (k : ℕ) (hk : k < L₀) (y : TruncPoly F k),
      (((supp.image (fun b => truncMap (by omega : k + 1 ≤ m) b.val)).filter
        (fun z => truncMap (Nat.le_succ k) z = y)).card : ℝ) ≤ (p : ℝ) ^ β :=
    fun k hk y => hbranch k (by omega) y
  have hcor := (cor1_7b_regularBranching_quotientTree_mass_bound p hf1 σ hσ_nn hL₀_le κ_σ ε β
    hβ_nn hσ_L_p supp hbranch_L₀ hd2 (B ∩ supp) Finset.inter_subset_right hQ_inter).2
  rw [hsum_eq, hcardF_real]
  refine hcor.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_)
  have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hβ_le : β ≤ (1 / 4) * (κ_σ - β / 2) * δ₀ * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_gap (by positivity : (0 : ℝ) ≤ (κ_σ - β / 2) * δ₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hε_bound : ε ≤ (1 / 4) * (κ_σ - β / 2) * δ₀ := hε_le.trans (min_le_right _ _)
  dsimp only [ε_T]
  nlinarith

end Corollaries17Unconditional

/-! ## Section 4: `asymStep` Convexity, Unit-Shift Invariance & Unconditional Theorem 1.8 -/

section Theorem18Unconditional

/-- Exact equivalence between membership of `x - z` in `truncPolyIdeal F m k` and equality of
degree-`k` truncations `truncMap hk x = truncMap hk z`. -/
private lemma sub_mem_truncPolyIdeal_iff {F : Type*} [CommRing F] {m k : ℕ} (hk : k ≤ m)
    (x z : TruncPoly F m) :
    x - z ∈ truncPolyIdeal F m k ↔ truncMap hk x = truncMap hk z := by
  constructor
  · intro h
    ext i
    have hi : (x - z).coeff ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = 0 := h ⟨i.1, lt_of_lt_of_le i.2 hk⟩ i.2
    simpa [truncMap, TruncPoly.sub_coeff, sub_eq_zero] using hi
  · intro h i hi
    have heq := congrArg (fun p : TruncPoly F k => p.coeff ⟨i.1, hi⟩) h
    simpa [truncMap, TruncPoly.sub_coeff, sub_eq_zero] using heq

/-- Uniform `pushProj hk ν y ≤ M` bounds are equivalent to uniform `truncPolyIdeal F m k` coset
mass bounds. -/
private lemma pushProj_le_iff_truncPolyIdeal_coset_le
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    [DecidablePred (· ∈ truncPolyIdeal F m k)]
    (ν : TruncPoly F m → ℝ) (M : ℝ) :
    (∀ y : TruncPoly F k, pushProj hk ν y ≤ M) ↔
      (∀ z : TruncPoly F m,
        ∑ x ∈ Finset.univ.filter (fun x : TruncPoly F m => x - z ∈ truncPolyIdeal F m k), ν x ≤ M) := by
  constructor
  · intro h z
    have hfilt :
        Finset.univ.filter (fun x : TruncPoly F m => x - z ∈ truncPolyIdeal F m k) =
          Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = truncMap hk z) := by
      ext x
      simp [sub_mem_truncPolyIdeal_iff hk]
    rw [hfilt]
    exact h (truncMap hk z)
  · intro h y
    let z : TruncPoly F m := ⟨fun i => if hi : i.1 < k then y.coeff ⟨i.1, hi⟩ else 0⟩
    have hz : truncMap hk z = y := by
      ext i
      simp [z, i.2]
    have hfilt :
        Finset.univ.filter (fun x : TruncPoly F m => truncMap hk x = y) =
          Finset.univ.filter (fun x : TruncPoly F m => x - z ∈ truncPolyIdeal F m k) := by
      ext x
      simp [sub_mem_truncPolyIdeal_iff hk, hz]
    unfold pushProj
    rw [hfilt]
    exact h z

/-- Zero-loss Frostman preservation of `pushProj hk` under `asymStep σ`. -/
private lemma asymStep_preserves_pushProj_bound
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    {σ : (TruncPoly F m)ˣ → ℝ} {ν : TruncPoly F m → ℝ} {M : ℝ}
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x : TruncPoly F m, ν x ≤ 1)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : (TruncPoly F m)ˣ, σ b ≤ 1)
    (hbound : ∀ y : TruncPoly F k, pushProj hk ν y ≤ M) :
    ∀ y : TruncPoly F k, pushProj hk (asymStep σ ν) y ≤ M := by
  classical
  have h1 := (pushProj_le_iff_truncPolyIdeal_coset_le hk ν M).mp hbound
  have h2 := asymStep_preserves_ideal_bound (truncPolyIdeal F m k) hν0 hν1 hσ0 hσ1 h1
  exact (pushProj_le_iff_truncPolyIdeal_coset_le hk (asymStep σ ν) M).mpr h2

/-- Left unit-shift pushforward of a measure `σ` on `Rˣ`: `(u · σ)(b) = σ(u⁻¹ b)`. -/
def unitMulShift {R : Type*} [CommRing R] (u : Rˣ) (σ : Rˣ → ℝ) : Rˣ → ℝ :=
  fun b => σ (u⁻¹ * b)

private lemma unitMulShift_nonneg {R : Type*} [CommRing R] (u : Rˣ) {σ : Rˣ → ℝ}
    (hσ0 : ∀ b, 0 ≤ σ b) (b : Rˣ) : 0 ≤ unitMulShift u σ b :=
  hσ0 (u⁻¹ * b)

private lemma unitMulShift_sum {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (u : Rˣ) (σ : Rˣ → ℝ) :
    ∑ b : Rˣ, unitMulShift u σ b = ∑ b : Rˣ, σ b :=
  Fintype.sum_equiv (Equiv.mulLeft u⁻¹) (fun b => σ (u⁻¹ * b)) σ (fun _ => rfl)

private lemma pushProjUnit_unitMulShift
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m k : ℕ} (hk : k ≤ m)
    (u : (TruncPoly F m)ˣ) (σ : (TruncPoly F m)ˣ → ℝ) (y : (TruncPoly F k)ˣ) :
    pushProjUnit hk (unitMulShift u σ) y =
      pushProjUnit hk σ (truncUnitHom hk u⁻¹ * y) := by
  unfold pushProjUnit unitMulShift
  refine Finset.sum_nbij (fun b => u⁻¹ * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [map_mul, hb]
  · intro b₁ _ b₂ _ h
    exact (Equiv.mulLeft u⁻¹).injective h
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨u * c, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, hc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · intro _ _
    rfl

private lemma sum_unitMulShift_eq_image
    {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (u : (TruncPoly F m)ˣ) (σ : (TruncPoly F m)ˣ → ℝ) (B : Finset (TruncPoly F m)ˣ) :
    ∑ b ∈ B, unitMulShift u σ b = ∑ c ∈ B.image (fun s => u⁻¹ * s), σ c := by
  unfold unitMulShift
  symm
  exact Finset.sum_image fun a _ b _ h => (Equiv.mulLeft u⁻¹).injective h

/-- The unit `-1` in any commutative ring `R`. -/
private def negOneUnit (R : Type*) [CommRing R] : Rˣ :=
  ⟨-1, -1, by ring, by ring⟩

@[simp] private lemma negOneUnit_val (R : Type*) [CommRing R] :
    (negOneUnit R : R) = -1 := rfl

@[simp] private lemma negOneUnit_inv (R : Type*) [CommRing R] :
    (negOneUnit R)⁻¹ = negOneUnit R := by
  ext; rfl

/-- Weighted Cauchy–Schwarz helper for nonnegative sub-probability weights. -/
private lemma weighted_sq_le_sum_sq_subprob {ι : Type*} [Fintype ι]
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
  have hnn : 0 ≤ ∑ i : ι, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  calc
    (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * a i)) ^ 2
        ≤ (∑ i : ι, w i) * ∑ i : ι, w i * (a i) ^ 2 := hcs
    _ ≤ 1 * ∑ i : ι, w i * (a i) ^ 2 := mul_le_mul_of_nonneg_right hw1 hnn
    _ = ∑ i : ι, w i * (a i) ^ 2 := one_mul _

/-- Convexity + unit-scaling reduction of `l2NormSq (asymStep σ ν)` to the averaged
`unitMulShift`-twisted `addConv ν (unitMulPush c ν)` energy. -/
private lemma l2NormSq_asymStep_le_avg_unitMulShift
    {R : Type*} [Fintype R] [CommRing R] [DecidableEq R]
    (σ : Rˣ → ℝ) (ν : R → ℝ)
    (hσ0 : ∀ b, 0 ≤ σ b) (hσ1 : ∑ b : Rˣ, σ b ≤ 1) :
    l2NormSq (asymStep σ ν) ≤
      ∑ b₁ : Rˣ, σ b₁ *
        ∑ c : Rˣ, unitMulShift (negOneUnit R * b₁⁻¹) σ c *
          l2NormSq (addConv ν (unitMulPush c ν)) := by
  have hneg_push (b : Rˣ) (x : R) :
      negMeasure (unitMulPush b ν) x = unitMulPush (negOneUnit R * b) ν x := by
    simp only [negMeasure, unitMulPush, mul_inv_rev, negOneUnit_inv, Units.val_mul, negOneUnit_val]
    congr 1
    ring
  have hasym_eq (x : R) :
      asymStep σ ν x =
        ∑ p : Rˣ × Rˣ,
          (σ p.1 * σ p.2) *
            addConv (unitMulPush p.1 ν) (unitMulPush (negOneUnit R * p.2) ν) x := by
    rw [Fintype.sum_prod_type]
    simp only [asymStep, addConv, negMeasure, unitMulConv, unitMulPush]
    have h1 :
        (∑ y : R,
            (∑ b₁ : Rˣ, σ b₁ * ν ((b₁⁻¹ : Rˣ).val * y)) *
              (∑ b₂ : Rˣ, σ b₂ * ν ((b₂⁻¹ : Rˣ).val * -(x - y)))) =
          ∑ y : R, ∑ b₁ : Rˣ, ∑ b₂ : Rˣ,
            (σ b₁ * σ b₂) *
              (ν ((b₁⁻¹ : Rˣ).val * y) *
                ν ((((negOneUnit R * b₂)⁻¹ : Rˣ).val) * (x - y))) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      have harg : (b₂⁻¹ : Rˣ).val * -(x - y) = ((negOneUnit R * b₂)⁻¹ : Rˣ).val * (x - y) := by
        simp only [mul_inv_rev, negOneUnit_inv, Units.val_mul, negOneUnit_val]
        ring
      rw [harg]
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
  have hw0 : ∀ p : Rˣ × Rˣ, 0 ≤ σ p.1 * σ p.2 := fun p => mul_nonneg (hσ0 p.1) (hσ0 p.2)
  have hw1 : ∑ p : Rˣ × Rˣ, σ p.1 * σ p.2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hfac : (∑ b₁ : Rˣ, ∑ b₂ : Rˣ, σ b₁ * σ b₂) = (∑ b₁ : Rˣ, σ b₁) * (∑ b₂ : Rˣ, σ b₂) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac]
    have hnn : 0 ≤ ∑ b : Rˣ, σ b := Finset.sum_nonneg fun b _ => hσ0 b
    nlinarith
  have hl2_scale (b₁ b₂ : Rˣ) :
      l2NormSq (addConv (unitMulPush b₁ ν) (unitMulPush (negOneUnit R * b₂) ν)) =
        l2NormSq (addConv ν (unitMulPush ((negOneUnit R * b₁⁻¹) * b₂) ν)) := by
    rw [← l2NormSq_unitMulPush b₁⁻¹]
    congr 1
    funext z
    simp only [unitMulPush, inv_inv, addConv]
    symm
    refine Fintype.sum_equiv b₁.mulLeft _ _ fun w => ?_
    simp only [Units.mulLeft_apply]
    have h1 : (b₁⁻¹ : Rˣ).val * (b₁.val * w) = w := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    have h2 :
        ((negOneUnit R * b₂)⁻¹ : Rˣ).val * (b₁.val * z - b₁.val * w) =
          (((negOneUnit R * b₁⁻¹) * b₂)⁻¹ : Rˣ).val * (z - w) := by
      simp only [mul_inv_rev, inv_inv, negOneUnit_inv, Units.val_mul, negOneUnit_val]
      ring
    rw [h1, h2]
  have hpt (x : R) :
      (asymStep σ ν x) ^ 2 ≤
        ∑ p : Rˣ × Rˣ,
          (σ p.1 * σ p.2) *
            (addConv (unitMulPush p.1 ν) (unitMulPush (negOneUnit R * p.2) ν) x) ^ 2 := by
    rw [hasym_eq x]
    exact weighted_sq_le_sum_sq_subprob (fun p : Rˣ × Rˣ => σ p.1 * σ p.2)
      (fun p : Rˣ × Rˣ => addConv (unitMulPush p.1 ν) (unitMulPush (negOneUnit R * p.2) ν) x)
      hw0 hw1
  calc
    l2NormSq (asymStep σ ν)
        ≤ ∑ x : R, ∑ p : Rˣ × Rˣ,
            (σ p.1 * σ p.2) *
              (addConv (unitMulPush p.1 ν) (unitMulPush (negOneUnit R * p.2) ν) x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ p : Rˣ × Rˣ, (σ p.1 * σ p.2) *
          l2NormSq (addConv (unitMulPush p.1 ν) (unitMulPush (negOneUnit R * p.2) ν)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ b₁ : Rˣ, σ b₁ * ∑ b₂ : Rˣ, σ b₂ *
          l2NormSq (addConv ν (unitMulPush ((negOneUnit R * b₁⁻¹) * b₂) ν)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [hl2_scale b₁ b₂, mul_assoc]
    _ = ∑ b₁ : Rˣ, σ b₁ * ∑ c : Rˣ, unitMulShift (negOneUnit R * b₁⁻¹) σ c *
          l2NormSq (addConv ν (unitMulPush c ν)) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft (negOneUnit R * b₁⁻¹)) _ _ fun b₂ => ?_
          change σ b₂ * l2NormSq (addConv ν (unitMulPush ((negOneUnit R * b₁⁻¹) * b₂) ν)) =
            σ ((negOneUnit R * b₁⁻¹)⁻¹ * ((negOneUnit R * b₁⁻¹) * b₂)) *
              l2NormSq (addConv ν (unitMulPush ((negOneUnit R * b₁⁻¹) * b₂) ν))
          rw [inv_mul_cancel_left]

/-- **Theorem 1.8 (Unconditional Sub-Half Multilinear Exponential Sum Power Decay)**:
For any finite field `F` of characteristic `p`, arbitrary Frostman exponent `κ₀ ∈ (0, 1)`, and
arbitrary tree-avoidance exponent `ε_T > 0`, taking `η = κ₀ / 3`, `k = ⌈(1 - κ₀ / 3) / ε_flat⌉`,
and `δ_ml = κ₀ / 2 ^ (k + 2)`, every `(k + 2)`-fold multilinear exponential sum
`multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁` (= `biMultiExpSum ... Fin.elim0`) at any unit
frequency `ξ : (TruncPoly F m)ˣ` satisfies the unconditional power-law bound
`‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤ |F| ^ (-δ_ml * m)`. -/
theorem theorem1_8_subhalf_multilinear_expSum_decay :
    ∃ (c₁ c₂ c₃ c₀ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₀ ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
        [CharP F p] [Algebra (ZMod p) F]
        (κ₀ ε_T : ℝ),
        0 < κ₀ → κ₀ < 1 → 0 < ε_T →
        let f : ℕ := Module.finrank (ZMod p) F
        let η : ℝ := κ₀ / 3
        let r₀ : ℕ := Nat.ceil (6 / κ₀)
        let r₁ : ℕ := Nat.ceil (3 / κ₀)
        let δ₀ : ℝ := η / (16 * (4 * (f : ℝ) * (r₀ : ℝ) + (r₁ : ℝ) + 2 * (f : ℝ)))
        let ε_flat : ℝ :=
          min (c₁ * κ₀ * κ₀ * η ^ 2 / ((f : ℝ) ^ 2 * (p : ℝ) ^ 3))
            (min (c₂ * κ₀ ^ 3 * η / (f : ℝ)) (c₃ * ε_T))
        let ε₀ : ℝ :=
          min (c₀ * min (κ₀ * η / (p : ℝ) ^ 3) (min (κ₀ ^ 2 * δ₀) ε_T)) (κ₀ / 6)
        let k : ℕ := Nat.ceil ((1 - κ₀ / 3) / ε_flat)
        let δ_ml : ℝ := κ₀ / (2 : ℝ) ^ (k + 2)
        ∃ m₀ : ℕ, ∀ (m : ℕ) (hm : 0 < m), m₀ ≤ m → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
          ∀ (μ₀ μ₁ : TruncPoly F m → ℝ) (σ : Fin k → (TruncPoly F m)ˣ → ℝ),
            (∀ x, 0 ≤ μ₀ x) → (∑ x, μ₀ x ≤ 1) →
            (∀ y, 0 ≤ μ₁ y) → (∑ y, μ₁ y ≤ 1) →
            (∀ j b, 0 ≤ σ j b) → (∀ j, ∑ b, σ j b ≤ 1) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₀ y ≤ (Fintype.card F : ℝ) ^ (-κ₀ * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : TruncPoly F r,
                pushProj hr μ₁ y ≤ (Fintype.card F : ℝ) ^ (-κ₀ * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (r : ℕ) (hr : r ≤ m), 1 ≤ r →
              ∀ y : (TruncPoly F r)ˣ,
                pushProjUnit hr (σ j) y ≤ (Fintype.card F : ℝ) ^ (-κ₀ * (r : ℝ) + ε * (m : ℝ))) →
            (∀ (j : Fin k) (d : ℕ) (E : Subfield F) (γ : Fˣ), isAdmissibleTreeParam d E →
              ∀ (B : Finset (TruncPoly F m)ˣ),
                isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m : ℝ))) B →
                ∑ b ∈ B, σ j b ≤ (Fintype.card F : ℝ) ^ (-ε_T * (m : ℝ))) →
            ∀ ξ : (TruncPoly F m)ˣ,
              ‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) ∧
              ‖biMultiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁ Fin.elim0‖ ≤
                (Fintype.card F : ℝ) ^ (-δ_ml * (m : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, hthm15⟩ := theorem1_5_subhalf_asymmetric_l2_flattening
  refine ⟨c₁, c₂, c₃, c₀, hc₁, hc₂, hc₃, hc₀, ?_⟩
  intro p hp F _ _ _ _ _ κ₀ ε_T hκ₀_pos hκ₀_lt1 hεT_pos f η r₀ r₁ δ₀ ε_flat ε₀ k δ_ml
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lt1 : η < 1 := by dsimp only [η]; linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hεflat_pos : 0 < ε_flat := by
    dsimp only [ε_flat]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨m₁, hm₁⟩ :=
    hthm15 p F κ₀ κ₀ η ε_T hκ₀_pos hκ₀_lt1 hκ₀_pos hκ₀_lt1 hη_pos hη_lt1 hεT_pos
  let m₀ : ℕ := max m₁ (Nat.ceil (24 / κ₀) + 1)
  refine ⟨m₀, fun m hm hm_ge ε hε_pos hε_le μ₀ μ₁ σ hμ₀_nn hμ₀_sum hμ₁_nn hμ₁_sum
    hσ_nn hσ_sum hμ₀_frost hμ₁_frost hσ_frost hσ_tree ξ => ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ge1 : (1 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F).le
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_24 : 24 / κ₀ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (24 / κ₀) ≤ m := le_trans (by omega) (le_trans (le_max_right _ _) hm_ge)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hcardR : (Fintype.card (TruncPoly F m) : ℝ) = q ^ (m : ℝ) := by
    rw [TruncPoly.card_truncPoly, Nat.cast_pow, Real.rpow_natCast]
  have hcardR_rpow : ∀ e : ℝ, (Fintype.card (TruncPoly F m) : ℝ) ^ e = q ^ (e * (m : ℝ)) := by
    intro e
    rw [hcardR, ← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  -- Invariant class P: nonnegative sub-probability measures obeying the scale-(η/8)m Frostman bound
  let P : (TruncPoly F m → ℝ) → Prop := fun ν =>
    (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x ≤ 1) ∧
      (∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
        ∀ y : TruncPoly F r, pushProj hr ν y ≤ q ^ (-κ₀ * (r : ℝ) + ε * (m : ℝ)))
  have hP₀ : P μ₀ := by
    refine ⟨hμ₀_nn, hμ₀_sum, fun r hr hr_lb y => ?_⟩
    have hr1 : 1 ≤ r := by
      have hge1 : (1 : ℝ) ≤ (η / 8) * (m : ℝ) := by
        have h1 : (24 : ℝ) ≤ κ₀ * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_24 hκ₀_pos.le
          rwa [mul_div_cancel₀ _ hκ₀_pos.ne'] at this
        dsimp only [η]
        linarith
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := le_trans hge1 hr_lb
      exact_mod_cast hr_ge1
    exact hμ₀_frost r hr hr1 y
  have hP_step : ∀ (i : Fin k) (ν : TruncPoly F m → ℝ), P ν → P (asymStep (σ i) ν) := by
    intro i ν ⟨hν0, hν1, hνf⟩
    refine ⟨asymStep_nonneg (hσ_nn i) hν0, ?_, fun r hr hr_lb =>
      asymStep_preserves_pushProj_bound hr hν0 hν1 (hσ_nn i) (hσ_sum i) (hνf r hr hr_lb)⟩
    rw [asymStep_sum]
    have hσ_nn_sum : 0 ≤ ∑ b : (TruncPoly F m)ˣ, σ i b :=
      Finset.sum_nonneg fun b _ => hσ_nn i b
    have hν_nn_sum : 0 ≤ ∑ x : TruncPoly F m, ν x :=
      Finset.sum_nonneg fun x _ => hν0 x
    have hprod_le : (∑ b : (TruncPoly F m)ˣ, σ i b) * (∑ x : TruncPoly F m, ν x) ≤ 1 := by
      calc
        (∑ b : (TruncPoly F m)ˣ, σ i b) * (∑ x : TruncPoly F m, ν x)
            ≤ 1 * 1 := mul_le_mul (hσ_sum i) hν1 hν_nn_sum zero_le_one
        _ = 1 := one_mul 1
    have hprod_nn : 0 ≤ (∑ b : (TruncPoly F m)ˣ, σ i b) * (∑ x : TruncPoly F m, ν x) :=
      mul_nonneg hσ_nn_sum hν_nn_sum
    nlinarith
  have hμ₀_l2 : l2NormSq μ₀ ≤ (Fintype.card (TruncPoly F m) : ℝ) ^ (-(0 : ℝ)) := by
    rw [neg_zero, Real.rpow_zero]
    unfold l2NormSq
    calc
      ∑ x : TruncPoly F m, (μ₀ x) ^ 2
          ≤ ∑ x : TruncPoly F m, μ₀ x := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hx0 : 0 ≤ μ₀ x := hμ₀_nn x
            have hx1 : μ₀ x ≤ 1 :=
              (Finset.single_le_sum (fun y _ => hμ₀_nn y) (Finset.mem_univ x)).trans hμ₀_sum
            nlinarith
      _ ≤ 1 := hμ₀_sum
  have hμ₁_l2 : l2NormSq μ₁ ≤ (Fintype.card (TruncPoly F m) : ℝ) ^ (-(κ₀ - ε)) := by
    rw [hcardR_rpow]
    have hpt : ∀ x : TruncPoly F m, μ₁ x ≤ q ^ (-(κ₀ - ε) * (m : ℝ)) := by
      intro x
      have hpush := hμ₁_frost m le_rfl hm x
      have heq : pushProj le_rfl μ₁ x = μ₁ x := by
        unfold pushProj
        have hfilt : Finset.univ.filter (fun y : TruncPoly F m => truncMap le_rfl y = x) = {x} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hy
            ext i
            exact congrArg (fun p : TruncPoly F m => p.coeff i) hy
          · rintro rfl
            ext i
            rfl
        rw [hfilt, Finset.sum_singleton]
      rw [heq] at hpush
      refine hpush.trans_eq ?_
      congr 1
      ring
    unfold l2NormSq
    calc
      ∑ x : TruncPoly F m, (μ₁ x) ^ 2
          = ∑ x : TruncPoly F m, μ₁ x * μ₁ x := Finset.sum_congr rfl fun x _ => sq _
      _ ≤ ∑ x : TruncPoly F m, q ^ (-(κ₀ - ε) * (m : ℝ)) * μ₁ x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hpt x) (hμ₁_nn x)
      _ = q ^ (-(κ₀ - ε) * (m : ℝ)) * ∑ x : TruncPoly F m, μ₁ x := (Finset.mul_sum _ _ _).symm
      _ ≤ q ^ (-(κ₀ - ε) * (m : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hμ₁_sum (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (-(κ₀ - ε) * (m : ℝ)) := mul_one _
  have hsteps : 1 - η ≤ (0 : ℝ) + (k : ℝ) * ε_flat := by
    have hk_ge : (1 - κ₀ / 3) / ε_flat ≤ (k : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hk_ge hεflat_pos.le
    rw [div_mul_cancel₀ _ hεflat_pos.ne'] at hmul
    dsimp only [η]
    linarith
  have hgain : ∀ (i : Fin k) (ν : TruncPoly F m → ℝ), P ν →
      l2NormSq (asymStep (σ i) ν) ≤
        max ((Fintype.card (TruncPoly F m) : ℝ) ^ (-(1 - η)))
          ((Fintype.card (TruncPoly F m) : ℝ) ^ (-ε_flat) * l2NormSq ν) := by
    intro i ν ⟨hν0, hν1, hνf⟩
    rw [hcardR_rpow, hcardR_rpow]
    by_cases hl2 : q ^ (-(1 - η) * (m : ℝ)) ≤ l2NormSq ν
    · apply le_max_of_le_right
      have hconv := l2NormSq_asymStep_le_avg_unitMulShift (σ i) ν (hσ_nn i) (hσ_sum i)
      have hinner : ∀ b₁ : (TruncPoly F m)ˣ,
          ∑ c : (TruncPoly F m)ˣ, unitMulShift (negOneUnit (TruncPoly F m) * b₁⁻¹) (σ i) c *
              l2NormSq (addConv ν (unitMulPush c ν)) ≤
            q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := by
        intro b₁
        set u : (TruncPoly F m)ˣ := negOneUnit (TruncPoly F m) * b₁⁻¹
        refine hm₁ m hm_m1 ε hε_pos (hε_le.trans (min_le_left _ _)) ν (unitMulShift u (σ i))
          hν0 hν1 (unitMulShift_nonneg u (hσ_nn i))
          (by rw [unitMulShift_sum]; exact hσ_sum i) hl2 hνf ?_ ?_
        · intro r hr hr1 y
          rw [pushProjUnit_unitMulShift]
          exact hσ_frost i r hr hr1 _
        · intro d E γ hadm B hQ
          rw [sum_unitMulShift_eq_image]
          have hQ_img : isQuotientTwistedTree d E γ (Nat.ceil (δ₀ * (m : ℝ)))
              (B.image (fun s => u⁻¹ * s)) :=
            (isQuotientTwistedTree_unit_mul_iff d E γ (Nat.ceil (δ₀ * (m : ℝ))) u⁻¹ B).mpr hQ
          exact hσ_tree i d E γ hadm _ hQ_img
      calc
        l2NormSq (asymStep (σ i) ν)
            ≤ ∑ b₁ : (TruncPoly F m)ˣ, σ i b₁ * (q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν) :=
              hconv.trans (Finset.sum_le_sum fun b₁ _ =>
                mul_le_mul_of_nonneg_left (hinner b₁) (hσ_nn i b₁))
        _ = (∑ b₁ : (TruncPoly F m)ˣ, σ i b₁) * (q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν) :=
              mul_le_mul_of_nonneg_right (hσ_sum i)
                (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (l2NormSq_nonneg ν))
        _ = q ^ (-ε_flat * (m : ℝ)) * l2NormSq ν := one_mul _
    · apply le_max_of_le_left
      exact (asymStep_l2_contraction hν0 hν1 (hσ_nn i) (hσ_sum i)).trans (le_of_not_ge hl2)
  have hdecay := multilinear_expSum_power_decay_from_gain (residueChar_nondegenerate F m hm) ξ
    P μ₀ σ μ₁ η ε_flat 0 (κ₀ - ε) hεflat_pos.le hsteps hP₀ hP_step
    hσ_nn hσ_sum hμ₁_nn hμ₁_sum hμ₀_l2 hgain hμ₁_l2
  rw [hcardR_rpow] at hdecay
  have hmain : ‖multiExpSum (residueChar F m hm) ξ.val μ₀ σ μ₁‖ ≤ q ^ (-δ_ml * (m : ℝ)) := by
    refine hdecay.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_)
    have hε_sixth : ε ≤ κ₀ / 6 := hε_le.trans (min_le_right _ _)
    have hnum : κ₀ / 2 ≤ (κ₀ - ε) - η := by dsimp only [η]; linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hdiv : κ₀ / (2 : ℝ) ^ (k + 2) ≤ ((κ₀ - ε) - η) / (2 : ℝ) ^ (k + 1) := by
      have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) h2pos.le
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hneg : -((κ₀ - ε) - η) / (2 ^ (k + 1) : ℝ) ≤ -δ_ml := by
      dsimp only [δ_ml]
      rw [neg_div]
      linarith
    exact mul_le_mul_of_nonneg_right hneg hm_nn
  refine ⟨hmain, ?_⟩
  rwa [← multiExpSum_eq_biMultiExpSum]

end Theorem18Unconditional

end CharpSumProduct

