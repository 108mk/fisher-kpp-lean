module

public import FisherKPP.Theorem12_1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constants in the query comparison
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (Lift project project_norm)
namespace FisherKPP.Physical
public section
noncomputable section

variable {n N m d k r J : ℕ} {s : Scheme} {C T R ε α₀ D a β z : ℝ}

/-! Four independently chosen iteration indices. Each trial has one
initial preparation, then one call and one adjoint per iteration. -/

@[expose] def iterations (j : Fin 4 → ℕ) : ℝ := ∑ i, (j i : ℝ)

@[expose] def attemptUses (j : Fin 4 → ℕ) : ℝ := ∑ i, (2*(j i : ℝ)+1)

/-- A uniform solver constant A includes the cost of each history call.
The bound allows every four-tuple of indices, including four maximal ones. -/
@[expose] def TrialBudget (J : ℕ) (z ε : ℝ) : Prop :=
  ∀ j : Fin 4 → ℕ, (∀ i, j i < J) →
    iterations j < 64*z ∧ attemptUses j < 128*z ∧
    ∀ qH A αL U Q₀ : ℝ, 0 ≤ qH → 0 ≤ Q₀ →
      Q₀ ≤ A * (αL * U * log (200*z/ε)) →
      qH * (attemptUses j * Q₀) ≤ 128*A * (qH*z*αL*U*log (200*z/ε))

theorem four_trial_budget (hJ : (J:ℝ) < 16*z) (ε : ℝ) : TrialBudget J z ε := by
  intro j hj
  have h (i : Fin 4) : (j i : ℝ) + 1 ≤ J := by
    exact_mod_cast (show j i + 1 ≤ J from hj i)
  have hi : iterations j ≤ 4*((J:ℝ)-1) := by
    have hh := sum_le_sum (s := (univ : Finset (Fin 4)))
      (fun i _ => (le_sub_iff_add_le.mpr (h i)))
    simpa [iterations,mul_sub] using hh
  have he : attemptUses j = 2*iterations j + 4 := by
    simp [attemptUses,iterations,sum_add_distrib,mul_sum]
  have hu : attemptUses j < 128*z := by linarith only [hi,hJ,he]
  refine ⟨by linarith only [hi,hJ],hu,?_⟩
  intro qH A αL U Q₀ hq hQ hc
  have hz : 0 ≤ 128*z := le_trans (by unfold attemptUses; positivity) hu.le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hu.le hc hQ hz) hq).trans
  exact le_of_eq (by ring)

/-- The least dyadic cutoff is the one used in Theorem 12.1. -/
@[expose] def QueryCutoff (z ε : ℝ) : Prop :=
  ∃ b : ℕ, let J := (2:ℕ)^b;
    8*z ≤ (J:ℝ) ∧ (J:ℝ) < 16*z ∧
    (∀ i : ℕ, 8*z ≤ (↑(2^i : ℕ) : ℝ) → b ≤ i) ∧ TrialBudget J z ε

theorem query_cutoff (hz : 1 ≤ z) (ε : ℝ) : QueryCutoff z ε := by
  obtain ⟨b,hl,hu,hmin⟩ := dyadic_trials hz
  exact ⟨b,hl,hu,hmin,four_trial_budget hu ε⟩

/-- Use the success witness for the actual compiled vector. In particular
the strict counts use the same J and include all four preparations. -/
theorem amplified_cutoff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w y : V} {t : Attempt w z ε} (h : Amplified t y) :
    let θ := arcsin (‖t.compiled‖/√2)
    ∃ b : ℕ, let J := (2:ℕ)^b;
      8*z ≤ (J:ℝ) ∧ (J:ℝ) < 16*z ∧
      (∀ i : ℕ, 8*z ≤ (↑(2^i : ℕ) : ℝ) → b ≤ i) ∧
      2/3 < 1-(1-meanSuccess θ J)^4 ∧ TrialBudget J z ε := by
  obtain ⟨b,⟨hl,hu,hm⟩,_,_,hp,_⟩ := h
  exact ⟨b,hl,hu,hm,hp,four_trial_budget hu ε⟩

/-- Specialization to an implementation satisfying the solver contract
from Theorem 12.1. The log there has 2 in place of 200. -/
theorem implemented_queries {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : V} {qH αL U B M W : ℝ}
    (c : Implementation w z ε (αL*U) qH M W B)
    (hq : 0 ≤ qH) (hκ : 0 ≤ αL*U) (hz : 0 < z) (he : 0 < ε)
    (h : TrialBudget J z ε) {j : Fin 4 → ℕ} (hj : ∀ i, j i < J) :
    qH * (attemptUses j * c.Q₀) ≤ 128*c.A * (qH*z*αL*U*log (200*z/ε)) := by
  apply (h j hj).2.2 qH c.A αL U c.Q₀ hq c.Qpos
  apply c.solver_steps.trans
  apply mul_le_mul_of_nonneg_left _ c.Apos.le
  apply mul_le_mul_of_nonneg_left _ hκ
  exact log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) he.le)

/-- On any of the four rows, keep the compiled vector from Realized,
its success probability and the generator charge for the same choices
of trial indices. Here αL and U are Theorem 12.1's padded budgets. -/
theorem row_query_bound [NeZero n] [NeZero N] {l : ℕ} {direct : Bool}
    {e : History (Lift ℂ n N) m l ≃L[ℝ] History (Lift ℂ n N) m l}
    {y : Lift ℂ n N} {target : Sites ℂ n} (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε)
    (h : RowResult direct s m d N R ε y target e) :
    let C := liftCost R N
    let z := Z C R
    let w := copies project (solvedState e y)
    let αL := scaleEnvelope direct s d
    let U := (m:ℝ)*clockCost (clock m) m*(512*C)
    let qH := queryFactor direct s d
    ∀ c : Implementation w z ε (αL*U) qH N (rowWork direct s m d C R ε)
        (rowGates direct s n N m d),
      let θ := arcsin (‖c.hybrid c.changes‖/√2)
      ∃ b : ℕ, let J := (2:ℕ)^b;
        8*z ≤ (J:ℝ) ∧ (J:ℝ) < 16*z ∧ 2/3 < 1-(1-meanSuccess θ J)^4 ∧
        ∀ j : Fin 4 → ℕ, (∀ i, j i < J) →
          iterations j < 64*z ∧ attemptUses j < 128*z ∧
          qH * (attemptUses j * c.Q₀) ≤ 128*c.A * (qH*z*αL*U*log (200*z/ε)) := by
  intro C z w αL U qH c θ
  obtain ⟨_,_,_,_,_,_,_,acc,realize⟩ := h
  obtain ⟨t,ht,amp,_⟩ := realize c
  obtain ⟨b,hl,hu,_,hp,hb⟩ := amplified_cutoff amp
  rw [ht] at hp
  refine ⟨b,hl,hu,hp,?_⟩
  intro j hj
  have hz : 0 < z := by
    have hC : 0 < C := zero_lt_one.trans_le (lift_bounds hr.le hr1 (NeZero.pos N)).1
    unfold z Z
    positivity
  have hκ : 0 ≤ αL*U := le_trans (by norm_num : (0:ℝ) ≤ 2) acc.1.le
  exact ⟨(hb j hj).1,(hb j hj).2.1,implemented_queries (αL := αL) (U := U) c
    (zero_le_one.trans acc.2.1) hκ hz he hb hj⟩

/-! Compare the displayed q_H α_L U_L / (m C_ω). The direct
scales and all generator multiplicities are those from Theorem 12.1.
For the preconditioned rows use the unpadded sums in the resource comparison. -/

@[expose] def uniformScale (direct : Bool) (s : Scheme) (d : ℕ) : ℝ :=
  if direct then rowScale true s d
  else match s with
    | .taylor => 6 + (2:ℝ)^((7:ℝ)/8)
    | .chebyshev => 2 + 6*(2+√2) + base*(1+2*√2) + 2

@[expose] def listedInverse (direct : Bool) (s : Scheme) (C : ℝ) : ℝ :=
  if direct then
    match s with
    | .taylor => √(1+2*C^2)
    | .chebyshev => 14*C
  else upper s C

@[expose] def listedFactor (direct : Bool) (s : Scheme) (d : ℕ) (C : ℝ) : ℝ :=
  queryFactor direct s d * uniformScale direct s d * listedInverse direct s C

/-- The listed inverse budget is m C_ω times listedInverse. Cancel the
common factor only after proving strict positivity on a valid clock. -/
theorem cancel_clock (direct : Bool) (s : Scheme) (d : ℕ) (C : ℝ) (hm : 1 ≤ m) :
    let M := (m:ℝ)*clockCost (clock m) m
    queryFactor direct s d * uniformScale direct s d * (M * listedInverse direct s C) / M =
      listedFactor direct s d C := by
  intro M
  have hp : 0 < M := mul_pos (Nat.cast_pos.mpr hm)
    (clockCost_pos _ hm (clock_weights m).1)
  rw [div_eq_iff hp.ne',listedFactor]
  ring

theorem uniform_taylor (d : ℕ) :
    uniformScale false .taylor d = 2+2+base*√2+2 ∧
    uniformScale false .taylor d ≤ scale .taylor := by
  have ht : (2:ℝ)^((7:ℝ)/8) = base*√2 := by
    rw [base,sqrt_eq_rpow,← rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hp := scale_padding.1
  norm_num [weight] at hp
  change 6+(2:ℝ)^((7:ℝ)/8) = _ ∧ 6+(2:ℝ)^((7:ℝ)/8) ≤ 8
  rw [ht]
  constructor <;> linarith

theorem uniform_integrated (d : ℕ) : uniformScale false .chebyshev d < 30 := by
  have h2 : √2 ≤ (1.42 : ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb := mul_le_mul_of_nonneg_right base_bounds.2 (show 0 ≤ 1+2*√2 by positivity)
  change 2+6*(2+√2)+base*(1+2*√2)+2 < 30
  linarith only [hb,h2]

/-- Rational enclosures sufficient for the strict decimal. All powers
are certified over the reals. The eighth powers reduce to integers. -/
private theorem eighth_powers :
    (1.29683 : ℝ) ≤ base ∧ (2:ℝ)^((7:ℝ)/8) ≤ 1.83401 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (zero_le_one.trans base_bounds.1)
    rw [base,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (3:ℝ) / 8 * (↑(8:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  · apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (7:ℝ) / 8 * (↑(8:ℕ):ℝ) = (↑(7:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num

private theorem decimal_certificate :
    (6 + (2:ℝ)^((7:ℝ)/8)) * √(23/3) < 3.926 * (2+base*exp 1) := by
  obtain ⟨hb,h7⟩ := eighth_powers
  have he : (2.71828:ℝ) ≤ exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hs : √(23/3) ≤ (2.76888:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hlo := mul_le_mul hb he (by norm_num) (zero_le_one.trans base_bounds.1)
  have hhi := mul_le_mul (add_le_add_right h7 (6:ℝ)) hs (sqrt_nonneg _) (by norm_num)
  linarith only [hlo,hhi]

theorem taylor_factors (k : ℕ) (C : ℝ) :
    listedFactor true .taylor k C =
      (k:ℝ)*(2+base*exp 1)*√(1+2*C^2) ∧
    listedFactor false .taylor k C =
      (6+(2:ℝ)^((7:ℝ)/8))*√(1+46*C^2/3) := by
  simp [listedFactor,queryFactor,uniformScale,rowScale,listedInverse,upper]

/-- The analytic bound holds for any real C and any positive degree. -/
theorem taylor_ratio (hk : 1 ≤ k) (C : ℝ) :
    let b := (6+(2:ℝ)^((7:ℝ)/8)) / ((k:ℝ)*(2+base*exp 1)) * √(23/3)
    listedFactor false .taylor k C / listedFactor true .taylor k C ≤ b ∧
    b < 3.926 / (k:ℝ) := by
  have hp : 0 < base := zero_lt_one.trans_le base_bounds.1
  have hK : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hD : 0 < (k:ℝ)*(2+base*exp 1) := by positivity
  have hS : 0 ≤ 6+(2:ℝ)^((7:ℝ)/8) := by positivity
  have h : √(1+46*C^2/3) ≤ √(23/3)*√(1+2*C^2) := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 23/3)]
    apply sqrt_le_sqrt
    linarith
  dsimp only
  rw [(taylor_factors k C).1,(taylor_factors k C).2,div_mul_eq_mul_div]
  constructor
  · apply (div_le_div_iff₀ (mul_pos hD (by positivity)) hD).mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hS) hD.le
    linarith only [hh]
  · apply (div_lt_div_iff₀ hD hK).mpr
    linarith only [mul_lt_mul_of_pos_right decimal_certificate hK]

theorem taylor_crossing (hk : 4 ≤ k) (C : ℝ) :
    listedFactor false .taylor k C < listedFactor true .taylor k C := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < k := by linarith
  have hp : 0 < base := zero_lt_one.trans_le base_bounds.1
  have hd : 0 < listedFactor true .taylor k C := by
    rw [(taylor_factors k C).1]
    positivity
  obtain ⟨h1,h2⟩ := taylor_ratio (show 1 ≤ k by omega) C
  exact (div_lt_one hd).mp ((h1.trans_lt h2).trans
    ((div_lt_one hK).mpr (by linarith only [hk'])))

theorem chebyshev_factors (r : ℕ) (C : ℝ) :
    listedFactor true .chebyshev r C = 14*C*(√(2*(r:ℝ))*((r:ℝ)^2+2+base)+2) ∧
    listedFactor false .chebyshev r C = 72*C*uniformScale false .chebyshev r := by
  simp only [listedFactor,queryFactor,one_mul,listedInverse,upper,uniformScale,rowScale,
    Bool.false_eq_true,↓reduceIte]
  constructor <;> ring

/-- Dyadicity is not needed once r ≥ 8. -/
theorem integrated_crossing (hr : 8 ≤ r) (hc : 0 < C) :
    listedFactor false .chebyshev r C < listedFactor true .chebyshev r C := by
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 4 ≤ √(2*(r:ℝ)) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hr2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hr' 2
  have hh : (67:ℝ) ≤ (r:ℝ)^2+2+base := by linarith only [hr2,base_bounds.1]
  have hlo := mul_le_mul hs hh (by norm_num) (sqrt_nonneg _)
  rw [(chebyshev_factors r C).1,(chebyshev_factors r C).2]
  have hcmp : 72*uniformScale false .chebyshev r <
      14*(√(2*(r:ℝ))*((r:ℝ)^2+2+base)+2) := by
    linarith only [hlo,uniform_integrated r]
  linarith only [mul_lt_mul_of_pos_left hcmp hc]

/-! Tie the printed comparisons to the degree choices and the
nonvanishing physical output in the exact-shift branch. -/
section PhysicalData
variable [NeZero n] {v : Sites ℝ n} {u : Curve n}

theorem accuracy_at_least_one (hv : ‖v‖ = 1) (ha : 0 < α₀)
    (hav : α₀ ≤ transform n v 0) (hR : 0 < R) (hr : R < 1)
    (he : 0 < ε) (he1 : ε ≤ 1) : 1 ≤ accuracy R ε α₀ := by
  have hab : α₀ ≤ 1 := by
    have h0 := single_le_sum (s := univ) (f := fun i => ‖transform n v i‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (0 : Fin n))
    rw [← norm_energy v,hv,Real.norm_of_nonneg (ha.le.trans hav)] at h0
    exact hav.trans (le_of_sq_le_sq h0 zero_le_one)
  have hc := (lift_bounds hR.le hr (order_pos hR hr he he1)).1
  unfold accuracy
  rw [le_div_iff₀ (mul_pos he ha),one_mul]
  exact ((mul_le_of_le_one_left ha.le he1).trans hab).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (by linarith))

theorem selected_taylor {Λ : ℝ} (hΛ : 1 ≤ Λ) (hk : eligible .taylor Λ k) :
    ((4:ℕ).factorial:ℝ) < 40*Λ ∧ 4 ≤ k := by
  have h : ((4:ℕ).factorial:ℝ) < 40*Λ := by
    norm_num [Nat.factorial]
    linarith
  refine ⟨h,?_⟩
  obtain ⟨h3,hf⟩ := hk
  by_contra h4
  have he : k+1 = 4 := by omega
  rw [he] at hf
  exact h.not_ge hf

/-- Both exact-shift histories use the same interval count within a
scheme. The least eligible degree is independent of the time horizon. -/
@[expose] def ExactMesh (s : Scheme) (d : ℕ) (hD : 0 < D) (a R ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let N := order R ε
  let A := normalization n N D a R
  IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
    ∃ hN : NeZero N, letI := hN; ∀ T, 0 < T →
      let m := ⌈T*A/budget s⌉₊
      Comparison s m d N hD a T A R ε α₀ 0 v u

theorem exact_mesh {hD : 0 < D} (h : ResourceComparison s hD a R ε α₀ v u) :
    ∃ d, ExactMesh s d hD a R ε α₀ v u := by
  obtain ⟨hN,d,hd,run⟩ := h
  exact ⟨d,hd,hN,fun T hT => (run T hT).1⟩

/-- Statements for the two pairs of printed generator factors. The
Chebyshev implication leaves the admissible degree four unrestricted. -/
@[expose] def FactorComparison (k r : ℕ) (C : ℝ) : Prop :=
  let b := (6+(2:ℝ)^((7:ℝ)/8)) / ((k:ℝ)*(2+base*exp 1)) * √(23/3)
  4 ≤ k ∧
  listedFactor false .taylor k C / listedFactor true .taylor k C ≤ b ∧
  b < 3.926 / (k:ℝ) ∧
  listedFactor false .taylor k C < listedFactor true .taylor k C ∧
  (8 ≤ r → listedFactor false .chebyshev r C < listedFactor true .chebyshev r C)

theorem factor_comparison (hk : 4 ≤ k) (r : ℕ) (hc : 0 < C) :
    FactorComparison k r C := by
  obtain ⟨h1,h2⟩ := taylor_ratio (show 1 ≤ k by omega) C
  exact ⟨hk,h1,h2,taylor_crossing hk C,fun h => integrated_crossing h hc⟩

/-- Constants in the query comparison, the resource comparison.
Theorem 12.1 supplies both exact runs and the common physical solution.
TrialBudget takes the solver cost as a hypothesis. FactorComparison
compares the manuscript's uniform upper bounds, with no claim about
an implementation attaining either of them. -/
theorem query_constants (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧
      (∀ T, 0 ≤ T → 0 < ‖embed (u T)‖) ∧
      ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 →
      ∀ ε, 0 < ε → ε ≤ 1 →
        let C := liftCost R (order R ε)
        QueryCutoff (Z C R) ε ∧ ((4:ℕ).factorial:ℝ) < 40*accuracy R ε α₀ ∧
        ∃ k r, ExactMesh .taylor k hD a R ε α₀ v u ∧
          ExactMesh .chebyshev r hD a R ε α₀ v u ∧ FactorComparison k r C := by
  intro R v
  obtain ⟨_,_,u,sol,start,_,hn,run⟩ := theorem12_1 x hx hne hD hβ hδ hr
  refine ⟨u,sol,start,hn,?_⟩
  intro α₀ ha hav ε he he1 C
  have hM := norm_pos_iff.mpr hne
  have hR : 0 < R := div_pos (mul_pos hβ hM) hδ
  have hv : ‖v‖ = 1 := by
    unfold v direction
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hM).le,inv_mul_cancel₀ hM.ne']
  have hc : 1 ≤ C := (lift_bounds hR.le hr (order_pos hR hr he he1)).1
  have hz : 1 ≤ Z C R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
      (by linarith : 1 ≤ 1+R)
  obtain ⟨ht,hc'⟩ := run α₀ ha hav ε he he1
  obtain ⟨k,tk⟩ := exact_mesh ht
  obtain ⟨r,cr⟩ := exact_mesh hc'
  obtain ⟨hf,hk⟩ := selected_taylor (k := k)
    (accuracy_at_least_one hv ha hav hR hr he he1) tk.1.1
  exact ⟨query_cutoff hz ε,hf,k,r,tk,cr,factor_comparison hk r (zero_lt_one.trans_le hc)⟩

end PhysicalData

#print axioms iterations
#print axioms attemptUses
#print axioms TrialBudget
#print axioms four_trial_budget
#print axioms QueryCutoff
#print axioms query_cutoff
#print axioms amplified_cutoff
#print axioms implemented_queries
#print axioms row_query_bound
#print axioms uniformScale
#print axioms listedInverse
#print axioms listedFactor
#print axioms cancel_clock
#print axioms uniform_taylor
#print axioms uniform_integrated
#print axioms eighth_powers
#print axioms decimal_certificate
#print axioms taylor_factors
#print axioms taylor_ratio
#print axioms taylor_crossing
#print axioms chebyshev_factors
#print axioms integrated_crossing
#print axioms accuracy_at_least_one
#print axioms selected_taylor
#print axioms ExactMesh
#print axioms exact_mesh
#print axioms FactorComparison
#print axioms factor_comparison
#print axioms query_constants

end
end
end FisherKPP.Physical
