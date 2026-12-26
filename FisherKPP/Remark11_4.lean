module

public import FisherKPP.ShiftTolerance
public import FisherKPP.Theorem11_3
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all FisherKPP.ShiftTaylor
import all FisherKPP.DirectDefect
import all FisherKPP.ChebyshevLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Remark 11.4. Choice of the shift tolerance
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.InverseBounds
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (siteScale gap_le_scale)
open scoped Topology
namespace FisherKPP.Physical
public section
noncomputable section

variable {n m r k : ℕ} {D a β δ T α ε R ζ θ : ℝ}

/-! ## The three sufficient tests, including the actual dyadic clock -/

private theorem base_sq : base^2 ≤ (841:ℝ)/500 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← pow_mul,base,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (3:ℝ)/8 * ↑(2*4:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Split off the current, possibly incomplete, shell of unit weights. -/
private theorem last_shell (k m : ℕ) (lo : 2^k ≤ m) (hi : m < 2^(k+1)) :
    let f := fun i : ℕ => (base^k / base^(Nat.log 2 (i+1)))^2
    ∑ i ∈ range m, f i = (∑ i ∈ range (2^k-1), f i) + ↑(m-(2^k-1) : ℕ) := by
  intro f
  have ht := pow_pos (by decide : 0 < (2:ℕ)) k
  let b := 2^k-1
  have hs : ∑ i ∈ range (m-b), f (b+i) = ∑ _i ∈ range (m-b), (1:ℝ) := by
    apply sum_congr rfl
    intro i hi'
    have hx := mem_range.mp hi'
    unfold f
    rw [Nat.log_eq_of_pow_le_of_lt_pow
      (show 2^k ≤ b+i+1 by unfold b at *; omega)
      (show b+i+1 < 2^(k+1) by omega),
      div_self (pow_pos (zero_lt_one.trans_le base_bounds.1) _).ne', one_pow]
  have h := sum_range_add f b (m-b)
  rw [Nat.add_sub_of_le (show b ≤ m by unfold b; omega),hs,sum_const,card_range,
    nsmul_eq_mul,mul_one] at h
  exact h

private theorem prior_shells (k : ℕ) :
    ∑ i ∈ range (2^k-1), (base^k / base^(Nat.log 2 (i+1)))^2 ≤
      (529:ℝ)/100 * ↑(2^k-1 : ℕ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht := pow_pos (by decide : 0 < (2:ℕ)) k
    have ht' := pow_pos (by decide : 0 < (2:ℕ)) (k+1)
    have eqn : 2^(k+1)-1-(2^k-1) = 2^k := by rw [pow_succ]; omega
    calc
      _ = base^2 * ∑ i ∈ range (2^(k+1)-1), (base^k/base^(Nat.log 2 (i+1)))^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_succ base k,mul_comm (base^k),mul_div_assoc,mul_pow]
      _ ≤ (841:ℝ)/500 * (529/100 * ↑(2^k-1 : ℕ) + ↑(2^k : ℕ)) := by
        apply mul_le_mul base_sq _ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        rw [last_shell k _ (by rw [pow_succ]; omega) (by omega),eqn]
        exact add_le_add ih le_rfl
      _ ≤ _ := by
        rw [Nat.cast_sub ht,Nat.cast_sub ht',Nat.cast_one,Nat.cast_pow,Nat.cast_pow,
          Nat.cast_ofNat,pow_succ (2:ℝ) k]
        linarith only [show 0 ≤ (2:ℝ)^k by positivity]

/-- Sharpen the coarse bound four used for Theorem 11.3. -/
theorem clock_23 (hm : 1 ≤ m) : clockCost (clock m) m ≤ 23/10 := by
  let k := Nat.log 2 m
  have hl : 2^k ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have hw : W (clock m) m ≤ (529:ℝ)/100 * m := by
    simp only [W,clock,inv_div]
    rw [last_shell k m hl hu,Nat.cast_sub (show 2^k-1 ≤ m by omega)]
    have hc : (↑(2^k-1 : ℕ):ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    linarith only [prior_shells k,hc]
  rw [W_clockCost _ hm,mul_comm (529/100:ℝ)] at hw
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs := (mul_le_mul_iff_right₀ hp).mp hw
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
  exact hs.trans_eq (by norm_num)

theorem clock_test (hm : 1 ≤ m) (hθ : 0 ≤ θ) (hu : θ ≤ 5/23) :
    2 * clockCost (clock m) m * θ ≤ 1 :=
  inverse_lower_test ⟨(clockCost_pos _ hm (clock_weights m).1).le,clock_23 hm⟩ ⟨hθ,hu⟩

/-- The common sufficient threshold is the Chebyshev threshold. -/
theorem joint_threshold (hm : 1 ≤ m) (hθ : 0 ≤ θ ∧ θ < 1/2) :
    (A_T θ ≤ 840/127 ∧ A_C θ ≤ 1152/35 ∧ 2 * clockCost (clock m) m * θ ≤ 1) ↔
      θ ≤ 23/179 := by
  rw [taylor_threshold hθ,chebyshev_threshold hθ]
  exact ⟨fun h => h.2.1,fun h =>
    ⟨h.trans threshold_order.2.1.le,h,clock_test hm hθ.1
      (h.trans (threshold_order.2.1.trans threshold_order.2.2).le)⟩⟩

theorem dyadic_choice (hm : 1 ≤ m) :
    (1:ℝ)/8 < 23/179 ∧ (23:ℝ)/179 < 1/4 ∧
    A_T (1/8) ≤ 840/127 ∧ A_C (1/8) ≤ 1152/35 ∧
    2 * clockCost (clock m) m * (1/8) ≤ 1 :=
  ⟨threshold_order.1,by norm_num,(joint_threshold hm (by norm_num)).mpr threshold_order.1.le⟩

/-- Reference generators on the two step scales. -/
@[expose] def stepGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Scheme) (τ : ℝ) (H : Module.End ℝ E) := -((τ / budget s) • H)

@[expose] def poissonBudget : Scheme → ℝ → ℝ
  | .taylor, t => 5 + 4*t
  | .chebyshev, t => 14/5 + 2*t

private theorem smooth_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {τ C : ℝ} {H L : Module.End ℝ E} (eqn : L = ChebyshevLocal.B τ H)
    (hc : 1 ≤ C) (hb : TaylorLocal.PowerBound (-L) C) (hl : ∀ v, ‖L v‖ ≤ ‖v‖) (i : ℕ) (v : E) :
    ∑ j ∈ range i, PoissonFour.orbitNorm hb ((L^4) ((DirectDefect.transfer L Real.pi ^ j) v)) ≤
      14/5 * PoissonFour.orbitNorm hb v := by
  subst L
  exact chebyshev_smooth hc hb hl i v

private theorem perturbed_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C τ z : ℝ} {H L X : Module.End ℝ E} {s : Scheme}
    (hl : ∀ v, ‖L v‖ ≤ ‖v‖) (hc : 1 ≤ C) (hb : TaylorLocal.PowerBound (-L) C)
    (hxL : X = L - z • 1) (hx : ∀ v, ‖X v‖ ≤ ‖v‖)
    (hL : L = stepGenerator s τ H) (i : ℕ) (htime : (i:ℝ)*|z| ≤ θ/budget s) (v : E) :
    let p := PoissonFour.orbitNorm hb
    ∑ j ∈ range i, p ((X^4) ((reference s τ H ^ j) v)) ≤ poissonBudget s θ * p v := by
  intro p
  have hq := PoissonFour.admissible (q := p) hc (TaylorLocal.norm_le_dagger hb)
    (TaylorLocal.dagger_le hb) (PoissonFour.orbit_shift hb) (PoissonFour.orbit_generator hb hl)
  have hp := orbit_perturbed hb hxL hx
  have htay (hs : s = .taylor) : L = -(τ • H) := by
    rw [hL,stepGenerator,hs,budget,div_one]
  have hcheb (hs : s = .chebyshev) : L = ChebyshevLocal.B τ H := by
    rw [hL,stepGenerator,hs,budget,ChebyshevLocal.B,neg_div,neg_smul]
  cases s with
  | taylor =>
    rw [reference,← htay rfl]
    have hy (w) : p (exactStep L w) ≤ p w := hq.propagate _ (by norm_num) w
    apply (perturbed_sum (q := p) (Y := exactStep L) (n := i) hxL hp hq.contract hy
      (taylor_smoothing hb hl hc i) v).trans
    apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
    rw [budget,div_one] at htime
    rw [poissonBudget]
    linarith only [htime]
  | chebyshev =>
    rw [reference,← hcheb rfl]
    have hy (w) : p (DirectDefect.transfer L Real.pi w) ≤ p w :=
      hq.propagate _ (sub_nonpos.mpr (Real.cos_le_one _)) w
    have hsm (w) : ∑ j ∈ range i, p ((L^4) ((DirectDefect.transfer L Real.pi ^ j) w)) ≤
        14/5 * p w := by
      exact smooth_at (hcheb rfl) hc hb hl i w
    apply (perturbed_sum (q := p) (Y := DirectDefect.transfer L Real.pi) (n := i)
      hxL hp hq.contract hy hsm v).trans
    apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
    rw [budget] at htime
    rw [poissonBudget]
    linarith only [htime]

/-- The Poisson sums on the enlarged mesh. The same orbit seminorm
works for all powers from four on, for every partial sum and every input. -/
theorem poisson_on_mesh [NeZero n] {N d : ℕ} [NeZero N] {s : Scheme} {τ Λ : ℝ}
    (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (hT : 0 < T) (hz : T*|ζ| ≤ θ)
    (mesh : Mesh s T (normalization n N D a R + θ/T) Λ m d τ) :
    let H := G n N hD a R
    let X := stepGenerator s τ (H + ζ • 1)
    ∃ p : Seminorm ℝ (LiftedGenerator.Lift ℂ n N),
      (∀ v, ‖v‖ ≤ p v ∧ p v ≤ liftCost R N * ‖v‖) ∧
      (∀ v, p (X v) ≤ p v) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v, p (DirectDefect.flow (stepGenerator s τ H) t v) ≤ p v) ∧
      X = stepGenerator s τ H - (τ/budget s * ζ) • 1 ∧
      budget s * |τ/budget s * ζ| ≤ T*|ζ| ∧
      ∀ l : ℕ, 4 ≤ l → ∀ i ≤ m, ∀ v,
        ∑ j ∈ range i, p ((X^l) ((reference s τ H ^ j) v)) ≤ poissonBudget s θ * p v := by
  intro H X
  let L := stepGenerator s τ H
  let A := normalization n N D a R + θ/T
  let z := τ / budget s * ζ
  have hθ : 0 ≤ θ := (mul_nonneg hT.le (abs_nonneg _)).trans hz
  obtain ⟨ha,ha'⟩ := normalized N hD hδ R
  have hn : normalization n N D a R ≤ A := le_add_of_nonneg_right (by positivity)
  have hA := ha.trans_le hn
  obtain ⟨hm,_,ht,hs⟩ := mesh_bounds mesh hT hA
  have hm' := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  have he : (m:ℝ)*τ = T := by rw [mesh.2.2,mul_div_cancel₀ _ hm'.ne']
  have hν : 0 < budget s := by cases s <;> norm_num [budget]
  have hstep : τ / budget s * A ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hν,one_mul]
    exact hs
  have h0 (v) := (ha' v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have h1 := shifted_bound (ζ := ζ) (α := A) ha'
    (add_le_add le_rfl ((le_div_iff₀' hT).mpr hz))
  have hl (v) : ‖L v‖ ≤ ‖v‖ := by
    unfold L stepGenerator
    rw [LinearMap.neg_apply,norm_neg]
    exact step_small (div_pos ht hν).le hstep h0 v
  have hx (v) : ‖X v‖ ≤ ‖v‖ := by
    unfold X stepGenerator
    rw [LinearMap.neg_apply,norm_neg]
    exact step_small (div_pos ht hν).le hstep h1 v
  have hxL : X = L - z • 1 := by
    unfold X L stepGenerator z
    rw [smul_add,smul_smul]
    abel
  have hc := (lift_bounds hR.le hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  have hb : TaylorLocal.PowerBound (-L) (liftCost R N) := by
    unfold L stepGenerator H
    rw [neg_neg]
    rw [G,LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le] at h0 ⊢
    exact power_on_mesh (gridSite n hD a) N hδ.le hR.le mesh hT hA h0
  let p := PoissonFour.orbitNorm hb
  have hq := PoissonFour.admissible (q := p) hc (TaylorLocal.norm_le_dagger hb)
    (TaylorLocal.dagger_le hb) (PoissonFour.orbit_shift hb) (PoissonFour.orbit_generator hb hl)
  have hp := orbit_perturbed hb hxL hx
  have hz' : budget s * |z| ≤ T * |ζ| := by
    unfold z
    rw [abs_mul,abs_of_pos (div_pos ht hν),← mul_assoc,mul_comm (budget s),div_mul_cancel₀ _ hν.ne']
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left ht.le (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans_eq he)
      (abs_nonneg _)
  refine ⟨p,fun v => ⟨hq.lower v,hq.upper v⟩,hp,hq.propagate,hxL,hz',?_⟩
  intro l h4 i hi v
  have htime : (i:ℝ)*|z| ≤ θ / budget s := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (abs_nonneg z)).trans
    rw [show z = τ / budget s * ζ from rfl,abs_mul,abs_of_pos (div_pos ht hν),
      ← mul_assoc,← mul_div_assoc,he,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hz hν.le
  apply le_trans (b := ∑ j ∈ range i, p ((X^4) ((reference s τ H ^ j) v)))
  · apply sum_le_sum
    intro j _
    rw [show X^l = X^(l-4) * X^4 by rw [← pow_add,Nat.sub_add_cancel h4],mul_apply_eq_comp]
    exact iterate hp _ _
  exact perturbed_four hl hc hb hxL hx rfl i htime v

/-! ## Tolerance-dependent defect factors -/

theorem growth_cap (hz : T*|ζ| ≤ θ) (ht : θ < 1/2) :
    growth T ζ ≤ Real.exp θ ∧ Real.exp θ ≤ 1/(1-θ) := by
  have h := Real.add_one_le_exp (-θ)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
  refine ⟨Real.exp_le_exp.mpr hz,(le_div_iff₀ (denominators_pos ht).1).mpr ?_⟩
  linarith only [h]

/-- Absorb the implicit Chebyshev error with the actual growth factor. -/
theorem collocation_cap {G : ℝ} (hp : 0 < G) (ht : θ < 1/2)
    (hg : G ≤ 1/(1-θ)) (hr : 4 ≤ r) :
    0 < 1 - 2*G/r ∧ 4*G/(1-2*G/r) ≤ 4/(1/2-θ) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith only [hr']
  have h := (le_div_iff₀ (denominators_pos ht).1).mp hg
  have h1 : 2*G/r ≤ G/2 := by
    rw [div_le_iff₀ hr0]
    linarith only [mul_le_mul_of_nonneg_left hr' hp.le]
  have h2 := (denominators_pos ht).2
  have h3 : G*(1/2-θ) ≤ 1-2*G/r := by linarith only [h,h1]
  have ha := (mul_pos hp h2).trans_le h3
  exact ⟨ha,(div_le_div_iff₀ ha h2).mpr (by linarith only [h3])⟩

/-- Majorants obtained by multiplying the local constants by the two
Poisson sums. These are valid on the whole open range θ < 1/2. -/
theorem defect_factors (hz : T*|ζ| ≤ θ) (ht : 0 ≤ θ ∧ θ < 1/2) (hr : 4 ≤ r) :
    let G := growth T ζ
    G*(5+4*θ) ≤ A_T θ ∧ 0 < 1 - 2*G/r ∧
    4*G/(1-2*G/r) * (14/5+2*θ) ≤ A_C θ := by
  intro G
  have h := growth_cap hz ht.2
  have hG : G ≤ 1/(1-θ) := h.1.trans h.2
  obtain ⟨hp,hc⟩ := collocation_cap (Real.exp_pos _) ht.2 hG hr
  have h0 := ht.1
  refine ⟨(mul_le_mul_of_nonneg_right hG (by positivity : 0 ≤ 5+4*θ)).trans_eq ?_,hp,
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 14/5+2*θ)).trans_eq ?_⟩
  · rw [div_mul_eq_mul_div,one_mul,A_T]
  · rw [div_mul_eq_mul_div,A_C]

/-- Apply the pilot transfer lemma to the exact factorial denominators
and the growth-dependent majorants, up to the common sufficient cutoff. -/
theorem propagated_factors (hz : T*|ζ| ≤ θ) (ht : 0 ≤ θ ∧ θ ≤ 23/179)
    (hk : 4 ≤ k) (hr : 4 ≤ r) :
    let G := growth T ζ
    let FT := ((k+1).factorial:ℝ)
    let FC := (2:ℝ)^r * r.factorial
    let t := G*(5+4*θ)/FT
    let c := (4*G/(1-2*G/r)*(14/5+2*θ))/FC
    t < 1 ∧ t/(1-t) ≤ 7/FT ∧ c < 1 ∧ c/(1-c) ≤ 36/FC := by
  intro G FT FC t c
  have h0 := ht.1
  have hh : 0 ≤ θ ∧ θ < 1/2 := ⟨h0,ht.2.trans_lt (by norm_num)⟩
  obtain ⟨hT,hp,hC⟩ := defect_factors hz hh hr
  have hf : 120 ≤ FT := by
    unfold FT
    exact_mod_cast (show 120 ≤ (k+1).factorial from Nat.factorial_le (by omega : 5 ≤ k+1))
  have hc : 384 ≤ FC := by
    have h1 : (2:ℝ)^4 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
    have h2 : (24:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hr
    exact (by norm_num : (384:ℝ) = 2^4*24).trans_le (mul_le_mul h1 h2 (by norm_num) (by positivity))
  have hg : 0 < G := Real.exp_pos _
  have hd : 0 < 1-2*G/r := hp
  have ha := (taylor_threshold hh).mpr (ht.2.trans threshold_order.2.1.le)
  have hb := (chebyshev_threshold hh).mpr ht.2
  rw [← taylor_cap] at ha
  rw [← chebyshev_cap] at hb
  have ht' := defect_transfer (by norm_num) hf (by norm_num : (0:ℝ) < 7)
    (D := t) (A := G*(5+4*θ)) ⟨by unfold t FT; positivity,le_rfl⟩ ⟨by positivity,hT.trans ha⟩
  have hc' := defect_transfer (by norm_num) hc (by norm_num : (0:ℝ) < 36)
    (D := c) (A := 4*G/(1-2*G/r)*(14/5+2*θ)) ⟨by unfold c FC; positivity,le_rfl⟩
    ⟨by positivity,hC.trans hb⟩
  exact ⟨ht'.1,ht'.2,hc'⟩

/-! ## Local constants before imposing the numerical choice 1/8

The bounds in ShiftTaylor and ShiftDefect specialize the exponential
estimate to 8/7. Here we retain the growth parameter, reusing the
transported derivative, residual expansion and alternating-grid lemmas.
-/

section Local
open Real FisherKPP.DirectDefect FisherKPP.ChebyshevLocal FisherKPP.TaylorLocal
open Polynomial.Chebyshev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ C F z : ℝ} {H L X : Module.End ℝ E} {q : Seminorm ℝ E}

theorem taylor_local_tolerance (h : -X = L - z • 1)
    (hf : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ q v)
    {g : ℝ} (hz : Real.exp |z| ≤ g) (v : E) (k : ℕ) :
    q (Real.exp (-z) • Q X k 0 v - flow L (-1) v) ≤
      (g / ((k+1).factorial:ℝ)) * q ((X^(k+1)) v) := by
  let w := (X^(k+1)) v
  obtain ⟨p,hp,hp'⟩ := DirectDefect.support q (Real.exp (-z) • Q X k 0 v - flow L (-1) v)
  let f := fun t => Real.exp (-z) * p (flow (-X) (t-1) (partialSum X v k t))
  let d := fun t => Real.exp (-z) * p (flow (-X) (t-1) (-((t^k / k.factorial) • w)))
  let b := (g / (k.factorial:ℝ)) * q w
  have hd (t : ℝ) : HasDerivAt f (d t) t := (weighted_deriv X v k p t).const_mul _
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : f 1 - f 0 = q (Real.exp (-z) • Q X k 0 v - flow L (-1) v) := by
    unfold f
    rw [sub_self, DirectDefect.flow_zero, partial_one, partial_zero, zero_sub, h, shifted_flow,
      smul_apply, map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
      show -z + -(-1:ℝ)*z = 0 by ring1, Real.exp_zero, one_mul, ← hp, map_sub, map_smul, smul_eq_mul]
  rw [← he]
  have hφ : Continuous (fun t : ℝ => t^k * b) := (continuous_id.pow _).mul continuous_const
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t^k * b := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) hφ.integrableOn_Icc ?_
      intro t ht
      have ht0 := ht.1.le
      have ht1 := ht.2.le
      have hs : Real.exp (-z) * Real.exp (-(t-1)*z) ≤ g := by
        rw [← Real.exp_add, show -z + -(t-1)*z = t*(-z) by ring1]
        apply le_trans _ hz
        rw [Real.exp_le_exp]
        exact (mul_le_mul_of_nonneg_left (neg_le_abs z) ht0).trans
          (mul_le_of_le_one_left (abs_nonneg _) ht1)
      unfold d
      apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp' _)) (Real.exp_pos _).le).trans
      rw [h, shifted_flow, smul_apply, map_smul_eq_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc]
      apply (mul_le_mul hs (hf _ (sub_nonpos.mpr ht1) _) (apply_nonneg _ _) ((Real.exp_pos _).le.trans hz)).trans
      rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      unfold b
      exact le_of_eq (by ring1)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (by omega : k+1 ≠ 0), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      unfold b w
      field_simp
      ring1

private theorem weighted_majorant {L : E →ₗ[ℝ] E} (h : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ Real.exp (-t*z) * q v)
    (r : ℕ) (v : E) (c : ℕ → E) (φ : ℝ → ℝ) (hc : Continuous φ)
    (hφ : ∀ x, 0 ≤ x → x ≤ π → sin x * q (slope r c x - L (profile r v c x)) ≤ φ x)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π) :
    q (profile r v c y - flow L (cos y - 1) v) ≤ gain z y * peak (-z) * ∫ x in (0:ℝ)..π, φ x := by
  obtain ⟨p,hp,hp'⟩ := DirectDefect.support q (profile r v c y - flow L (cos y - 1) v)
  let g := fun x => p (flow L (cos y - cos x) (profile r v c x))
  let d := fun x => p (flow L (cos y - cos x) ((-sin x) •
    (slope r c x - L (profile r v c x))))
  have hd (x : ℝ) : HasDerivAt g (d x) x := transported_deriv L r v c p y x
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he : g y - g 0 = q (profile r v c y - flow L (cos y - 1) v) := by
    simp only [g, sub_self, DirectDefect.flow_zero, Real.cos_zero, profile_start, ← map_sub, hp]
  rw [← he, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable _ _)]
  have hg : 0 ≤ gain z y * peak (-z) := mul_nonneg (Real.exp_pos _).le (peak_pos _).le
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  apply le_add_of_le_of_nonneg
  · refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hy hcg.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) (continuous_const.mul hc).integrableOn_Icc ?_
    intro x hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans hy')
    have ht := sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hy' hx.2.le)
    apply le_trans (le_abs_self (d x))
    apply le_trans (hp' _)
    apply le_trans (h _ ht _)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    apply mul_le_mul _ (hφ x hx.1.le (hx.2.le.trans hy')) (mul_nonneg hs (apply_nonneg _ _)) hg
    apply le_trans _ (mul_le_mul_of_nonneg_left (gain_le (-z) x) (Real.exp_pos _).le)
    rw [gain, ← Real.exp_add, show -(cos y - cos x)*z =
      (1 - cos y)*z + (1 - cos x)*(-z) by ring1]
  · apply mul_nonneg hg
    apply intervalIntegral.integral_nonneg hy'
    intro x hx
    exact (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hy.trans hx.1) hx.2)
      (apply_nonneg _ _)).trans (hφ x (hy.trans hx.1) hx.2)

private theorem weighted_variation (hr : 1 ≤ r) (hc : 1 ≤ C) (hu : ∀ v, q v ≤ C * ‖v‖)
    (h : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow (B τ H) t v) ≤ Real.exp (-t*z) * q v)
    (v : E) (c : ℕ → E)
    (hF : 0 ≤ F) (hn : Nodal r (B τ H) v c F) (θ : ℝ) :
    q (profile r v c θ - flow (B τ H) (cos θ - 1) v) ≤
      gain z θ * peak (-z) * (π*C*F + 2*q (B τ H (highest r c))) := by
  obtain ⟨a,ha⟩ := residual_expansion hr τ H v c
  have hb (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) : ‖DirectDefect.series r a (angle r l)‖ ≤ F := by
    have hp : psi r (angle r l) = 0 := by
      rw [psi, ← last_column hl (by omega : l < 2*r), neg_add_cancel]
    simpa only [ha, hp, zero_smul, sub_zero] using hn l hl hlr
  let K := q (B τ H (highest r c))
  let φ := fun x => C * (sin x * ‖DirectDefect.series r a x‖) + sin x * |psi r x| * K
  have h1 : Continuous (fun x => C * (sin x * ‖DirectDefect.series r a x‖)) :=
    continuous_const.mul (continuous_sin.mul (series_cont r a).norm)
  have h2 : Continuous (fun x => sin x * |psi r x| * K) :=
    (continuous_sin.mul (psi_cont r).abs).mul continuous_const
  have hφ (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π) :
      sin x * q (slope r c x - B τ H (profile r v c x)) ≤ φ x := by
    rw [ha]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx hx'
    refine (mul_le_mul_of_nonneg_left ((qsub _ _ _).trans
      (add_le_add (hu _) le_rfl)) hs).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    unfold φ K
    exact le_of_eq (by ring1)
  have hy := Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  have hm := weighted_majorant h r v c φ (h1.add h2) hφ (arccos (cos θ))
    (arccos_nonneg _) (arccos_le_pi _)
  rw [same_profile r v c hy, gain, hy] at hm
  refine hm.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (peak_pos _).le)
  unfold φ
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, psi_integral hr]
  have hC := le_trans zero_le_one hc
  unfold K
  linarith only [mul_le_mul_of_nonneg_left (forcing_integral hr a hF hb) hC]


private theorem weighted_recovery {L : E →ₗ[ℝ] E} (hn : 1 ≤ n) (h : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ Real.exp (-t*z) * q v)
    (v : E) (c : ℕ → E) (w : ℝ)
    (hw : ∀ j, j ≤ n → q (L (slope (n+1) c (angle (n+1) (j+1))) -
      L (L (flow L (cos (angle (n+1) (j+1))-1) v))) ≤ w) :
    (n.factorial:ℝ) * 2^n * ((↑(n+1 : ℕ) : ℝ) * q (L (highest (n+1) c)) - w) ≤
      peak z * q ((L^(n+2)) v) := by
  obtain ⟨p,hp,hp'⟩ := support q (L (highest (n+1) c))
  let x := fun j => cos (angle (n+1) (j+1))
  have hs (j : ℕ) (hj : j ≤ n) : (-1:ℝ)^j * testFn n L v c p w 0 (x j) ≤ 0 := by
    unfold x
    have hy := grid_sign (r := n+1) (j := j) (by omega)
    rw [Nat.add_sub_cancel] at hy
    rw [test_zero hn, hy, mul_sub, ← mul_assoc _ _ w, ← sq, ← pow_mul,
      mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul, sub_nonpos]
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hp' _).trans (hw j hj)
  obtain ⟨t,hl,ht,he⟩ := bracketed n (testFn n L v c p w) x
    (fun i _ => test_deriv _ _ _ _ _ _ i) (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
    (fun j hj => grid_lt (by omega)) hs
  rw [test_top hn, hp, sub_nonpos] at he
  apply he.trans
  apply (le_abs_self _).trans
  apply (hp' _).trans
  apply (h _ (sub_nonpos.mpr ht) _).trans
  rw [neg_sub]
  exact mul_le_mul_of_nonneg_right (exp_le_peak z hl ht) (apply_nonneg _ _)

private theorem peak_product (z : ℝ) : peak z * peak (-z) = Real.exp (2*|z|) := by
  rw [peak,peak,← Real.exp_add]
  congr 1
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,max_eq_left (by linarith : 0 ≤ 2*z),
      max_eq_right (by linarith : 2*(-z) ≤ 0),add_zero]
  · rw [abs_of_nonpos h,max_eq_right (by linarith : 2*z ≤ 0),
      max_eq_left (by linarith : 0 ≤ 2*(-z)),zero_add]

private theorem absorb_variable {g b w : ℝ} (hw : 0 ≤ w)
    (hg : Real.exp (2*|z|) ≤ g) (ha : 0 < 1 - 2*g/↑(n+1:ℕ))
    (hb : (n.factorial:ℝ)*2^n * ((↑(n+1:ℕ):ℝ)*b - g*(2*b)) ≤ peak z * w) :
    peak (-z)*(2*b) ≤ 4*g/(1-2*g/↑(n+1:ℕ))/(2^(n+1)*((n+1).factorial:ℝ))*w := by
  have hr : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),le_div_iff₀ ha]
  calc
    _ = 4 * peak (-z) * ((n.factorial:ℝ)*2^n * ((↑(n+1:ℕ):ℝ)*b - g*(2*b))) := by
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      field_simp
      ring1
    _ ≤ 4 * peak (-z) * (peak z * w) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (peak_pos _).le)
    _ = 4 * (peak z * peak (-z)) * w := by ring1
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((peak_product z).trans_le hg) (by norm_num)) hw

/-- For any homogeneous collocation profile the rescaled local defect
carries the full degree power and the unrounded constant 4g/(1-2g/r). -/
theorem chebyshev_local_tolerance (hr : 4 ≤ r) (hc : 1 ≤ C)
    (hu : ∀ v, q v ≤ C * ‖v‖) (hx : ∀ v, q (B τ H v) ≤ q v)
    (he : B τ H = L - z • 1) (hf : ∀ t : ℝ, t ≤ 0 → ∀ v, q (flow L t v) ≤ q v)
    {g : ℝ} (hg : Real.exp (2*|z|) ≤ g) (ha : 0 < 1 - 2*g/r)
    (v : E) (c : ℕ → E) (hn : Nodal r (B τ H) v c 0) (φ : ℝ) :
    q ((gain z φ)⁻¹ • profile r v c φ - DirectDefect.transfer L φ v) ≤
      4*g/(1-2*g/r)/(2^r*(r.factorial:ℝ)) * q ((B τ H ^ (r+1)) v) := by
  have hflow (t : ℝ) (ht : t ≤ 0) (w : E) :
      q (flow (B τ H) t w) ≤ Real.exp (-t*z) * q w := by
    rw [he,shifted_flow,smul_apply,map_smul_eq_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hf t ht w) (Real.exp_pos _).le
  cases r with
  | zero => omega
  | succ n =>
    let Y := B τ H
    let b := q (Y (highest (n+1) c))
    have hb : 0 ≤ b := apply_nonneg _ _
    have hv := weighted_variation (by omega : 1 ≤ n+1) hc hu hflow v c le_rfl hn
    simp only [mul_zero,zero_add] at hv
    have hw (j : ℕ) (hj : j ≤ n) :
        q (Y (slope (n+1) c (angle (n+1) (j+1))) -
          Y (Y (flow Y (cos (angle (n+1) (j+1))-1) v))) ≤ g*(2*b) := by
      let x := angle (n+1) (j+1)
      let u := profile (n+1) v c x
      let w := flow Y (cos x - 1) v
      have hy : slope (n+1) c x = Y u :=
        sub_eq_zero.mp (norm_le_zero_iff.mp (hn (j+1) (by omega) (by omega)))
      change q (Y (slope (n+1) c x) - Y (Y w)) ≤ _
      rw [hy,← map_sub,← map_sub]
      have hpk := (mul_le_mul_of_nonneg_right (gain_le z x) (peak_pos (-z)).le).trans
        ((peak_product z).trans_le hg)
      exact (hx _).trans ((hx _).trans ((hv x).trans (mul_le_mul_of_nonneg_right hpk
        (mul_nonneg (by norm_num) hb))))
    have hh := weighted_recovery (by omega : 1 ≤ n) hflow v c _ hw
    have hd := absorb_variable (apply_nonneg _ _) hg ha hh
    have heq : flow (B τ H) (cos φ - 1) v = gain z φ • DirectDefect.transfer L φ v := by
      rw [he,shifted_flow,neg_sub]
      rfl
    have hv' := hv φ
    rw [heq,mul_assoc] at hv'
    have hpos : 0 < gain z φ := Real.exp_pos _
    rw [← inv_smul_smul₀ hpos.ne' (DirectDefect.transfer L φ v),← smul_sub,map_smul_eq_mul,
      Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_le_iff₀ hpos]
    exact hv'.trans (mul_le_mul_of_nonneg_left hd hpos.le)

end Local

section Accumulation
open FisherKPP.DirectDefect FisherKPP.ChebyshevLocal FisherKPP.TaylorLocal
variable [NeZero n] {N : ℕ} [NeZero N] {τ Λ : ℝ}

/-- Accumulated Taylor defect on each exact orbit, without a local-error
assumption. The intermediate bound retains the actual exponential. -/
theorem taylor_accumulated (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (hT : 0 < T) (hz : T*|ζ| ≤ θ) (ht : θ < 1/2) (hk : 4 ≤ k)
    (mesh : Mesh .taylor T (normalization n N D a R + θ/T) Λ m k τ) :
    let H := G n N hD a R
    let X := stepGenerator .taylor τ (H + ζ • 1)
    let L := stepGenerator .taylor τ H
    let Y := reference .taylor τ H
    let F := ((k+1).factorial:ℝ)
    ∃ p : Seminorm ℝ (LiftedGenerator.Lift ℂ n N),
      (∀ v, ‖v‖ ≤ p v ∧ p v ≤ liftCost R N * ‖v‖) ∧
      ∀ v, (∑ j ∈ range m, p (Real.exp (-(τ*ζ)) • Q (-X) k 0 ((Y^j) v) -
        flow L (-1) ((Y^j) v))) ≤ growth T ζ * (5+4*θ)/F * p v ∧
        growth T ζ * (5+4*θ)/F ≤ A_T θ / F := by
  intro H X L Y F
  obtain ⟨p,hp,hx,hf,hxL,hz',hs⟩ := poisson_on_mesh hD hδ hR hr hT hz mesh
  have hθ := (mul_nonneg hT.le (abs_nonneg ζ)).trans hz
  rw [budget,div_one,one_mul] at hz'
  rw [budget,div_one] at hxL
  have hg : Real.exp |τ*ζ| ≤ growth T ζ := Real.exp_le_exp.mpr hz'
  have hX : -(-X) = L - (τ*ζ) • 1 := by rw [neg_neg]; exact hxL
  have hn (w) : p ((-X) w) ≤ p w := by rw [LinearMap.neg_apply,map_neg_eq_map]; exact hx w
  have h0 : 0 ≤ growth T ζ / F := by unfold growth F; positivity
  have hd (w) : p (Real.exp (-(τ*ζ)) • Q (-X) k 0 w - flow L (-1) w) ≤
      growth T ζ / F * p ((X^4) w) := by
    apply (taylor_local_tolerance hX hf hg w k).trans
    apply mul_le_mul_of_nonneg_left _ h0
    rw [show (-X)^(k+1) = (-X)^(k+1-4)*(-X)^4 by rw [← pow_add,Nat.sub_add_cancel (by omega)],
      show (-X)^4 = X^4 by rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,neg_sq]]
    exact iterate hn _ _
  refine ⟨p,hp,fun v => ⟨?_,div_le_div_of_nonneg_right
    (defect_factors hz ⟨hθ,ht⟩ (le_refl 4)).1 (by unfold F; positivity)⟩⟩
  apply (sum_le_sum (s := range m) fun j _ => hd ((Y^j) v)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs 4 le_rfl m le_rfl v) h0).trans_eq
  rw [poissonBudget,← mul_assoc,div_mul_eq_mul_div]

/-- The Chebyshev sum permits a different interior point in every
interval. The only requirement on coefficients is the homogeneous
collocation equation at the specified nodes. -/
theorem chebyshev_accumulated (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (hT : 0 < T) (hz : T*|ζ| ≤ θ) (ht : θ < 1/2) (hd : 4 ≤ r)
    (mesh : Mesh .chebyshev T (normalization n N D a R + θ/T) Λ m r τ) :
    let H := G n N hD a R
    let X := B τ (H + ζ • 1)
    let L := B τ H
    let Y := reference .chebyshev τ H
    let F := (2:ℝ)^r * r.factorial
    let g := growth T ζ
    let a₀ := 4*g/(1-2*g/r)*(14/5+2*θ)
    ∃ p : Seminorm ℝ (LiftedGenerator.Lift ℂ n N),
      (∀ v, ‖v‖ ≤ p v ∧ p v ≤ liftCost R N * ‖v‖) ∧
      ∀ v (c : ℕ → ℕ → LiftedGenerator.Lift ℂ n N) (φ : ℕ → ℝ),
        (∀ j < m, Nodal r X ((Y^j) v) (c j) 0) →
        (∑ j ∈ range m, p ((gain (τ/2*ζ) (φ j))⁻¹ • profile r ((Y^j) v) (c j) (φ j) -
          DirectDefect.transfer L (φ j) ((Y^j) v))) ≤ a₀/F * p v ∧ a₀/F ≤ A_C θ/F := by
  intro H X L Y F g a₀
  obtain ⟨p,hp,hx,hf,hxL,hz',hs⟩ := poisson_on_mesh hD hδ hR hr hT hz mesh
  have hb (M : Module.End ℝ (LiftedGenerator.Lift ℂ n N)) :
      stepGenerator .chebyshev τ M = B τ M := by rw [stepGenerator,budget,B,neg_div,neg_smul]
  simp only [hb] at hx hf hs
  simp only [hb,budget] at hxL
  rw [budget] at hz'
  have hg : Real.exp (2*|τ/2*ζ|) ≤ g := Real.exp_le_exp.mpr hz'
  have hc := (lift_bounds hR.le hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  have hθ := (mul_nonneg hT.le (abs_nonneg ζ)).trans hz
  obtain ⟨_,ha,hb'⟩ := defect_factors hz ⟨hθ,ht⟩ hd
  have hp' : 0 < 1-2*g/r := ha
  have hg' : 0 < g := Real.exp_pos _
  have h0 : 0 ≤ 4*g/(1-2*g/r)/F := by unfold F; positivity
  refine ⟨p,hp,?_⟩
  intro v c φ hn
  refine ⟨?_,div_le_div_of_nonneg_right hb' (by unfold F; positivity)⟩
  apply (sum_le_sum (s := range m) fun j hj =>
    chebyshev_local_tolerance hd hc (fun w => (hp w).2) hx hxL hf hg ha
      ((Y^j) v) (c j) (hn j (mem_range.mp hj)) (φ j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs (r+1) (by omega) m le_rfl v) h0).trans_eq
  rw [poissonBudget,← mul_assoc,div_mul_eq_mul_div]

end Accumulation

/-- Fractional precision of the normalized scalar shift. -/
@[expose] def shiftBits (T α : ℝ) : ℕ :=
  ⌈Real.log (1 + 8*T*α) / Real.log 2⌉₊

/-- Integer stored in b fractional bits when δ/α lies in [0,1). -/
@[expose] def shiftCode (b : ℕ) (δ α : ℝ) : ℕ :=
  ⌊δ / α * (2:ℝ)^b⌋₊

/-- Decode in physical units. -/
@[expose] def roundedShift (b : ℕ) (δ α : ℝ) : ℝ :=
  (shiftCode b δ α : ℝ) * (α / (2:ℝ)^b)

theorem shift_resolution (hT : 0 < T) (hα : 0 < α) :
    1 + 8*T*α ≤ (2:ℝ)^(shiftBits T α) ∧
    α / (2:ℝ)^(shiftBits T α) ≤ 1/(8*T) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := Nat.le_ceil (Real.log (1 + 8*T*α) / Real.log 2)
  have hp : 1 + 8*T*α ≤ (2:ℝ)^(shiftBits T α) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp hb
  refine ⟨hp, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  rw [one_mul,mul_comm α]
  exact (le_add_of_nonneg_left zero_le_one).trans hp

/-- The integer fits, the decoded shift is in [0,δ], and the error is
strictly less than one unit in the last place. Zero is a valid code. -/
theorem shift_rounding (hδ : 0 < δ) (hlt : δ < α) (b : ℕ) :
    shiftCode b δ α < 2^b ∧ 0 ≤ roundedShift b δ α ∧
    0 ≤ δ - roundedShift b δ α ∧ δ - roundedShift b δ α < α / (2:ℝ)^b := by
  have ha := hδ.trans hlt
  let y := δ / α * (2:ℝ)^b
  have hy : 0 ≤ y := by unfold y; positivity
  have hq : 0 < α / (2:ℝ)^b := by positivity
  have he : y * (α / (2:ℝ)^b) = δ := by unfold y; field_simp
  have hf : (shiftCode b δ α : ℝ) ≤ y := Nat.floor_le hy
  have hl : y < (2:ℝ)^b := mul_lt_of_lt_one_left (by positivity) ((div_lt_one ha).mpr hlt)
  have h1 := mul_le_mul_of_nonneg_right hf hq.le
  have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one y) hq
  rw [he] at h1
  rw [he,add_mul,one_mul] at h2
  refine ⟨by exact_mod_cast hf.trans_lt hl, mul_nonneg (Nat.cast_nonneg _) hq.le,
    sub_nonneg.mpr h1,?_⟩
  exact sub_lt_iff_lt_add'.mpr h2

theorem shift_tolerance (hδ : 0 < δ) (hlt : δ < α) (hT : 0 < T) :
    let b := shiftBits T α
    let d := roundedShift b δ α
    shiftCode b δ α < 2^b ∧ 0 ≤ d ∧ 0 ≤ δ-d ∧
      δ-d ≤ α / (2:ℝ)^b ∧ α / (2:ℝ)^b ≤ 1/(8*T) ∧
      δ-d ≤ min δ (1/(8*T)) ∧ T*|d-δ| ≤ 1/8 := by
  intro b d
  obtain ⟨hf,hd,hlo,hhi⟩ := shift_rounding hδ hlt b
  have hu := (shift_resolution hT (hδ.trans hlt)).2
  have hm : δ-d ≤ min δ (1/(8*T)) := le_min (sub_le_self _ hd) (hhi.le.trans hu)
  refine ⟨hf,hd,hlo,hhi.le,hu,hm,downward_tolerance (δ := δ) hT ?_ ?_⟩
  · rw [neg_sub]; exact hlo
  · rw [neg_sub]; exact hm

/-- A uniform scalar shift acts by a positive multiple at every time,
even after a linear projection. The normalized exact output is unchanged. -/
theorem exact_shift_direction {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Module.End ℝ E) (P : E →ₗ[ℝ] V) (x : E) (ζ T : ℝ) :
    P (DirectDefect.flow (H + ζ • 1) T x) = Real.exp (ζ*T) • P (DirectDefect.flow H T x) ∧
    direction (P (DirectDefect.flow (H + ζ • 1) T x)) =
      direction (P (DirectDefect.flow H T x)) := by
  have h := shifted_flow H (-ζ) T
  rw [neg_smul,sub_neg_eq_add,neg_mul_neg,mul_comm T] at h
  rw [h,smul_apply,map_smul,positive_scale (Real.exp_pos _)]
  exact ⟨rfl,rfl⟩

/-- With R fixed the lift order is at most a constant times log(1/ε)
as soon as the latter dominates log 8 and one. -/
private theorem order_log (hR : 0 < R) (hr : R < 1) (he : 0 < ε)
    (hl : 1 ≤ Real.log (1/ε)) (h8 : Real.log 8 ≤ Real.log (1/ε)) :
    (order R ε : ℝ) ≤ (2 / Real.log (1/R) + 1) * Real.log (1/ε) := by
  have hd := Real.log_pos ((one_lt_div hR).mpr hr)
  have h : Real.log (8/ε) = Real.log 8 + Real.log (1/ε) := by
    rw [Real.log_div (by norm_num) he.ne',Real.log_div one_ne_zero he.ne',Real.log_one]
    ring1
  have h0 := Real.log_pos (by norm_num : (1:ℝ) < 8)
  apply (Nat.ceil_lt_add_one (show 0 ≤ Real.log (8/ε) / Real.log (1/R) by
    rw [h]; exact div_nonneg (add_nonneg h0.le (zero_le_one.trans hl)) hd.le)).le.trans
  rw [h,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith only [h8]) hd.le) hl

/-- The constants in the eventual threshold may depend on the grid,
time and physical parameters. The comparison multiplier is absolute. -/
private theorem bits_affine (hR : 0 < R) (hr : R < 1) (hδ : 0 < δ)
    (hT : 0 < T) {b : ℝ} (hb : 0 < b) :
    Asymptotics.IsBigO (𝓝[>] (0:ℝ))
      (fun ε : ℝ => (shiftBits T (order R ε * b + δ) : ℝ))
      (fun ε : ℝ => Real.log (Real.log (1/ε))) := by
  let L := fun ε : ℝ => Real.log (1/ε)
  have ht : Tendsto L (𝓝[>] (0:ℝ)) atTop := by
    simpa only [L,one_div,Real.log_inv,Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht' : Tendsto (fun ε => Real.log (L ε)) (𝓝[>] (0:ℝ)) atTop :=
    Real.tendsto_log_atTop.comp ht
  let K := 2 / Real.log (1/R) + 1
  let B := 1 + 8*T*(K*b + δ)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply Asymptotics.IsBigO.of_bound (2 / Real.log 2 + 1)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (Real.log 8)),ht.eventually (eventually_ge_atTop B),
    ht'.eventually (eventually_ge_atTop 1)] with ε he hl h8 hB hlog
  have he' : 0 < ε := he
  let A := (order R ε:ℝ)*b + δ
  have ha : 0 < A := by unfold A; positivity
  have hN : (order R ε:ℝ) ≤ K * L ε := order_log hR hr he' hl h8
  have hL := zero_lt_one.trans_le hl
  have hA : A ≤ (K*b + δ) * L ε := by
    rw [add_mul,mul_right_comm K]
    exact add_le_add (mul_le_mul_of_nonneg_right hN hb.le) (le_mul_of_one_le_right hδ.le hl)
  have hsq : 1 + 8*T*A ≤ L ε ^ 2 := by
    calc
      _ ≤ B * L ε := by
        unfold B
        rw [add_mul 1,one_mul,mul_assoc (8*T)]
        exact add_le_add hl (mul_le_mul_of_nonneg_left hA (by positivity))
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hB hL.le
  have h1 : 1 ≤ 1 + 8*T*A := le_add_of_nonneg_right (by positivity)
  have hu := Real.log_le_log (zero_lt_one.trans_le h1) hsq
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  change ‖(shiftBits T A : ℝ)‖ ≤ _ * ‖Real.log (L ε)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (zero_le_one.trans hlog)]
  apply (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h1) h2.le)).le.trans
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right hu h2.le) hlog

/-- Actual shift precision of cmp:param as ε approaches zero through
positive values, with grid, physical parameters and horizon fixed. -/
theorem shiftBits_isBigO [NeZero n] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hR : 0 < R) (hr : R < 1) (hT : 0 < T) :
    Asymptotics.IsBigO (𝓝[>] (0:ℝ))
      (fun ε : ℝ => (shiftBits T (normalization n (order R ε) D a R) : ℝ))
      (fun ε : ℝ => Real.log (Real.log (1/ε))) := by
  have h := hδ.trans_le (gap_le_scale hD a)
  exact bits_affine hR hr hδ hT
    (by positivity : 0 < siteScale n D a + Real.sqrt R * gap n D a)

section Grid
variable [NeZero n] {s : Scheme} {α₀ : ℝ} {v : Sites ℝ n} {u : Curve n}

/-- Choose the least eligible degree before the time horizon. Decode the
actual integer shift and retain the original clock and inverse bounds. -/
@[expose] def Rounded (s : Scheme) (hD : 0 < D) (a R ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let K := order R ε
  let A := normalization n K D a R
  let δ := gap n D a
  ∃ hK : NeZero K, letI := hK; ∃ d, IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
    ∀ T, 0 < T →
      let m := ⌈T*A/budget s⌉₊
      let b := shiftBits T A
      let g := roundedShift b δ A
      shiftCode b δ A < 2^b ∧ 0 ≤ g ∧ 0 ≤ δ-g ∧
      δ-g ≤ A / (2:ℝ)^b ∧ A / (2:ℝ)^b ≤ 1/(8*T) ∧ T*|g-δ| ≤ 1/8 ∧
      MeshResult s m d T A (upper s (liftCost R K)) R ε α₀ (g-δ) K hD a v u

theorem rounded_of_robust (hD : 0 < D) (hδ : 0 < gap n D a)
    (h : Robust s hD a R ε α₀ v u) : Rounded s hD a R ε α₀ v u := by
  obtain ⟨hK,d,hd,run⟩ := h
  refine ⟨hK,d,hd,?_⟩
  intro T hT m b g
  have hN := Nat.pos_of_ne_zero (NeZero.ne (order R ε))
  have hs := hδ.trans_le (gap_le_scale hD a)
  have hA : gap n D a < normalization n (order R ε) D a R := by
    unfold normalization LiftedGenerator.alpha
    exact lt_add_of_pos_left _ (by positivity)
  obtain ⟨hf,hg,hl,hh,hu,hm,hz⟩ := shift_tolerance hδ hA hT
  refine ⟨hf,hg,hl,hh,hu,hz,(run T hT (g-gap n D a)).2 ?_ ?_⟩
  · rw [neg_sub]; exact hl
  · rw [neg_sub]; exact hm

/-- Remark 11.4, finite precision and asymptotic cost. The original
data determine the lift, the admissible overlap and the physical solution.
Both preconditioned methods use the computed shift on the unpadded mesh. -/
theorem remark11_4 (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    let safe := amplitude n * Real.sin (Real.pi / q n)
    (∀ T : ℝ, 0 < T → Asymptotics.IsBigO (𝓝[>] (0:ℝ))
      (fun ε : ℝ => (shiftBits T (normalization n (order R ε) D a R) : ℝ))
      (fun ε : ℝ => Real.log (Real.log (1/ε)))) ∧
    0 < safe ∧ safe ≤ transform n v 0 ∧
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧ ContDiff ℝ 1 u ∧
      (∀ t, 0 ≤ t → u t ≠ 0 ∧ 0 < ‖embed (u t)‖ ∧ ‖direction (embed (u t))‖ = 1) ∧
      ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 → ∀ ε, 0 < ε → ε ≤ 1 →
        Rounded .taylor hD a R ε α₀ v u ∧ Rounded .chebyshev hD a R ε α₀ v u := by
  obtain ⟨hR,_,hsa,hsb,u,e,hi,hc,_,hn,run⟩ := FisherKPP.Physical.theorem11_3 x hx hne hD hβ hδ hr
  refine ⟨fun _ ht => shiftBits_isBigO hD hδ hR hr ht,hsa,hsb,u,e,hi,hc,hn,?_⟩
  intro α₀ ha hav ε he he1
  obtain ⟨ht,hch⟩ := (run α₀ ha hav).2 ε he he1
  exact ⟨rounded_of_robust hD hδ ht,rounded_of_robust hD hδ hch⟩

end Grid

#print axioms base_sq
#print axioms last_shell
#print axioms prior_shells
#print axioms clock_23
#print axioms clock_test
#print axioms joint_threshold
#print axioms dyadic_choice
#print axioms stepGenerator
#print axioms poissonBudget
#print axioms smooth_at
#print axioms perturbed_four
#print axioms poisson_on_mesh
#print axioms growth_cap
#print axioms collocation_cap
#print axioms defect_factors
#print axioms propagated_factors
#print axioms taylor_local_tolerance
#print axioms weighted_majorant
#print axioms weighted_variation
#print axioms weighted_recovery
#print axioms peak_product
#print axioms absorb_variable
#print axioms chebyshev_local_tolerance
#print axioms taylor_accumulated
#print axioms chebyshev_accumulated
#print axioms shiftBits
#print axioms shiftCode
#print axioms roundedShift
#print axioms shift_resolution
#print axioms shift_rounding
#print axioms shift_tolerance
#print axioms exact_shift_direction
#print axioms order_log
#print axioms bits_affine
#print axioms shiftBits_isBigO
#print axioms Rounded
#print axioms rounded_of_robust
#print axioms remark11_4

end
end
end FisherKPP.Physical
