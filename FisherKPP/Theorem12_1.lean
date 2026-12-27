module

public import FisherKPP.Theorem11_3
import all FisherKPP.DirectDefect
import all FisherKPP.StageSystems
import all FisherKPP.TaylorLocal
import all FisherKPP.ChebyshevLocal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 12.1. Resource comparison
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

variable {n N m d : ℕ} {s : Scheme} {τ C ζ T R ε α₀ D a β α U z : ℝ}
  {v : Sites ℝ n} {u : Curve n}

/-! The randomized joint test. Coordinates are along the normalized good
and bad components. A Grover step negates the good coordinate and then
reflects in the prepared state. -/

@[expose] def reflectStep (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let h := -x.1 * sin θ + x.2 * cos θ
  (2*h*sin θ+x.1, 2*h*cos θ-x.2)

@[expose] def orbit (θ : ℝ) (j : ℕ) :=
  (reflectStep θ)^[j] (sin θ,cos θ)

theorem orbit_formula (θ : ℝ) (j : ℕ) :
    orbit θ j = (sin ((2*(j:ℝ)+1)*θ),cos ((2*(j:ℝ)+1)*θ)) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [show orbit θ (j+1) = reflectStep θ (orbit θ j) from
      Function.iterate_succ_apply' _ _ _,ih,Nat.cast_succ,
      show (2*((j:ℝ)+1)+1)*θ = (2*j+1)*θ + 2*θ by ring]
    simp only [reflectStep,sin_add,cos_add,sin_two_mul,cos_two_mul]
    apply Prod.ext
    · dsimp
      linear_combination -2*sin ((2*(j:ℝ)+1)*θ) * (sin_sq_add_cos_sq θ)
    · dsimp
      ring

@[expose] def meanSuccess (θ : ℝ) (J : ℕ) : ℝ :=
  (∑ j ∈ range J, (orbit θ j).1^2) / J

theorem success_sum (θ : ℝ) (J : ℕ) :
    4*sin (2*θ) * (∑ j ∈ range J, (orbit θ j).1^2) =
      2*J*sin (2*θ) - sin (4*J*θ) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,mul_add,ih,orbit_formula,Nat.cast_succ]
    let x := (2*(j:ℝ)+1)*θ
    have hh : sin (4*((j:ℝ)+1)*θ) - sin (4*j*θ) =
        2*sin (2*θ)*(1-2*sin x^2) := by
      rw [sin_sub_sin,show (4*((j:ℝ)+1)*θ-4*j*θ)/2 = 2*θ by ring,
        show (4*((j:ℝ)+1)*θ+4*j*θ)/2 = 2*x by unfold x; ring,cos_two_mul_eq_one_sub]
    change _ + 4*sin (2*θ) * sin x^2 = _
    linarith only [hh]

theorem dyadic_trials (hz : 1 ≤ z) :
    ∃ k : ℕ, 8*z ≤ (↑(2^k : ℕ) : ℝ) ∧ (↑(2^k : ℕ) : ℝ) < 16*z ∧
      ∀ i : ℕ, 8*z ≤ (↑(2^i : ℕ) : ℝ) → k ≤ i := by
  have h : ∃ k : ℕ, 8*z ≤ (↑(2^k : ℕ) : ℝ) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*z) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,by exact_mod_cast hk.le⟩
  classical
  refine ⟨Nat.find h,Nat.find_spec h,?_,fun i hi => Nat.find_min' h hi⟩
  cases he : Nat.find h with
  | zero => norm_num; linarith
  | succ k =>
    have hk := lt_of_not_ge (Nat.find_min h (show k < Nat.find h by omega))
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hk]

theorem four_trials {θ : ℝ} {J : ℕ} (hz : 1 ≤ z)
    (ha : 1/(8*z) ≤ sin θ) (hb : sin θ ≤ 1/√2) (hc : 0 ≤ cos θ)
    (hJ : 8*z ≤ (J:ℝ)) :
    1/4 ≤ meanSuccess θ J ∧ meanSuccess θ J ≤ 1 ∧
    2/3 < 1-(1-meanSuccess θ J)^4 := by
  have hp : 0 < z := by linarith
  have hs := (by positivity : 0 < 1/(8*z)).trans_le ha
  have hu : sin θ ^ 2 ≤ 1/2 := by
    apply (pow_le_pow_left₀ hs.le hb 2).trans
    rw [div_pow,sq_sqrt (by norm_num),one_pow]
  have h2 : 1/2 ≤ cos θ := by nlinarith only [hu,hc,sin_sq_add_cos_sq θ]
  have ht : sin θ ≤ sin (2*θ) := by
    rw [sin_two_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hs.le]
  have ht' := hs.trans_le ht
  have hj : (0:ℝ) < J := by linarith
  have h1 : 1 ≤ (J:ℝ)*sin (2*θ) := by
    have h := (div_le_iff₀ (by positivity)).mp (ha.trans ht)
    linarith only [h,mul_le_mul_of_nonneg_right hJ ht'.le]
  have hl : 1/4 ≤ meanSuccess θ J := by
    rw [meanSuccess,le_div_iff₀ hj]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [success_sum θ J,h1,sin_le_one (4*J*θ)]
  have htop : meanSuccess θ J ≤ 1 := by
    rw [meanSuccess,div_le_iff₀ hj,one_mul]
    apply le_trans (b := ∑ _j ∈ range J, (1:ℝ))
    · apply sum_le_sum
      intro j _
      rw [orbit_formula]
      exact sin_sq_le_one _
    · simp
  refine ⟨hl,htop,?_⟩
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr htop)
    (show 1-meanSuccess θ J ≤ 3/4 by linarith) 4]

section Amplification
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x y w : V}

/-- Unamplified uniform-copy component of the exact normalized history. -/
@[expose] def Readable (w y : V) (z ε : ℝ) : Prop :=
  1/(9*z^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧ ‖direction w - direction y‖ ≤ ε/2

/-- Contract on one coherent projected attempt, in a common phase.
The solver error and the error of compiling that attempt are separate. -/
structure Attempt (w : V) (z ε : ℝ) where
  flag : ℝ
  solver : V
  compiled : V
  flag_pos : 0 ≤ flag
  flag_prob : 1/2 ≤ flag^2
  flag_le : flag ≤ 1
  approximation : ‖solver - flag • w‖ ≤ ε/(100*z)
  synthesis : ‖compiled - solver‖ ≤ ε/(100*z)
  contractive : ‖compiled‖ ≤ 1

omit [InnerProductSpace ℝ V] in
private theorem joint_triangle (a b c : V) :
    ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

theorem fair_flag (h : Readable w y z ε) (hz : 1 ≤ z)
    (he : 0 < ε) (he1 : ε ≤ 1) (q : Attempt w z ε) :
    1/(8*z) ≤ ‖q.compiled‖/√2 ∧ ‖q.compiled‖/√2 ≤ 1/√2 ∧
    0 < ‖q.compiled‖ ∧ ‖direction q.compiled - direction y‖ ≤ ε := by
  have hz0 := zero_lt_one.trans_le hz
  have hf : 7/10 ≤ q.flag := by nlinarith only [q.flag_pos,q.flag_prob]
  have hw : 1/(3*z) ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [div_pow,mul_pow]
    rw [show (3:ℝ)^2 = 9 by norm_num,one_pow]
    exact h.1
  have hr : 7/(30*z) ≤ ‖q.flag • w‖ := by
    rw [norm_smul,Real.norm_of_nonneg q.flag_pos]
    apply le_trans _ (mul_le_mul hf hw (by positivity) q.flag_pos)
    exact le_of_eq (by ring)
  have hp : 0 < ‖q.flag • w‖ := (by positivity : 0 < 7/(30*z)).trans_le hr
  have hdiff := (joint_triangle q.compiled q.solver (q.flag • w)).trans
    (add_le_add q.synthesis q.approximation)
  have hlow : 1/(5*z) ≤ ‖q.compiled‖ := by
    have hh := norm_le_norm_sub_add (q.flag • w) q.compiled
    rw [norm_sub_rev] at hh
    have hb : 1/(5*z) + (ε/(100*z)+ε/(100*z)) ≤ 7/(30*z) := by
      field_simp
      linarith
    linarith only [hb,hh,hr,hdiff]
  have hs : √2 ≤ 8/5 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  refine ⟨?_,div_le_div_of_nonneg_right q.contractive (sqrt_nonneg _),
    (by positivity : 0 < 1/(5*z)).trans_le hlow,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hlow
    field_simp
    linarith
  have hrel : ‖q.compiled - q.flag • w‖ ≤ 5*ε/16 * ‖q.flag • w‖ := by
    apply hdiff.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
    field_simp
    linarith
  have hd := (direction_close hp he he1 hrel).2
  rw [positive_scale (by linarith : 0 < q.flag)] at hd
  exact (joint_triangle _ (direction w) _).trans ((add_le_add hd h.2.2).trans_eq (by ring))

/-- Each successful iteration returns the same state up to a real sign,
hence up to a complex phase when the spatial register is complex. -/
theorem signed_direction {r : ℝ} (hr : r ≠ 0) (x : V) :
    ∃ σ : ℝ, |σ| = 1 ∧ σ • direction (r • x) = direction x := by
  rcases lt_or_gt_of_ne hr with h | h
  · refine ⟨-1,by norm_num,?_⟩
    have he := positive_scale (neg_pos.mpr h) x
    rw [neg_smul] at he
    simpa [direction] using he
  · exact ⟨1,by norm_num,by rw [one_smul,positive_scale h]⟩

@[expose] def Amplified (q : Attempt w z ε) (y : V) : Prop :=
  let θ := arcsin (‖q.compiled‖/√2)
  ∃ k : ℕ, let J : ℕ := 2^k;
    (8*z ≤ (J:ℝ) ∧ (J:ℝ) < 16*z ∧
      ∀ i : ℕ, 8*z ≤ (↑(2^i : ℕ) : ℝ) → k ≤ i) ∧
    1/4 ≤ meanSuccess θ J ∧ meanSuccess θ J ≤ 1 ∧
    2/3 < 1-(1-meanSuccess θ J)^4 ∧
    (4:ℝ)*(2*J-1) ≤ 128*z ∧
    ∀ j < J, (orbit θ j).1 ≠ 0 →
      ∃ σ : ℝ, |σ| = 1 ∧
        ‖σ • direction ((orbit θ j).1 • direction q.compiled) - direction y‖ ≤ ε

theorem amplify (h : Readable w y z ε) (hz : 1 ≤ z)
    (he : 0 < ε) (he1 : ε ≤ 1) (q : Attempt w z ε) : Amplified q y := by
  obtain ⟨hl,hu,hp,hd⟩ := fair_flag h hz he he1 q
  let θ := arcsin (‖q.compiled‖/√2)
  have hs : sin θ = ‖q.compiled‖/√2 := sin_arcsin
    ((by norm_num : (-1:ℝ) ≤ 0).trans (by positivity))
    (hu.trans ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr (by norm_num))))
  obtain ⟨k,hk,ht,hm⟩ := dyadic_trials hz
  obtain ⟨h1,h2,h4⟩ := four_trials hz (hl.trans_eq hs.symm) (hs.le.trans hu)
    (cos_arcsin_nonneg _) hk
  refine ⟨k,⟨hk,ht,hm⟩,h1,h2,h4,by linarith only [ht],?_⟩
  intro j _ hj
  obtain ⟨σ,hσ,heq⟩ := signed_direction hj (direction q.compiled)
  refine ⟨σ,hσ,?_⟩
  rw [heq,show direction (direction q.compiled) = direction q.compiled from
    positive_scale (inv_pos.mpr hp) q.compiled]
  exact hd

end Amplification

/-! The four rows. The Boolean is true for the direct representation.
All four use a common conservative inverse constant. -/

variable {direct : Bool}

@[expose] def queryFactor (direct : Bool) (s : Scheme) (d : ℕ) : ℝ :=
  match direct,s with
  | true,.taylor => d
  | _,_ => 1

@[expose] def extraWork (direct : Bool) (s : Scheme) (d : ℕ) : ℝ :=
  match direct,s with
  | true,.chebyshev => (d:ℝ)^2 * √d
  | _,_ => 1

@[expose] def rowWork (direct : Bool) (s : Scheme) (m d : ℕ) (C R ε : ℝ) : ℝ :=
  work m C R ε * extraWork direct s d

@[expose] def rowGates (direct : Bool) (s : Scheme) (n N m d : ℕ) : ℝ :=
  otherGates m d (queryFactor direct s d * (N * log (2*(n:ℝ)*N)))

@[expose] def rowScale (direct : Bool) (s : Scheme) (d : ℕ) : ℝ :=
  if direct then
    match s with
    | .taylor => 2 + base * exp 1
    | .chebyshev => √(2*(d:ℝ))*((d:ℝ)^2 + 2 + base) + 2
  else scale s

/-- For a direct row this bounds the operator norm. Constructing a
block encoding with this normalization and the prescribed gate cost
remains an implementation assumption. For a preconditioned row,
StageAccess proves the compression identity at scale s. -/
@[expose] def scaleEnvelope (direct : Bool) (s : Scheme) (d : ℕ) : ℝ :=
  if direct then 180*extraWork direct s d else scale s

@[expose] def conditionBudget (direct : Bool) (s : Scheme) (m d : ℕ) (C : ℝ) : ℝ :=
  scaleEnvelope direct s d * ((m:ℝ)*clockCost (clock m) m * (512*C))

theorem derivative_factor (d : ℕ) :
    extraWork true .chebyshev d = (d:ℝ) ^ ((5:ℝ)/2) := by
  change (d:ℝ)^2 * √d = _
  rw [show (5:ℝ)/2 = (↑(2:ℕ):ℝ)+1/2 by norm_num,
    rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),
    rpow_natCast,sqrt_eq_rpow]

theorem row_scales (direct : Bool) (s : Scheme) (hd : 1 ≤ d) :
    1 ≤ queryFactor direct s d ∧ 1 ≤ extraWork direct s d ∧
    1 ≤ rowScale direct s d ∧ rowScale direct s d ≤ scale s * extraWork direct s d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs := one_le_sqrt.mpr hd'
  have ht := one_le_pow₀ (n := 2) hd'
  have h0 := base_bounds.1
  have h1 := base_bounds.2
  cases direct with
  | false =>
    cases s <;> norm_num [queryFactor,extraWork,rowScale,scale]
  | true =>
    cases s with
    | taylor =>
      have hh : exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hp := exp_pos 1
      simp only [queryFactor,extraWork,rowScale,scale]
      norm_num
      exact ⟨hd,by nlinarith,by nlinarith⟩
    | chebyshev =>
      have h2 : √(2*(d:ℝ)) ≤ 2 * √d := by
        rw [sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right
          (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg _)
      have h3 : (d:ℝ)^2+2+base ≤ 5*(d:ℝ)^2 := by linarith
      have h4 := one_le_mul_of_one_le_of_one_le ht hs
      have h5 : 0 ≤ (d:ℝ)^2+2+base := by linarith
      have h6 := mul_le_mul h2 h3 h5 (by positivity)
      exact ⟨le_rfl,h4,by
        change 1 ≤ √(2*(d:ℝ))*((d:ℝ)^2+2+base) + 2
        linarith [mul_nonneg (sqrt_nonneg (2*(d:ℝ))) h5],by
        change √(2*(d:ℝ))*((d:ℝ)^2+2+base) + 2 ≤ 30*((d:ℝ)^2 * √d)
        linarith only [h6,h4]⟩

theorem envelope_bounds (direct : Bool) (s : Scheme) (hd : 1 ≤ d) :
    rowScale direct s d ≤ scaleEnvelope direct s d ∧
      scaleEnvelope direct s d ≤ 24*scale s * extraWork direct s d := by
  obtain ⟨_,hw,_,hu⟩ := row_scales direct s hd
  have h1 : 8 ≤ scale s := by cases s <;> norm_num [scale]
  cases direct with
  | false => exact ⟨le_rfl,by cases s <;> norm_num [scaleEnvelope,scale,extraWork]⟩
  | true =>
    have hh := zero_le_one.trans hw
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right
      ((scale_bounds s).2.1.trans (by norm_num)) hh),
      mul_le_mul_of_nonneg_right (by linarith : 180 ≤ 24*scale s) hh⟩

private theorem clock_lower (hm : 1 ≤ m) : 1 ≤ clockCost (clock m) m := by
  rw [clockCost,one_le_sqrt,le_div_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m),one_mul]
  have h (j : ℕ) (hj : j ∈ range m) : (1:ℝ) ≤ (clock m (j+1))⁻¹^2 := by
    obtain ⟨hl,hu⟩ := (clock_weights m).1 (j+1) (by omega) (mem_range.mp hj)
    exact one_le_pow₀ (one_le_inv₀ hl |>.mpr hu)
  simpa [W] using (sum_le_sum h)

theorem row_solver (direct : Bool) (s : Scheme) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hc : 1 ≤ C) (hr : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) :
    2 < conditionBudget direct s m d C ∧
    Z C R * conditionBudget direct s m d C * log (2*Z C R/ε) ≤
      96 * overhead * rowWork direct s m d C R ε := by
  obtain ⟨_,hw,hl',_⟩ := row_scales direct s hd
  obtain ⟨hb,hu⟩ := envelope_bounds direct s hd
  have hl := hl'.trans hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hclock := one_le_mul_of_one_le_of_one_le hm' (clock_lower hm)
  have hcost := one_le_mul_of_one_le_of_one_le hclock hc
  have hz : 1 ≤ Z C R := by
    unfold Z
    nlinarith [one_le_mul_of_one_le_of_one_le hc (show 1 ≤ 1+R by linarith)]
  have hp := zero_lt_one.trans_le hc
  have hc0 := zero_lt_one.trans_le (clock_lower hm)
  have hz0 := zero_lt_one.trans_le hz
  have hlog := log_nonneg (show 1 ≤ 2*Z C R/ε from (le_div_iff₀ he).mpr (by linarith))
  constructor
  · unfold conditionBudget
    linarith only [one_le_mul_of_one_le_of_one_le hl hcost]
  have hh := solver_budget s hm hc hr he he1 (by positivity : 0 ≤ 128*C) le_rfl
  unfold conditionBudget
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (m:ℝ)*clockCost (clock m) m * (512*C)))
    hz0.le) hlog).trans
  have hx := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hw)
  unfold solverTerm at hx
  unfold rowWork
  linarith only [hx]

/-- Costs per solver step are those of the access and synthesis model
in the resource comparison. A absorbs absolute solver and implementation constants.
The inequalities quantify over either primitive gate model. -/
@[expose] def Counts (q N W B ε A steps : ℝ) : Prop :=
  let K := 12288 * A * overhead
  let l := precision W B ε
  steps ≤ K*W ∧
  q*steps ≤ K*(q*W) ∧ N*steps ≤ K*(N*W) ∧
  ∀ gx gF : ℝ, 0 ≤ gx → 0 ≤ gF →
    steps*(N*gx+q*gF+B) ≤ K*(W*(N*gx+q*gF+B)) ∧
    steps*(N*gx+q*gF+B*l^4) ≤ K*(W*(N*gx+q*gF+B*l^4))

/-- The coherent solver cost is for one attempt. The number of uses
includes the exact adjoints required in the joint reflections. -/
@[expose] def Accounting (direct : Bool) (s : Scheme) (n N m d : ℕ) (C R ε : ℝ) : Prop :=
  let κ := conditionBudget direct s m d C
  let W := rowWork direct s m d C R ε
  let B := rowGates direct s n N m d
  let q := queryFactor direct s d
  2 < κ ∧ 1 ≤ q ∧ 0 < W ∧ 0 < B ∧
  ∀ A Q₀ uses : ℝ, 0 < A → 0 ≤ Q₀ → 0 ≤ uses →
    Q₀ ≤ A * (κ * log (2*Z C R/ε)) → uses ≤ 128*Z C R →
    Counts q N W B ε A (uses * Q₀)

theorem accounting [NeZero n] [NeZero N] (direct : Bool) (s : Scheme)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : 1 ≤ C) (hr : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) :
    Accounting direct s n N m d C R ε := by
  obtain ⟨hκ,hs⟩ := row_solver direct s hm hd hc hr he he1
  obtain ⟨hq,hw,_,_⟩ := row_scales direct s hd
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hb : 0 < log (2*(n:ℝ)*N) :=
    log_pos (by linarith only [one_le_mul_of_one_le_of_one_le hn hN])
  have hb' : 0 < rowGates direct s n N m d := by unfold rowGates otherGates; positivity
  have hl : 0 < log (2*C*(1+R)/ε) :=
    log_pos ((one_lt_div he).mpr (by nlinarith only [he1,hc,mul_pos (zero_lt_one.trans_le hc) hr]))
  have hz : 0 < Z C R := by unfold Z; positivity
  refine ⟨hκ,hq,by unfold rowWork work; positivity,hb',?_⟩
  intro A Q uses ha hQ _ hat hu
  have hsteps : uses*Q ≤ 12288*A*overhead*rowWork direct s m d C R ε := by
    have h1 := mul_le_mul hu hat hQ (by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_left hs ha.le]
  refine ⟨hsteps,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hsteps (zero_le_one.trans hq)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hsteps (Nat.cast_nonneg N)).trans_eq (by ring)
  intro gx gF hx hf
  constructor <;> rw [← mul_assoc (12288*A*overhead)] <;>
    exact mul_le_mul_of_nonneg_right hsteps (by positivity)

/-- A telescoping estimate for any ordered hybrid sequence of circuits.
The consecutive differences may already include the norm-one projection. -/
theorem hybrid_error {V : Type*} [NormedAddCommGroup V] (f : ℕ → V) (n : ℕ)
    (e : ℕ → ℝ) (h : ∀ j < n, ‖f (j+1) - f j‖ ≤ e j) :
    ‖f n - f 0‖ ≤ ∑ j ∈ range n, e j := by
  rw [← sum_range_sub f n]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j hj => h j (mem_range.mp hj))

/-- Sufficient component precisions. A single absolute bound L controls
the three counts per attempt in units of W/Z. -/
theorem synthesis_error {L W B N q r i f : ℝ} (hl : 0 < L) (hw : 0 < W) (hb : 0 < B)
    (hn : 0 < N) (hq : 0 < q) (hz : 0 < z) (he : 0 < ε)
    (hr : r ≤ L*W*B/z) (hi : i ≤ L*W*N/z) (hf : f ≤ L*W*q/z) :
    r * (ε/(300*L*W*B)) + i * (ε/(300*L*W*N)) + f * (ε/(300*L*W*q)) ≤
      ε/(100*z) := by
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
    (mul_le_mul_of_nonneg_right hi (by positivity)))
    (mul_le_mul_of_nonneg_right hf (by positivity))).trans
  apply le_of_eq
  field_simp
  ring

/-! Ordinary Chebyshev coordinates and derivative residuals. The
interpolation estimates here are uniform in the collocation degree. -/
section Direct
open FisherKPP.ChebyshevLocal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Module.End ℝ E}

@[expose] def ordinary (d : ℕ) (v : E) (g : ℕ → E) : ℕ → E
  | 0 => v - ∑ j ∈ range d, (dyadic (j+1))⁻¹ • g (j+1)
  | j+1 => (dyadic (j+1))⁻¹ • g (j+1)

@[expose] def derivativeRows (d : ℕ) (g : ℕ → E) (l : ℕ) : E :=
  ∑ j ∈ range d, ChebyshevLocal.D j (angle d l) • g (j+1)

theorem ordinary_profile (d : ℕ) (v : E) (g : ℕ → E) (θ : ℝ) :
    ordinary d v g 0 + (∑ j ∈ range d, cos (↑(j+1 : ℕ)*θ) • ordinary d v g (j+1)) =
      profile d v g θ := by
  simp only [ordinary,profile,smul_smul,sub_mul,div_eq_mul_inv,one_mul,sub_smul,
    sum_sub_distrib]
  abel

theorem derivative_equations (v : E) (g : ℕ → E) (l : ℕ) (hl : 1 ≤ l) (hd : l ≤ d) :
    derivativeRows d (auxRow .chebyshev d τ H v g) l =
      (∑ j ∈ range d, ((↑(j+1 : ℕ) : ℝ) * ChebyshevLocal.D j (angle d l)) •
        ordinary d v g (j+1)) - B τ H (profile d v g (angle d l)) := by
  have h := nodal_identity τ H v g hl hd
  rw [slope_formula] at h
  simp only [derivative_basis,div_eq_mul_inv,mul_smul, ChebyshevLocal.residual] at h
  simp only [ordinary,mul_smul,derivativeRows]
  rw [h,add_sub_cancel_left]

private theorem ordinary_energy (d : ℕ) (v : E) (g : ℕ → E) :
    block d (ordinary d v g 0) (ordinary d v g)^2 ≤ 4*block d v g^2 := by
  let a := ∑ j ∈ range d, ‖g (j+1)‖^2
  let b := ∑ j ∈ range d, (dyadic (j+1))⁻¹ • g (j+1)
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hh (j : ℕ) : 1 ≤ dyadic (j+1) := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hk (j : ℕ) : 0 < dyadic (j+1) := zero_lt_one.trans_le (hh j)
  have hs : ∑ j ∈ range d, (dyadic (j+1))⁻¹ ^ 2 ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ d))
      (fun j _ _ => sq_nonneg (dyadic (j+1))⁻¹)).trans (TaylorLocal.scale_sum d)
  have hb : ‖b‖^2 ≤ 2*a := by
    have ht : ‖b‖ ≤ √2 * √a := by
      apply (norm_sum_le _ _).trans
      simp only [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hk _)).le]
      apply (Real.sum_mul_le_sqrt_mul_sqrt (range d)
        (fun j => (dyadic (j+1))⁻¹) (fun j => ‖g (j+1)‖)).trans
      exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hs) (sqrt_nonneg _)
    simpa only [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt ha]
      using pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hq : (∑ j ∈ range d, ‖ordinary d v g (j+1)‖^2) ≤ a := by
    apply sum_le_sum
    intro j _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [ordinary,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hk j)).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hh j))
  unfold block
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  change ‖v-b‖^2 + _ ≤ 4*(‖v‖^2+a)
  linarith only [hq,hb, pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v b) 2,
    sq_nonneg (2*‖v‖-‖b‖),sq_nonneg ‖v‖]

private theorem derivative_energy (hd : 1 ≤ d) (g : ℕ → E) :
    auxSize d g ≤ 2 * auxSize d (derivativeRows d g) := by
  obtain ⟨a,hb,ha⟩ := DirectDefect.invert_shift d g
  have he (l : ℕ) : DirectDefect.series d a (angle d l) = derivativeRows d g l := by
    rw [DirectDefect.series,← shift_formula _ hb,derivativeRows]
    exact sum_congr rfl fun j hj => by rw [ha j (mem_range.mp hj)]
  have hn := DirectDefect.coeff_bound hd a (F := auxSize d (derivativeRows d g)) (by
    intro l hl hl'
    rw [he]
    apply le_sqrt_of_sq_le
    exact (show ‖derivativeRows d g l‖^2 = ‖derivativeRows d g (l-1+1)‖^2 by
      rw [Nat.sub_add_cancel hl]).le.trans
      (single_le_sum (f := fun i => ‖derivativeRows d g (i+1)‖^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))))
  have hh : auxSize d g = auxSize d (shift a) := by
    unfold auxSize
    congr 1
    exact sum_congr rfl fun j hj => by rw [ha j (mem_range.mp hj)]
  rw [hh]
  apply (shift_bound a hb).trans
  exact mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hn).trans_eq
    (sqrt_sq (show 0 ≤ auxSize d (derivativeRows d g) from sqrt_nonneg _))) (by norm_num)

/-- Number of auxiliary spatial vectors in the direct system. -/
@[expose] def width (s : Scheme) (d : ℕ) : ℕ :=
  match s with
  | .taylor => 0
  | .chebyshev => d

@[expose] def displayed (s : Scheme) (d : ℕ) (x : Rows E) : Rows E :=
  match s with
  | .taylor => x
  | .chebyshev => ⟨fun i => ordinary d (x.start i) (x.aux i) 0,
      fun i => ordinary d (x.start i) (x.aux i), x.copy⟩

@[expose] def restore (s : Scheme) (d : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (x : Rows E) : Rows E :=
  match s with
  | .taylor => ⟨x.start,fun i j => TaylorLocal.stage (τ • H) j (x.start i),x.copy⟩
  | .chebyshev => ⟨fun i => x.start i + ∑ j ∈ range d, x.aux i (j+1),
      fun i j => dyadic j • x.aux i j,x.copy⟩

@[expose] def tested (s : Scheme) (d : ℕ) (x : Rows E) : Rows E :=
  match s with
  | .taylor => x
  | .chebyshev => ⟨x.start,fun i => derivativeRows d (x.aux i),x.copy⟩

theorem displayed_le (s : Scheme) (m d : ℕ) (x : Rows E) :
    ‖(displayed s d x).pack m (width s d)‖ ≤ 2*‖x.pack m d‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,packed_energy,packed_energy,mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    cases s with
    | chebyshev =>
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact ordinary_energy d (x.start (i+1)) (x.aux (i+1))
    | taylor =>
      simp only [displayed,width,stack,block,sum_range_zero,add_zero]
      rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
      linarith only [sq_nonneg ‖x.start (i+1)‖,show 0 ≤
        ∑ j ∈ range d, ‖x.aux (i+1) (j+1)‖^2 from sum_nonneg fun _ _ => sq_nonneg _]
  · have h : (displayed s d x).copy = x.copy := by cases s <;> rfl
    rw [h]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem display_restore (s : Scheme) (m d : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (x : Rows E) :
    (displayed s d (restore s d τ H x)).pack m (width s d) = x.pack m (width s d) := by
  have hp (j : ℕ) : dyadic j ≠ 0 := by unfold dyadic; positivity
  cases s with
  | taylor =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i)
    · rfl
    · exact Fin.elim0 j
    · rfl
  | chebyshev =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i) <;>
      simp only [displayed,restore,Rows.pack,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
        ordinary,inv_smul_smul₀ (hp _),add_sub_cancel_right]

private theorem restore_estimate (s : Scheme) (m : ℕ) (hd : 1 ≤ d)
    (τ : ℝ) (H : Module.End ℝ E) (x : Rows E) :
    let y := L s m d (clock m) τ H (restore s d τ H x)
    ‖y.pack m d‖ ≤ 2 * ‖(tested s d y).pack m (width s d)‖ := by
  intro y
  apply le_of_sq_le_sq _ (by positivity)
  rw [pack_norm_sq,mul_pow,pack_norm_sq,mul_add,mul_add]
  have h1 : y.start = (tested s d y).start := by cases s <;> rfl
  have h2 : y.copy = (tested s d y).copy := by cases s <;> rfl
  apply add_le_add
  · apply add_le_add
    · rw [h1]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    cases s with
    | taylor => simp [y,L,restore,TaylorLocal.homogeneous_rows,width]
    | chebyshev =>
      have hh := derivative_energy hd (y.aux (i+1))
      have he := pow_le_pow_left₀ (show 0 ≤ auxSize d (y.aux (i+1)) from sqrt_nonneg _) hh 2
      rw [mul_pow] at he
      unfold auxSize at he
      rw [sq_sqrt (by positivity),sq_sqrt (by positivity)] at he
      exact he
  · rw [h2]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

open FisherKPP.TaylorLocal in
private theorem stage_unique (v : E) (g : ℕ → E)
    (h : ∀ j, 1 ≤ j → j ≤ d → auxRow .taylor d τ H v g j = 0) {i : ℕ} (hi : i < d) :
    stage (τ • H) (i+1) v = g (i+1) := by
  have he (j : ℕ) (hj : j < d) :
      g (j+1) = TaylorLocal.alpha (j+1) • (τ • H) (join v g j) := by
    have hh := row_division τ H d v g j
    rw [h _ (by omega) hj,smul_zero] at hh
    exact sub_eq_zero.mp hh.symm
  induction i with
  | zero => rw [stage_step,he 0 hi,join_zero,stage,one_apply_eq_self]
  | succ i ih => rw [stage_step,he _ hi,join_next,ih (by omega)]

private theorem restore_display (s : Scheme) (m d : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (x : Rows E) (hf : ∀ i j, 1 ≤ j → j ≤ d → auxRow s d τ H (x.start i) (x.aux i) j = 0) :
    (restore s d τ H (displayed s d x)).pack m d = x.pack m d := by
  have hp (j : ℕ) : dyadic j ≠ 0 := by unfold dyadic; positivity
  cases s with
  | taylor =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i)
    · rfl
    · exact stage_unique _ _ (hf (i.val+1)) j.isLt
    · rfl
  | chebyshev =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i) <;>
      simp only [displayed,restore,Rows.pack,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
        ordinary,smul_inv_smul₀ (hp _),sub_add_cancel]

end Direct

section Representation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Module.End ℝ E}

private def restoreMap (s : Scheme) (m d : ℕ) (τ : ℝ) (H : Module.End ℝ E) :
    History E m (width s d) →ₗ[ℝ] History E m d := by
  cases s with
  | taylor =>
    exact {
      toFun := fun x => WithLp.toLp 2 (Sum.elim (Sum.elim
        (fun i => x (.inl (.inl i)))
        (fun ij => TaylorLocal.stage (τ • H) (ij.2.val+1) (x (.inl (.inl ij.1)))))
        (fun i => x (.inr i)))
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [map_add]
      map_smul' := by
        intro t x
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [map_smul] }
  | chebyshev =>
    change History E m d →ₗ[ℝ] History E m d
    exact {
      toFun := fun x => WithLp.toLp 2 (Sum.elim (Sum.elim
        (fun i => x (.inl (.inl i)) + ∑ j : Fin d, x (.inl (.inr (i,j))))
        (fun ij => dyadic (ij.2.val+1) • x (.inl (.inr ij)))) (fun i => x (.inr i)))
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [smul_add,sum_add_distrib,add_add_add_comm]
      map_smul' := by
        intro t x
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [smul_add,Finset.smul_sum,smul_comm t] }

private def testMap (s : Scheme) (m d : ℕ) :
    History E m d →ₗ[ℝ] History E m (width s d) := by
  cases s with
  | taylor =>
    change History E m d →ₗ[ℝ] History E m 0
    exact {
      toFun := fun x => WithLp.toLp 2 (Sum.elim (Sum.elim
        (fun i => x (.inl (.inl i))) (fun _ => 0)) (fun i => x (.inr i)))
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp
      map_smul' := by
        intro t x
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp }
  | chebyshev =>
    change History E m d →ₗ[ℝ] History E m d
    exact {
      toFun := fun x => WithLp.toLp 2 (Sum.elim (Sum.elim
        (fun i => x (.inl (.inl i)))
        (fun ij => ∑ j : Fin d, ChebyshevLocal.D j.val
          (ChebyshevLocal.angle d (ij.2.val+1)) • x (.inl (.inr (ij.1,j)))))
        (fun i => x (.inr i)))
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [smul_add,sum_add_distrib]
      map_smul' := by
        intro t x
        apply PiLp.ext
        rintro ((i|⟨i,j⟩)|i) <;> simp [Finset.smul_sum,smul_comm t] }

private theorem restore_pack (s : Scheme) (m d : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (x : Rows E) :
    restoreMap s m d τ H (x.pack m (width s d)) = (restore s d τ H x).pack m d := by
  cases s with
  | taylor => apply PiLp.ext; rintro ((i|⟨i,j⟩)|i) <;> rfl
  | chebyshev =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i)
    · exact congrArg (x.start (i.val+1) + ·)
        (Fin.sum_univ_eq_sum_range (fun j => x.aux (i.val+1) (j+1)) d)
    · rfl
    · rfl

private theorem test_pack (s : Scheme) (m d : ℕ) (x : Rows E) :
    testMap s m d (x.pack m d) = (tested s d x).pack m (width s d) := by
  cases s with
  | taylor =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i)
    · rfl
    · exact Fin.elim0 j
    · rfl
  | chebyshev =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i)
    · rfl
    · exact Fin.sum_univ_eq_sum_range (fun k => ChebyshevLocal.D k
        (ChebyshevLocal.angle d (j.val+1)) • x.aux (i.val+1) (k+1)) d
    · rfl

/-- Test every direct input. Taylor restores its unique homogeneous stages
before dropping the zero auxiliary residuals. Chebyshev converts to anchored
coordinates before evaluating the derivative residuals at all d nodes.
The identities ordinary_profile and derivative_equations justify the
coordinate change and the collocation equations in the direct system. -/
@[expose] def DirectRows (s : Scheme) (m d : ℕ) (τ : ℝ) (H : Module.End ℝ E)
    (f : History E m (width s d) ≃L[ℝ] History E m (width s d)) : Prop :=
  ∀ x : Rows E, f (x.pack m (width s d)) =
    (tested s d (L s m d (clock m) τ H (restore s d τ H x))).pack m (width s d)

theorem endpoint_equation (d : ℕ) (τ : ℝ) (H : Module.End ℝ E) (x : Rows E) (i : ℕ) :
    endpoint .taylor d ((restore .taylor d τ H x).start i)
      ((restore .taylor d τ H x).aux i) = TaylorLocal.Q (τ • H) d 0 (x.start i) :=
  TaylorLocal.homogeneous_endpoint τ H d (x.start i)

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 500000 in
theorem direct_inverse (hd : 1 ≤ d)
    {e : History E m d ≃L[ℝ] History E m d} (he : Represents s (clock m) τ H e) :
    ∃ f, DirectRows s m d τ H f ∧ inverseNorm f ≤ 4 * inverseNorm e := by
  let F := (testMap (E := E) s m d).comp (e.toLinearEquiv.toLinearMap.comp (restoreMap s m d τ H))
  have hF (x : Rows E) : F (x.pack m (width s d)) =
      (tested s d (L s m d (clock m) τ H (restore s d τ H x))).pack m (width s d) := by
    change testMap s m d (e (restoreMap s m d τ H _)) = _
    rw [restore_pack,he,test_pack]
  have hle (x : History E m (width s d)) : ‖x‖ ≤ 4 * inverseNorm e * ‖F x‖ := by
    obtain ⟨x,rfl⟩ := pack_surjective _ _ x
    let v := restore s d τ H x
    have h1 := displayed_le s m d v
    unfold v at h1
    rw [display_restore] at h1
    have h2 := e.symm.toContinuousLinearMap.le_opNorm (e (v.pack m d))
    change ‖e.symm (e (v.pack m d))‖ ≤ inverseNorm e * ‖e (v.pack m d)‖ at h2
    rw [e.symm_apply_apply,he] at h2
    have h3 := mul_le_mul_of_nonneg_left (restore_estimate s m hd τ H x)
      (show 0 ≤ inverseNorm e from e.symm.toContinuousLinearMap.opNorm_nonneg)
    rw [hF]
    unfold v at h2
    linarith only [h1,h2,h3]
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hh := hle x
    rw [hx,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  let f := (LinearEquiv.ofInjectiveEndo F hi).toContinuousLinearEquiv
  refine ⟨f,hF,?_⟩
  apply f.symm.toContinuousLinearMap.opNorm_le_bound
    (mul_nonneg (by norm_num) (show 0 ≤ inverseNorm e from e.symm.toContinuousLinearMap.opNorm_nonneg))
  intro x
  have hh := hle (f.symm x)
  change ‖f.symm x‖ ≤ 4 * inverseNorm e * ‖f (f.symm x)‖ at hh
  rw [f.apply_symm_apply] at hh
  exact hh

theorem direct_image (p : Path s m d τ C ζ H) (hm : 1 ≤ m) (y : E)
    {e : History E m d ≃L[ℝ] History E m d}
    (he : Represents s (clock m) τ (H + ζ • 1) e)
    {f : History E m (width s d) ≃L[ℝ] History E m (width s d)}
    (hf : DirectRows s m d τ (H + ζ • 1) f) :
    f.symm ((startRows m y).pack m (width s d)) =
      (displayed s d (history p y)).pack m (width s d) := by
  have hu := inverse_start p hm y he
  have hv := congrArg e hu
  rw [e.apply_symm_apply] at hv
  have hh := restore_display s m d τ (H + ζ • 1) (history p y) (history_rows p hm y).2.1
  apply f.injective
  rw [f.apply_symm_apply,hf,← test_pack,← he,hh,← hv,test_pack]
  cases s with
  | taylor => rfl
  | chebyshev =>
    apply PiLp.ext
    rintro ((i|⟨i,j⟩)|i) <;> simp [tested,Rows.pack,startRows,derivativeRows]

end Representation

section Readout
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {H : Module.End ℝ E}
  {proj : E →ₗ[ℝ] V} {v : E} {u : V}

/-- Sharpen the signal lower bound in the argument of readout_bound.
The spare factor four in squared mass covers both changes of coordinates. -/
private theorem stronger_mass (p : Path s m d τ C ζ H)
    (a : Simulation s m τ R C α₀ (order R ε) H proj v u)
    (hproj : ∀ w, ‖proj w‖ ≤ ‖w‖)
    (hm : 1 ≤ m) (hd : eligible s (C^2*(1+R)/(ε*α₀)) d) (hC : 1 ≤ C)
    (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α₀) :
    4 * ‖(history p v).pack m d‖^2 ≤
      m * ‖proj ((p.P^m) v)‖^2 * (9 * Z C R ^ 2) := by
  let c := Real.sqrt R
  let b := c * a.decay m / (1+R)
  let w := (p.P^m) v
  let e := Real.exp (-((m:ℝ)*τ*ζ))
  have hc : 0 < c := Real.sqrt_pos.mpr hr
  have hc' := zero_lt_one.trans_le hC
  have he' : 0 < e := Real.exp_pos _
  have hd' := ha.trans_le a.lower
  have hb : 0 < b := by unfold b; positivity
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 := degree_budget hd he ha hr.le
  have hE : err s d * (C*‖v‖) ≤ 3*ε/16 * b := by
    rw [a.initial]
    unfold b c
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h1 := hd0.trans (mul_le_mul_of_nonneg_left a.lower (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le]
  have hEb : err s d * (C*‖v‖) ≤ c * C * a.decay m := by
    apply hE.trans
    have h1 := div_le_self (mul_pos hc hd').le
      (show 1 ≤ 1+R from le_add_of_nonneg_right hr.le)
    apply (mul_le_of_le_one_left hb.le (by linarith only [he1] : 3*ε/16 ≤ 1)).trans
    exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hC) hd'.le)
  have htarget : 0 < ‖a.target‖ := hb.trans_le a.signal
  have hrel : ‖e • proj w - a.target‖ ≤ 5*ε/16 * ‖a.target‖ := by
    rw [← map_smul]
    rw [← sub_add_sub_cancel (proj (e • w)) (proj ((reference s τ H ^ m) v)) a.target]
    apply (norm_add_le _ _).trans
    rw [← map_sub]
    have h1 := hE.trans (mul_le_mul_of_nonneg_left a.signal (by positivity))
    have h2 := a.trunc.trans (mul_le_mul_of_nonneg_right (truncation hr hr1 he) htarget.le)
    exact (add_le_add ((hproj _).trans ((p.accuracy v).trans h1)) h2).trans_eq (by ring1)
  have hlow : 11/16*b ≤ e * ‖proj w‖ := by
    have ht := norm_le_norm_sub_add a.target (e • proj w)
    rw [norm_sub_rev,norm_smul,Real.norm_of_nonneg he'.le] at ht
    linarith only [ht,hrel,mul_le_mul_of_nonneg_right he1 htarget.le,a.signal]
  apply le_of_mul_le_mul_left _ (pow_pos he' 2)
  rw [mul_left_comm (e^2) 4]
  apply (mul_le_mul_of_nonneg_left (total_mass p a hC hEb) (by norm_num : (0:ℝ) ≤ 4)).trans
  have hsig : c * C * a.decay m ≤ (e * ‖proj w‖) * ((16/11)*C*(1+R)) := by
    have hv := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (16/11)*C*(1+R))
    apply le_trans _ hv
    unfold b
    field_simp
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hsig 2
  change 4*((64*1024^2+4) * (m:ℝ) * (c*C*a.decay m)^2) ≤
    e^2 * (m * ‖proj w‖^2 * (9 * Z C R ^ 2))
  rw [← mul_assoc 4]
  apply (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4*((64*1024^2+4)*(m:ℝ)))).trans
  unfold Z
  rw [mul_pow (e * _), mul_pow e, mul_pow (16/11*C), mul_pow (8192*C)]
  linarith only [show 0 ≤ (m:ℝ) * e^2 * ‖proj w‖^2 * C^2 * (1+R)^2 by positivity]

set_option maxHeartbeats 600000 in
theorem direct_readable (p : Path s m d τ C ζ H)
    (a : Simulation s m τ R C α₀ (order R ε) H proj v u)
    (hproj : ∀ w, ‖proj w‖ ≤ ‖w‖)
    (hm : 1 ≤ m) (hd : eligible s (C^2*(1+R)/(ε*α₀)) d) (hC : 1 ≤ C)
    (hr : 0 < R) (hr1 : R < 1) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α₀)
    {e : History E m d ≃L[ℝ] History E m d} (heq : Represents s (clock m) τ (H + ζ • 1) e)
    {f : History E m (width s d) ≃L[ℝ] History E m (width s d)}
    (hf : DirectRows s m d τ (H + ζ • 1) f) :
    Readable (copies proj (solvedState f v)) u (Z C R) ε ∧
    direction (copies proj (solvedState f v)) = direction (proj ((p.P^m) v)) := by
  obtain ⟨hp,hdir,_⟩ := readout_bound p a hproj hm hd hC hr hr1 he he1 ha
  have ht := stronger_mass p a hproj hm hd hC hr hr1 he he1 ha
  let x := (displayed s d (history p v)).pack m (width s d)
  let w := (p.P^m) v
  have hc : (displayed s d (history p v)).copy = fun _ => w := by cases s <;> rfl
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hub : (m:ℝ)*‖proj w‖^2 ≤ ‖x‖^2 := by
    unfold x
    rw [packed_energy,hc]
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hproj w) 2)
      hm'.le).trans (le_add_of_nonneg_left (by positivity))
  have hx : 0 < ‖x‖ := by
    have hh := (mul_pos hm' (pow_pos hp 2)).trans_le hub
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hz; rw [← hz] at hh; norm_num at hh)
  have hc' := zero_lt_one.trans_le hC
  have hb : 0 < ‖(startRows m v).pack m (width s d)‖ := by
    rw [start_norm hm,a.initial]
    exact mul_pos ((clock_weights m).1 1 le_rfl hm).1 (by positivity)
  have hq := div_pos (sqrt_pos.mpr hm') hx
  have hw : copies proj (solvedState f v) = (√m/‖x‖) • proj w := by
    change copies proj (direction (f.symm (‖(startRows m v).pack m (width s d)‖⁻¹ •
      (startRows m v).pack m (width s d)))) = _
    rw [map_smul,
      positive_scale (inv_pos.mpr hb),direct_image p hm v heq hf]
    have hi (i : Fin m) : proj (direction x (.inr i)) = ‖x‖⁻¹ • proj w := by
      change proj (‖x‖⁻¹ • (displayed s d (history p v)).copy (i.val+1)) = _
      rw [hc,map_smul]
    change (√m)⁻¹ • ∑ i : Fin m, proj (direction x (.inr i)) = _
    simp only [hi,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    rw [← mul_assoc,show (√m)⁻¹ * (m:ℝ) = √m by
      rw [mul_comm,← div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hm').ne',← sq,sq_sqrt hm'.le],
      div_eq_mul_inv]
  have hZ : 0 < Z C R := by unfold Z; positivity
  refine ⟨?_,by rw [hw,positive_scale hq]⟩
  rw [Readable,hw,positive_scale hq,norm_smul,Real.norm_of_nonneg hq.le,
    mul_pow,div_pow,sq_sqrt hm'.le,div_mul_eq_mul_div]
  refine ⟨?_,(div_le_one (by positivity)).mpr hub,hdir⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (displayed_le s m d (history p v)) 2
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num] at hh
  exact hh.trans ht

end Readout

/-! Forward bounds for the direct matrices. Discrete orthogonality on
the doubled grid gives the correct degree power even for the derivative
rows. No regularity assumption on the input coefficient vectors is used. -/
section Forward
open FisherKPP.ChebyshevLocal Polynomial.Chebyshev
local notation "Uval" => FisherKPP.ChebyshevLocal.D

private theorem column_difference (j : ℕ) (θ : ℝ) :
    Uval (j+1 : ℕ) θ ^ 2 - Uval j θ ^ 2 = Y (j+1) (2*θ) := by
  by_cases h : sin θ = 0
  · have hc : cos θ = 1 ∨ cos θ = -1 := by
      have ht := sin_sq_add_cos_sq θ
      rw [h] at ht
      exact or_iff_not_imp_left.mpr (by
        intro he
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (cos θ-1)*(cos θ- -1) = 0 by linarith)).resolve_left
        exact sub_ne_zero.mpr he)
    have hc2 : cos (2*θ) = 1 := by rw [cos_two_mul_eq_one_sub,h]; norm_num
    unfold Y ChebyshevLocal.D
    rcases hc with hc | hc
    · simp only [hc,hc2,U_eval_one]
      push_cast
      ring
    · simp only [hc,hc2,U_eval_one,U_eval_neg_one,Int.cast_negOnePow_natCast]
      have negsq (k : ℕ) : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul,mul_comm k,pow_mul]; norm_num
      simp only [mul_pow,negsq]
      push_cast
      ring
  have hh := ChebyshevLocal.half_sine (j+1) (2*θ)
  rw [mul_div_cancel_left₀ θ (by norm_num : (2:ℝ) ≠ 0)] at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [sub_mul,← mul_pow,← mul_pow,ChebyshevLocal.D,ChebyshevLocal.D,
    U_real_cos,U_real_cos,sq (sin θ),← mul_assoc,mul_comm (Y (j+1) (2*θ)) (sin θ),hh]
  push_cast
  rw [show (((j:ℝ)+1+1/2)*(2*θ)) = 2*((j+1)*θ)+θ by ring,
    show ((j:ℝ)+1+1)*θ = (j+1)*θ+θ by ring,
    sin_add,sin_add,sin_two_mul,cos_two_mul']
  linear_combination sin (((j:ℝ)+1)*θ)^2 * sin_sq_add_cos_sq θ

private theorem column_energy {j : ℕ} (hj : j < d) :
    ∑ l ∈ range (2*d), Uval j (angle d l)^2 = 2*(d:ℝ)*(j+1) := by
  have hy (i : ℕ) (hi : i < d) :
      ∑ l ∈ range (2*d), Y i (2*angle d l) = 2*(d:ℝ) := by
    induction i with
    | zero => simp [Y,ChebyshevLocal.D]
    | succ i ih =>
      have hz := ChebyshevLocal.cosine_grid (r := d) (j := 2*(i+1)) (by omega) (by omega)
      have he (l) := Y_step i (2*angle d l)
      have hf (l) : Y (i+1) (2*angle d l) = Y i (2*angle d l) +
          2*cos (↑(2*(i+1) : ℕ) * angle d l) := by
        rw [show (↑(2*(i+1) : ℕ) : ℝ) * angle d l =
          (↑(i+1 : ℕ) : ℝ) * (2*angle d l) by push_cast; ring]
        linarith only [he l]
      simp only [hf,sum_add_distrib,← mul_sum,hz,ih (by omega),mul_zero,add_zero]
  induction j with
  | zero => simp [ChebyshevLocal.D]
  | succ j ih =>
    have ht := hy (j+1) hj
    simp_rw [← column_difference] at ht
    rw [sum_sub_distrib,ih (by omega)] at ht
    push_cast at ht ⊢
    linarith

private theorem column_upper {j : ℕ} (hj : j < d) :
    ∑ l ∈ range d, Uval j (angle d (l+1))^2 ≤ 2*(d:ℝ)^2 := by
  let g := fun l => Uval j (angle d l)^2
  have hh := sum_range_succ' g d
  apply le_trans (b := ∑ l ∈ range (2*d), g l)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show d+1 ≤ 2*d by omega)) (fun l _ _ => sq_nonneg _))
    rw [hh]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · unfold g
    rw [column_energy hj]
    have hx : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) d)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Module.End ℝ E}

private theorem nodal_upper (d : ℕ) (g : ℕ → E) :
    ∑ l ∈ range d, ‖derivativeRows d g (l+1)‖^2 ≤
      2*(d:ℝ)^3 * ∑ j ∈ range d, ‖g (j+1)‖^2 := by
  let A := ∑ j ∈ range d, ‖g (j+1)‖^2
  let w := fun (l j : ℕ) => Uval j (angle d (l+1))
  have hh (l : ℕ) : ‖derivativeRows d g (l+1)‖^2 ≤
      (∑ j ∈ range d, (w l j)^2) * A := by
    have h : ‖derivativeRows d g (l+1)‖ ≤
        √(∑ j ∈ range d, (w l j)^2) * √A := by
      apply (norm_sum_le _ _).trans
      simp only [norm_smul,Real.norm_eq_abs]
      simpa only [sq_abs] using (Real.sum_mul_le_sqrt_mul_sqrt (range d)
        (fun j : ℕ => |w l j|) (fun j => ‖g (j+1)‖))
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    unfold A
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  apply (sum_le_sum (fun l _ => hh l)).trans
  rw [← sum_mul,sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (fun j hj => column_upper (mem_range.mp hj))).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [InnerProductSpace ℝ E] in
private theorem row_bound {a b : ℕ} (x y : Rows E) {k : ℝ} (hk : 1 ≤ k)
    (hc : y.copy = x.copy)
    (hs : ∀ i, block b (y.start i) (y.aux i) ≤ k * block a (x.start i) (x.aux i)) (m : ℕ) :
    ‖y.pack m b‖ ≤ k * ‖x.pack m a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,packed_energy,packed_energy,hc,mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (hs (i+1)) 2
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk)

omit [InnerProductSpace ℝ E] in
private theorem stack_sq (d : ℕ) (v : E) (g : ℕ → E) :
    block d v g^2 = ‖v‖^2 + ∑ i ∈ range d, ‖g (i+1)‖^2 := by
  unfold block
  rw [sq_sqrt (by positivity)]

private theorem ordinary_restore (hd : 1 ≤ d) (v : E) (g : ℕ → E) :
    block d (v + ∑ i ∈ range d, g (i+1)) (fun j => dyadic j • g j) ≤
      3*(d:ℝ)*block d v g := by
  let B := block d v g
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ B := sqrt_nonneg _
  have hs : (∑ i ∈ range d, ‖g (i+1)‖^2) ≤ B^2 :=
    (le_add_of_nonneg_left (sq_nonneg ‖v‖)).trans_eq (stack_sq d v g).symm
  have hv : ‖v‖ ≤ B := le_of_sq_le_sq (by
    unfold B; rw [stack_sq]; exact le_add_of_nonneg_right (by positivity)) hh
  have hl : ‖v + ∑ i ∈ range d, g (i+1)‖ ≤ 2*d*B := by
    apply (norm_add_le _ _).trans
    have hg : ‖∑ i ∈ range d, g (i+1)‖ ≤ ∑ _i ∈ range d, B := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun i hi => le_of_sq_le_sq
        ((single_le_sum (f := fun j => ‖g (j+1)‖^2) (fun _ _ => sq_nonneg _) hi).trans hs) hh
    rw [sum_const,card_range,nsmul_eq_mul] at hg
    linarith only [hg,hv,le_mul_of_one_le_left hh hD]
  have ha : (∑ i ∈ range d, ‖dyadic (i+1) • g (i+1)‖^2) ≤ (d:ℝ)^2 * B^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have ht : dyadic (i+1) ≤ (d:ℝ) := by
      unfold dyadic
      exact_mod_cast (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)).trans (mem_range.mp hi)
    have hp : 0 ≤ dyadic (i+1) := by unfold dyadic; positivity
    rw [norm_smul,Real.norm_of_nonneg hp,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp ht 2) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hh)
  rw [stack_sq]
  change _ ≤ (3*(d:ℝ)*B)^2
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,ha,sq_nonneg ((d:ℝ)*B)]

private theorem upper_test (hd : 1 ≤ d) (v : E) (g : ℕ → E) :
    block d v (derivativeRows d g) ≤ 2*d*√d * block d v g := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 ≤ block d v g := sqrt_nonneg _
  have ha := one_le_pow₀ (n := 3) hd'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (2*(d:ℝ)),sq_sqrt (by positivity),stack_sq,stack_sq]
  linarith only [nodal_upper d g,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖),
    sq_nonneg ‖v‖,show 0 ≤ (d:ℝ)^3 * ∑ j ∈ range d, ‖g (j+1)‖^2 by positivity]

set_option maxHeartbeats 800000 in
theorem direct_forward (hd : 1 ≤ d) (hx : ∀ x, ‖((τ / budget s) • H) x‖ ≤ ‖x‖)
    {e : History E m d ≃L[ℝ] History E m d} (he : Represents s (clock m) τ H e)
    (hL : ‖e.toContinuousLinearMap‖ ≤ scale s)
    {f : History E m (width s d) ≃L[ℝ] History E m (width s d)}
    (hf : DirectRows s m d τ H f) :
    ‖f.toContinuousLinearMap‖ ≤ 180 * extraWork true s d := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht := (row_scales true s hd).2.1
  apply f.toContinuousLinearMap.opNorm_le_bound (by positivity)
  intro z
  obtain ⟨x,rfl⟩ := pack_surjective _ _ z
  let v := restore s d τ H x
  let y := L s m d (clock m) τ H v
  have hu : ‖y.pack m d‖ ≤ 30*‖v.pack m d‖ := by
    unfold y
    rw [← he]
    exact (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hL.trans (scale_bounds s).2.1) (norm_nonneg _))
  change ‖f (x.pack m (width s d))‖ ≤ _
  rw [hf]
  change ‖(tested s d y).pack m (width s d)‖ ≤ _
  cases s with
  | taylor =>
    have h0 : ∀ w, ‖(τ • H) w‖ ≤ ‖w‖ := by simpa [budget] using hx
    have h1 : ‖v.pack m d‖ ≤ 3*‖x.pack m 0‖ := by
      apply row_bound x v (by norm_num) rfl
      intro i
      have hb : block 0 (x.start i) (x.aux i) = ‖x.start i‖ := by
        simp [block,Real.sqrt_sq]
      rw [hb]
      exact (TaylorLocal.homogeneous_stack h0 d (x.start i)).trans
        (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
          (norm_nonneg _))
    have h2 : ‖y.pack m 0‖ ≤ ‖y.pack m d‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [pack_norm_sq,pack_norm_sq]
      simp only [sum_range_zero,sum_const_zero,add_zero]
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    change ‖y.pack m 0‖ ≤ 180*1*‖x.pack m 0‖
    linarith only [hu,h1,h2,norm_nonneg (x.pack m 0)]
  | chebyshev =>
    have h1 : ‖v.pack m d‖ ≤ 3*d*‖x.pack m d‖ :=
      row_bound (a := d) (b := d) x v (by linarith) rfl
        (fun i => ordinary_restore hd (x.start i) (x.aux i)) m
    have hp : 1 ≤ 2*(d:ℝ)*√d := one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_sqrt.mpr hD)
    have h2 : ‖(tested .chebyshev d y).pack m d‖ ≤ 2*d*√d*‖y.pack m d‖ :=
      row_bound (a := d) (b := d) y (tested .chebyshev d y) hp rfl
        (fun i => upper_test hd (y.start i) (y.aux i)) m
    apply h2.trans
    apply (mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left h1 (by norm_num))) (zero_le_one.trans hp)).trans
    change _ ≤ 180*((d:ℝ)^2*√d)*‖x.pack m d‖
    exact le_of_eq (by ring)

end Forward

section Queries

/-- The Taylor selector is a probability distribution on 0 through d. -/
@[expose] def selectorSum (a : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ range (d+1), a^j / (j.factorial : ℝ)

@[expose] def selectorAmp (a : ℝ) (d j : ℕ) : ℝ :=
  √((a^j / (j.factorial : ℝ)) / selectorSum a d)

theorem selector_norm (d : ℕ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 ≤ selectorSum a d ∧ selectorSum a d ≤ exp 1 ∧
    ∑ j ∈ range (d+1), selectorAmp a d j ^ 2 = 1 := by
  have hl : 1 ≤ selectorSum a d := by
    have h := single_le_sum (s := range (d+1)) (f := fun j => a^j / (j.factorial : ℝ))
      (fun j _ => by positivity) (mem_range.mpr (Nat.succ_pos d))
    simpa [selectorSum] using h
  refine ⟨hl,(Real.sum_le_exp_of_nonneg ha _).trans (exp_le_exp.mpr ha1),?_⟩
  have hp := zero_lt_one.trans_le hl
  unfold selectorAmp
  have hh (j : ℕ) : 0 ≤ a^j / (j.factorial : ℝ) / selectorSum a d := by positivity
  simp_rw [sq_sqrt (hh _)]
  rw [← sum_div]
  exact div_self hp.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {H : Module.End ℝ E} {o : Pair E ≃ₗᵢ[ℂ] Pair E}

/-- Signal component with a fresh flag at each controlled call. There
are k slots in the circuit. Slot l acts on every label j with l ≤ j.
Previously rejected branches never contribute to this component. -/
@[expose] def controlledPrefix (o : Pair E ≃ₗᵢ[ℂ] Pair E) (j : ℕ) (x : E) : ℕ → E
  | 0 => x
  | k+1 => let y := controlledPrefix o j x k
           if k+1 ≤ j then o (zeroAnc y) 0 else y

omit [IsScalarTower ℝ ℂ E] in
theorem prefix_action (ho : Oracle α H o) (τ : ℝ) (x : E) (j k : ℕ) :
    ((τ*α)^min k j) • controlledPrefix o j x k =
      ((τ • H)^min k j) x := by
  induction k with
  | zero => simp [controlledPrefix]
  | succ k ih =>
    by_cases h : k+1 ≤ j
    · rw [min_eq_left (by omega : k ≤ j)] at ih
      rw [min_eq_left h, controlledPrefix,ite_eq_left h,pow_succ',pow_succ',
        mul_apply_eq_comp,← ih,LinearMap.smul_apply,map_smul,← ho]
      simp only [smul_smul]
      congr 1
      ring
    · rw [min_eq_right (by omega : j ≤ k)] at ih
      rw [min_eq_right (by omega : j ≤ k+1),controlledPrefix,ite_eq_right h]
      exact ih

omit [IsScalarTower ℝ ℂ E] in
theorem selector_action (ho : Oracle α H o) (hd : 0 ≤ τ*α) (hu : τ*α ≤ 1)
    (d : ℕ) (x : E) :
    selectorSum (τ*α) d • (∑ j ∈ range (d+1),
      selectorAmp (τ*α) d j ^ 2 • controlledPrefix o j x d) =
      TaylorLocal.Q (τ • H) d 0 x := by
  have hp := zero_lt_one.trans_le (selector_norm d hd hu).1
  rw [Finset.smul_sum,TaylorLocal.Q,Nat.sub_zero,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j hj
  have hx := prefix_action ho τ x j d
  rw [min_eq_right (Nat.le_of_lt_succ (mem_range.mp hj))] at hx
  rw [selectorAmp,sq_sqrt (by positivity),smul_smul,mul_div_cancel₀ _ hp.ne',
    LinearMap.smul_apply,← hx,smul_smul]
  simp [taylorWeight,div_eq_mul_inv,mul_comm]

variable [FiniteDimensional ℂ E]

/-- Same one-controlled-query compression for every valid generator
oracle. The four free gates are fixed before the oracle is supplied. -/
@[expose] def StageAccess (s : Scheme) (m d : ℕ) (α : ℝ) (H : Module.End ℝ E)
    (e : History E m d ≃L[ℝ] History E m d) : Prop :=
  queryFactor false s d = 1 ∧
  ∃ B : Fin 4 → Work E m d ≃ₗᵢ[ℂ] Work E m d, ∀ o, Oracle α H o →
    ∀ z, e z = scale s • (input s m d).toLinearMap.adjoint (unitary B o (input s m d z))

theorem stage_access (hc : Certified s m d τ α U H)
    {e : History E m d ≃L[ℝ] History E m d} (he : Represents s (clock m) τ H e) :
    StageAccess s m d α H e := by
  obtain ⟨B,h⟩ := hc
  refine ⟨by cases s <;> rfl,B,?_⟩
  intro o ho z
  obtain ⟨g,hg,hr,_⟩ := h o ho
  obtain ⟨x,rfl⟩ := pack_surjective _ _ z
  rw [← hg,he,hr]

/-- Direct Chebyshev surrounds the single call by two oracle-free
coordinate operations. For Taylor the selector implements precisely
the endpoint used in the start and first-copy rows. -/
@[expose] def DirectAccess (s : Scheme) (m d : ℕ) (τ α : ℝ) (H : Module.End ℝ E)
    (e : History E m d ≃L[ℝ] History E m d)
    (f : History E m (width s d) ≃L[ℝ] History E m (width s d)) : Prop :=
  (s = .chebyshev → queryFactor true s d = 1 ∧
    ∀ x y : Rows E, e ((restore s d 0 0 x).pack m d) = y.pack m d →
      f (x.pack m (width s d)) = (tested s d y).pack m (width s d)) ∧
  (s = .taylor → queryFactor true s d = d ∧
    1 ≤ selectorSum (τ*α) d ∧ selectorSum (τ*α) d ≤ exp 1 ∧
    (∑ j ∈ range (d+1), selectorAmp (τ*α) d j ^ 2) = 1 ∧
    ∀ o, Oracle α H o → ∀ (x : Rows E) i,
      selectorSum (τ*α) d • (∑ j ∈ range (d+1),
        selectorAmp (τ*α) d j ^ 2 • controlledPrefix o j (x.start i) d) =
        endpoint s d ((restore s d τ H x).start i) ((restore s d τ H x).aux i))

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
theorem direct_access (ht : 0 < τ) (ha : 0 < α) (hs : τ*α ≤ budget s)
    {e : History E m d ≃L[ℝ] History E m d} (he : Represents s (clock m) τ H e)
    {f : History E m (width s d) ≃L[ℝ] History E m (width s d)}
    (hf : DirectRows s m d τ H f) : DirectAccess s m d τ α H e f := by
  constructor
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro x y hy
    rw [he] at hy
    rw [hf,← test_pack,← test_pack,← hy]
    rfl
  · rintro rfl
    have ht' := (mul_pos ht ha).le
    obtain ⟨hl,hu,hn⟩ := selector_norm d ht' hs
    refine ⟨rfl,hl,hu,hn,?_⟩
    intro o ho x i
    rw [endpoint_equation]
    exact selector_action ho ht' hs d _

end Queries

section Implementation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {w y : V}

/-- Assumptions on one coherent solver attempt in the access model of
Theorem 12.1. The solver supplies the step bound with constant A, flag
probability at least one half and projected error at most ε/(100z).
The implementation supplies a contractive output, per-operation error
bounds along a hybrid sequence and total charges for rotations, input
calls and generator calls bounded by Q₀ times B, N and q respectively.
Counts prices these operations in the two gate models. Construction of
the solver, encodings at the charged cost and gate synthesis are external.
Use CostContract in Theorem12_1Layers for one cap on A across instances. -/
structure Implementation (w : V) (z ε κ q N W B : ℝ) where
  A : ℝ
  Apos : 0 < A
  Q₀ : ℝ
  Qpos : 0 ≤ Q₀
  solver_steps : Q₀ ≤ A*(κ*log (2*z/ε))
  flag : ℝ
  flag_pos : 0 ≤ flag
  flag_prob : 1/2 ≤ flag^2
  flag_le : flag ≤ 1
  changes : ℕ
  hybrid : ℕ → V
  solver : ‖hybrid 0 - flag • w‖ ≤ ε/(100*z)
  contraction : ‖hybrid changes‖ ≤ 1
  rotations : ℕ → ℝ
  inputs : ℕ → ℝ
  components : ℕ → ℝ
  nonneg : ∀ j < changes, 0 ≤ rotations j ∧ 0 ≤ inputs j ∧ 0 ≤ components j
  elementary : ∀ j < changes, ‖hybrid (j+1) - hybrid j‖ ≤
    rotations j * (ε/(300*(A*96*overhead)*W*B)) + inputs j * (ε/(300*(A*96*overhead)*W*N)) +
    components j * (ε/(300*(A*96*overhead)*W*q))
  rot_count : ∑ j ∈ range changes, rotations j ≤ Q₀*B
  input_count : ∑ j ∈ range changes, inputs j ≤ Q₀*N
  component_count : ∑ j ∈ range changes, components j ≤ Q₀*q

/-- Each component precision uses a single absolute constant. The
condition and work estimates pay for every hybrid in an attempt. -/
theorem compile_attempt {κ q M W B : ℝ} (hz : 0 < z) (he : 0 < ε)
    (hw : 0 < W) (hb : 0 < B) (hm : 0 < M) (hq : 0 < q)
    (c : Implementation w z ε κ q M W B)
    (h : z*c.Q₀ ≤ (c.A*96*overhead)*W) :
    ∃ t : Attempt w z ε, t.compiled = c.hybrid c.changes := by
  refine ⟨⟨c.flag,c.hybrid 0,c.hybrid c.changes,c.flag_pos,c.flag_prob,c.flag_le,
    c.solver,?_,c.contraction⟩,rfl⟩
  apply (hybrid_error c.hybrid c.changes _ c.elementary).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul]
  have h0 (x : ℝ) (hx : 0 ≤ x) : c.Q₀*x ≤ (c.A*96*overhead)*W*x/z := by
    rw [le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right h hx]
  have ha := c.Apos
  exact synthesis_error (L := c.A*96*overhead) (by unfold overhead; positivity) hw hb hm hq hz he
    (c.rot_count.trans (h0 B hb.le)) (c.input_count.trans (h0 M hm.le))
    (c.component_count.trans (h0 q hq.le))

end Implementation

/-- Consequences for the actual compiled output of each admissible
implementation. The same trial count pays for all four cost expressions. -/
@[expose] def Realized {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (direct : Bool) (s : Scheme) (n N m d : ℕ) (C R ε : ℝ) (w y : V) : Prop :=
  let q := queryFactor direct s d
  let W := rowWork direct s m d C R ε
  let B := rowGates direct s n N m d
  let κ := conditionBudget direct s m d C
  let z := Z C R
  ∀ c : Implementation w z ε κ q N W B, ∃ t : Attempt w z ε,
    t.compiled = c.hybrid c.changes ∧ Amplified t y ∧
    Counts q N W B ε c.A (128*z*c.Q₀)

theorem realize_costs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w y : V} [NeZero N] (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : 1 ≤ C)
    (hr : 0 < R) (he : 0 < ε) (he1 : ε ≤ 1) (hz : 1 ≤ Z C R)
    (h : Readable w y (Z C R) ε) (ha : Accounting direct s n N m d C R ε) :
    Realized direct s n N m d C R ε w y := by
  obtain ⟨_,hq,hw,hb,hcost⟩ := ha
  unfold Realized
  intro q W B κ z c
  have hz0 := zero_lt_one.trans_le hz
  have hh : z*c.Q₀ ≤ (c.A*96*overhead)*W := by
    have h1 := mul_le_mul_of_nonneg_left c.solver_steps hz0.le
    have h2 := mul_le_mul_of_nonneg_left (row_solver direct s hm hd hc hr he he1).2 c.Apos.le
    change Z C R * c.Q₀ ≤ Z C R * (c.A *
      (conditionBudget direct s m d C * log (2*Z C R/ε))) at h1
    unfold z W
    linarith only [h1,h2]
  obtain ⟨t,ht⟩ := compile_attempt hz0 he hw hb (Nat.cast_pos.mpr (NeZero.pos N))
    (zero_lt_one.trans_le hq) c hh
  exact ⟨t,ht,amplify h hz he he1 t,
    hcost c.A c.Q₀ (128*z) c.Apos c.Qpos (mul_nonneg (by norm_num) hz0.le) c.solver_steps le_rfl⟩

section Comparison
variable [NeZero n]

/-- Explicit interface between the exact normalized readout and a coherent
solver with its compiled joint flag. The ideal projected attempt witnesses
consistency of the contract, without charging it as an implementation. -/
theorem joint_test {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w y : V} (h : Readable w y z ε) (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1) :
    Nonempty (Attempt w z ε) ∧ ∀ q : Attempt w z ε, Amplified q y := by
  have hz0 := zero_lt_one.trans_le hz
  refine ⟨⟨⟨1,w,w,by norm_num,by norm_num,le_rfl,?_,?_,?_⟩⟩,amplify h hz he he1⟩
  · rw [one_smul,sub_self,norm_zero]; positivity
  · rw [sub_self,norm_zero]; positivity
  · nlinarith only [h.2.1]

/-- One history in the cost table. The width is tied to the actual domain
of its inverse. Its inverse norm, copy projector, solver budget and
implementation costs refer to this same choice of m, d and N.
For direct rows the forward estimate is a norm bound. Nonempty Attempt
witnesses consistency via the ideal projected vector alone. Amplified
uses the exact two-dimensional reflection model. Realized quantifies
over implementations satisfying the solver, precision and cost contract. -/
@[expose] def RowResult (direct : Bool) (s : Scheme) (m d N : ℕ) [NeZero N]
    (R ε : ℝ) (y : Lift ℂ n N) (target : Sites ℂ n) {l : ℕ}
    (e : History (Lift ℂ n N) m l ≃L[ℝ] History (Lift ℂ n N) m l) : Prop :=
  let C := liftCost R N
  let w := copies project (solvedState e y)
  l = (if direct then width s d else d) ∧
  inverseNorm e ≤ m * clockCost (clock m) m * (512*C) ∧
  ‖e.toContinuousLinearMap‖ ≤ scaleEnvelope direct s d ∧
  scaleEnvelope direct s d * inverseNorm e ≤ conditionBudget direct s m d C ∧
  Readable w target (Z C R) ε ∧
  Nonempty (Attempt w (Z C R) ε) ∧
  (∀ q : Attempt w (Z C R) ε, Amplified q target) ∧
  Accounting direct s n N m d C R ε ∧
  Realized direct s n N m d C R ε w target

private theorem certify_row [NeZero N] {l : ℕ}
    {e : History (Lift ℂ n N) m l ≃L[ℝ] History (Lift ℂ n N) m l}
    {y : Lift ℂ n N} {target : Sites ℂ n}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 0 < R) (hr1 : R < 1)
    (he : 0 < ε) (he1 : ε ≤ 1) (hwidth : l = if direct then width s d else d)
    (hL : ‖e.toContinuousLinearMap‖ ≤ scaleEnvelope direct s d)
    (hi : inverseNorm e ≤ m * clockCost (clock m) m * (512*liftCost R N))
    (h : Readable (copies project (solvedState e y)) target (Z (liftCost R N) R) ε) :
    RowResult direct s m d N R ε y target e := by
  have hc := (lift_bounds hr.le hr1 (NeZero.pos N)).1
  have hz : 1 ≤ Z (liftCost R N) R := by
    unfold Z
    nlinarith only [one_le_mul_of_one_le_of_one_le hc (show 1 ≤ 1+R by linarith)]
  obtain ⟨h0,h1⟩ := joint_test h hz he he1
  have hbudget := accounting (n := n) (N := N) direct s hm hd hc hr he he1
  exact ⟨hwidth,hi,hL,mul_le_mul_of_nonneg_left hi
    (zero_le_one.trans ((row_scales direct s hd).2.2.1.trans (envelope_bounds direct s hd).1)),h,h0,h1,
    hbudget,realize_costs hm hd hc hr he he1 hz h hbudget⟩

/-- A preconditioned implementation and, at zero perturbation, its direct
counterpart. Their endpoint data come from the same solution of the IVP. -/
@[expose] def Comparison (s : Scheme) (m d N : ℕ) [NeZero N] (hD : 0 < D)
    (a T α R ε α₀ ζ : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop :=
  let H := G n N hD a R + ζ • 1
  let y := initial N (√R) v
  let τ := T / m
  Mesh s T α (accuracy R ε α₀) m d τ ∧
  (∃ o, Oracle α H o) ∧
  ∃ e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
    Represents s (clock m) τ H e ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧
    StageAccess s m d α H e ∧
    RowResult false s m d N R ε y (embed (u T)) e ∧
    (ζ = 0 → ∃ f, DirectRows s m d τ H f ∧
      DirectAccess s m d τ α H e f ∧
      RowResult true s m d N R ε y (embed (u T)) f ∧
      direction (copies project (solvedState f y)) =
        direction (copies project (solvedState e y)))

set_option maxHeartbeats 850000 in
theorem compare_mesh [NeZero N] {M : ℝ} (hD : 0 < D) (hδ : 0 < gap n D a)
    (hT : 0 < T) (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (hav : α₀ ≤ transform n v 0) (hM : 0 < M)
    (hdef : R = β*M/gap n D a) (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    (sol : Solution D a β M v u) (hn : N = order R ε)
    (hα : normalization n N D a R ≤ α) (hU : U ≤ 128*liftCost R N)
    (h : MeshResult s m d T α U R ε α₀ ζ N hD a v u) :
    Comparison s m d N hD a T α R ε α₀ ζ v u := by
  have mesh := h.1
  have hm := h.2.1
  have ho := h.2.2.2.2.1
  have hcert := h.2.2.2.2.2.1
  obtain ⟨o,hO⟩ := ho
  obtain ⟨_,enc⟩ := hcert
  obtain ⟨e,_,heq,_,hL,_,_,hI⟩ := enc o hO
  have hscale := (normalized N hD hδ R).1.trans_le hα
  have hd := (mesh_bounds mesh hT hscale).2.1
  have hC := (lift_bounds hR.le hr (NeZero.pos N)).1
  have hclock := mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m)
    (clockCost_pos _ hm (clock_weights m).1)
  have h0 := (div_le_iff₀ hclock).mp (hI.trans hU)
  have h1 : 4*inverseNorm e ≤ m * clockCost (clock m) m * (512*liftCost R N) := by
    linarith only [h0]
  have h2 := (le_mul_of_one_le_left (show 0 ≤ inverseNorm e from
    e.symm.toContinuousLinearMap.opNorm_nonneg) (by norm_num : (1:ℝ) ≤ 4)).trans h1
  have hc := sqrt_pos.mpr hR
  let γ := M / √R
  have hγ : 0 < γ := div_pos hM hc
  have hb : β*γ = √R * gap n D a := by
    rw [show γ = M / √R from rfl,← mul_div_assoc,div_eq_iff hc.ne']
    have hx := (eq_div_iff hδ.ne').mp hdef
    rw [← hx,mul_right_comm (√R),← sq,sq_sqrt hR.le]
  have hs : Solution D a β (γ*√R) v u := by unfold γ; rw [div_mul_cancel₀ M hc.ne']; exact sol
  obtain ⟨sim⟩ := physicalSimulation hD hδ hR hr hγ hb hv hv1 hav hs hT mesh hα
  obtain ⟨p,hp,hacc,_⟩ := h.2.2.2.2.2.2.2.2.2
  have hy : 0 < ‖initial N (√R) v‖ := by
    rw [norm_initial N hc hv1,sq_sqrt hR.le]
    exact mul_pos hc (zero_lt_one.trans_le hC)
  obtain ⟨_,_,_,_,_,_,hdir,hmass,hu⟩ :=
    inverse_readout p hm project project_norm hy hp heq
  have sim' : Simulation s m (T/m) R (liftCost R N) α₀ (order R ε)
      (G n N hD a R) project (initial N (√R) v) (embed (u T)) := by rw [← hn]; exact sim
  have hl := (readout_bound p sim' project_norm hm mesh.2.1.1 hC hR hr he he1 ha).2.2
  have hread : Readable (copies project (solvedState e (initial N (√R) v)))
      (embed (u T)) (Z (liftCost R N) R) ε := ⟨hl.trans_eq hmass.symm,hu,by rw [hdir]; exact hacc⟩
  have stage := certify_row (direct := false) (s := s) (e := e) hm hd hR hr he he1 rfl hL h2 hread
  refine ⟨by unfold accuracy; rw [← hn]; exact mesh,⟨o,hO⟩,e,heq,hL,stage_access h.2.2.2.2.2.1 heq,stage,?_⟩
  intro hz
  obtain ⟨f,hf,hbound⟩ := direct_inverse hd heq
  have hnrm (x : Lift ℂ n N) : ‖(G n N hD a R + ζ • 1) x‖ ≤ α*‖x‖ := by
    rw [hz,zero_smul,add_zero]
    exact ((normalized N hD hδ R).2 x).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))
  have hν : 0 < budget s := by cases s <;> norm_num [budget]
  obtain ⟨_,_,ht,hs0⟩ := mesh_bounds mesh hT hscale
  have hstep := step_small (div_pos ht hν).le
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hν,one_mul]; exact hs0) hnrm
  have hF := direct_forward hd hstep heq hL hf
  have hs' := direct_readable p sim' project_norm hm mesh.2.1.1 hC hR hr he he1 ha heq hf
  exact ⟨f,hf,direct_access ht hscale hs0 heq hf,
    certify_row (direct := true) (s := s) (e := f) hm hd hR hr he he1 rfl hF (hbound.trans h1) hs'.1,
    hs'.2.trans hdir.symm⟩

/-- Exact mesh for all four rows, padded two-sided mesh and unpadded
downward rounding for the two preconditioned rows. -/
@[expose] def ResourceComparison (s : Scheme) (hD : 0 < D) (a R ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let N := order R ε
  let A := normalization n N D a R
  ∃ hN : NeZero N, letI := hN; ∃ d, IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
    ∀ T, 0 < T →
      let m := ⌈T*A/budget s⌉₊
      let B := FisherKPP.ShiftRobustness.pad A T
      let m' := ⌈T*B/budget s⌉₊
      Comparison s m d N hD a T A R ε α₀ 0 v u ∧
      ∀ ζ : ℝ, (T*|ζ| ≤ 1/8 → m ≤ m' ∧ m' ≤ m+1 ∧
        Comparison s m' d N hD a T B R ε α₀ ζ v u) ∧
        (0 ≤ -ζ → -ζ ≤ min (gap n D a) (1/(8*T)) →
          Comparison s m d N hD a T A R ε α₀ ζ v u)

private theorem use_robust {M : ℝ} (hD : 0 < D) (hδ : 0 < gap n D a)
    (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (hav : α₀ ≤ transform n v 0) (hM : 0 < M)
    (hdef : R = β*M/gap n D a) (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    (sol : Solution D a β M v u) (h : Robust s hD a R ε α₀ v u) :
    ResourceComparison s hD a R ε α₀ v u := by
  unfold ResourceComparison
  intro N A
  obtain ⟨hN,d,hd,run⟩ := h
  refine ⟨hN,d,hd,?_⟩
  intro T hT m B m'
  have hC := (lift_bounds hR.le hr (order_pos hR hr he he1)).1
  have hupper : upper s (liftCost R N) ≤ 128*liftCost R N :=
    (uniform_upper s hC).trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hC))
  have down (ζ : ℝ) (hz : 0 ≤ -ζ) (hz1 : -ζ ≤ min (gap n D a) (1/(8*T))) :=
    compare_mesh hD hδ hT hR hr he he1 ha hav hM hdef hv hv1 sol rfl le_rfl hupper
      ((run T hT ζ).2 hz hz1)
  refine ⟨down 0 (by simp) (by rw [neg_zero]; exact le_min hδ.le (by positivity)),?_⟩
  intro ζ
  refine ⟨?_,down ζ⟩
  intro hz
  obtain ⟨_,h1,h2,h3⟩ := (run T hT ζ).1 hz
  exact ⟨h1,h2,compare_mesh hD hδ hT hR hr he he1 ha hav hM hdef hv hv1 sol rfl
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(8*T))) (robustUpper_le s hT hz hC) h3⟩

/-- Combined Theorem 12.1 from grid data. The history estimates are
unconditional under the grid hypotheses. Amplification uses an ideal
two-dimensional iteration for admissible attempts. Implementation costs
are conditional. Theorem12_1Layers exposes the three results separately. -/
theorem theorem12_1 (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    let safe := amplitude n * Real.sin (Real.pi / q n)
    0 < safe ∧ safe ≤ transform n v 0 ∧
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧
      (∀ y : Curve n, Solution D a β ‖x‖ v y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
      (∀ T, 0 ≤ T → 0 < ‖embed (u T)‖) ∧
      ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 →
      ∀ ε, 0 < ε → ε ≤ 1 →
        ResourceComparison .taylor hD a R ε α₀ v u ∧
        ResourceComparison .chebyshev hD a R ε α₀ v u := by
  intro R v safe
  obtain ⟨hR,hv1,h₀,h₁,u,sol,hstart,_,hu,hn,hrun⟩ :=
    FisherKPP.Physical.theorem11_3 x hx hne hD hβ hδ hr
  have hM := norm_pos_iff.mpr hne
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (inv_pos.mpr hM).le (hx i)
  refine ⟨h₀,h₁,u,sol,hstart,hu,fun T hT => (hn T hT).2.1,?_⟩
  intro α₀ ha hav ε he he1
  obtain ⟨ht,hc⟩ := (hrun α₀ ha hav).2 ε he he1
  exact ⟨use_robust hD hδ hR hr he he1 ha hav hM rfl hv hv1 sol ht,
    use_robust hD hδ hR hr he he1 ha hav hM rfl hv hv1 sol hc⟩

end Comparison

#print axioms reflectStep
#print axioms orbit
#print axioms orbit_formula
#print axioms meanSuccess
#print axioms success_sum
#print axioms dyadic_trials
#print axioms four_trials
#print axioms Readable
#print axioms Attempt
#print axioms joint_triangle
#print axioms fair_flag
#print axioms signed_direction
#print axioms Amplified
#print axioms amplify
#print axioms queryFactor
#print axioms extraWork
#print axioms rowWork
#print axioms rowGates
#print axioms rowScale
#print axioms scaleEnvelope
#print axioms conditionBudget
#print axioms derivative_factor
#print axioms row_scales
#print axioms envelope_bounds
#print axioms clock_lower
#print axioms row_solver
#print axioms Counts
#print axioms Accounting
#print axioms accounting
#print axioms hybrid_error
#print axioms synthesis_error
#print axioms ordinary
#print axioms derivativeRows
#print axioms ordinary_profile
#print axioms derivative_equations
#print axioms ordinary_energy
#print axioms derivative_energy
#print axioms width
#print axioms displayed
#print axioms restore
#print axioms tested
#print axioms displayed_le
#print axioms display_restore
#print axioms restore_estimate
#print axioms stage_unique
#print axioms restore_display
#print axioms restoreMap
#print axioms testMap
#print axioms restore_pack
#print axioms test_pack
#print axioms DirectRows
#print axioms endpoint_equation
#print axioms direct_inverse
#print axioms direct_image
#print axioms stronger_mass
#print axioms direct_readable
#print axioms column_difference
#print axioms column_energy
#print axioms column_upper
#print axioms nodal_upper
#print axioms row_bound
#print axioms stack_sq
#print axioms ordinary_restore
#print axioms upper_test
#print axioms direct_forward
#print axioms selectorSum
#print axioms selectorAmp
#print axioms selector_norm
#print axioms controlledPrefix
#print axioms prefix_action
#print axioms selector_action
#print axioms StageAccess
#print axioms stage_access
#print axioms DirectAccess
#print axioms direct_access
#print axioms Implementation
#print axioms compile_attempt
#print axioms Realized
#print axioms realize_costs
#print axioms joint_test
#print axioms RowResult
#print axioms certify_row
#print axioms Comparison
#print axioms compare_mesh
#print axioms ResourceComparison
#print axioms use_robust
#print axioms theorem12_1

end
end
end FisherKPP.Physical
