module

public import FisherKPP.Theorem11_3
import all FisherKPP.PhysicalTrajectory
import all FisherKPP.DirectDefect
import all FisherKPP.StageSystems

/-!
# Reusing a certified gap estimate
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (Lift project project_norm siteScale gap_le_scale)
open FisherKPP.DirectDefect (flow)
namespace FisherKPP.Physical
public section
noncomputable section

variable {n N m d : ℕ} {s : Scheme} {τ C ζ T R S ε α₀ D a β α U δ g b p : ℝ}
  {v : Sites ℝ n} {u : Curve n}

/-- The lower-endpoint test uses only the enclosing interval and the data. -/
theorem interval_gap {hi : ℝ} (hl : g ≤ δ) (hu : δ ≤ hi)
    (hw : hi - g ≤ min (1/(8*T)) (g - b)) :
    0 ≤ δ - g ∧ δ - g ≤ min (1/(8*T)) ((δ-b)/2) := by
  obtain ⟨h,k⟩ := le_min_iff.mp hw
  exact ⟨sub_nonneg.mpr hl,le_min (by linarith) (by linarith)⟩

structure GapScale (δ g R S p : ℝ) : Prop where
  pos : 0 < g
  lower : g ≤ δ
  twice : δ ≤ 2*g
  ratio : R ≤ S
  mid : S ≤ 2*R/(1+R)
  top : 2*R/(1+R) ≤ √R
  small : S < 1
  strict : R < p
  bound : p ≤ √R
  input : p * √S = R
  coupling : p * δ = √S * g
  root : √S * g = √(R*δ*g)

theorem certify_scale (hδ : 0 < δ) (hR : 0 < R) (hr : R < 1)
    (hg : 0 ≤ δ-g) (hs : δ-g ≤ (δ-R*δ)/2) :
    GapScale δ g R (R*δ/g) (√(R*δ/g)*g/δ) := by
  let S := R*δ/g
  let p := √S*g/δ
  have hl : g ≤ δ := by linarith
  have hb : R*δ < g := by nlinarith [mul_lt_mul_of_pos_right hr hδ]
  have h0 := (mul_pos hR hδ).trans hb
  have hS : 0 < S := div_pos (mul_pos hR hδ) h0
  have hu : S < 1 := (div_lt_one h0).mpr hb
  have he : S*g = R*δ := div_mul_cancel₀ _ h0.ne'
  have hRS : R ≤ S := (le_div_iff₀ h0).mpr (mul_le_mul_of_nonneg_left hl hR.le)
  have hm : S ≤ 2*R/(1+R) := by
    rw [le_div_iff₀ (by positivity),show S = R*δ/g by rfl,div_mul_eq_mul_div,
      div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_left hs hR.le]
  have ht : 2*R/(1+R) ≤ √R := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_sqrt hR.le,mul_nonneg (sqrt_nonneg R) (sq_nonneg (1-√R)),
      congrArg (fun z : ℝ => √R*z) (sq_sqrt hR.le)]
  have hc : p*δ = √S*g := div_mul_cancel₀ _ hδ.ne'
  have hi : p*√S = R := by
    apply mul_right_cancel₀ hδ.ne'
    rw [mul_right_comm,hc,mul_right_comm,← sq,sq_sqrt hS.le,he]
  have hp : 0 < p := by unfold p; positivity
  have hpr : R < p := by
    have hh : √S < 1 := by nlinarith [sq_sqrt hS.le]
    exact hi.symm.trans_lt (mul_lt_of_lt_one_right hp hh)
  have hpc : p ≤ √R := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hS)
    rw [hi]
    exact (mul_self_sqrt hR.le).symm.le.trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hRS) (sqrt_nonneg _))
  refine ⟨h0,hl,by nlinarith,hRS,hm,ht,hu,hpr,hpc,hi,hc,?_⟩
  change √S*g = _
  rw [← he, mul_assoc, ← sq, sqrt_mul hS.le, sqrt_sq h0.le]

theorem gap_orders (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : GapScale δ g R S p) :
    order R ε ≤ order S ε ∧ order S ε ≤ 2*order R ε := by
  have hS := hR.trans_le h.ratio
  have h1 := log_pos ((one_lt_div hR).mpr hr)
  have h2 := log_pos ((one_lt_div hS).mpr h.small)
  have h3 := log_pos ((one_lt_div he).mpr (by linarith only [he1] : ε < 8))
  have h4 : S^2 ≤ R := (pow_le_pow_left₀ hS.le (h.mid.trans h.top) 2).trans_eq (sq_sqrt hR.le)
  have h5 : log (1/R) ≤ 2*log (1/S) := by
    have hh := log_le_log (by positivity : 0 < 1/R) (one_div_le_one_div_of_le (by positivity) h4)
    rw [one_div,one_div,log_inv,log_inv,log_pow] at hh
    rw [one_div,one_div,log_inv,log_inv]
    push_cast at hh
    linarith
  constructor
  · exact Nat.ceil_mono (div_le_div_of_nonneg_left h3.le h2
      (log_le_log (by positivity) (one_div_le_one_div_of_le hR h.ratio)))
  · apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ h2]
    have hl := (div_le_iff₀ h1).mp (Nat.le_ceil (log (8/ε) / log (1/R)))
    change log (8/ε) ≤ (order R ε : ℝ) * _ at hl
    linarith only [hl,mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (order R ε))]

private theorem cost_identity (hR : 0 ≤ R) (N : ℕ) :
    liftCost R N ^ 2 * (1-R) = 1-R^N := by
  unfold liftCost
  rw [sq_sqrt (sum_nonneg (fun j _ => pow_nonneg hR j))]
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring

theorem gap_costs (hR : 0 < R) (hr : R < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (h : GapScale δ g R S p) :
    liftCost S (order S ε)^2 ≤ 2/(1-R) ∧
    2/(1-R) ≤ 16/7 * liftCost R (order R ε)^2 ∧
    accuracy S ε α₀ ≤ 32/7 * accuracy R ε α₀ := by
  have hS := hR.trans_le h.ratio
  have hl := (le_div_iff₀ (by positivity)).mp h.mid
  have h1 : liftCost S (order S ε)^2 ≤ 2/(1-R) := by
    rw [le_div_iff₀ (sub_pos.mpr hr)]
    have hx : 1-R ≤ 2*(1-S) := by
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr h.small.le)]
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (liftCost S (order S ε))),
      cost_identity hS.le (order S ε),pow_nonneg hS.le (order S ε)]
  have h2 : 2/(1-R) ≤ 16/7 * liftCost R (order R ε)^2 := by
    rw [div_le_iff₀ (sub_pos.mpr hr),mul_assoc,cost_identity hR.le]
    linarith only [truncation hR hr he,he1]
  refine ⟨h1,h2,?_⟩
  unfold accuracy
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := mul_le_mul (h1.trans h2) (show 1+S ≤ 2*(1+R) by linarith [h.small])
    (by positivity) (by positivity)
  linarith only [hh]

/-- Rescale each tensor degree, keeping the underlying site vector fixed. -/
@[expose] def changeLift (r : ℝ) : Module.End ℝ (Lift ℂ n N) where
  toFun z := WithLp.toLp 2 fun i => r^(i.val+1) • z i
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply,smul_add]
  map_smul' t x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

theorem change_block (r : ℝ) (x : Lift ℂ n N) (i : Fin N) :
    changeLift r x i = r^(i.val+1) • x i := rfl

theorem change_initial (N : ℕ) (c r : ℝ) (v : Sites ℝ n) :
    changeLift r (initial N c v) = initial N (r*c) v := by
  apply PiLp.ext
  intro i
  rw [change_block]
  apply PiLp.ext
  intro w
  rw [PiLp.smul_apply]
  change r^(i.val+1) • ((∏ j, c * v (w j) : ℝ) : ℂ) =
    ((∏ j, r*c*v (w j) : ℝ) : ℂ)
  simp only [mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Complex.ofReal_mul,Complex.real_smul]

theorem change_first [NeZero N] (r : ℝ) (z : Lift ℂ n N) :
    project (changeLift r z) = r • project z := by
  change LiftedGenerator.degreeOne.symm (changeLift r z 0) = _
  rw [change_block]
  change LiftedGenerator.degreeOne.symm (r^1 • z 0) = _
  rw [pow_one]
  rfl

variable [NeZero n]

open FisherKPP.LiftedGenerator in
theorem change_generator {c r : ℝ} (hD : 0 < D) (a : ℝ) (h : p*r = c)
    (x : Lift ℂ n N) :
    H hD a p (changeLift r x) = changeLift r (H hD a c x) := by
  apply PiLp.ext
  intro i
  rw [change_block,H_row,H_row,change_block,map_smul,smul_add,smul_add,
    smul_comm (gap n D a)]
  congr 1
  by_cases hi : i.val+1 < N
  · rw [upper_next _ _ _ _ hi,upper_next _ _ _ _ hi,change_block,map_smul,
      tensorUpper,tensorUpper,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,smul_smul]
    congr 1
    change r^(i.val+1+1)*_ = _
    rw [pow_succ,← h]
    ring
  · have hl : i.val+1 = N := by omega
    rw [upper_last _ _ _ _ hl,upper_last _ _ _ _ hl,smul_zero]

theorem change_flow {c r : ℝ} (hD : 0 < D) (a : ℝ) (h : p*r = c)
    (x : Lift ℂ n N) (t : ℝ) :
    flow (LiftedGenerator.H hD a p) t (changeLift r x) =
      changeLift r (flow (LiftedGenerator.H hD a c) t x) := by
  let L := (LiftedGenerator.H hD a c : Module.End ℝ (Lift ℂ n N))
  let y := fun t => changeLift r (flow L t x)
  have hd (s : ℝ) : HasDerivAt y (LiftedGenerator.H hD a p (y s)) s := by
    have hx : HasDerivAt (fun t => flow L t x) (L (flow L s x)) s := by
      rw [DirectDefect.flow_comm]
      simpa only [zero_smul,zero_apply,map_zero,add_zero,zero_add,
        mul_apply_eq_comp,LinearMap.coe_toContinuousLinearMap] using!
        (DirectDefect.flow_deriv L s).clm_apply (hasDerivAt_const s x)
    unfold y
    rw [change_generator hD a h]
    exact (LinearMap.toContinuousLinearMap (changeLift (n := n) (N := N) r)).hasFDerivAt.comp_hasDerivAt
      s hx
  have he := identify (LiftedGenerator.H hD a p) y hd t
  unfold y at he
  rw [DirectDefect.flow_zero] at he
  exact he

theorem gap_flow (hD : 0 < D) (hR : 0 < R) (h : GapScale (gap n D a) g R S p)
    (N : ℕ) (v : Sites ℝ n) (t : ℝ) :
    flow (G n N hD a (p^2)) t (initial N (√S) v) =
      changeLift (√S/√R) (trajectory hD a (√R) N v t) := by
  have hc := sqrt_pos.mpr hR
  have he : p*(√S/√R) = √R := by
    rw [← mul_div_assoc,h.input,div_eq_iff hc.ne',mul_self_sqrt hR.le]
  rw [G,sqrt_sq (hR.trans h.strict).le,trajectory,← change_flow hD a he,
    change_initial,div_mul_cancel₀ _ hc.ne']

theorem gap_shift (hD : 0 < D) (hR : 0 < R) (h : GapScale (gap n D a) g R S p)
    (N : ℕ) (v : Sites ℝ n) (t : ℝ) :
    flow (G n N hD a (p^2) + (g-gap n D a) • 1) t (initial N (√S) v) =
      exp (-(gap n D a-g)*t) • changeLift (√S/√R) (trajectory hD a (√R) N v t) := by
  rw [← neg_sub (gap n D a) g,neg_smul,← sub_eq_add_neg,shifted_flow,
    smul_apply,gap_flow hD hR h]
  congr 2
  ring

theorem gap_trajectory (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (h : GapScale (gap n D a) g R S p) (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ‖flow (G n N hD a (p^2)) t (initial N (√S) v)‖ ≤
      √S * liftCost S N * ‖heat D a t v‖ := by
  have hS := hR.trans_le h.ratio
  have hc := sqrt_pos.mpr hR
  have hc1 := (sq_sqrt hR.le).le.trans hr.le
  rw [gap_flow hD hR h]
  apply le_of_sq_le_sq _ (by unfold liftCost; positivity)
  have he := lift_sum N (√S)
  rw [sq_sqrt hS.le] at he
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,← he,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_pow,change_block,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left (block_norm hD hc hc1 hδ hv hv1 ht j).2
    (by positivity : 0 ≤ (√S/√R)^(j.val+1))).trans
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hc.ne']

/-- Normalization priced at the certified gap. -/
@[expose] def gapAlpha (n N : ℕ) (D a S g : ℝ) : ℝ :=
  N * (siteScale n D a + √S * g) + g

theorem gap_alpha_pos (hD : 0 < D) (hδ : 0 < gap n D a) (hg : 0 < g)
    (N : ℕ) (S : ℝ) : 0 < gapAlpha n N D a S g := by
  have hl := hδ.trans_le (gap_le_scale hD a)
  unfold gapAlpha
  positivity

theorem gap_alpha_le (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R) (hr : R < 1)
    (he : 0 < ε) (he1 : ε ≤ 1) (h : GapScale (gap n D a) g R S p) :
    gapAlpha n (order S ε) D a S g ≤ 2 * normalization n (order R ε) D a R := by
  have hl := hδ.trans_le (gap_le_scale hD a)
  have hK : (order S ε : ℝ) ≤ 2*order R ε := by
    exact_mod_cast (gap_orders hR hr he he1 h).2
  have hc := mul_le_mul_of_nonneg_right h.bound hδ.le
  have hg := h.pos
  rw [h.coupling] at hc
  have hh := mul_le_mul hK (add_le_add_right hc (siteScale n D a)) (by positivity)
    (by positivity)
  unfold gapAlpha normalization LiftedGenerator.alpha
  linarith only [hh,h.lower,hδ]

open scoped RealInnerProductSpace in
theorem gap_blocks (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R)
    (h : GapScale (gap n D a) g R S p) (j : ℕ) (x : Tensor ℂ n (j+1))
    (y : Tensor ℂ n (j+1+1)) :
    ⟪tensorDiagonal (gridSite n hD a) j x,x⟫ ≤ -((j:ℝ)+1)*g*‖x‖^2 ∧
    ‖tensorUpper p (gap n D a) (j+1) y‖ ≤ ((j:ℝ)+1)*√S*g*‖y‖ := by
  constructor
  · apply (tensor_gap (gridSite n hD a) x).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left h.lower (neg_nonpos.mpr (by positivity))) (sq_nonneg _)
  · apply (tensor_coupling (hR.trans h.strict).le hδ.le (j+1) y).trans
    rw [Nat.cast_add,Nat.cast_one,mul_assoc _ p,h.coupling,← mul_assoc]

private theorem certified_mesh_heat {N d : ℕ} [NeZero N] {s : Scheme} {α Λ : ℝ}
    (hD : 0 < D) (hδ : 0 < gap n D a) (hT : 0 < T)
    (hm : Mesh s T α Λ m d τ) (hg : 0 < g) (hn : gapAlpha n N D a S g ≤ α) :
    meshRate D n * T ≤ m := by
  have hq := q_pos n
  have h2 : 2 ≤ q n := by
    have := NeZero.pos n
    unfold q
    norm_cast
    omega
  have hc : 0 ≤ Real.cos (phase (0:Fin n)) := by
    apply Real.cos_nonneg_of_mem_Icc
    simp only [phase,Fin.val_zero,Nat.zero_add,Nat.cast_one,one_mul,Set.mem_Icc]
    constructor
    · exact (neg_nonpos.mpr (by positivity : 0 ≤ π/2)).trans (by positivity)
    · rw [div_le_div_iff₀ hq (by norm_num)]
      exact mul_le_mul_of_nonneg_left h2 pi_pos.le
  have hh : 0 ≤ meshRate D n := mul_nonneg hD.le (sq_nonneg _)
  have ha : a ≤ 2*meshRate D n := by
    have h0 := hδ
    rw [gap,rate_cos] at h0
    linarith only [h0, mul_nonneg hh hc]
  have hs : 2*meshRate D n ≤ FisherKPP.LiftedGenerator.siteScale n D a + √S * g := by
    unfold FisherKPP.LiftedGenerator.siteScale
    linarith only [ha,mul_nonneg (sqrt_nonneg S) hg.le]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hb : 0 < budget s ∧ budget s ≤ 2 := by cases s <;> norm_num [budget]
  have hl : budget s * meshRate D n ≤ α := by
    apply le_trans _ hn
    unfold gapAlpha
    exact ((mul_le_mul_of_nonneg_right hb.2 hh).trans hs).trans
      ((le_mul_of_one_le_left ((by positivity : 0 ≤ 2*meshRate D n).trans hs) hN).trans
        (le_add_of_nonneg_right hg.le))
  have hu : T*α/budget s ≤ (m:ℝ) := by rw [hm.1]; exact Nat.le_ceil _
  apply le_of_mul_le_mul_right _ hb.1
  linarith only [mul_le_mul_of_nonneg_left hl hT.le,(div_le_iff₀ hb.1).mp hu]

set_option maxHeartbeats 600000 in
/-- Physical target in the new coordinates. The change of units is
positive, so the direction of the final solution is unchanged. -/
theorem gap_simulation [NeZero N] {γ Λ : ℝ} (hD : 0 < D) (hδ : 0 < gap n D a)
    (hR : 0 < R) (hr : R < 1) (h : GapScale (gap n D a) g R S p)
    (hγ : 0 < γ) (hb : β*γ = √R * gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ha : α₀ ≤ transform n v 0)
    (e : Solution D a β (γ*√R) v u) (hT : 0 < T)
    (hm : Mesh s T (gapAlpha n N D a S g) Λ m d τ) :
    Nonempty (Simulation s m τ S (liftCost S N) α₀ N (G n N hD a (p^2))
      project (initial N (√S) v) (embed (u T))) := by
  have hp := gap_alpha_pos hD hδ h.pos N S
  obtain ⟨hm1,_,ht,_⟩ := mesh_bounds hm hT hp
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm1
  have he : T = (m:ℝ)*τ := by rw [hm.2.2,mul_div_cancel₀ _ hm'.ne']
  let δ := gap n D a
  let c := √R
  let r := √S/√R
  let z : Curve n := fun t i => γ⁻¹ * u t i
  have hc : 0 < c := sqrt_pos.mpr hR
  have hS := hR.trans_le h.ratio
  have hr0 : 0 < r := div_pos (sqrt_pos.mpr hS) hc
  have hrc : r*c = √S := div_mul_cancel₀ _ hc.ne'
  have hc2 : c^2 = R := sq_sqrt hR.le
  have hc1 := hc2.le.trans hr.le
  have hz : Solution D a (c*δ) c v z := by rw [show c*δ = β*γ from hb.symm]; exact rescale hγ e
  obtain ⟨hs,_,htr⟩ := signal (N := N) hD hc hc1 hδ hv hv1 hz hT.le
  rw [hc2] at hs
  have hs' : √S * ‖heat D a T v‖ / (1+S) ≤ ‖r • target δ z T‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr0.le,← hrc,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hr0.le)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [h.ratio])
  let H := G n N hD a (p^2)
  let y := initial N (√S) v
  have ht0 : (reference s τ H ^ m) y = flow H T y := by rw [reference_time,← he]
  have hcost : 0 ≤ √S * liftCost S N := by unfold liftCost; positivity
  refine ⟨⟨fun i => ‖heat D a (i*τ) v‖,r • target δ z T,r*(exp (δ*T)*γ⁻¹),
    by positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold target
    rw [mul_smul,mul_smul]
    congr 2
    apply PiLp.ext
    intro i
    change (↑(γ⁻¹ * u T i) : ℂ) = γ⁻¹ • (↑(u T i) : ℂ)
    rw [Complex.ofReal_mul,Complex.real_smul]
  · simpa only [sq_sqrt hS.le] using norm_initial N (sqrt_pos.mpr hS) hv1
  · rw [← he]; exact hs'
  · rw [ht0,gap_flow hD hR h,change_first]
    change ‖r • project (trajectory hD a c N v T) - r • target δ z T‖ ≤ _
    rw [← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg hr0.le,mul_left_comm (S^N)]
    apply mul_le_mul_of_nonneg_left _ hr0.le
    exact htr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (tol_bounds hδ hc1 hT.le).1
        (((tol_bounds hδ hc1 hT.le).2.1.trans_eq hc2).trans h.ratio) _) (norm_nonneg _))
  · rw [ht0,← he]
    exact gap_trajectory hD hδ hR hr h hv hv1 hT.le N
  · intro i _ θ
    obtain ⟨t,hi,_,hh⟩ := sample_time s ht H i θ y
    rw [hh]
    exact (gap_trajectory hD hδ hR hr h hv hv1
      ((by positivity : 0 ≤ (i:ℝ)*τ).trans hi) N).trans
        (mul_le_mul_of_nonneg_left (decay hD a v hi) hcost)
  · exact ha.trans (overlap ..)
  · intro i hi
    exact decay hD a v (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) ht.le)
  · rw [← he]
    exact weighted_heat hD a ht hm1 he
      (certified_mesh_heat (N := N) (S := S) hD hδ hT hm h.pos le_rfl) hv

private theorem coupling_cost (hR : 0 < R) (h : GapScale δ g R S p) (N : ℕ) :
    liftCost (p^2) N ≤ liftCost S N := by
  have hp := hR.trans h.strict
  have hs := ((pow_le_pow_left₀ hp.le h.bound 2).trans_eq (sq_sqrt hR.le)).trans h.ratio
  exact sqrt_le_sqrt (sum_le_sum fun j _ => pow_le_pow_left₀ (sq_nonneg p) hs j)

/-- The true-gap generator and the rounded one both fit the new scale.
The unshifted part of the budget pays for a power step after factoring
out the scalar 1 + t ζ. -/
theorem gap_euler [NeZero N] (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R)
    (h : GapScale (gap n D a) g R S p) {t : ℝ} (ht : 0 < t)
    (ht1 : t * gapAlpha n N D a S g ≤ 1) (hz : ζ ≤ 0)
    (hz1 : -ζ ≤ g) :
    let H := G n N hD a (p^2)
    (∀ x, ‖(H + ζ • 1) x‖ ≤ gapAlpha n N D a S g * ‖x‖) ∧
    TaylorLocal.PowerBound (t • (H + ζ • 1)) (liftCost S N) := by
  intro H
  let A := gapAlpha n N D a S g
  let w := 1+t*ζ
  have hw : 0 < 1+t*ζ := by
    have hl := hδ.trans_le (gap_le_scale hD a)
    have hN := NeZero.pos N
    have hg := h.pos
    have hA : g < gapAlpha n N D a S g := by
      unfold gapAlpha
      exact lt_add_of_pos_left _ (by positivity)
    linarith only [ht1,mul_lt_mul_of_pos_left (hz1.trans_lt hA) ht]
  have hs (x : Lift ℂ n N) : ‖H x‖ ≤ (A-g)*‖x‖ := by
    have he := spare hD hδ (p^2) x
    rw [normalization,LiftedGenerator.alpha,sqrt_sq (hR.trans h.strict).le,
      h.coupling,add_sub_cancel_right] at he
    unfold A gapAlpha
    rw [add_sub_cancel_right]
    exact he
  refine ⟨shifted_bound (α := A) hs (by rw [abs_of_nonpos hz]; linarith),?_⟩
  have hw1 : w ≤ 1 := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hz)
  have hsmall := step_small (div_pos ht hw).le (α := A - g)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hw]
        change t*A ≤ 1 at ht1
        linarith only [ht1,mul_le_mul_of_nonneg_left hz1 ht.le]) hs
  have hpow : TaylorLocal.PowerBound ((t/w) • H) (liftCost (p^2) N) := by
    unfold H G at hsmall ⊢
    rw [LiftedGenerator.H_eq_generator hD (sqrt_nonneg (p^2)) hδ.le] at hsmall ⊢
    exact ordered_power (gridSite n hD a) N hδ.le (sq_nonneg p) (div_pos ht hw).le hsmall
  have he : TaylorLocal.V (t • (H + ζ • 1)) = w • TaylorLocal.V ((t/w) • H) := by
    rw [TaylorLocal.V,TaylorLocal.V,smul_add,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ hw.ne']
    unfold w
    rw [add_smul,one_smul]
    abel
  intro j x
  rw [he,smul_pow,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (pow_pos hw j).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw.le hw1)).trans
    ((hpow j x).trans (mul_le_mul_of_nonneg_right (coupling_cost hR h N) (norm_nonneg _)))

set_option maxHeartbeats 600000 in
theorem gap_outcome [NeZero N] (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R)
    (h : GapScale (gap n D a) g R S p) (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 < T)
    (ha : 0 < α₀) (ha1 : α₀ ≤ 1) (hz : gap n D a-g ≤ 1/(8*T))
    (hN : N = order S ε)
    (mesh : Mesh s T (gapAlpha n N D a S g) (liftCost S N ^ 2 * (1+S)/(ε*α₀)) m d τ) :
    Outcome s m d T τ (gapAlpha n N D a S g) (upper s (liftCost S N))
      S ε α₀ (g-gap n D a) N (G n N hD a (p^2)) := by
  let ζ := g-gap n D a
  let A := gapAlpha n N D a S g
  let t := τ / budget s
  have hS := hR.trans_le h.ratio
  have hC := (lift_bounds hS.le h.small (NeZero.pos N)).1
  have hd := degree_four mesh.2.1.1 hC he he1 ha ha1 hS.le
  have hp : 0 < A := gap_alpha_pos hD hδ h.pos N S
  obtain ⟨hm,_,ht,hs⟩ := mesh_bounds mesh hT hp
  have hν : 1 ≤ budget s := by cases s <;> norm_num [budget]
  have hb := zero_lt_one.trans_le hν
  have ht0 : 0 < t := div_pos ht hb
  have ht1 : t * A ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, one_mul]
    exact hs
  have hz0 : ζ ≤ 0 := sub_nonpos.mpr h.lower
  have hg : -ζ ≤ g := by unfold ζ; linarith only [h.twice]
  have hz' : T*|ζ| ≤ 1/8 := downward_tolerance hT (neg_nonneg.mpr hz0)
    (le_min (hg.trans h.lower) (by unfold ζ; linarith only [hz]))
  obtain ⟨hn,hpow⟩ := gap_euler hD hδ hR h ht0 ht1 hz0 hg
  have hs0 := gap_euler hD hδ hR h ht0 ht1 (ζ := 0) le_rfl
    (by simpa using h.pos.le)
  simp only [zero_smul,add_zero] at hs0
  obtain ⟨hu,hHu⟩ := LiftedGenerator.stationary n N hD a (√(p^2))
  have hcert := bounded_certificate mesh hT hp hz' hu
    (show G n N hD a (p^2) _ = 0 from hHu) hC hpow (step_small ht0.le ht1 hn)
  obtain ⟨_,⟨path⟩⟩ := assemble mesh hT hp hz' hC hd hs0.1 hn hs0.2 hu hHu
  have hU : upper s (liftCost S N) ≤ 128 * liftCost S N :=
    (uniform_upper s hC).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (zero_le_one.trans hC))
  refine ⟨mesh,shifted_oracle hD hp hn,hcert,
    solver_budget s hm hC hS he he1 (upper_sq s hC).1 hU,path,?_⟩
  intro _ y z sim
  subst N
  exact readout_bound path sim project_norm hm mesh.2.1.1 hC hS h.small he he1 ha

/-- A single mesh and degree for the encoded operator, its inverse,
the normalized physical readout and all four cost bounds. Certified
quantifies over every permitted generator oracle. The readout below
holds for every equivalence realizing the specified history rows. -/
@[expose] def GapMeshResult (s : Scheme) (m d : ℕ) (T α U R ε α₀ ζ : ℝ)
    (N : ℕ) [NeZero N] (hD : 0 < D) (a P : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop :=
  let τ := T/(m:ℝ)
  let C := liftCost R N
  let H := G n N hD a P
  let H' := H + ζ • 1
  let y := initial N (Real.sqrt R) v
  Mesh s T α (C^2*(1+R)/(ε*α₀)) m d τ ∧
  1 ≤ m ∧ 0 < τ ∧ τ*α ≤ budget s ∧
  (∃ o, Oracle α H' o) ∧ Certified s m d τ α U H' ∧
  (∃! e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
    Represents s (clock m) τ H' e) ∧
  Resources s n N m d U C R ε ∧ Resources s n N m d (128*C) C R ε ∧
  ∃ p : Path s m d τ C ζ H,
    let f := project ((p.P^m) y)
    0 < ‖f‖ ∧ ‖direction f - direction (embed (u T))‖ ≤ ε/2 ∧
    ∀ e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
      Represents s (clock m) τ H' e →
      let b := direction ((startRows m y).pack m d)
      let z := solvedState e y
      let w := copies project z
      1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧ scale s ≤ 30 ∧
      1 ≤ inverseNorm e / ((m:ℝ)*clockCost (clock m) m) ∧
      inverseNorm e / ((m:ℝ)*clockCost (clock m) m) ≤ U ∧
      ‖b‖ = 1 ∧ 0 < ‖e.symm b‖ ∧ ‖z‖ = 1 ∧
      z = direction ((history p y).pack m d) ∧
      0 < ‖w‖ ∧ ‖direction w‖ = 1 ∧ direction w = direction f ∧
      ‖direction w - direction (embed (u T))‖ ≤ ε/2 ∧
      ‖w‖^2 = probability p project y ∧ 1/(9*Z C R^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧
      ‖w‖⁻¹ * (scale s * inverseNorm e) * Real.log (2*Z C R/ε) ≤
        3*(overhead * work m C R ε)

set_option maxHeartbeats 500000 in
private theorem assemble_gap {P : ℝ} [NeZero N] (hD : 0 < D) (hR : 0 < R) (hr : R < 1)
    (hv : ‖v‖ = 1) (hT : 0 < T) (hα : 0 < α) (he : 0 < ε) (he1 : ε ≤ 1)
    (ho : Outcome s m d T (T/m) α U R ε α₀ ζ N (G n N hD a P))
    (sim : Simulation s m (T/m) R (liftCost R N) α₀ N (G n N hD a P)
      project (initial N (√R) v) (embed (u T))) :
    GapMeshResult s m d T α U R ε α₀ ζ N hD a P v u := by
  have mesh := ho.1
  obtain ⟨p,hread⟩ := ho.2.2.2.2
  obtain ⟨hp,hd,hprob⟩ := hread _ _ sim
  obtain ⟨hm,_,ht,hs⟩ := mesh_bounds mesh hT hα
  have hC := (lift_bounds hR.le hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  have hy : 0 < ‖initial N (Real.sqrt R) v‖ := by
    rw [norm_initial N (Real.sqrt_pos.mpr hR) hv,Real.sq_sqrt hR.le]
    exact mul_pos (Real.sqrt_pos.mpr hR) (zero_lt_one.trans_le hC)
  have hmax := solver_budget s hm hC hR he he1
    (by positivity : 0 ≤ 128 * liftCost R N) le_rfl
  obtain ⟨o,horacle⟩ := ho.2.1
  obtain ⟨_,enc⟩ := ho.2.2.1
  obtain ⟨f,_,hf,h1,h2,h3,h4,h5⟩ := enc o horacle
  refine ⟨mesh,hm,ht,hs,ho.2.1,ho.2.2.1,⟨f,hf,fun _ hx => rows_unique hx hf⟩,
    resources_of_budget ho.2.2.2.1,resources_of_budget hmax,
    p,hp,hd,?_⟩
  intro e hL
  have hfe : e = f := rows_unique hL hf
  subst e
  obtain ⟨hb,hinv,hz,heq,hw,hw1,hdir,hmass,hub⟩ :=
    inverse_readout p hm project project_norm hy hp hL
  have hl := hprob.trans_eq hmass.symm
  exact ⟨h1,h2,h3,h4,h5,hb,hinv,hz,heq,hw,hw1,hdir,by rw [hdir]; exact hd,
    hmass,hl,hub,amplified_budget hm hC hR he he1 hw hl (norm_nonneg _) h5 ho.2.2.2.1⟩

/-- Doubling a candidate absorbs the possible increase of Λ. Doubling
preserves the power-of-two restriction for direct collocation. -/
theorem gap_degree {L L' : ℝ} {d' : ℕ} (h : L' ≤ 32/7*L)
    (hd : eligible s L d) (hk : IsLeast {j | eligible s L' j} d') :
    d' ≤ 2*d := by
  apply hk.2
  change eligible s L' (2*d)
  cases s with
  | taylor =>
    have h3 := hd.1
    refine ⟨by omega,?_⟩
    have hf : (Nat.factorial (d+1+1) : ℝ) ≤ Nat.factorial (2*d+1) := by
      exact_mod_cast Nat.factorial_le (show d+1+1 ≤ 2*d+1 by omega)
    apply le_trans _ hf
    rw [Nat.factorial_succ (d+1),Nat.cast_mul]
    have h5 : (5:ℝ) ≤ ((d+1+1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ d+1+1 by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))
    linarith only [h,hd.2,Nat.cast_nonneg (α := ℝ) (Nat.factorial (d+1))]
  | chebyshev =>
    obtain ⟨h4,⟨k,hk'⟩,hf⟩ := hd
    refine ⟨by omega,⟨k+1,by rw [pow_succ',← hk']⟩,?_⟩
    have h5 : (5:ℝ) ≤ 2^d :=
      (by norm_num : (5:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) h4)
    have hfac : (Nat.factorial d : ℝ) ≤ Nat.factorial (2*d) := by
      exact_mod_cast Nat.factorial_le (show d ≤ 2*d by omega)
    rw [two_mul,pow_add]
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right h5 (by positivity))
      (show (Nat.factorial d : ℝ) ≤ Nat.factorial (d+d) by simpa only [two_mul] using hfac)
      (by positivity) (by positivity))
    linarith only [h,hf,show (0:ℝ) ≤ 2^d*(Nat.factorial d : ℝ) by positivity]

theorem gap_steps (s : Scheme) (hT : 0 < T) {A B : ℝ} (h : B ≤ 2*A) :
    ⌈T*B/budget s⌉₊ ≤ 2*⌈T*A/budget s⌉₊ := by
  have hb : 0 < budget s := by cases s <;> norm_num [budget]
  apply Nat.ceil_le.mpr
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (T*A/budget s)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left h hT.le]) hb.le

private theorem log_factor {x y : ℝ} (hx : 2 ≤ x) (hy : 0 < y) (k : ℕ)
    (h : y ≤ 2^k*x) : log y ≤ ((k:ℝ)+1) * log x := by
  have h2 : 0 < x := by linarith
  apply (log_le_log hy h).trans
  rw [log_mul (by positivity) h2.ne',log_pow,add_mul,one_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num) hx) (Nat.cast_nonneg _)) _

set_option maxHeartbeats 400000 in
theorem gap_work {m' : ℕ} {C' : ℝ} (hR : 0 < R) (hS : 0 < S) (hs : S < 1)
    (he : 0 < ε) (he1 : ε ≤ 1) (hc : 1 ≤ C) (hc' : 1 ≤ C')
    (hh : C'^2 ≤ 16/7 * C^2) (hm : m' ≤ 2*m) :
    0 ≤ work m C R ε ∧ 0 ≤ work m' C' S ε ∧ work m' C' S ε ≤ 32 * work m C R ε := by
  have hp := zero_lt_one.trans_le hc
  have hp' := zero_lt_one.trans_le hc'
  have h2 (x y : ℝ) (hx : 1 ≤ x) (hy : 0 < y) : 2 ≤ 2*x*(1+y)/ε := by
    rw [le_div_iff₀ he]
    nlinarith only [he1,hx,mul_nonneg (zero_le_one.trans hx) hy.le]
  have hlog := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (h2 C R hc hR))
  have hlog' := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (h2 C' S hc' hS))
  have hC : C' ≤ 2*C := by nlinarith only [hh,sq_nonneg C,hp,hp']
  have hS1 : 1+S ≤ 2*(1+R) := by linarith
  have hL : log (2*C'*(1+S)/ε) ≤ 3*log (2*C*(1+R)/ε) := by
    have hl := log_factor (h2 C R hc hR) (by positivity : 0 < 2*C'*(1+S)/ε) 2 (by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ he.le
      linarith only [mul_le_mul hC hS1 (by positivity) (by positivity)])
    norm_num at hl
    exact hl
  have hm' : (m':ℝ) ≤ 2*m := by exact_mod_cast hm
  unfold work
  refine ⟨by positivity,by positivity,?_⟩
  have hh' := mul_le_mul (mul_le_mul (mul_le_mul hS1 hh (sq_nonneg C') (by positivity))
    hL hlog' (by positivity)) hm' (by positivity) (by positivity)
  linarith only [hh',show (0:ℝ) ≤ (1+R)*C^2*log (2*C*(1+R)/ε)*m by positivity]

/-- Non-query gate term in the verified implementation model. -/
@[expose] def gateBase (n N m d : ℕ) : ℝ :=
  otherGates m d (N * log (2*(n:ℝ)*N))

theorem gap_gates {K m' d' : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hk : K ≤ 2*N) (hm : m' ≤ 2*m) (hd : d' ≤ 2*d) :
    0 ≤ gateBase n N m d ∧ 0 ≤ gateBase n K m' d' ∧
    gateBase n K m' d' ≤ 4 * gateBase n N m d := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have htop (j : ℕ) (hj : 1 ≤ j) : 2 ≤ 2*(n:ℝ)*j := by
    have hx : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [one_le_mul_of_one_le_of_one_le hn hx]
  have h1 := (by norm_num : (1:ℝ) ≤ 2).trans (htop N hN)
  have h2 := (by norm_num : (1:ℝ) ≤ 2).trans (htop K hK)
  have h0 := log_nonneg h1
  have h0' := log_nonneg h2
  have hx : (K:ℝ) ≤ 2*N := by exact_mod_cast hk
  have hy : (m':ℝ) ≤ 2*m := by exact_mod_cast hm
  have hz : (d':ℝ) ≤ 2*d := by exact_mod_cast hd
  have hL := log_factor (htop N hN) (zero_lt_one.trans_le h2) 1
    (by linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)])
  have hM := log_factor (show 2 ≤ 2+(m:ℝ)+d by
    linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) d])
    (by positivity : 0 < 2+(m':ℝ)+d') 1 (by linarith)
  norm_num at hL hM
  have hM0 := log_nonneg (show 1 ≤ 2+(m':ℝ)+d' by
    linarith [Nat.cast_nonneg (α := ℝ) m',Nat.cast_nonneg (α := ℝ) d'])
  unfold gateBase otherGates
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_le_mul hx hL h0' (by positivity),pow_le_pow_left₀ hM0 hM 2]

theorem gap_precision {W W' B B' : ℝ} (he : 0 < ε)
    (hw : 0 ≤ W) (hw' : 0 ≤ W') (hw1 : W' ≤ 32*W)
    (hb : 0 ≤ B) (hb' : 0 ≤ B') (hb1 : B' ≤ 4*B) :
    precision W' B' ε ≤ 8 * precision W B ε := by
  have hl := log_factor (le_add_of_nonneg_right
    (by positivity : 0 ≤ W*B/ε) : 2 ≤ 2+W*B/ε) (by positivity : 0 < 2+W'*B'/ε) 7 (by
      have hh := div_le_div_of_nonneg_right (mul_le_mul hw1 hb1 hb' (by positivity)) he.le
      rw [show 32*W*(4*B) / ε = 128*(W*B/ε) by ring] at hh
      linarith only [hh])
  norm_num at hl
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold precision
  apply Nat.ceil_le.mpr
  push_cast
  rw [div_le_iff₀ h2]
  linarith only [hl,(div_le_iff₀ h2).mp (Nat.le_ceil (log (2+W*B/ε) / log 2))]

/-- Compare actual charges on the recomputed mesh with upper bounds
expressed entirely in the original problem parameters. These uniform
factors are deliberately loose. -/
@[expose] def OriginalBudgets (s : Scheme) (K m' d' N m d n : ℕ)
    (C' S C R ε : ℝ) : Prop :=
  let W := work m C R ε
  let B := gateBase n N m d
  let l := precision W B ε
  let W' := work m' C' S ε
  let B' := gateBase n K m' d'
  let l' := precision W' B' ε
  W' ≤ 32*W ∧ B' ≤ 4*B ∧ l' ≤ 8*l ∧
  ∀ A gx gF : ℝ, 0 ≤ A → 0 ≤ gx → 0 ≤ gF →
    ∀ z : Charges K A (solverTerm s m' (upper s C') C' S ε) gx gF B' l',
      z.generatorCalls ≤ (A*overhead)*(32*W) ∧
      z.inputCalls ≤ (A*overhead)*(64*(N*W)) ∧
      z.rotations ≤ (A*overhead)*(128*(W*(N*gx+gF+B))) ∧
      z.cliffordT ≤ (A*overhead)*(524288*(W*(N*gx+gF+B*l^4)))

set_option maxHeartbeats 600000 in
theorem gap_transfer {K m' d' : ℕ} {C' : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hk : K ≤ 2*N) (hm : m' ≤ 2*m) (hd : d' ≤ 2*d)
    (hR : 0 < R) (hS : 0 < S) (hs : S < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hc : 1 ≤ C) (hc' : 1 ≤ C') (hh : C'^2 ≤ 16/7 * C^2)
    (res : Resources s n K m' d' (upper s C') C' S ε) :
    OriginalBudgets s K m' d' N m d n C' S C R ε := by
  let W := work m C R ε
  let W' := work m' C' S ε
  let B := gateBase n N m d
  let B' := gateBase n K m' d'
  let l := precision W B ε
  let l' := precision W' B' ε
  obtain ⟨hw,hw',hw1⟩ := gap_work hR hS hs he he1 hc hc' hh hm
  obtain ⟨hb,hb',hb1⟩ := gap_gates (n := n) hN hK hk hm hd
  have hl := gap_precision he hw hw' hw1 hb hb' hb1
  refine ⟨hw1,hb1,hl,?_⟩
  intro A gx gF ha hx hf z
  obtain ⟨q1,q2,q3,q4⟩ := res.2 A gx gF ha hx hf z
  have hA : 0 ≤ A*overhead := by unfold overhead; positivity
  have hKN : (K:ℝ) ≤ 2*N := by exact_mod_cast hk
  have hn := mul_le_mul_of_nonneg_right hKN hx
  have hnx := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hx
  have hll : (l':ℝ) ≤ 8*l := by exact_mod_cast hl
  change 0 ≤ W at hw
  change 0 ≤ B at hb
  change 0 ≤ B' at hb'
  change W' ≤ 32*W at hw1
  have hbl : B'*(l':ℝ)^4 ≤ (4*B)*(8*(l:ℝ))^4 :=
    mul_le_mul hb1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hll 4) (by positivity) (by positivity)
  have hr : K*gx+gF+B' ≤ 4*(N*gx+gF+B) := by
    change B' ≤ 4*B at hb1
    linarith only [hn,hnx,hf,hb1]
  have ht : K*gx+gF+B'*(l':ℝ)^4 ≤ 16384*(N*gx+gF+B*(l:ℝ)^4) := by
    linarith only [hn,hnx,hf,hbl]
  refine ⟨q1.trans (mul_le_mul_of_nonneg_left hw1 hA),
    q2.trans (mul_le_mul_of_nonneg_left ?_ hA),
    q3.trans (mul_le_mul_of_nonneg_left ?_ hA),
    q4.trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  · apply (mul_le_mul hKN hw1 hw' (by positivity)).trans
    change 2*(N:ℝ)*(32*W) ≤ 64*(N*W)
    exact le_of_eq (by ring)
  · apply (mul_le_mul hw1 hr (by positivity) (by positivity)).trans
    change 32*W*(4*(N*gx+gF+B)) ≤ 128*(W*(N*gx+gF+B))
    exact le_of_eq (by ring)
  · apply (mul_le_mul hw1 ht (by positivity) (by positivity)).trans
    change 32*W*(16384*(N*gx+gF+B*(l:ℝ)^4)) ≤ 524288*(W*(N*gx+gF+B*(l:ℝ)^4))
    exact le_of_eq (by ring)

open FisherKPP.LiftedGenerator in
/-- In the implemented operator only the scalar shift and lift scaling
change. The site operator is the very same gridSite. -/
theorem gap_operator (hD : 0 < D) (hR : 0 < R)
    (h : GapScale (gap n D a) g R S p) (N : ℕ) :
    G n N hD a (p^2) + (g-gap n D a) • 1 =
      diagPart (gridSite n hD a) + upperPart (√S) g + g • 1 := by
  have hh : (upperPart p (gap n D a) : Module.End ℝ (Lift ℂ n N)) = upperPart (√S) g := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    by_cases hi : i.val+1 < N
    · rw [upper_next _ _ _ _ hi,upper_next _ _ _ _ hi,tensorUpper,tensorUpper,h.coupling]
    · have hl : i.val+1 = N := by omega
      rw [upper_last _ _ _ _ hl,upper_last _ _ _ _ hl]
  rw [G,sqrt_sq (hR.trans h.strict).le,LiftedGenerator.H,LiftedGenerator.A,hh,add_assoc,← add_smul,
    show gap n D a + (g-gap n D a) = g by ring]

/-- The comparison uses the original least degree and the new least degree
on their respective meshes. -/
@[expose] def CertifiedRun (s : Scheme) (hD : 0 < D) (a T g R S p ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let N := order R ε
  let K := order S ε
  let A := normalization n N D a R
  let B := gapAlpha n K D a S g
  let m := ⌈T*A/budget s⌉₊
  let k := ⌈T*B/budget s⌉₊
  ∃ hK : NeZero K, letI := hK; ∃ d j,
    IsLeast {i | eligible s (accuracy R ε α₀) i} d ∧
    IsLeast {i | eligible s (accuracy S ε α₀) i} j ∧
    k ≤ 2*m ∧ j ≤ 2*d ∧
    GapMeshResult s k j T B (upper s (liftCost S K)) S ε α₀
      (g-gap n D a) K hD a (p^2) v u ∧
    OriginalBudgets s K k j N m d n (liftCost S K) S (liftCost R N) R ε

set_option maxHeartbeats 650000 in
theorem certified_run (s : Scheme) (hD : 0 < D) (hδ : 0 < gap n D a) (hR : 0 < R)
    (hr : R < 1) (h : GapScale (gap n D a) g R S p)
    (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 < T) (ha : 0 < α₀) (hav : α₀ ≤ transform n v 0)
    (hz : gap n D a-g ≤ 1/(8*T)) {M : ℝ} (hM : 0 < M) (hdef : R = β*M/gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (e : Solution D a β M v u) :
    CertifiedRun s hD a T g R S p ε α₀ v u := by
  unfold CertifiedRun
  intro N K A B m k
  have hc := sqrt_pos.mpr hR
  let γ := M / √R
  have hγ : 0 < γ := div_pos hM hc
  have hb : β*γ = √R * gap n D a := by
    rw [show γ = M / √R from rfl,← mul_div_assoc,div_eq_iff hc.ne']
    have hx := (eq_div_iff hδ.ne').mp hdef
    rw [← hx,mul_right_comm (√R),← sq,sq_sqrt hR.le]
  have hsol : Solution D a β (γ*√R) v u := by unfold γ; rw [div_mul_cancel₀ M hc.ne']; exact e
  have h1 := hav.trans (overlap D a 0 v)
  rw [heat_zero,hv1] at h1
  have hS := hR.trans_le h.ratio
  have hN : 1 ≤ N := order_pos hR hr he he1
  have hK : 1 ≤ K := order_pos hS h.small he he1
  let hK' : NeZero K := ⟨Nat.ne_of_gt hK⟩
  obtain ⟨_,d,_,_,hd,_⟩ := mesh_exists s T A (accuracy R ε α₀)
  obtain ⟨_,j,_,_,hj,_⟩ := mesh_exists s T B (accuracy S ε α₀)
  have mesh : Mesh s T B (accuracy S ε α₀) k j (T/k) := ⟨rfl,hj,rfl⟩
  have hα := gap_alpha_le hD hδ hR hr he he1 h
  have hm : k ≤ 2*m := gap_steps s hT hα
  obtain ⟨hl,hu,hΛ⟩ := gap_costs hR hr he he1 ha h
  have hdeg := gap_degree hΛ hd.1 hj
  have ho := gap_outcome hD hδ hR h he he1 hT ha h1 hz (N := K) rfl mesh
  obtain ⟨sim⟩ := gap_simulation (N := K) hD hδ hR hr h hγ hb hv hv1 hav hsol hT mesh
  have hp := gap_alpha_pos hD hδ h.pos K S
  have result := assemble_gap hD hS h.small hv1 hT hp he he1 ho sim
  refine ⟨hK',d,j,hd,hj,hm,hdeg,result,?_⟩
  exact gap_transfer hN hK (gap_orders hR hr he he1 h).2 hm hdeg hR hS h.small he he1
    (lift_bounds hR.le hr hN).1 (lift_bounds hS.le h.small hK).1 (hl.trans hu)
    (resources_of_budget ho.2.2.2.1)

/-- Algebra of the recomputed input and the coefficient in front of
the equal-pair restrictions. -/
theorem gap_units {M : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hR : 0 < R)
    (hb : R*δ = β*M) (h : GapScale δ g R S p) :
    let γ := √S*g/β
    0 < γ ∧ M/γ = √S ∧ β*γ/δ = p ∧ p = R/√S ∧ √S*g ≤ √R*δ := by
  intro γ
  have hS := hR.trans_le h.ratio
  have hg := h.pos
  have hγ : 0 < γ := by unfold γ; positivity
  have he : β*γ = p*δ := by unfold γ; rw [mul_div_cancel₀ _ hβ.ne',h.coupling]
  refine ⟨hγ,(div_eq_iff hγ.ne').mpr ?_,(div_eq_iff hδ.ne').mpr he,
    (eq_div_iff (sqrt_pos.mpr hS).ne').mpr h.input,?_⟩
  · apply mul_left_cancel₀ hβ.ne'
    rw [← hb,← h.input]
    calc
      p * √S * δ = √S*(p*δ) := by ring
      _ = β * (√S * γ) := by rw [← he]; ring
  · rw [← h.coupling]
    exact mul_le_mul_of_nonneg_right h.bound hδ.le

set_option maxHeartbeats 700000 in
/-- Reusing a certified gap estimate, from the original physical input.
Both methods approximate the same unique classical solution. -/
theorem certified_gap (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1)
    (hT : 0 < T) (he : 0 < ε) (he1 : ε ≤ 1)
    (ha : 0 < α₀) (hav : α₀ ≤ transform n (direction x) 0)
    (hg : 0 ≤ gap n D a - g)
    (hw : gap n D a - g ≤ min (1/(8*T)) ((gap n D a-β*‖x‖)/2)) :
    let δ := gap n D a
    let b := β*‖x‖
    let R := b/δ
    let S := b/g
    let p := √S*g/δ
    let γ := √S*g/β
    let N := order R ε
    let K := order S ε
    GapScale δ g R S p ∧
    (0 < γ ∧ ‖x‖/γ = √S ∧ β*γ/δ = p ∧ p = R/√S ∧ √S*g ≤ √R*δ) ∧
    √S*g = √(b*g) ∧
    (N ≤ K ∧ K ≤ 2*N) ∧ R^N ≤ 1/8 ∧ R^K ≤ S^K ∧ S^K ≤ ε/8 ∧
    (liftCost S K^2 ≤ 2/(1-R) ∧ 2/(1-R) ≤ 16/7 * liftCost R N^2 ∧
      accuracy S ε α₀ ≤ 32/7 * accuracy R ε α₀) ∧
    gapAlpha n K D a S g ≤ 2 * normalization n N D a R ∧
    (G n K hD a (p^2) + (g-δ) • 1 =
      LiftedGenerator.diagPart (gridSite n hD a) + LiftedGenerator.upperPart (√S) g + g • 1) ∧
    (∀ t : ℝ, 0 < t → t * gapAlpha n K D a S g ≤ 1 →
      TaylorLocal.PowerBound (t • (G n K hD a (p^2) + (g-δ) • 1)) (liftCost S K)) ∧
    (∀ t : ℝ, flow (G n K hD a (p^2) + (g-δ) • 1) t (initial K (√S) (direction x)) =
      exp (-(δ-g)*t) • changeLift (√S/√R) (trajectory hD a (√R) K (direction x) t)) ∧
    ∃ u : Curve n, Solution D a β ‖x‖ (direction x) u ∧ (∀ i, u 0 i = x i) ∧
      (∀ y : Curve n, Solution D a β ‖x‖ (direction x) y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
      0 < ‖embed (u T)‖ ∧
      CertifiedRun .taylor hD a T g R S p ε α₀ (direction x) u ∧
      CertifiedRun .chebyshev hD a T g R S p ε α₀ (direction x) u := by
  intro δ b R S p γ N K
  obtain ⟨hR,hv1,_,_,u,e,hstart,_,hu,hn,_⟩ :=
    FisherKPP.Physical.theorem11_3 x hx hne hD hβ hδ hr
  have hb : R*δ = β*‖x‖ := div_mul_cancel₀ _ hδ.ne'
  have hz := le_min_iff.mp hw
  have h : GapScale δ g R S p := by
    have h0 := certify_scale hδ (R := R) hR hr hg (by rw [hb]; exact hz.2)
    rw [hb] at h0
    exact h0
  have hS := hR.trans_le h.ratio
  have hM := norm_pos_iff.mpr hne
  have hv : ∀ i, 0 ≤ direction x i := fun i => mul_nonneg (inv_pos.mpr hM).le (hx i)
  have run (s : Scheme) := certified_run s hD hδ hR hr h he he1 hT ha hav hz.1
    hM rfl hv hv1 e
  refine ⟨h,gap_units hβ hδ hR hb h,?_,gap_orders hR hr he he1 h,?_,
    pow_le_pow_left₀ hR.le h.ratio K,truncation hS h.small he,gap_costs hR hr he he1 ha h,
    gap_alpha_le hD hδ hR hr he he1 h,gap_operator hD hR h K,?_,
    gap_shift hD hR h K (direction x),u,e,hstart,hu,(hn T hT.le).2.1,run .taylor,run .chebyshev⟩
  · have hh := h.root
    rw [hb] at hh
    exact hh
  · exact (truncation hR hr he).trans (by linarith only [he1])
  · intro t ht ht1
    let hK : NeZero K := ⟨(order_pos hS h.small he he1).ne'⟩
    exact (gap_euler hD hδ hR h ht ht1 (sub_nonpos.mpr h.lower)
      (by linarith only [h.twice])).2


#print axioms interval_gap
#print axioms GapScale
#print axioms certify_scale
#print axioms gap_orders
#print axioms cost_identity
#print axioms gap_costs
#print axioms changeLift
#print axioms change_block
#print axioms change_initial
#print axioms change_first
#print axioms change_generator
#print axioms change_flow
#print axioms gap_flow
#print axioms gap_shift
#print axioms gap_trajectory
#print axioms gapAlpha
#print axioms gap_alpha_pos
#print axioms gap_alpha_le
#print axioms gap_blocks
#print axioms certified_mesh_heat
#print axioms gap_simulation
#print axioms coupling_cost
#print axioms gap_euler
#print axioms gap_outcome
#print axioms GapMeshResult
#print axioms assemble_gap
#print axioms gap_degree
#print axioms gap_steps
#print axioms log_factor
#print axioms gap_work
#print axioms gateBase
#print axioms gap_gates
#print axioms gap_precision
#print axioms OriginalBudgets
#print axioms gap_transfer
#print axioms gap_operator
#print axioms CertifiedRun
#print axioms certified_run
#print axioms gap_units
#print axioms certified_gap

end
end
end FisherKPP.Physical
