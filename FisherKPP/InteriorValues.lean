module

public import FisherKPP.FixedDegree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import all FisherKPP.TaylorLocal
import all FisherKPP.ChebyshevLocal
import all FisherKPP.DirectDefect
import all FisherKPP.PoissonFour

/-!
# Interior values

Both rows act on the existing interval stacks. The error estimates concern
the unweighted trajectory. The Taylor estimates use the short step throughout.
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.TaylorLocal
open FisherKPP.ShiftRobustness FisherKPP.Theorem11_2
open FisherKPP.ChebyshevLocal (B)
open FisherKPP.DirectDefect (flow)
open FisherKPP.PoissonFour (orbitNorm orbit_shift orbit_generator)
open FisherKPP.Physical (flow_scale flow_combine reference_time)

namespace FisherKPP.InteriorValues
public section
noncomputable section

variable {r k : ℕ} {x θ C τ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A scalar Euclidean row acts coordinatewise on a stack of spatial vectors. -/
theorem row_bound {ι : Type*} [Fintype ι] (a : PiLp 2 (fun _ : ι => ℝ))
    (z : PiLp 2 (fun _ : ι => E)) :
    ‖∑ i, a i • z i‖ ≤ ‖a‖ * ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul]
  rw [PiLp.norm_eq_of_L2 a, PiLp.norm_eq_of_L2 z]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖a i‖) (fun i => ‖z i‖)

/-! ### Integrated Chebyshev coordinates -/

@[expose] def chebWeight (x : ℝ) (j : ℕ) : ℝ :=
  ((Polynomial.Chebyshev.T ℝ j).eval x - 1) / dyadic j

/-- The separate start slot has coefficient one. The remaining labels run from 1 to r. -/
@[expose] def chebRow (r : ℕ) (x : ℝ) : ChebyshevLocal.Stack ℝ r :=
  WithLp.toLp 2 (Sum.elim (fun _ => 1) (fun i : Fin r => chebWeight x (i.val+1)))

theorem chebWeight_eq (hx : x ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    chebWeight x j = (Real.cos ((j:ℝ) * Real.arccos x) - 1) / dyadic j := by
  have h : (Polynomial.Chebyshev.T ℝ j).eval x = Real.cos ((j:ℝ) * Real.arccos x) := by
    simpa only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast] using
      congrArg (fun z => (Polynomial.Chebyshev.T ℝ j).eval z) (Real.cos_arccos hx.1 hx.2).symm
  rw [chebWeight, h]

theorem chebRow_norm (r : ℕ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖chebRow r x‖ ≤ 3 := by
  have hs : ∑ i ∈ range r, (dyadic (i+1))⁻¹ ^ 2 ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ r))
      (fun _ _ _ => sq_nonneg _)).trans (scale_sum r)
  have h : 1 + ∑ i ∈ range r, ‖chebWeight x (i+1)‖^2 ≤ (3:ℝ)^2 := by
    have he (i : ℕ) : ‖chebWeight x (i+1)‖^2 ≤ 4 * (dyadic (i+1))⁻¹ ^ 2 := by
      have hi : 0 < dyadic (i+1) := by unfold dyadic; positivity
      rw [show (4:ℝ) = 2^2 by norm_num, ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [chebWeight_eq hx, Real.norm_eq_abs, abs_div, abs_of_pos hi, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hi).le
      exact (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _) le_rfl).trans (by norm_num))
    have hu := sum_le_sum (s := range r) fun i _ => he i
    rw [← mul_sum] at hu
    linarith only [hu, hs]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simpa [chebRow, ← Fin.sum_univ_eq_sum_range] using h

/-- Evaluation of any anchored polynomial, including both endpoints. -/
theorem cheb_eval (r : ℕ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : E) (c : ℕ → E) :
    ∑ i, chebRow r x i • Sum.elim (fun _ : Unit => v) (fun j : Fin r => c (j.val+1)) i =
      ChebyshevLocal.profile r v c (Real.arccos x) := by
  rw [Fintype.sum_sum_type, ChebyshevLocal.profile, ← Fin.sum_univ_eq_sum_range]
  simp [chebRow, chebWeight_eq hx]

section Chebyshev
variable [FiniteDimensional ℝ E] {H : Module.End ℝ E}

/-- On the solved stack the row is the partial transfer, for any interval start. -/
theorem cheb_stack_eval (a : ChebyshevLocal.Analysis r τ C H)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : E) :
    ∑ i, chebRow r x i • ChebyshevLocal.stackMap a v i =
      ChebyshevLocal.transfer a (Real.arccos x) v :=
  cheb_eval r hx v (ChebyshevLocal.homogeneous a v)

theorem cheb_start (a : ChebyshevLocal.Analysis r τ C H) (v : E) :
    ∑ i, chebRow r 1 i • ChebyshevLocal.stackMap a v i = v := by
  have hx : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [cheb_stack_eval a hx, Real.arccos_one]
  exact ChebyshevLocal.profile_start r v (ChebyshevLocal.homogeneous a v)

/-- At x = −1 the solved row agrees with the endpoint used in the history. -/
theorem cheb_end (a : ChebyshevLocal.Analysis r τ C H) (v : E) :
    ∑ i, chebRow r (-1) i • ChebyshevLocal.stackMap a v i =
      endpoint .chebyshev r v (ChebyshevLocal.homogeneous a v) := by
  have hx : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [cheb_stack_eval a hx, Real.arccos_neg_one]
  exact ChebyshevLocal.profile_end r v (ChebyshevLocal.homogeneous a v)

/-- The coordinate x runs from 1 to −1. The physical time advances by (1−x)τ/2. -/
theorem cheb_error (hr : 4 ≤ r) (hc : 1 ≤ C)
    (hb : PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) (y₀ : E) :
    let a := PoissonFour.chebyshevAnalysis hr hc hb hl
    let v := (ChebyshevLocal.transfer a Real.pi ^ j) y₀
    ‖(∑ i, chebRow r x i • ChebyshevLocal.stackMap a v i) -
      flow H (((j:ℝ) + (1-x)/2) * τ) y₀‖ ≤ FixedDegree.cheb r * (C * ‖y₀‖) := by
  intro a v
  have he : a.R (Real.arccos x) ((a.R Real.pi ^ j) y₀) =
      flow H (((j:ℝ) + (1-x)/2) * τ) y₀ := by
    change flow (B τ H) (Real.cos (Real.arccos x)-1) ((reference .chebyshev τ H ^ j) y₀) = _
    rw [Real.cos_arccos hx.1 hx.2, reference_time, B, flow_scale, flow_combine,
      show (x-1)*(-τ/2) + (j:ℝ)*τ = (j+(1-x)/2)*τ by ring1]
  rw [cheb_stack_eval a hx v, ← he]
  exact FixedDegree.cheb_error a j y₀ (Real.arccos x)

end Chebyshev

/-! ### Scaled Taylor stages -/

@[expose] def taylorRow (k : ℕ) (θ : ℝ) : Stack ℝ k :=
  WithLp.toLp 2 fun j : Fin (k+1) => θ^j.val / s j.val

theorem taylorRow_zero (k : ℕ) (θ : ℝ) : taylorRow k θ 0 = 1 := by
  change θ^0 / s 0 = 1
  rw [s_zero, pow_zero, div_one]

theorem taylorRow_norm (k : ℕ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    ‖taylorRow k θ‖ ≤ Real.sqrt 2 := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs := scale_sum k
  rw [← Fin.sum_univ_eq_sum_range] at hs
  apply le_trans _ hs
  apply sum_le_sum
  intro i _
  change ‖θ^i.val / s i.val‖^2 ≤ (s i.val)⁻¹ ^ 2
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hθ.1 _) (s_pos _).le), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_pos.mpr (s_pos _)).le (pow_le_one₀ hθ.1 hθ.2)

theorem stage_scale (X : Module.End ℝ E) (θ : ℝ) (v : E) (j : ℕ) :
    stage (θ • X) j v = θ^j • stage X j v := by
  induction j with
  | zero => simp only [stage, pow_zero, one_smul]
  | succ j ih =>
    rw [stage_step, ih, LinearMap.smul_apply, map_smul, stage_step, smul_smul θ,
      pow_succ' θ, smul_comm (TaylorLocal.alpha (j+1))]

/-- Applying the row to the zero-residual stages evaluates Pₖ(θX) at the start. -/
theorem taylor_eval (X : Module.End ℝ E) (k : ℕ) (θ : ℝ) (v : E) :
    ∑ i, taylorRow k θ i • stackMap X k v i = Q (θ • X) k 0 v := by
  rw [← homogeneous_endpoint θ X k v, endpoint_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change (θ^i.val / s i.val) • stage X i.val v = _
  rw [scaled, join_stage, stage_scale, smul_smul, div_eq_inv_mul]

/-! ### The short step

Here L = −X, so the orbit seminorm is the supremum over powers of I + X.
The exact advance is flow L (−θ). The same seminorm is used for every θ.
-/

variable {L : Module.End ℝ E}

/-- I + θX is a convex combination of I and I + X. Apply the endpoint
expansion in powers of this combination in the original dagger norm. -/
theorem fractional_contract (hb : PowerBound (-L) C) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (v : E) :
    dagger (-L) (Q (θ • (-L)) k 0 v) ≤ dagger (-L) v := by
  let p := orbitNorm hb
  have hv (w : E) : p (V (θ • (-L)) w) ≤ p w := by
    have he : V (θ • (-L)) w = (1-θ) • w + θ • V (-L) w := by
      simp only [V, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
        sub_smul, one_smul, smul_add]
      abel
    rw [he]
    apply (map_add_le_add p _ _).trans
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
      Real.norm_of_nonneg hθ.1]
    have h : p (V (-L) w) ≤ p w := orbit_shift hb w
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hθ.1)).trans_eq (by ring1)
  obtain ⟨hn, hs⟩ := taylorEndpoint_coefficients (Nat.zero_le k)
  apply ciSup_le
  intro n
  rw [Q_expansion, map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (k-0+1), taylorCoeff k 0 i * dagger (-L) v := by
      refine sum_le_sum fun i hi => ?_
      rw [map_smul, norm_smul, Real.norm_of_nonneg (hn i hi)]
      exact mul_le_mul_of_nonneg_left ((orbit_le hb n _).trans (iterate hv i v)) (hn i hi)
    _ = _ := by rw [← sum_mul, hs, one_mul]

variable [FiniteDimensional ℝ E]

/-- The unshifted integral remainder rescales to θX. Retaining the
omitted power allows the same lemma to control the endpoint sum. -/
theorem fractional_remainder (hb : PowerBound (-L) C)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (v : E) :
    dagger (-L) (Q (θ • (-L)) k 0 v - flow L (-θ) v) ≤
      1 / ((k+1).factorial:ℝ) * dagger (-L) ((L^(k+1)) v) := by
  let p := orbitNorm hb
  have he (t : ℝ) : flow (-(θ • (-L))) t = flow L (t*θ) := by
    rw [smul_neg, neg_neg, flow_scale]
  have hf (t : ℝ) (ht : t ≤ 0) (w : E) : p (flow (-(θ • (-L))) t w) ≤ p w := by
    rw [he, ← neg_neg (t*θ)]
    exact PoissonFour.flow_contract (q := p) (dagger_le hb) (orbit_shift hb)
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht hθ.1)) w
  have h := LongTaylor.sharp_remainder (q := p) (θ • (-L)) hf v k
  rw [he, neg_one_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [smul_neg, ← neg_smul, smul_pow, LinearMap.smul_apply, map_smul_eq_mul,
    norm_pow, Real.norm_eq_abs, abs_neg, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (apply_nonneg p _) (pow_le_one₀ hθ.1 hθ.2)

theorem exact_sample_remainder (hb : PowerBound (-L) C)
    (hl : ∀ w, ‖L w‖ ≤ ‖w‖) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (k j : ℕ) (y₀ : E) :
    let w := (exactStep L ^ j) y₀
    dagger (-L) (Q (θ • (-L)) k 0 w - flow L (-θ) w) ≤
      C * ‖y₀‖ / ((k+1).factorial:ℝ) := by
  intro w
  have hw : orbitNorm hb w ≤ orbitNorm hb y₀ := by
    unfold w
    rw [exact_power]
    exact PoissonFour.flow_contract (q := orbitNorm hb) (dagger_le hb) (orbit_shift hb)
      (Nat.cast_nonneg j) y₀
  apply (fractional_remainder hb hθ k w).trans
  rw [one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((iterate (orbit_generator hb hl) (k+1) w).trans (hw.trans (dagger_le hb y₀))) (by positivity)

/-- The unperturbed endpoint estimate in the dagger norm, including k = 3.
Factor the omitted power through L⁴ to use order-four smoothing. -/
theorem endpoint_error (hk : 3 ≤ k) (hc : 1 ≤ C) (hb : PowerBound (-L) C)
    (hl : ∀ w, ‖L w‖ ≤ ‖w‖) (j : ℕ) (y₀ : E) :
    dagger (-L) ((Q (-L) k 0 ^ j) y₀ - (exactStep L ^ j) y₀) ≤
      5 / ((k+1).factorial:ℝ) * dagger (-L) y₀ := by
  let p := orbitNorm hb
  let P := Q (-L) k 0
  let Y := exactStep L
  let c := 1 / ((k+1).factorial:ℝ)
  have hc' : 0 ≤ c := by unfold c; positivity
  have hd (w : E) : p (P w - Y w) ≤ c * p ((L^4) w) := by
    have h := fractional_remainder hb (θ := 1) ⟨zero_le_one, le_rfl⟩ k w
    rw [one_smul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hc'
    rw [show L^(k+1) = L^(k+1-4)*L^4 by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      mul_apply_eq_comp]
    exact iterate (orbit_generator hb hl) _ _
  have ht : p ((P^j) y₀ - (Y^j) y₀) ≤
      c * ∑ i ∈ range j, p ((L^4) ((Y^i) y₀)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : (P^(j+1)) y₀ - (Y^(j+1)) y₀ =
          P ((P^j) y₀ - (Y^j) y₀) + (P ((Y^j) y₀) - Y ((Y^j) y₀)) := by
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
          sub_add_sub_cancel]
      rw [he, sum_range_succ, mul_add]
      apply (map_add_le_add p _ _).trans
      exact add_le_add ((Q_contract hb (Nat.zero_le k) _).trans ih) (hd _)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (taylor_smoothing hb hl hc j y₀) hc').trans_eq
  change c * (5 * p y₀) = 5 / ((k+1).factorial:ℝ) * p y₀
  unfold c
  ring1

/-- Split at the fractional polynomial applied to the exact start.
The conversion from the orbit norm to the Euclidean bound costs C once. -/
theorem interior_error (hk : 3 ≤ k) (hc : 1 ≤ C) (hb : PowerBound (-L) C)
    (hl : ∀ w, ‖L w‖ ≤ ‖w‖) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (j : ℕ) (y₀ : E) :
    dagger (-L) (Q (θ • (-L)) k 0 ((Q (-L) k 0 ^ j) y₀) -
      flow L (-θ) ((exactStep L ^ j) y₀)) ≤ 6 * C * ‖y₀‖ / ((k+1).factorial:ℝ) := by
  let v := (Q (-L) k 0 ^ j) y₀
  let w := (exactStep L ^ j) y₀
  let P := Q (θ • (-L)) k 0
  have hp : dagger (-L) (P (v-w)) ≤ 5 / ((k+1).factorial:ℝ) * (C * ‖y₀‖) :=
    (fractional_contract hb hθ k (v-w)).trans ((endpoint_error hk hc hb hl j y₀).trans
      (mul_le_mul_of_nonneg_left (dagger_le hb y₀) (by positivity)))
  have he : P v - flow L (-θ) w = P (v-w) + (P w - flow L (-θ) w) := by
    rw [map_sub, sub_add_sub_cancel]
  change orbitNorm hb (P v - flow L (-θ) w) ≤ _
  rw [he]
  apply (map_add_le_add (orbitNorm hb) _ _).trans
  exact (add_le_add hp (exact_sample_remainder hb hl hθ k j y₀)).trans_eq (by ring1)

/-- The row acts directly on the scaled stages of the j-th numerical start. -/
theorem taylor_error {H : Module.End ℝ E} (hk : 3 ≤ k) (hc : 1 ≤ C)
    (hb : PowerBound (τ • H) C) (hs : ∀ w, ‖(τ • H) w‖ ≤ ‖w‖)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (j : ℕ) (y₀ : E) :
    let X := τ • H
    let v := (Q X k 0 ^ j) y₀
    ‖(∑ i, taylorRow k θ i • stackMap X k v i) - flow H (((j:ℝ)+θ)*τ) y₀‖ ≤
      6 * C * ‖y₀‖ / ((k+1).factorial:ℝ) := by
  intro X v
  have hb' : PowerBound (-(-X)) C := by rw [neg_neg]; exact hb
  have hl (w : E) : ‖(-X) w‖ ≤ ‖w‖ := by rw [LinearMap.neg_apply, norm_neg]; exact hs w
  have h := interior_error hk hc hb' hl hθ j y₀
  rw [neg_neg] at h
  have he : flow (-X) (-θ) ((exactStep (-X) ^ j) y₀) = flow H (((j:ℝ)+θ)*τ) y₀ := by
    change flow (-(τ • H)) (-θ) ((reference .taylor τ H ^ j) y₀) = _
    rw [reference_time, ← neg_smul, flow_scale, flow_combine,
      show -θ * -τ + (j:ℝ)*τ = (j+θ)*τ by ring1]
  rw [taylor_eval, ← he]
  exact (norm_le_dagger hb _).trans h

/-- On the manuscript's short grid mesh, derive both operator hypotheses
from the generator and recover the degree floor from the Taylor test. -/
theorem short_mesh {n N m : ℕ} [NeZero n] [NeZero N] {D a R T Λ : ℝ}
    (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a) (hR : 0 ≤ R) (hr : R < 1)
    (hT : 0 < T) (hm : Mesh .taylor T (normalization n N D a R) Λ m k τ)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (j : ℕ) (y₀ : LiftedGenerator.Lift ℂ n N) :
    let H := G n N hD a R
    let X := τ • H
    let v := (Q X k 0 ^ j) y₀
    ‖(∑ i, taylorRow k θ i • stackMap X k v i) - flow H (((j:ℝ)+θ)*τ) y₀‖ ≤
      6 * liftCost R N * ‖y₀‖ / ((k+1).factorial:ℝ) := by
  obtain ⟨ha, hn⟩ := normalized N hD hδ R
  obtain ⟨_, _, ht, hs⟩ := mesh_bounds hm hT ha
  have hb : PowerBound ((τ / budget .taylor) • G n N hD a R) (liftCost R N) := by
    rw [G, LiftedGenerator.H_eq_generator hD (Real.sqrt_nonneg R) hδ.le]
    exact ShiftedPower.power_on_mesh (GridSpectrum.gridSite n hD a) N hδ.le hR
      hm hT ha (LiftedGenerator.generator_bound hD hδ.le R)
  rw [budget, div_one] at hb
  have hk : 3 ≤ k := hm.2.1.1.1
  have hc := (lift_bounds hR hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  exact taylor_error hk hc hb (step_small ht.le hs hn) hθ j y₀

#print axioms row_bound
#print axioms chebWeight
#print axioms chebRow
#print axioms chebWeight_eq
#print axioms chebRow_norm
#print axioms cheb_eval
#print axioms cheb_stack_eval
#print axioms cheb_start
#print axioms cheb_end
#print axioms cheb_error
#print axioms taylorRow
#print axioms taylorRow_zero
#print axioms taylorRow_norm
#print axioms stage_scale
#print axioms taylor_eval
#print axioms fractional_contract
#print axioms fractional_remainder
#print axioms exact_sample_remainder
#print axioms endpoint_error
#print axioms interior_error
#print axioms taylor_error
#print axioms short_mesh

end
end
end FisherKPP.InteriorValues
