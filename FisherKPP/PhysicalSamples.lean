module

public import FisherKPP.PhysicalTrajectory
public import FisherKPP.ShiftRobustness
import all FisherKPP.TensorFlow
import all FisherKPP.GridSpectrum

/-!
# Exact heat flow and physical sampling times
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


open FisherKPP.ShiftRobustness FisherKPP.Stages FisherKPP.TrialHistory
open FisherKPP.DirectDefect (flow)
variable {n m : ℕ} {D a β γ c t τ : ℝ} {v : Sites ℝ n} {u : Curve n}

/-- Change physical units once, before the common shift. -/
theorem rescale (hγ : 0 < γ) (e : Solution D a β (γ*c) v u) :
    Solution D a (β*γ) c v (fun s i => γ⁻¹ * u s i) := by
  refine ⟨fun i => continuous_const.mul (e.cont i),fun i => ?_,fun s hs i => ?_⟩
  · rw [e.start]; field_simp
  · convert (e.diff s hs i).const_mul γ⁻¹ using 1
    rw [row_mul]
    field_simp

section Grid
variable [NeZero n]

theorem heat_flow (D a t : ℝ) (v : Sites ℝ n) :
    heat D a t v = flow (grid D a + gap n D a • 1) t v := by
  let y := fun s => (WithLp.toLp 2 (linear D a 1 v s) : Sites ℝ n)
  have hy : ∀ s, HasDerivAt y (grid D a (y s)) s := fun s =>
    lp_deriv fun i => linear_deriv D a 1 v s i
  have he := identify (grid D a) y hy t
  have h0 : y 0 = v := by
    apply PiLp.ext
    intro i
    change linear D a 1 v 0 i = _
    rw [linear_heat,heat_zero,mul_zero,neg_zero,exp_zero,one_mul,one_mul]
  rw [h0] at he
  have h := shifted_flow (grid (W := ℝ) (n := n) D a) (-(gap n D a)) t
  rw [neg_smul,sub_neg_eq_add,neg_mul_neg,mul_comm t] at h
  rw [h,smul_apply,he]
  apply PiLp.ext
  intro i
  change heat D a t v i = exp (gap n D a*t) * linear D a 1 v t i
  rw [linear_heat,one_mul,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem mode_min (i : Fin n) : amplitude n * sin (π / q n) ≤ mode (0:Fin n) i := by
  have hq := q_pos n
  have hl : π / q n ≤ phase i := by
    apply div_le_div_of_nonneg_right _ hq.le
    exact le_mul_of_one_le_left pi_pos.le (by norm_cast; omega)
  have hu : phase i + π / q n ≤ π := by
    rw [phase,← add_div,div_le_iff₀ hq]
    have he : (↑(i.val+1:ℕ):ℝ)+1 ≤ q n := by unfold q; norm_cast; omega
    linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]
  rw [mode_symm]
  change _ ≤ amplitude n * sin (phase i * (↑((0:Fin n).val+1:ℕ):ℝ))
  rw [Fin.val_zero,zero_add,Nat.cast_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have h0 : -(π/2) ≤ π/q n := (neg_nonpos.mpr (by positivity : 0 ≤ π/2)).trans (by positivity)
  rcases le_total (phase i) (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two h0 h hl
  · rw [← sin_pi_sub (phase i)]
    exact sin_le_sin_of_le_of_le_pi_div_two h0 (by linarith only [h]) (by linarith only [hu])

theorem safe_overlap (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) :
    0 < amplitude n * sin (π/q n) ∧ amplitude n * sin (π/q n) ≤ transform n v 0 := by
  have hp : 0 < amplitude n * sin (π/q n) := by
    have h := principal_pos (0:Fin n)
    simpa only [mode,PiLp.toLp_apply,GridSpectrum.sample,phase,Fin.val_zero,
      zero_add,Nat.cast_one,one_mul,mul_one] using h
  have h1 : (1:ℝ) ≤ ∑ i, v i := by
    have he := PiLp.norm_sq_eq_of_L2 _ v
    rw [hv1,one_pow] at he
    rw [he]
    apply sum_le_sum
    intro i _
    have hh := PiLp.norm_apply_le v i
    rw [Real.norm_of_nonneg (hv i),hv1] at hh
    rw [Real.norm_of_nonneg (hv i),sq]
    exact mul_le_of_le_one_right (hv i) hh
  refine ⟨hp,(le_mul_of_one_le_right hp.le h1).trans ?_⟩
  rw [mul_sum,transform,action_apply]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mode_min i) (hv i)

end Grid

section Times
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flow_combine (L : E →ₗ[ℝ] E) (t s : ℝ) (v : E) :
    flow L t (flow L s v) = flow L (t+s) v := by
  let := FiniteDimensional.completeSpace ℝ E
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) :=
    NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  unfold flow
  rw [add_smul,NormedSpace.exp_add_of_commute
    (((Commute.refl L.toContinuousLinearMap).smul_left t).smul_right s)]
  rfl

theorem flow_scale (L : E →ₗ[ℝ] E) (t r : ℝ) :
    flow (r • L) t = flow L (t*r) := by
  have h : (r • L).toContinuousLinearMap = r • L.toContinuousLinearMap := by exact ContinuousLinearMap.ext fun _ => rfl
  rw [flow,flow,h,smul_smul]

theorem reference_time (s : Scheme) (τ : ℝ) (L : E →ₗ[ℝ] E) (i : ℕ) (v : E) :
    (reference s τ L ^ i) v = flow L (i*τ) v := by
  have he : reference s τ L = exactStep (-(τ • L)) := by
    cases s with
    | taylor => rfl
    | chebyshev =>
      rw [reference,exactStep,FisherKPP.DirectDefect.transfer,FisherKPP.ChebyshevLocal.B,
        cos_pi,← neg_smul,flow_scale,flow_scale,show (-1-1)*(-τ/2) = (-1)*(-τ) by ring1]
  rw [he,exact_power,← neg_smul,flow_scale,neg_mul_neg]

theorem sample_time (s : Scheme) (ht : 0 < τ) (L : E →ₗ[ℝ] E) (i : ℕ) (θ : ℝ) (v : E) :
    ∃ u, (i:ℝ)*τ ≤ u ∧ u ≤ (i+1:ℝ)*τ ∧
      FisherKPP.ShiftRobustness.sample s τ L i θ v = flow L u v := by
  cases s with
  | taylor => exact ⟨_,le_rfl,by linarith,reference_time .taylor τ L i v⟩
  | chebyshev =>
    refine ⟨(cos θ-1)*(-τ/2)+i*τ,?_,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right (cos_le_one θ) ht.le]
    · linarith only [mul_le_mul_of_nonneg_right (neg_one_le_cos θ) ht.le]
    · change flow (FisherKPP.ChebyshevLocal.B τ L) (cos θ-1)
        ((reference .chebyshev τ L ^ i) v) = _
      rw [reference_time,FisherKPP.ChebyshevLocal.B,flow_scale,flow_combine]

end Times

#print axioms rescale
#print axioms heat_flow
#print axioms mode_min
#print axioms safe_overlap
#print axioms flow_combine
#print axioms flow_scale
#print axioms reference_time
#print axioms sample_time

end
end
end FisherKPP.Physical
