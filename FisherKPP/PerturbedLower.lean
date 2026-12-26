module

public import FisherKPP.LiftedGenerator

/-!
# Perturbation lower bound immediately after Theorem 11.2
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FisherKPP.TrialHistory FisherKPP.InverseBounds
open FisherKPP.Stages (clock clock_weights Mesh mesh_bounds)
open FisherKPP.LiftedGenerator (Lift H starMode stationary)

namespace FisherKPP.PerturbedLower
public section
noncomputable section

variable {s : Scheme} {m d n N : ℕ} {ω : ℕ → ℝ} {T τ ζ D a R Λ : ℝ}

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F P : Module.End ℝ V} {u : V}
    {e : History V m d ≃L[ℝ] History V m d}

/-- Evaluate the perturbed map on the original stationary mode. -/
theorem residual (P : Module.End ℝ V) (hu : F u = 0) : (F + P) u = P u := by
  rw [LinearMap.add_apply, hu, zero_add]

/-- The unit mode is a test vector for the variational minimum.
It need not minimize the perturbed residual. -/
theorem sigma_le_residual (P : Module.End ℝ V) (hu : ‖u‖ = 1) (hFu : F u = 0) :
    sigmaMin (F + P) ≤ ‖P u‖ := by
  have hmem : ‖P u‖ ∈ (fun v : V => ‖(F + P) v‖) '' Metric.sphere (0 : V) 1 :=
    ⟨u, by simpa [Metric.mem_sphere] using hu, congrArg norm (residual P hFu)⟩
  exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩ hmem

theorem scalar_residual (ζ : ℝ) (hu : ‖u‖ = 1) :
    ‖(ζ • (1 : Module.End ℝ V)) u‖ = |ζ| := by
  rw [LinearMap.smul_apply, one_apply_eq_self, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- The shared tolerance uses b_T = 2 and b_C = 1/2.
This equivalence concerns the two sufficient tests only. -/
theorem shared_test_iff {C : ℝ} (hT : 0 < T) (hC : 0 < C) :
    (∀ s : Scheme, b s * T * C * |ζ| ≤ 1) ↔ |ζ| ≤ 1 / (2 * T * C) := by
  rw [le_div_iff₀' (by positivity : 0 < 2 * T * C)]
  refine ⟨fun h => h .taylor, fun h s => ?_⟩
  have hb : b s ≤ 2 := by cases s <;> norm_num [b]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hT.le) hC.le)
    (abs_nonneg ζ)).trans h

variable [Nontrivial V] [FiniteDimensional ℝ V]

/-- The perturbation claim for either history and any admissible weights.
Invertibility of the perturbed history is precisely the equivalence e. -/
theorem perturbation_lower (hL : Represents s ω τ (F + P) e)
    (hT : T = (m : ℝ) * τ) (hTpos : 0 < T) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1)
    (hu : ‖u‖ = 1) (hFu : F u = 0)
    (hP : b s * T * clockCost ω m * ‖P u‖ ≤ 1) :
    (m : ℝ) * clockCost ω m ≤ inverseNorm e := by
  have hb : 0 < b s := by cases s <;> norm_num [b]
  have hc := clockCost_pos ω hm hω
  apply (inverse_lower_bounds hL hT hTpos hm hd hω hEnd).2.2
  exact (mul_le_mul_of_nonneg_left (sigma_le_residual P hu hFu)
    (mul_pos (mul_pos hb hTpos) hc).le).trans hP

/-- One scalar-shift criterion valid for both schemes, including equality. -/
theorem scalar_lower (hL : Represents s ω τ (F + ζ • (1 : Module.End ℝ V)) e)
    (hT : T = (m : ℝ) * τ) (hTpos : 0 < T) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hω : ∀ i, 1 ≤ i → i ≤ m → 0 < ω i ∧ ω i ≤ 1) (hEnd : ω m = 1)
    (hu : ‖u‖ = 1) (hFu : F u = 0)
    (hζ : |ζ| ≤ 1 / (2 * T * clockCost ω m)) :
    (m : ℝ) * clockCost ω m ≤ inverseNorm e := by
  apply perturbation_lower hL hT hTpos hm hd hω hEnd hu hFu
  rw [scalar_residual ζ hu]
  exact (shared_test_iff hTpos (clockCost_pos ω hm hω)).mpr hζ s

end General

section Concrete
variable [NeZero n] [NeZero N]
    {e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d}

/-- The canonical lift at c = √R. Neither the mesh nor the degree
needs to be changed to evaluate the residual on u_*. -/
theorem lifted_residual (hD : 0 < D) (a R : ℝ) (P : Module.End ℝ (Lift ℂ n N)) :
    (H (W := ℂ) (n := n) (N := N) hD a (Real.sqrt R) + P) (starMode n N) = P (starMode n N) ∧
    sigmaMin (H hD a (Real.sqrt R) + P) ≤ ‖P (starMode n N)‖ := by
  obtain ⟨hu, hHu⟩ := stationary n N hD a (Real.sqrt R)
  exact ⟨residual P hHu, sigma_le_residual P hu hHu⟩

/-- Theorem 11.2's dyadic clock with the actual ordered tensor lift.
P is arbitrary away from u_*. -/
theorem lifted_lower (hD : 0 < D) (P : Module.End ℝ (Lift ℂ n N))
    (hL : Represents s (clock m) τ (H hD a (Real.sqrt R) + P) e)
    (hT : T = (m : ℝ) * τ) (hTpos : 0 < T) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hP : b s * T * clockCost (clock m) m * ‖P (starMode n N)‖ ≤ 1) :
    (m : ℝ) * clockCost (clock m) m ≤ inverseNorm e := by
  obtain ⟨hu, hHu⟩ := stationary n N hD a (Real.sqrt R)
  obtain ⟨hω, hEnd⟩ := clock_weights m
  exact perturbation_lower hL hT hTpos hm hd hω hEnd hu hHu hP

theorem lifted_scalar_lower (hD : 0 < D)
    (hL : Represents s (clock m) τ
      (H hD a (Real.sqrt R) + ζ • (1 : Module.End ℝ (Lift ℂ n N))) e)
    (hT : T = (m : ℝ) * τ) (hTpos : 0 < T) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hζ : |ζ| ≤ 1 / (2 * T * clockCost (clock m) m)) :
    (m : ℝ) * clockCost (clock m) m ≤ inverseNorm e := by
  obtain ⟨hu, hHu⟩ := stationary n N hD a (Real.sqrt R)
  obtain ⟨hω, hEnd⟩ := clock_weights m
  exact scalar_lower hL hT hTpos hm hd hω hEnd hu hHu hζ

omit [NeZero N] in
/-- Recover the timing hypotheses, including m ≥ 1 and d ≥ 1, directly
from the verified definitions of cmp:T and cmp:C. -/
private theorem timing (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a)
    (hT : 0 < T)
    (mesh : Mesh s T (LiftedGenerator.alpha n N D a (Real.sqrt R)) Λ m d τ) :
    T = (m : ℝ) * τ ∧ 1 ≤ m ∧ 1 ≤ d := by
  have ha := LiftedGenerator.alpha_pos N hD (Real.sqrt_nonneg R) hδ
  obtain ⟨hm, hd, _, _⟩ := mesh_bounds mesh hT ha
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  exact ⟨by rw [mesh.2.2, mul_div_cancel₀ _ hm'.ne'], hm, hd⟩

/-- The general perturbation bound on either mesh, in the unnormalized
and normalized forms used at the end of cmp:main. -/
theorem on_mesh (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a) (hT : 0 < T)
    (mesh : Mesh s T (LiftedGenerator.alpha n N D a (Real.sqrt R)) Λ m d τ)
    (P : Module.End ℝ (Lift ℂ n N))
    (hL : Represents s (clock m) τ (H hD a (Real.sqrt R) + P) e)
    (hP : b s * T * clockCost (clock m) m * ‖P (starMode n N)‖ ≤ 1) :
    (m : ℝ) * clockCost (clock m) m ≤ inverseNorm e ∧
    1 ≤ inverseNorm e / ((m : ℝ) * clockCost (clock m) m) := by
  obtain ⟨ht, hm, hd⟩ := timing hD hδ hT mesh
  have h := lifted_lower hD P hL ht hT hm hd hP
  have hp := mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    (clockCost_pos (clock m) hm (clock_weights m).1)
  exact ⟨h, (one_le_div hp).mpr h⟩

theorem scalar_on_mesh (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a) (hT : 0 < T)
    (mesh : Mesh s T (LiftedGenerator.alpha n N D a (Real.sqrt R)) Λ m d τ)
    (hL : Represents s (clock m) τ
      (H hD a (Real.sqrt R) + ζ • (1 : Module.End ℝ (Lift ℂ n N))) e)
    (hζ : |ζ| ≤ 1 / (2 * T * clockCost (clock m) m)) :
    (m : ℝ) * clockCost (clock m) m ≤ inverseNorm e := by
  obtain ⟨ht, hm, hd⟩ := timing hD hδ hT mesh
  exact lifted_scalar_lower hD hL ht hT hm hd hζ

/-- A single real error ζ for both discretizations. Their interval counts,
degrees and step lengths may differ. Use the larger of the two clock costs. -/
theorem both_scalar {mT mC k r : ℕ} {τT τC : ℝ}
    {eT : History (Lift ℂ n N) mT k ≃L[ℝ] History (Lift ℂ n N) mT k}
    {eC : History (Lift ℂ n N) mC r ≃L[ℝ] History (Lift ℂ n N) mC r}
    (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a) (hT : 0 < T)
    (mt : Mesh .taylor T (LiftedGenerator.alpha n N D a (Real.sqrt R)) Λ mT k τT)
    (mc : Mesh .chebyshev T (LiftedGenerator.alpha n N D a (Real.sqrt R)) Λ mC r τC)
    (ht : Represents .taylor (clock mT) τT
      (H hD a (Real.sqrt R) + ζ • (1 : Module.End ℝ (Lift ℂ n N))) eT)
    (hc : Represents .chebyshev (clock mC) τC
      (H hD a (Real.sqrt R) + ζ • (1 : Module.End ℝ (Lift ℂ n N))) eC)
    (hζ : |ζ| ≤ 1 / (2 * T * max (clockCost (clock mT) mT) (clockCost (clock mC) mC))) :
    (mT : ℝ) * clockCost (clock mT) mT ≤ inverseNorm eT ∧
    (mC : ℝ) * clockCost (clock mC) mC ≤ inverseNorm eC := by
  have htp := clockCost_pos (clock mT) (timing hD hδ hT mt).2.1 (clock_weights mT).1
  have hcp := clockCost_pos (clock mC) (timing hD hδ hT mc).2.1 (clock_weights mC).1
  have h2 : 0 < 2 * T := by positivity
  exact ⟨scalar_on_mesh hD hδ hT mt ht (hζ.trans (one_div_le_one_div_of_le (mul_pos h2 htp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h2.le))),
    scalar_on_mesh hD hδ hT mc hc (hζ.trans (one_div_le_one_div_of_le (mul_pos h2 hcp)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h2.le)))⟩

end Concrete

#print axioms residual
#print axioms sigma_le_residual
#print axioms scalar_residual
#print axioms shared_test_iff
#print axioms perturbation_lower
#print axioms scalar_lower
#print axioms lifted_residual
#print axioms lifted_lower
#print axioms lifted_scalar_lower
#print axioms timing
#print axioms on_mesh
#print axioms scalar_on_mesh
#print axioms both_scalar

end
end
end FisherKPP.PerturbedLower
