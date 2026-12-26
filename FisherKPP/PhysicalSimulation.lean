module

public import FisherKPP.PhysicalSamples

/-!
# Physical data for Theorem 11.3
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section

open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (project)
variable {n N m d : ℕ} [NeZero n] {D a β γ R T τ α α₀ Λ ε U ζ : ℝ}
  {v : Sites ℝ n} {u : Curve n} {s : Scheme}

/-- All fields of the previous readout interface follow from a classical
solution and the parameter and mesh choices. There are no sample, signal,
trajectory, inverse-clock or decay bounds among the inputs. -/
theorem physicalSimulation [NeZero N] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hR : 0 < R) (hr : R < 1) (hγ : 0 < γ) (hb : β*γ = √R * gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ha : α₀ ≤ transform n v 0)
    (e : Solution D a β (γ*√R) v u) (hT : 0 < T)
    (hm : Mesh s T α Λ m d τ) (hn : normalization n N D a R ≤ α) :
    Nonempty (Simulation s m τ R (liftCost R N) α₀ N (G n N hD a R)
      project (initial N (√R) v) (embed (u T))) := by
  have hp := (normalized N hD hδ R).1.trans_le hn
  obtain ⟨hm1,_,ht,_⟩ := mesh_bounds hm hT hp
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm1
  have he : T = (m:ℝ)*τ := by rw [hm.2.2,mul_div_cancel₀ _ hm'.ne']
  let δ := gap n D a
  let c := √R
  let z : Curve n := fun t i => γ⁻¹ * u t i
  have hc : 0 < c := sqrt_pos.mpr hR
  have hc2 : c^2 = R := sq_sqrt hR.le
  have hc1 := hc2.le.trans hr.le
  have hz : Solution D a (c*δ) c v z := by rw [show c*δ = β*γ from hb.symm]; exact rescale hγ e
  obtain ⟨hs,_,htr⟩ := signal (N := N) hD hc hc1 hδ hv hv1 hz hT.le
  rw [hc2] at hs
  have htraj (t) (ht : 0 ≤ t) :
      ‖trajectory hD a c N v t‖ ≤ c * liftCost R N * ‖heat D a t v‖ := by
    simpa only [hc2] using trajectory_norm hD hc hc1 hδ hv hv1 ht N
  have hcost : 0 ≤ c * liftCost R N := by unfold liftCost; positivity
  have hpw : (reference s τ (G n N hD a R) ^ m) (initial N c v) = trajectory hD a c N v T := by
    rw [reference_time,← he]; rfl
  refine ⟨⟨fun i => ‖heat D a (i*τ) v‖,target δ z T,exp (δ*T)*γ⁻¹,by positivity,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · unfold target
    rw [mul_smul]
    congr 1
    apply PiLp.ext
    intro i
    change (↑(γ⁻¹ * u T i) : ℂ) = γ⁻¹ • (↑(u T i) : ℂ)
    rw [Complex.ofReal_mul,Complex.real_smul]
  · simpa only [hc2] using norm_initial N hc hv1
  · rw [← he]; exact hs
  · rw [hpw]
    exact htr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (tol_bounds hδ hc1 hT.le).1
        ((tol_bounds hδ hc1 hT.le).2.1.trans_eq hc2) _) (norm_nonneg _))
  · rw [hpw,← he]; exact htraj T hT.le
  · intro i _ θ
    obtain ⟨t,hi,_,h⟩ := sample_time s ht (G n N hD a R) i θ (initial N c v)
    rw [h]
    exact (htraj t ((by positivity : 0 ≤ (i:ℝ)*τ).trans hi)).trans
      (mul_le_mul_of_nonneg_left (decay hD a v hi) hcost)
  · exact ha.trans (overlap ..)
  · intro i hi
    exact decay hD a v (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) ht.le)
  · rw [← he]
    exact weighted_heat hD a ht hm1 he (mesh_heat hD hδ hT hm hn) hv

/-- Exactly the previous numerical conclusion, now for the product lift
of this input and the terminal solution of the nonlinear IVP. -/
@[expose] def PhysicalOutcome (s : Scheme) (m d : ℕ) (T τ α U R ε α₀ ζ : ℝ)
    (N : ℕ) [NeZero N] (hD : 0 < D) (a : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop :=
  let C := liftCost R N
  let H := G n N hD a R
  let y := initial N (√R) v
  Outcome s m d T τ α U R ε α₀ ζ N H ∧
  ∃ p : Path s m d τ C ζ H,
    0 < ‖project ((p.P^m) y)‖ ∧
    ‖direction (project ((p.P^m) y)) - direction (embed (u T))‖ ≤ ε/2 ∧
    1 / (9 * Z C R ^ 2) ≤ probability p project y

theorem specialize [NeZero N] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hR : 0 < R) (hr : R < 1) (hγ : 0 < γ) (hb : β*γ = √R * gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (ha : α₀ ≤ transform n v 0)
    (e : Solution D a β (γ*√R) v u) (hT : 0 < T)
    (hn : normalization n N D a R ≤ α)
    (ho : Outcome s m d T τ α U R ε α₀ ζ N (G n N hD a R)) :
    PhysicalOutcome s m d T τ α U R ε α₀ ζ N hD a v u := by
  obtain ⟨sim⟩ := physicalSimulation hD hδ hR hr hγ hb hv hv1 ha e hT ho.1 hn
  obtain ⟨p,hp⟩ := ho.2.2.2.2
  exact ⟨ho,p,hp _ _ sim⟩

/-- Discharge the physical part of Theorem 11.3 on both of its meshes.
M is the initial norm and v its unit direction. The scale γ is derived.
The choice in safe_overlap needs no estimate of the final solution. -/
theorem physical11_3 (s : Scheme) (hD : 0 < D) (hδ : 0 < gap n D a)
    {M : ℝ} (hM : 0 < M) (hβ : 0 < β) (hdef : R = β*M / gap n D a) (hr : R < 1)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (e : Solution D a β M v u)
    (ha : 0 < α₀) (hav : α₀ ≤ transform n v 0)
    (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 < T) (hz : T*|ζ| ≤ 1/8) :
    let K := order R ε
    let C := liftCost R K
    let A := normalization n K D a R
    let m₀ := ⌈T*A/budget s⌉₊
    let m := ⌈T*FisherKPP.ShiftRobustness.pad A T/budget s⌉₊
    growth T ζ ≤ 8/7 ∧ m₀ ≤ m ∧ m ≤ m₀+1 ∧
    ∃ hK : NeZero K, letI := hK; ∃ d,
      PhysicalOutcome s m d T (T/m) (FisherKPP.ShiftRobustness.pad A T)
        (robustUpper s T ζ C) R ε α₀ ζ K hD a v u ∧
      (0 ≤ -ζ → -ζ ≤ min (gap n D a) (1/(8*T)) →
        PhysicalOutcome s m₀ d T (T/m₀) A (upper s C) R ε α₀ ζ K hD a v u) := by
  intro K C A m₀ m
  have hR : 0 < R := hdef.symm ▸ div_pos (mul_pos hβ hM) hδ
  have hc := sqrt_pos.mpr hR
  let γ := M / √R
  have hγ : 0 < γ := div_pos hM hc
  have hb : β*γ = √R * gap n D a := by
    rw [show γ = M / √R from rfl,← mul_div_assoc,div_eq_iff hc.ne']
    have hx := (eq_div_iff hδ.ne').mp hdef
    rw [← hx, mul_right_comm (√R),← sq,sq_sqrt hR.le]
  have hsol : Solution D a β (γ*√R) v u := by unfold γ; rw [div_mul_cancel₀ M hc.ne']; exact e
  have h1 := hav.trans (overlap D a 0 v)
  rw [heat_zero,hv1] at h1
  let hK : NeZero K := ⟨(order_pos hR hr he he1).ne'⟩
  obtain ⟨g,l,r,d,p,q⟩ := theorem11_3 s hD hδ hR hr he he1 hT ha h1 hz
  refine ⟨g,l,r,hK,d,?_,?_⟩
  · exact specialize hD hδ hR hr hγ hb hv hv1 hav hsol hT
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(8*T))) p
  · intro h0 h
    exact specialize hD hδ hR hr hγ hb hv hv1 hav hsol hT le_rfl (q h0 h)

#print axioms physicalSimulation
#print axioms PhysicalOutcome
#print axioms specialize
#print axioms physical11_3

end
end
end FisherKPP.Physical
