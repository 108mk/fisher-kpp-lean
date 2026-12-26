module

public import FisherKPP.GlobalUniqueness
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nonvanishing of the classical Fisher–KPP grid solution at finite times
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open FisherKPP.GridSpectrum FisherKPP.ShiftedPower
open FisherKPP.ShiftRobustness
namespace FisherKPP.Physical
public section
noncomputable section

variable {n : ℕ} {D a β M T : ℝ} {v : Sites ℝ n} {u : Curve n}

private theorem smooth_grid (D a β : ℝ) : ContDiff ℝ 1 (gridField (n := n) D a β) := by
  apply contDiff_pi.mpr
  intro i
  have hp (j : Fin n) : ContDiff ℝ 1 (fun z : FieldAt n => z j) :=
    contDiff_apply ℝ (fun _ : Fin n => ℝ) j
  exact (ContDiff.sum (s := Finset.univ) (fun j _ => (contDiff_const (c := entry D a i j)).mul
    (hp j))).sub (contDiff_const.mul ((hp i).mul (hp i)))

/-- The only trajectory that can reach zero at T is identically zero
on [0,T]. Derivatives are required only at times in (0,T]. -/
theorem Solution.zero_on_Icc_of_eq_zero (e : Solution D a β M v u) (hT : 0 ≤ T)
    (hz : u T = 0) : Set.EqOn u (fun _ => 0) (Set.Icc 0 T) := by
  let F := gridField (n := n) D a β
  let S := u '' Set.Icc 0 T
  have hc : Continuous u := continuous_pi e.cont
  have hs : IsCompact S := isCompact_Icc.image hc
  have hF : LocallyLipschitzOn S F := (smooth_grid D a β).locallyLipschitz.locallyLipschitzOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hF
  have h0 : (0 : FieldAt n) ∈ S := ⟨T,⟨hT,le_rfl⟩,hz⟩
  have f0 : F 0 = 0 := by
    funext i
    simp [F,gridField,rowF]
  have du (t) (ht : 0 < t) : HasDerivAt u (F (u t)) t := hasDerivAt_pi.mpr (e.diff t ht)
  have dz (t) : HasDerivAt (fun _ : ℝ => (0 : FieldAt n)) (F 0) t := by
    rw [f0]
    exact hasDerivAt_const _ _
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => S)
    (f := u) (g := fun _ => 0) (a := 0) (b := T)
    (fun _ _ => hK) hc.continuousOn (fun t ht => (du t ht.1).hasDerivWithinAt)
    (fun t ht => ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩)
    continuousOn_const (fun t _ => (dz t).hasDerivWithinAt) (fun _ _ => h0) hz

/-- Finite-time nonvanishing for any classical solution with nonzero
initial value. This implication needs no sign or spectral assumptions. -/
theorem Solution.nonvanishing (e : Solution D a β M v u) (h0 : u 0 ≠ 0)
    (hT : 0 ≤ T) : u T ≠ 0 := by
  intro hz
  exact h0 (e.zero_on_Icc_of_eq_zero hT hz (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩))

theorem Solution.initial_ne_zero (e : Solution D a β M v u) (hM : M ≠ 0)
    (hv : v ≠ 0) : u 0 ≠ 0 := by
  intro hz
  apply hv
  apply PiLp.ext
  intro i
  have h : M * v i = 0 := (e.start i).symm.trans (congrFun hz i)
  exact (mul_eq_zero.mp h).resolve_left hM

/-- The Euclidean norm used by the readout is strictly positive, so
normalizing the physical endpoint gives a unit vector. -/
theorem Solution.unit_target (e : Solution D a β M v u) (h0 : u 0 ≠ 0) (hT : 0 ≤ T) :
    0 < ‖embed (u T)‖ ∧ ‖direction (embed (u T))‖ = 1 := by
  have hp : 0 < ‖embed (u T)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply e.nonvanishing h0 hT
    funext i
    exact congrArg (fun z : Sites ℂ n => (z i).re) hz
  exact ⟨hp,by rw [direction,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne']⟩

/-- Existence and nonvanishing without the smallness conditions of
the numerical theorem. The same solution works for every finite horizon. -/
theorem global_nonvanishing (hD : 0 < D) (a : ℝ) (hβ : 0 < β) (hM : 0 < M)
    (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0) :
    ∃ u : Curve n, Solution D a β M v u ∧ ContDiff ℝ 1 u ∧
      (∀ y : Curve n, Solution D a β M v y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
      ∀ t, 0 ≤ t → u t ≠ 0 ∧ 0 < ‖embed (u t)‖ ∧ ‖direction (embed (u t))‖ = 1 := by
  obtain ⟨u,e,hc,_⟩ := global_exists hD a hβ hM.le hv
  have h0 := e.initial_ne_zero hM.ne' hne
  exact ⟨u,e,hc,fun _ ey => ey.unique e hD,fun _ ht =>
    ⟨e.nonvanishing h0 ht,e.unit_target h0 ht⟩⟩

/-- Quantitative nonvanishing in physical units under the hypotheses
of Theorem 11.3. Only the lower component of signal is needed, which
is independent of the lift order. -/
theorem Solution.signal_lower [NeZero n] (e : Solution D a β M v u)
    (hD : 0 < D) (hδ : 0 < gap n D a) (hM : 0 < M) (hβ : 0 < β)
    {R : ℝ} (hdef : R = β*M / gap n D a) (hr : R < 1)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) (hT : 0 ≤ T)
    {α₀ : ℝ} (ha : 0 < α₀) (hav : α₀ ≤ transform n v 0) :
    0 < M*α₀*Real.exp (-(gap n D a*T))/(1+R) ∧
    M*α₀*Real.exp (-(gap n D a*T))/(1+R) ≤ ‖embed (u T)‖ := by
  have hR : 0 < R := hdef.symm ▸ div_pos (mul_pos hβ hM) hδ
  have hc := Real.sqrt_pos.mpr hR
  let γ := M / √R
  have hγ : 0 < γ := div_pos hM hc
  have hb : β*γ = √R * gap n D a := by
    unfold γ
    rw [← mul_div_assoc,div_eq_iff hc.ne',← (eq_div_iff hδ.ne').mp hdef,
      mul_right_comm (√R),← sq,Real.sq_sqrt hR.le]
  let z : Curve n := fun t i => γ⁻¹ * u t i
  have hz : Solution D a (√R * gap n D a) (√R) v z := by
    rw [← hb]
    apply rescale hγ
    unfold γ
    rw [div_mul_cancel₀ M hc.ne']
    exact e
  have hs := (signal (N := 1) hD hc ((Real.sq_sqrt hR.le).le.trans hr.le) hδ hv hv1 hz hT).1
  have he : target (gap n D a) z T = (Real.exp (gap n D a*T)*γ⁻¹) • embed (u T) := by
    rw [target,mul_smul]
    congr 1
    apply PiLp.ext
    intro i
    change (↑(γ⁻¹ * u T i) : ℂ) = γ⁻¹ • (↑(u T i) : ℂ)
    rw [Complex.ofReal_mul,Complex.real_smul]
  have hp : 0 < Real.exp (gap n D a*T)*γ⁻¹ := by positivity
  rw [Real.sq_sqrt hR.le,he,norm_smul,Real.norm_of_nonneg hp.le] at hs
  refine ⟨by positivity,le_of_mul_le_mul_left ?_ hp⟩
  apply le_trans _ hs
  have hx : α₀ ≤ ‖heat D a T v‖ := hav.trans (overlap D a T v)
  calc
    _ = √R*α₀/(1+R) := by
      rw [Real.exp_neg]
      unfold γ
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) (by positivity)

open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2

/-- The same unique physical trajectory has a nonzero endpoint and a
unit target at every forward time. The original two meshes and readout
claims come directly from unique11_3. -/
theorem nonvanishing11_3 [NeZero n] (hD : 0 < D) (hδ : 0 < gap n D a)
    (hM : 0 < M) (hβ : 0 < β) {R : ℝ} (hdef : R = β*M / gap n D a) (hr : R < 1)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) :
    ∃ u : Curve n, Solution D a β M v u ∧ ContDiff ℝ 1 u ∧
      (∀ y : Curve n, Solution D a β M v y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
      (∀ t, 0 ≤ t → ∀ i, 0 ≤ u t i ∧ u t i ≤ linear D a M v t i) ∧
      (∀ t, 0 ≤ t → u t ≠ 0 ∧ 0 < ‖embed (u t)‖ ∧ ‖direction (embed (u t))‖ = 1) ∧
      (∀ t, 0 ≤ t → ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 →
        0 < M*α₀*Real.exp (-(gap n D a*t))/(1+R) ∧
        M*α₀*Real.exp (-(gap n D a*t))/(1+R) ≤ ‖embed (u t)‖) ∧
      ∀ (s : Scheme) (α₀ ε T ζ : ℝ), 0 < α₀ → α₀ ≤ transform n v 0 →
      0 < ε → ε ≤ 1 → 0 < T → T*|ζ| ≤ 1/8 →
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
  obtain ⟨u,e,hc,hu,hb,hrun⟩ := unique11_3 hD hδ hM hβ hdef hr hv hv1
  have hne : v ≠ 0 := norm_pos_iff.mp (hv1.symm ▸ zero_lt_one)
  have h0 := e.initial_ne_zero hM.ne' hne
  exact ⟨u,e,hc,hu,hb,fun _ ht => ⟨e.nonvanishing h0 ht,e.unit_target h0 ht⟩,
    fun _ ht _ ha hav => e.signal_lower hD hδ hM hβ hdef hr hv hv1 ht ha hav,hrun⟩

#print axioms smooth_grid
#print axioms Solution.zero_on_Icc_of_eq_zero
#print axioms Solution.nonvanishing
#print axioms Solution.initial_ne_zero
#print axioms Solution.unit_target
#print axioms global_nonvanishing
#print axioms Solution.signal_lower
#print axioms nonvanishing11_3

end
end
end FisherKPP.Physical
