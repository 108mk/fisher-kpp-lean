module

public import FisherKPP.GridDynamics
import all FisherKPP.GridDynamics

/-!
# Coefficient and relative remainder bounds from the ODE
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


variable {n k : ℕ} {D a b c δ t : ℝ} {h z : ℕ → Curve n} {u : Curve n}
@[expose] def fall (δ t : ℝ) := exp (-(δ*t))
@[expose] def tol (δ c t : ℝ) := c^2 * (1 - fall δ t)

theorem tol_deriv (δ c t : ℝ) :
    HasDerivAt (tol δ c) (c*δ * (c*fall δ t)) t := by
  convert (((((hasDerivAt_id' t).const_mul δ).neg.exp).const_sub 1).const_mul (c^2)) using 1 <;> try rfl
  simp only [fall,Pi.neg_apply]
  ring1

theorem tol_bounds (hδ : 0 < δ) (hc : c^2 ≤ 1) (ht : 0 ≤ t) :
    0 ≤ tol δ c t ∧ tol δ c t ≤ c^2 ∧ fall δ t + tol δ c t ≤ 1 := by
  have hx : 0 < fall δ t := Real.exp_pos _
  have he : fall δ t ≤ 1 := Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (mul_nonneg hδ.le ht))
  unfold tol
  have hp := sub_nonneg.mpr he
  exact ⟨mul_nonneg (sq_nonneg _) hp, mul_le_of_le_one_right (sq_nonneg _) (by linarith),
    by linarith only [mul_le_mul_of_nonneg_right hc hp]⟩

@[expose] def source (h z : ℕ → Curve n) (k : ℕ) (t : ℝ) (i : Fin n) :=
  (∑ j ∈ range k, h j t i * z (k-j) t i) + z k t i * z 0 t i

theorem source_self (h : ℕ → Curve n) (k : ℕ) (t : ℝ) (i : Fin n) :
    source h h k t i = conv h k t i := by rw [source,conv,sum_range_succ,Nat.sub_self]

structure Chain (D a b : ℝ) (h z : ℕ → Curve n) : Prop where
  cont : ∀ k i, Continuous (fun s => z k s i)
  start : ∀ k i, z (k+1) 0 i = 0
  diff : ∀ k s, 0 < s → ∀ i, HasDerivAt (fun t => z (k+1) t i)
    (rowF D a (z (k+1) s) i + b * source h z k s i) s

@[expose] def Positive (z : ℕ → Curve n) := ∀ k t, 0 ≤ t → ∀ i, 0 ≤ z k t i

theorem chain_positive (hD : 0 < D) (hb : 0 ≤ b) (e : Chain D a b h z)
    (h0 : ∀ t, 0 ≤ t → ∀ i, 0 ≤ z 0 t i)
    (hp : h = z ∨ Positive h) : Positive z := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ k =>
      intro t ht i
      apply positive_forcing hD a (z (k+1)) (e.cont _) (fun j => (e.start k j).ge) _ ht i
      intro s hs j
      refine ⟨_, le_add_of_nonneg_right (mul_nonneg hb ?_),e.diff k s hs j⟩
      apply add_nonneg _ (mul_nonneg (ih k (by omega) s hs.le j) (h0 s hs.le j))
      apply sum_nonneg
      intro p hpk
      have hp' := mem_range.mp hpk
      apply mul_nonneg _ (ih (k-p) (by omega) s hs.le j)
      rcases hp with rfl|hp
      · exact ih _ (by omega) s hs.le j
      · exact hp _ _ hs.le _

@[expose] def Ratio (δ c : ℝ) (z : ℕ → Curve n) (k : ℕ) :=
  ∀ t, 0 ≤ t → ∀ i, z (k+1) t i ≤ tol δ c t * z k t i

private theorem source_step (hp : Positive z)
    (ih : ∀ j, j < k+1 → Ratio δ c h j) (iz : Ratio δ c z k)
    (ht : 0 ≤ t) (i : Fin n) :
    source h z (k+1) t i ≤ h 0 t i * z (k+1) t i + tol δ c t * source h z k t i := by
  rw [source,source,sum_range_succ',Nat.sub_zero,mul_add,← add_assoc,mul_sum]
  apply add_le_add _ ((mul_le_mul_of_nonneg_right (iz t ht i) (hp 0 t ht i)).trans_eq
    (mul_assoc _ _ _))
  rw [add_comm _ (h 0 t i * _)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  rw [Nat.succ_sub_succ_eq_sub,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ih _ (by have := mem_range.mp hj; omega) t ht i)
    (hp _ _ ht i)

theorem chain_ratio (hD : 0 < D) (hb : 0 ≤ c*δ) (e : Chain D a (c*δ) h z)
    (hp : Positive z) (hlin : ∀ t, 0 ≤ t → ∀ i, h 0 t i ≤ c*fall δ t)
    (hbase : Ratio δ c z 0) (hh : h = z ∨ ∀ j, Ratio δ c h j) :
    ∀ j, Ratio δ c z j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact hbase
    | succ k =>
      intro t ht i
      apply sub_nonneg.mp
      apply positive_forcing hD a (fun u l => tol δ c u * z (k+1) u l - z (k+2) u l)
        (fun l => ((continuous_iff_continuousAt.mpr fun s => (tol_deriv δ c s).continuousAt).mul
          (e.cont _ l)).sub (e.cont _ l)) (fun l => by simp only [e.start,mul_zero,sub_zero,le_refl])
        _ ht i
      intro s hs l
      refine ⟨_, ?_, ((tol_deriv δ c s).mul (e.diff k s hs l)).sub (e.diff (k+1) s hs l)⟩
      rw [row_sub,row_mul]
      have hh' : ∀ j, j < k+1 → Ratio δ c h j := by
        rcases hh with rfl|hh
        · exact ih
        · exact fun j _ => hh j
      have ht' := source_step hp hh' (ih k (by omega)) hs.le l
      have hr := mul_le_mul_of_nonneg_right (hlin s hs.le l) (hp (k+1) s hs.le l)
      linarith only [mul_le_mul_of_nonneg_left ht' hb,mul_le_mul_of_nonneg_left hr hb]

variable [NeZero n] {v : Sites ℝ n}
theorem zero_jet (D a b c : ℝ) (v : Sites ℝ n) (i : Fin n) :
    jet D a b c v 0 0 i = c*v i := by
  rw [jet,linear_heat,heat_zero, mul_zero,neg_zero,exp_zero,one_mul]

theorem jet_bounds (hD : 0 < D) (hc : 0 < c) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1) :
    let δ := gap n D a
    let H := jet D a (c*δ) c v
    Positive H ∧ (∀ t, 0 ≤ t → ∀ i, H 0 t i ≤ c * fall δ t) ∧ ∀ k, Ratio δ c H k := by
  intro δ H
  have e : Chain D a (c*δ) H H := by
    refine ⟨jet_cont D a (c*δ) c v,jet_zero D a (c*δ) c v,fun k s _ i => ?_⟩
    rw [source_self]
    exact jet_deriv ..
  have h0 (s) (hs : 0 ≤ s) (i) : 0 ≤ H 0 s i := by
    apply positive_forcing hD a (H 0) (e.cont _) (fun j => by
      unfold H; rw [zero_jet]; exact mul_nonneg hc.le (hv j)) _ hs i
    intro t _ j
    unfold H
    rw [jet]
    exact ⟨_,le_rfl,linear_deriv ..⟩
  have hb : 0 ≤ c*δ := mul_nonneg hc.le hδ.le
  have hp := chain_positive hD hb e h0 (.inl rfl)
  have hl (s) (hs : 0 ≤ s) (i) : H 0 s i ≤ c * fall δ s := by
    have hh : ‖heat D a s v‖ ≤ ‖heat D a 0 v‖ := decay hD a v hs
    rw [heat_zero,hv1] at hh
    have hx := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le (heat D a s v) i).trans hh))
    unfold H
    rw [jet,linear_heat, mul_comm c (fall _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc.le hx) (exp_pos _).le
  refine ⟨hp,hl,chain_ratio hD hb e hp hl ?_ (.inl rfl)⟩
  intro t ht i
  apply sub_nonneg.mp
  apply positive_forcing hD a (fun s l => tol δ c s * H 0 s l - H 1 s l)
    (fun l => ((continuous_iff_continuousAt.mpr fun s => (tol_deriv δ c s).continuousAt).mul
      (e.cont _ l)).sub (e.cont _ l))
    (fun l => by simp [tol,fall,show H 1 0 l = 0 from e.start 0 l]) _ ht i
  intro s hs l
  have hd : HasDerivAt (fun u => H 0 u l) (rowF D a (H 0 s) l) s := by
    unfold H; rw [jet]; exact linear_deriv ..
  refine ⟨_, ?_, ((tol_deriv δ c s).mul hd).sub (e.diff 0 s hs l)⟩
  rw [row_sub,row_mul,source,sum_range_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hl s hs.le l) (h0 s hs.le l)) hb]

#print axioms fall
#print axioms tol
#print axioms tol_deriv
#print axioms tol_bounds
#print axioms source
#print axioms source_self
#print axioms Chain
#print axioms Positive
#print axioms chain_positive
#print axioms Ratio
#print axioms source_step
#print axioms chain_ratio
#print axioms zero_jet
#print axioms jet_bounds

end
end
end FisherKPP.Physical
