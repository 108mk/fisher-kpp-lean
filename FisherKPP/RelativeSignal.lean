module

public import FisherKPP.CoefficientBounds
import all FisherKPP.GridDynamics

/-!
# Physical signal and the alternating Taylor remainder
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section


variable {n : ℕ} {D a b c t : ℝ} {v : Sites ℝ n} {u : Curve n}
  {h : ℕ → Curve n}

/-- The classical grid solution in units of γ, so b = βγ and u₀/γ = c v. -/
structure Solution (D a b c : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop where
  cont : ∀ i, Continuous (fun t => u t i)
  start : ∀ i, u 0 i = c*v i
  diff : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => u s i)
    (rowF D a (u t) i - b * (u t i * u t i)) t

@[expose] def tail (h : ℕ → Curve n) (u : Curve n) : ℕ → Curve n
  | 0 => u
  | k+1 => fun s i => h k s i - tail h u k s i

private theorem split_source (h : ℕ → Curve n) (u : Curve n) (k : ℕ) (t : ℝ) (i : Fin n) :
    conv h k t i - source h (tail h u) k t i = source h (tail h u) (k+1) t i := by
  rw [conv,source,source,sum_range_succ,sum_range_succ _ k,Nat.sub_self,
    Nat.add_sub_cancel_left,tail,tail]
  have he : (∑ j ∈ range k, h j t i * tail h u (k+1-j) t i) =
      (∑ j ∈ range k, h j t i * h (k-j) t i) -
      (∑ j ∈ range k, h j t i * tail h u (k-j) t i) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show k+1-j = (k-j)+1 by omega,tail,mul_sub]
  rw [he]
  simp only [tail]
  ring1

variable [NeZero n]

theorem remainder_chain (e : Solution D a b c v u) :
    Chain D a b (jet D a b c v) (tail (jet D a b c v) u) := by
  let H := jet D a b c v
  constructor
  · intro k i
    induction k with
    | zero => exact e.cont i
    | succ k ih => exact (jet_cont D a b c v k i).sub ih
  · intro k i
    induction k with
    | zero => simp only [tail,zero_jet,e.start,sub_self]
    | succ k ih => rw [tail]; exact sub_eq_zero.mpr ((jet_zero ..).trans ih.symm)
  · intro k s hs i
    induction k with
    | zero =>
      have he : HasDerivAt (fun t => H 0 t i) (rowF D a (H 0 s) i) s := by
        unfold H; rw [jet]; exact linear_deriv ..
      convert he.sub (e.diff s hs i) using 1 <;> try rfl
      simp only [source,tail,row_sub,sum_range_zero,zero_add,H]
      ring1
    | succ k ih =>
      convert (jet_deriv D a b c v k s i).sub ih using 1 <;> try rfl
      rw [← split_source,tail]
      dsimp only
      rw [row_sub]
      ring1

theorem remainder_bounds (hD : 0 < D) (hc : 0 < c) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    (e : Solution D a (c*gap n D a) c v u) :
    let δ := gap n D a
    let H := jet D a (c*δ) c v
    let Z := tail H u
    Positive Z ∧ ∀ k, Ratio δ c Z k := by
  intro δ H Z
  have hb : 0 ≤ c*δ := mul_nonneg hc.le hδ.le
  obtain ⟨hp,hl,hr⟩ := jet_bounds hD hc hδ hv hv1
  have h0 (s) (hs : 0 ≤ s) (i) : 0 ≤ u s i := by
    apply compare_grid hD a u (fun t j => -(c*δ)*u t j) e.cont
      (fun j => continuous_const.mul (e.cont j))
      (fun j => by rw [e.start]; exact mul_nonneg hc.le (hv j)) _ hs i
    intro t ht j
    exact ⟨_, by unfold δ; exact le_of_eq (by ring1), e.diff t ht j⟩
  have hZ := remainder_chain e
  have hn : Positive Z := chain_positive hD hb hZ h0 (.inr hp)
  refine ⟨hn,chain_ratio hD hb hZ hn hl ?_ (.inr hr)⟩
  intro t ht i
  apply sub_nonneg.mp
  apply compare_grid hD a (fun s j => tol δ c s * u s j - Z 1 s j)
    (fun s j => -(c*δ)*u s j)
    (fun j => ((continuous_iff_continuousAt.mpr fun s => (tol_deriv δ c s).continuousAt).mul
      (e.cont j)).sub (hZ.cont _ j)) (fun j => continuous_const.mul (e.cont j))
    (fun l => by simp [tol,fall,show Z 1 0 l = 0 from hZ.start 0 l]) _ ht i
  intro s hs j
  refine ⟨_, ?_, ((tol_deriv δ c s).mul (e.diff s hs j)).sub (hZ.diff 0 s hs j)⟩
  rw [row_sub,row_mul,source,sum_range_zero,zero_add,zero_add]
  have hh : Z 1 s j = H 0 s j - u s j := rfl
  change tol δ c s * _ - rowF D a (Z 1 s) j + -(c*δ)*u s j*(tol δ c s * u s j - Z 1 s j) ≤
    c*δ*(c*fall δ s)*u s j + tol δ c s * (_ - c*δ*(u s j*u s j)) -
      (rowF D a (Z 1 s) j + c*δ*(u s j*u s j))
  rw [hh]
  have hx : H 0 s j ≤ c*fall δ s := hl s hs.le j
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (h0 s hs.le j)) hb]

omit [NeZero n] in
theorem ratio_pow {δ : ℝ} {z : ℕ → Curve n} (hr : ∀ k, Ratio δ c z k)
    (ht : 0 ≤ t) (hf : 0 ≤ tol δ c t) (i : Fin n) (k : ℕ) :
    z k t i ≤ tol δ c t ^ k * z 0 t i := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (hr k t ht i).trans (mul_le_mul_of_nonneg_left ih hf)

omit [NeZero n] in
theorem alternating (h : ℕ → Curve n) (u : Curve n) (t : ℝ) (i : Fin n) (k : ℕ) :
    u t i - ∑ j ∈ range k, (-1:ℝ)^j * h j t i = (-1:ℝ)^k * tail h u k t i := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    rw [sum_range_succ,← sub_sub,ih,pow_succ,tail]
    ring1

theorem site_bounds (hD : 0 < D) (hc : 0 < c) (hc1 : c^2 ≤ 1) (hδ : 0 < gap n D a)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ = 1)
    (e : Solution D a (c*gap n D a) c v u) (ht : 0 ≤ t) (i : Fin n) (N : ℕ) :
    let δ := gap n D a
    let H := jet D a (c*δ) c v
    0 ≤ u t i ∧ u t i ≤ H 0 t i ∧ H 0 t i ≤ (1+tol δ c t)*u t i ∧
      |(∑ j ∈ range N, (-1:ℝ)^j * H j t i) - u t i| ≤ tol δ c t ^ N * u t i := by
  intro δ H
  obtain ⟨hp,hr⟩ := remainder_bounds hD hc hδ hv hv1 e
  have hl : 0 ≤ H 0 t i - u t i := hp 1 t ht i
  have hu : H 0 t i - u t i ≤ tol δ c t * u t i := hr 0 t ht i
  refine ⟨hp 0 t ht i,sub_nonneg.mp hl,by linarith only [hu],?_⟩
  rw [abs_sub_comm,alternating,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (show 0 ≤ tail H u N t i from hp N t ht i)]
  exact ratio_pow hr ht (tol_bounds hδ hc1 ht).1 i N

#print axioms Solution
#print axioms tail
#print axioms split_source
#print axioms remainder_chain
#print axioms remainder_bounds
#print axioms ratio_pow
#print axioms alternating
#print axioms site_bounds

end
end
end FisherKPP.Physical
