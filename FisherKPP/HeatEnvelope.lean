module

public import FisherKPP.HeatKernel
import all FisherKPP.GridSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-!
# Uniform bounds on the boundary heat kernel
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section

variable {n : ℕ} [NeZero n] {D a t : ℝ}

@[expose] def attenuation (D a : ℝ) (k : Fin n) := rate D a (0:Fin n) - rate D a k

omit [NeZero n] in
private theorem sin_control {p : ℝ} (h : 0 ≤ p) (hp : p ≤ q n) :
    p / q n ≤ sin (p*π/(2*q n)) ∧ sin (p*π/(2*q n)) ≤ p*π/(2*q n) := by
  have hq := q_pos n
  have h1 : p*π/(2*q n) ≤ π/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hp pi_pos.le]
  refine ⟨?_, Real.sin_le (by positivity)⟩
  apply le_trans _ (Real.mul_le_sin (by positivity) h1)
  exact le_of_eq (by field_simp)

theorem attenuation_bounds (hD : 0 < D) (a : ℝ) (k : Fin n) :
    4*D*((↑(k.val+1:ℕ):ℝ)^2-1) ≤ attenuation D a k ∧
    attenuation D a k ≤ π^2*D*((↑(k.val+1:ℕ):ℝ)^2-1) := by
  let p : ℝ := ↑(k.val+1:ℕ)
  have hp : 1 ≤ p := by unfold p; norm_cast; omega
  have hk : p+1 ≤ q n := by unfold p q; norm_cast; omega
  have hq := q_pos n
  let x := p*π/(2*q n)
  let y := π/(2*q n)
  have he : attenuation D a k = 4*D*q n^2 *
      (sin ((p-1)*π/(2*q n))*sin ((p+1)*π/(2*q n))) := by
    rw [attenuation, rate_formula, rate_formula, Fin.val_zero, Nat.zero_add, Nat.cast_one, one_mul,
      show (p-1)*π/(2*q n) = x-y by unfold x y; ring1,
      show (p+1)*π/(2*q n) = x+y by unfold x y; ring1, Real.sin_sub, Real.sin_add]
    change a - 4*meshRate D n*sin y^2 - (a - 4*meshRate D n*sin x^2) = _
    rw [meshRate]
    linear_combination (4*D*q n^2*sin y^2) * Real.sin_sq_add_cos_sq x -
      (4*D*q n^2*sin x^2) * Real.sin_sq_add_cos_sq y
  have hm := sin_control (n := n) (by linarith only [hp] : 0 ≤ p-1) (by linarith)
  have hu := sin_control (n := n) (by linarith : 0 ≤ p+1) hk
  have ha : 0 ≤ (p-1)/q n := div_nonneg (by linarith) hq.le
  have hb : 0 ≤ (p+1)/q n := div_nonneg (by linarith) hq.le
  rw [he]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul hm.1 hu.1 hb (ha.trans hm.1)) (by positivity))
    change 4*D*(p^2-1) ≤ _
    exact le_of_eq (by field_simp; ring1)
  · apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hm.2 hu.2 (hb.trans hu.1) ((ha.trans hm.1).trans hm.2))
      (by positivity : 0 ≤ 4*D*q n^2)).trans
    change _ ≤ π^2*D*(p^2-1)
    exact le_of_eq (by field_simp; ring1)

/-- y³ is the time-dependent denominator in the envelope. -/
@[expose] def spread (n : ℕ) (D t : ℝ) := Real.sqrt (1 + meshRate D n * t)

theorem spread_basic (n : ℕ) (hD : 0 < D) (ht : 0 ≤ t) :
    1 ≤ spread n D t ∧ spread n D t ^ 2 = 1 + meshRate D n * t := by
  have hu : 0 ≤ meshRate D n * t := mul_nonneg (mul_nonneg hD.le (sq_nonneg (q n))) ht
  exact ⟨Real.one_le_sqrt.mpr (le_add_of_nonneg_right hu), Real.sq_sqrt (by linarith)⟩

@[expose] def term (D a t : ℝ) (k : Fin n) :=
  exp (-(2*attenuation D a k*t)) * (2/q n) * sin (phase k)^2

theorem boundary_sum (n : ℕ) [NeZero n] (D a t : ℝ) :
    boundary n D a t = ∑ k : Fin n, term D a t k := by
  unfold boundary ker
  apply sum_congr rfl
  intro k _
  have h : mode k 0 = amplitude n * sin (phase k) := by simp [mode, GridSpectrum.sample]
  rw [h, term, attenuation, gap, show
    (2*rate D a k+2*(-rate D a (0:Fin n)))*t =
      -(2*(rate D a (0:Fin n)-rate D a k)*t) by ring1,
    mul_assoc, ← sq, mul_pow, amplitude, Real.sq_sqrt
      (div_nonneg (by norm_num) (q_pos n).le)]
  ring1

/-- Rational comparison of the exponential tail. The factor on the
right telescopes in consecutive positive grid frequencies. -/
private theorem gaussian {u w p : ℝ} (hw : 0 < w) (hp : 1 ≤ p)
    (hx : 3*(p/w)^2 ≤ u) :
    exp (-u) * p^2 ≤ w^4 * (1/(w+(p-1)) - 1/(w+p)) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < w+(p-1) := by linarith
  have hh (x : ℝ) : x^2*(1+x)^2 ≤ exp (3*x^2) := by
    have ht := Real.add_one_le_exp (3*x^2/2)
    have he : exp (3*x^2) = exp (3*x^2/2)^2 := by
      rw [sq (exp _), ← Real.exp_add, add_halves]
    rw [he]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 2)
    linarith only [sq_nonneg (x*(x-1)), sq_nonneg (x^2), sq_nonneg x]
  have hd : p^2*(w+p)^2 ≤ exp u * w^4 := by
    have h := (hh (p/w)).trans (exp_le_exp.mpr hx)
    rw [show (1:ℝ)+p/w = (w+p)/w by rw [add_div, div_self hw.ne'], div_pow, div_pow, div_mul_div_comm,
      div_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring1)
  rw [exp_neg, ← one_div, div_mul_eq_mul_div, one_mul,
    div_sub_div _ _ h1.ne' (by positivity), ← mul_div_assoc, div_le_div_iff₀
      (exp_pos _) (by positivity)]
  apply le_trans _ (hd.trans_eq (show exp u * w^4 =
    w^4 * (1*(w+p)-(w+(p-1))*1) * exp u by ring1))
  rw [sq (w+p)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
    (by positivity)) (sq_nonneg _)

private theorem majorant (a : ℝ) (k : Fin n) :
    term D a t k ≤ 20 / (q n)^3 *
      (exp (-(2*attenuation D a k*t)) * (↑(k.val+1:ℕ):ℝ)^2) := by
  have hq := q_pos n
  have hp := phase_range k
  have hb := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hp.1.le hp.2.le)
    (Real.sin_le hp.1.le) 2
  have hπ : 2*π^2 ≤ 20 := by nlinarith only [Real.pi_lt_d2, pi_pos]
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ exp (-(2*attenuation D a k*t)) * (2/q n))).trans
  rw [phase]
  field_simp
  linarith only [hπ]

private theorem tail_sum (hD : 0 < D) (a : ℝ) (ht : 0 ≤ t) (hu : 1 ≤ meshRate D n * t) :
    ∑ k : Fin n, (exp (-(2*attenuation D a k*t)) * (↑(k.val+1:ℕ):ℝ)^2) ≤
      1 + (q n / spread n D t)^3 := by
  have hq := q_pos n
  obtain ⟨hy,hy2⟩ := spread_basic n hD ht
  have hy0 := zero_lt_one.trans_le hy
  let w := q n / spread n D t
  have hw : 0 < w := div_pos hq hy0
  let g := fun i : ℕ => w^4 * (1/(w+i))
  have hg (i : ℕ) : 0 ≤ g (i+1) ∧ g (i+1) ≤ g i := by
    unfold g
    refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  have hh (k : Fin n) :
      exp (-(2*attenuation D a k*t)) * (↑(k.val+1:ℕ):ℝ)^2 ≤
        (if k = 0 then 1 else 0) + (g k.val - g (k.val+1)) := by
    by_cases hk : k = 0
    · subst k
      simpa [attenuation] using (hg 0).2
    rw [ite_eq_right hk, zero_add]
    let p : ℝ := (↑(k.val+1:ℕ):ℝ)
    have hp : 2 ≤ p := by
      have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
      unfold p
      exact_mod_cast (show 2 ≤ k.val+1 by omega)
    have hh : 3*(p/w)^2 ≤ 2*attenuation D a k*t := by
      have hp' : 4 ≤ p^2 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right (attenuation_bounds hD a k).1 ht
      have h2 : spread n D t ^ 2 ≤ 2*D*q n^2*t := by
        unfold meshRate at *
        linarith only [hy2,hu]
      unfold w
      rw [div_div_eq_mul_div, div_pow, mul_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      change 4*D*(p^2-1)*t ≤ _ at h1
      linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg p),
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (q n)),
        mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ D*q n^2*t)]
    have h := gaussian hw (by linarith : 1 ≤ p) hh
    rw [show p-1 = k.val by unfold p; push_cast; ring1, mul_sub] at h
    exact h
  apply (sum_le_sum (s := univ) fun k _ => hh k).trans
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ (0:Fin n)),
    Fin.sum_univ_eq_sum_range (fun i => g i - g (i+1)), sum_range_sub']
  have hl : 0 ≤ g n := by unfold g; positivity
  have he : g 0 = w^3 := by unfold g; push_cast; field_simp; ring1
  rw [he]
  exact add_le_add le_rfl (sub_le_self _ hl)

theorem boundary_upper (hD : 0 < D) (a : ℝ) (ht : 0 ≤ t) :
    boundary n D a t ≤ 20 / (q n)^3 + 20 / (spread n D t)^3 := by
  have hq := q_pos n
  obtain ⟨h1,h2⟩ := spread_basic n hD ht
  have hp := zero_lt_one.trans_le h1
  by_cases hu : 1 ≤ meshRate D n * t
  · rw [boundary_sum]
    apply (sum_le_sum (fun k _ => majorant (D := D) (t := t) a k)).trans
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (tail_sum hD a ht hu)
      (by positivity : 0 ≤ 20/(q n)^3)).trans_eq (by field_simp)
  have hb : boundary n D a t ≤ 1 := by
    apply le_trans (b := ∑ k : Fin n, mode k 0 ^ 2)
    · unfold boundary ker
      apply sum_le_sum
      intro k _
      rw [mul_assoc, ← sq]
      apply mul_le_of_le_one_left (sq_nonneg _)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [rate_top hD a k]) ht)
    · rw [← mode_mass (0:Fin n)]
      exact le_of_eq (sum_congr rfl fun k _ => by rw [mode_symm k 0])
  have h3 : spread n D t ≤ 2 := by nlinarith only [h2,hu]
  apply hb.trans
  apply le_add_of_nonneg_of_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hp.le h3 3]

private theorem low_mode (k : Fin n) (hp : (↑(k.val+1:ℕ):ℝ)*2 ≤ q n)
    (he : 2 * attenuation D a k * t ≤ 5/4) :
    2*(↑(k.val+1:ℕ):ℝ)^2/(q n)^3 ≤ term D a t k := by
  have hq := q_pos n
  have hs : 2*(↑(k.val+1:ℕ):ℝ)/q n ≤ sin (phase k) := by
    apply le_trans _ (Real.mul_le_sin (phase_range k).1.le (by
      rw [phase,div_le_div_iff₀ hq (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hp pi_pos.le]))
    rw [phase]
    exact le_of_eq (by field_simp)
  have hu : exp (5/4) ≤ 4 := by
    rw [show (5:ℝ)/4 = 1 + 1/4 by norm_num, Real.exp_add]
    apply le_trans (mul_le_mul Real.exp_one_lt_three.le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
      (exp_pos _).le (by norm_num))
    norm_num
  have he' : 1/4 ≤ exp (-(2 * attenuation D a k*t)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((Real.exp_le_exp.mpr he).trans hu)
  unfold term
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2/q n))
    (pow_le_pow_left₀ (by positivity) hs 2) (sq_nonneg _) (by positivity))
  exact le_of_eq (by field_simp; ring1)

theorem principal_lower (n : ℕ) [NeZero n] (D a t : ℝ) :
    2 / q n ^ 3 ≤ boundary n D a t := by
  rw [boundary_sum]
  have hq := q_pos n
  have hp : 2 ≤ q n := by
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    unfold q
    exact_mod_cast (show 2 ≤ n+1 by omega)
  apply le_trans _ (single_le_sum (f := term D a t) (fun k _ => by unfold term; positivity)
    (mem_univ (0:Fin n)))
  simpa using low_mode (D := D) (a := a) (t := t) (0:Fin n)
    (by simpa using hp) (by simp [attenuation]; norm_num)

private theorem squares (j : ℕ) (hj : 1 ≤ j) :
    ((j:ℝ)+1)^3 ≤ 8 * ∑ i ∈ range j, (↑(i+1:ℕ):ℝ)^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j; norm_num
    rw [sum_range_succ, Nat.cast_succ]
    have hp : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith only [ih (by omega), hp, sq_nonneg (j:ℝ)]

theorem spread_lower (hD : 0 < D) (a : ℝ) (ht : 0 ≤ t) :
    1 / (256 * spread n D t ^ 3) ≤ boundary n D a t := by
  have hq := q_pos n
  obtain ⟨hy1,hy2⟩ := spread_basic n hD ht
  let y := spread n D t
  have hy : 0 < y := zero_lt_one.trans_le hy1
  by_cases h : q n < 4*y
  · apply le_trans _ (principal_lower n D a t)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change 1*q n^3 ≤ 2*(256*y^3)
    linarith only [pow_le_pow_left₀ hq.le h.le 3, pow_pos hy 3]
  let j := ⌊q n / (4*y)⌋₊
  have hj : 1 ≤ j := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by positivity)).mpr (not_lt.mp h))
  have hle : (j:ℝ)*(4*y) ≤ q n := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ q n / (4*y)))
  have hlt := (div_lt_iff₀ (by positivity : 0 < 4*y)).mp (Nat.lt_floor_add_one (q n / (4*y)))
  have hjn : j ≤ n := by
    have hh : (j:ℝ) < q n := by
      change 1 ≤ y at hy1
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      linarith only [hle, mul_le_mul_of_nonneg_left hy1 (Nat.cast_nonneg j), hj']
    exact Nat.le_of_lt_succ (by unfold q at hh; exact_mod_cast hh)
  have hk (i : ℕ) (hi : i < j) :
      2*(↑(i+1:ℕ):ℝ)^2/q n^3 ≤ term D a t ⟨i,hi.trans_le hjn⟩ := by
    let k : Fin n := ⟨i,hi.trans_le hjn⟩
    let p : ℝ := ↑(k.val+1:ℕ)
    have hp : 0 < p := by unfold p; positivity
    have hj' : p ≤ j := Nat.cast_le.mpr hi
    have hpy := (mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ 4*y)).trans hle
    change 1 ≤ y at hy1
    apply low_mode k (by change p*2 ≤ _; linarith only [hp,hpy,mul_le_mul_of_nonneg_left hy1 hp.le])
    have hu := (attenuation_bounds hD a k).2
    have hb : attenuation D a k ≤ 10*D*p^2 := by
      change _ ≤ π^2*D*(p^2-1) at hu
      have hπ : π^2 ≤ 10 := by nlinarith only [pi_pos, Real.pi_lt_d2]
      linarith only [hu, mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ D*p^2),
        show 0 ≤ π^2*D by positivity]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ p*(4*y)) hpy 2
    change y^2 = 1 + meshRate D n * t at hy2
    rw [mul_pow, mul_pow (4:ℝ), hy2, meshRate] at hsq
    have hsmall : 16*p^2*D*t ≤ 1 := by
      apply le_of_mul_le_mul_right _ (pow_pos hq 2)
      linarith only [hsq,sq_nonneg p]
    linarith only [mul_le_mul_of_nonneg_right hb ht,hsmall]
  have hl : ∑ i ∈ range j, 2*(↑(i+1:ℕ):ℝ)^2/q n^3 ≤ boundary n D a t := by
    rw [boundary_sum, ← Fin.sum_univ_eq_sum_range (fun i => 2*(↑(i+1:ℕ):ℝ)^2/q n^3)]
    let e := Fin.castLEEmb hjn
    apply le_trans (b := ∑ i : Fin j, term D a t (e i))
      (sum_le_sum fun i _ => hk i.val i.isLt)
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by unfold term; positivity
  apply le_trans _ hl
  rw [← sum_div, ← mul_sum, div_le_div_iff₀ (by positivity) (by positivity)]
  change 1*q n^3 ≤ 2*_*(256*y^3)
  linarith only [pow_le_pow_left₀ hq.le hlt.le 3,
    mul_le_mul_of_nonneg_right (squares j hj) (pow_pos hy 3).le]

#print axioms attenuation
#print axioms sin_control
#print axioms attenuation_bounds
#print axioms spread
#print axioms spread_basic
#print axioms term
#print axioms boundary_sum
#print axioms gaussian
#print axioms majorant
#print axioms tail_sum
#print axioms boundary_upper
#print axioms low_mode
#print axioms principal_lower
#print axioms squares
#print axioms spread_lower

end
end
end FisherKPP.Physical
