module

public import PrimeCircle.Strip

@[expose] public section

/-! # A one-integer difference of two triangular cutoffs

For n = 1, …, X, the weights (X+1-n) and (X-n) differ by one.
In Mellin coordinates use the derivative bound at low heights and the
two endpoint bounds at large heights. Only a fractional power is needed.
-/

open Complex Set
noncomputable section
namespace PrimeCircle
variable {x c : ℝ} {s : ℂ}

def slope (x : ℝ) (s : ℂ) := (x:ℂ) ^ (s+1) / (s+1)
def step (x : ℝ) (s : ℂ) := (slope (x+1) s - slope x s) / s
def tent (x : ℝ) (s : ℂ) := (x:ℂ)^s / (s*(s+1))

lemma rise (hx : 0 < x) (hs : 0 < s.re) :
    ‖slope (x+1) s - slope x s‖ ≤ (x+1) ^ s.re := by
  have hne : s ≠ -1 := by intro h; rw [h] at hs; norm_num at hs
  have hd (y : ℝ) (hy : y ∈ Icc x (x+1)) :
      HasDerivAt (fun t => slope t s) ((y:ℂ)^s) y :=
    hasDerivAt_ofReal_cpow_const' (hx.trans_le hy.1).ne' hne
  have hb (y : ℝ) (hy : y ∈ Icc x (x+1)) :
      ‖deriv (fun t => slope t s) y‖ ≤ (x+1)^s.re := by
    rw [(hd y hy).deriv,norm_cpow_eq_rpow_re_of_pos (hx.trans_le hy.1)]
    exact Real.rpow_le_rpow (hx.trans_le hy.1).le hy.2 hs.le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt) hb (convex_Icc _ _)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simpa using h

theorem tent_slope (hx : 0 < x) (s : ℂ) : slope x s / s = (x:ℂ)*tent x s := by
  rw [slope,tent,Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem step_eq (hx : 0 < x) (s : ℂ) :
    step x s = ((x+1:ℝ):ℂ)*tent (x+1) s - (x:ℂ)*tent x s := by
  rw [step,sub_div,tent_slope (by positivity),tent_slope hx]

theorem step_reg (hx : 0 < x) : Regular (step x) := by
  intro s hs
  have h₁ := edge_pos.trans_le hs.1
  have h₂ : s ≠ 0 := ne_of_apply_ne re (by simp; linarith)
  have h₃ : s+1 ≠ 0 := ne_of_apply_ne re (by simp; linarith)
  have hx₁ : ((x:ℂ)) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hx₂ : ((x+1:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold step slope
  fun_prop (disch:=first | assumption | exact Or.inl hx₂ | exact Or.inl hx₁)

lemma height_margin (hc : edge ≤ c) (t : ℝ) :
    ht t ≤ 3 * ‖line c t‖ ∧ ht t ≤ 3 * ‖line c t+1‖ := by
  have h1 := abs_im_le_norm (line c t)
  have h2 := abs_im_le_norm (line c t+1)
  have h3 := re_le_norm (line c t)
  have h4 := re_le_norm (line c t+1)
  simp only [re_line,im_line,add_im,one_im,add_zero,add_re,one_re] at h1 h2 h3 h4
  unfold ht; unfold edge at hc
  constructor <;> linarith

lemma step_first (hx : 0 < x) (hc : edge ≤ c) (t : ℝ) :
    ‖step x (line c t)‖ * ht t ≤ 3*(x+1)^c := by
  have h₁ := edge_pos.trans_le hc
  have hn : 0 < ‖line c t‖ := h₁.trans_le (by simpa using re_le_norm (line c t))
  have he := rise hx (show 0 < (line c t).re by simpa)
  rw [re_line] at he
  apply (mul_le_mul_of_nonneg_left (height_margin hc t).1 (norm_nonneg _)).trans
  rw [step,norm_div,mul_left_comm,div_mul_cancel₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_left he (by norm_num)

lemma slope_second (hx : 0 < x) (hc : edge ≤ c) (t : ℝ) :
    ‖slope x (line c t)‖ * ht t ≤ 3*x^(c+1) := by
  have h₁ := edge_pos.trans_le hc
  have hn : 0 < ‖line c t+1‖ := by
    have := re_le_norm (line c t+1)
    simp only [add_re,re_line,one_re] at this
    linarith
  apply (mul_le_mul_of_nonneg_left (height_margin hc t).2 (norm_nonneg _)).trans
  rw [slope,norm_div,mul_left_comm,div_mul_cancel₀ _ hn.ne',norm_cpow_eq_rpow_re_of_pos hx,
    add_re,re_line,one_re]

lemma step_second (hx : 0 < x) (hc : edge ≤ c) (t : ℝ) :
    ‖step x (line c t)‖ * ht t * ht t ≤ 18*(x+1)^(c+1) := by
  have h₁ := edge_pos.trans_le hc
  have hn : 0 < ‖line c t‖ := h₁.trans_le (by simpa using re_le_norm (line c t))
  have he := Real.rpow_le_rpow hx.le (by linarith : x ≤ x+1) (by positivity : 0 ≤ c+1)
  have ht' := ht_pos t
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (height_margin hc t).1 (norm_nonneg _)) ht'.le).trans
  rw [step,norm_div,mul_left_comm,div_mul_cancel₀ _ hn.ne',mul_assoc]
  have h₂ := mul_le_mul_of_nonneg_right
    (norm_sub_le (slope (x+1) (line c t)) (slope x (line c t))) ht'.le
  linarith only [h₂,he,slope_second hx hc t,slope_second (show 0 < x+1 by positivity) hc t]

lemma interpolate {w a t x : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hx : 0 < x)
    (h1 : w*t ≤ a) (h2 : w*t*t ≤ a*x) :
    w*t ≤ a*(x/t)^((1:ℝ)/32) := by
  rcases le_total t x with h | h
  · exact h1.trans (le_mul_of_one_le_right ha (Real.one_le_rpow
      (one_le_div ht |>.mpr h) (by norm_num)))
  have h' : w*t ≤ a*(x/t) := by rw [← mul_div_assoc,le_div_iff₀ ht]; exact h2
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ ha)
  exact le_trans (Real.rpow_one _).symm.le
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one ht).mpr h) (by norm_num))

theorem step_bound (hx : 0 < x) (hc : edge ≤ c) (t : ℝ) :
    ‖step x (line c t)‖ ≤ 18*(x+1)^(c+(1:ℝ)/32) / ht t ^ (1+(1:ℝ)/32) := by
  have ht' := ht_pos t
  have hp : 0 < x+1 := by positivity
  have h1 := step_first hx hc t
  have h2 := step_second hx hc t
  rw [Real.rpow_add hp,Real.rpow_one,← mul_assoc] at h2
  have h := interpolate (a:=18*(x+1)^c) (by positivity) ht' hp
    (h1.trans (by gcongr; norm_num)) h2
  rw [Real.div_rpow hp.le ht'.le,← mul_div_assoc,le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity), Real.rpow_add hp,Real.rpow_add ht',Real.rpow_one,
    ← mul_assoc,← mul_assoc]
  exact h

end PrimeCircle
#print axioms PrimeCircle.step_bound
