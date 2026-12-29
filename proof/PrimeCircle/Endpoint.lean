module

public import PrimeCircle.Triangular

@[expose] public section

/-! # Exact cancellation of the ramp weights at integral endpoints -/
open Complex Finset
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace PrimeCircle

variable {N X : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℝ)

def main (u x : ℝ) :=
  (slope (x+1) (pole u) - slope x (pole u) - 1) / pole u

theorem adjacent (a : ℕ → ℂ) (X : ℕ) :
    triangle a (X+1) - triangle a X = ∑ n ∈ Icc 1 X, a n := by
  have hi : Ioo 0 (X+1) = Icc 1 X := by
    ext; simp only [mem_Ioo,mem_Icc]; omega
  have he : triangle a X = ∑ n ∈ Icc 1 X, a n * ((X:ℂ)-n) := by
    refine sum_subset (fun i hi => ?_) ?_
    · exact mem_Icc.mpr ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.le⟩
    intro i hi hn
    simp only [mem_Icc,mem_Ioo] at hi hn
    have : i = X := by omega
    simp [this]
  rw [he,triangle,hi,← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by push_cast; ring

theorem residue_diff (x : ℝ) : residue u (x+1) - residue u x = main u x := by
  simp only [residue,main,ofReal_add,ofReal_one]
  ring

theorem main_zero (x : ℝ) : main 0 x = (x:ℂ)-1/2 := by
  have h : pole 0 = 1 := by simp [pole,freq]
  rw [main,h,slope,slope,show (1:ℂ)+1 = ((2:ℕ):ℂ) by norm_num,
    cpow_natCast,cpow_natCast]
  push_cast
  ring

theorem main_size {x : ℝ} (hx : 0 < x) : ‖main u x‖ ≤ (2*(x+2))/(1+|u|) := by
  have h := rise hx (show 0 < (pole u).re by simp)
  rw [pole_re,Real.rpow_one] at h
  have h₁ := abs_im_le_norm (pole u)
  have h₂ := re_le_norm (pole u)
  rw [pole_im] at h₁
  rw [pole_re] at h₂
  rw [main,norm_div,div_le_div_iff₀ (by linarith : 0 < ‖pole u‖) (by positivity)]
  have h₃ := (norm_sub_le (slope (x+1) (pole u) - slope x (pole u)) 1).trans
    (add_le_add h (norm_one (α:=ℂ)).le)
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1+|u| by positivity),
    mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (show 0 ≤ x+2 by positivity)]

theorem explicit_sum (h : ZeroFree) (hX : 1 ≤ X) :
    ‖(∑ n ∈ Icc 1 X, weight χ u n) - delta χ * main u X‖ ≤
      constant * cost N u * ((X:ℝ)+1)^rate := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have he := subtract χ u h hx
  rw [← Nat.cast_succ,evaluate_along χ u h (Nat.le_add_left 1 X),evaluate_along χ u h hX,
    Nat.cast_succ] at he
  have hg := rem_estimate χ u h hx
  rw [← he] at hg
  rw [← adjacent,← residue_diff]
  apply le_trans (le_of_eq ?_) hg
  rw [← norm_neg]
  congr 1
  ring

end PrimeCircle
#print axioms PrimeCircle.explicit_sum
