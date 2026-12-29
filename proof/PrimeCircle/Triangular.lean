module

public import PrimeCircle.Cross
public import PrimeCircle.Series

@[expose] public section

/-! # Evaluate the two triangles on the original vertical line
Use the two direct Mellin inversions from PrimeCircle.Inversion. The pole is
removed before crossing the strip. Its contribution stays explicit.
-/
open Complex Filter Topology MeasureTheory Finset
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace PrimeCircle

variable {N X : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℝ) {x : ℝ}

def triangular (F : ℂ → ℂ) (x t : ℝ) :=
  (x:ℂ) * (F (line 2 t) * tent x (line 2 t))
def evaluate (F : ℂ → ℂ) (x : ℝ) := factor * ∫ t : ℝ, triangular F x t

def temp (χ : DirichletCharacter ℂ N) (u : ℝ) (s : ℂ) := delta χ / (s-pole u)
def residue (u x : ℝ) := (slope x (pole u) - (x:ℂ)) / pole u + 1 / (1+pole u)
def triangle (a : ℕ → ℂ) (X : ℕ) := ∑ n ∈ Ioo 0 X, a n * ((X:ℂ)-n)

lemma int_dir (h : ZeroFree) (hx : 0 < x) :
    Integrable (triangular (dir χ u) x) :=
  (integral_dir χ u h hx).const_mul (x:ℂ)

theorem evaluate_dir (hX : 1 ≤ X) :
    evaluate (dir χ u) X = triangle (weight χ u) X := by
  have hp := weighted (weight χ u) (absolute χ u) hX
  have hxe : (X:ℂ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have he : evaluate (dir χ u) X =
      (X:ℂ) * ∑ n ∈ Ioo 0 X, weight χ u n * (1 - (n:ℂ)/X) := by
    rw [← hp,evaluate]
    simp only [triangular,ofReal_natCast,dir]
    rw [integral_const_mul,mul_left_comm factor]
  rw [he,triangle,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  field_simp

theorem temp_eq (x : ℝ) :
    triangular (temp χ u) x = fun t => ((x:ℂ)*delta χ) * double x (pole u) t := by
  funext t
  simp only [triangular,temp,tent,double,div_eq_mul_inv,mul_inv_rev]
  ring

lemma int_temp (hx : 0 < x) :
    Integrable (triangular (temp χ u) x) := by
  rw [temp_eq]
  exact (double_int hx (by simp : (pole u).re ≤ 1) (pole_ne_neg u)).const_mul _

theorem evaluate_temp (hx : 1 ≤ x) :
    evaluate (temp χ u) x = delta χ * residue u x := by
  have hp := double_eval hx (by simp : (pole u).re ≤ 1) (pole_ne u) (pole_ne_neg u)
  rw [evaluate,temp_eq,integral_const_mul,mul_left_comm factor,hp,residue,slope,
    cpow_add _ _ (ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'),cpow_one,cpow_neg_one]
  have he : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
  have ha := pole_ne u
  have hb := pole_ne_neg u
  have hc : 1+pole u ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hb
  rw [add_comm 1 (pole u)] at *
  field_simp

lemma reduced (x : ℝ) :
    triangular (along χ u) x = fun t => triangular (temp χ u) x t -
      triangular (dir χ u) x t := by
  funext t
  simp only [triangular,temp,on_right]
  ring

theorem int_reduced (h : ZeroFree) (hx : 0 < x) : Integrable (triangular (along χ u) x) := by
  rw [reduced]
  exact (int_temp χ u hx).sub (int_dir χ u h hx)

theorem evaluate_along (h : ZeroFree) (hX : 1 ≤ X) :
    evaluate (along χ u) X = delta χ * residue u X - triangle (weight χ u) X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  rw [← evaluate_temp χ u hx,← evaluate_dir χ u hX,evaluate,evaluate,evaluate,reduced,
    integral_sub (int_temp χ u (zero_lt_one.trans_le hx))
      (int_dir χ u h (zero_lt_one.trans_le hx)),mul_sub]

lemma subtract (h : ZeroFree) (hx : 0 < x) :
    evaluate (along χ u) (x+1) - evaluate (along χ u) x =
      factor * vertical (remainder χ u x) 2 := by
  rw [evaluate,evaluate,← mul_sub,← integral_sub (int_reduced χ u h (by positivity))
    (int_reduced χ u h hx),vertical]
  apply congrArg (factor * ·)
  refine integral_congr_ae (ae_of_all _ (fun t => ?_))
  dsimp only [remainder,triangular]
  rw [step_eq hx]
  ring

end PrimeCircle
#print axioms PrimeCircle.evaluate_along
#print axioms PrimeCircle.subtract
