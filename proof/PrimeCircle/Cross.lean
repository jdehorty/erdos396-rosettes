module

public import PrimeCircle.Difference
public import PrimeCircle.Frequency

@[expose] public section

/-! # The integrated remainder, with one universal constant -/
open Complex Set Filter MeasureTheory
noncomputable section
namespace PrimeCircle
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℝ) {c x : ℝ}

def remainder (χ : DirichletCharacter ℂ N) (u x : ℝ) (s : ℂ) :=
  along χ u s * step x s
def scale (N : ℕ) (u x c : ℝ) := 55296 * cost N u * (x+1)^(c+(1:ℝ)/32)
def factor : ℂ := 1/(2*Real.pi)
def constant : ℝ := 55296 * (1 + ∫ t : ℝ, envelope t)
def rate : ℝ := 19/32

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem norm_factor : ‖factor‖ ≤ 1 := by
  rw [factor,norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num,div_le_one (by positivity)]
  linarith [Real.pi_gt_three]

theorem constant_pos : 0 < constant := by
  have hp : 0 ≤ ∫ t : ℝ, envelope t := integral_nonneg (fun _ => (envelope_pos _).le)
  unfold constant; positivity

theorem rem_reg (h : ZeroFree) (hx : 0 < x) : Regular (remainder χ u x) :=
  fun s hs => (along_reg χ h u s hs).mul (step_reg hx s hs)

theorem rem_bound (h : ZeroFree) (hx : 0 < x) (hc : c ∈ Icc edge 2) (t : ℝ) :
    ‖remainder χ u x (line c t)‖ ≤ scale N u x c * envelope t := by
  have hp := ht_pos t
  have hC := cost_pos N u
  rw [remainder,norm_mul]
  refine (mul_le_mul (along_bound χ h hc t u) (step_bound hx hc.1 t) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  have he : ht t ^ ((1:ℝ)/64) / ht t ^ (1+(1:ℝ)/32) = envelope t := by
    rw [← Real.rpow_sub hp,envelope]; norm_num
  rw [← he,scale]
  ring

theorem rem_control (h : ZeroFree) (hx : 0 < x) :
    Control (remainder χ u x) (scale N u x 2) := by
  intro c hc t
  refine (rem_bound χ u h hx hc t).trans
    (mul_le_mul_of_nonneg_right ?_ (envelope_pos _).le)
  have hC := cost_pos N u
  unfold scale
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (add_le_add_left hc.2 _)) (by positivity)

theorem rem_estimate (h : ZeroFree) (hx : 0 < x) :
    ‖factor * vertical (remainder χ u x) 2‖ ≤ constant * cost N u * (x+1)^rate := by
  rw [slide (rem_reg χ u h hx) (rem_control χ u h hx),norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) norm_factor).trans
  apply (norm_integral_le_of_norm_le (envelope_int.const_mul (scale N u x edge))
    (ae_of_all _ (rem_bound χ u h hx ⟨le_rfl,edge_le⟩))).trans
  rw [integral_const_mul,scale,show edge+(1:ℝ)/32 = rate by norm_num [edge,rate],constant]
  have hc := cost_pos N u
  linarith only [show 0 < cost N u * (x+1)^rate by positivity]

end PrimeCircle
#print axioms PrimeCircle.rem_estimate
