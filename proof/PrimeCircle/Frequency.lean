module

public import PrimeCircle.Rim

@[expose] public section

/-! # Put the twist in the vertical coordinate -/
open Complex Set Filter
noncomputable section
namespace PrimeCircle

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {c : ℝ}

def displacement (u : ℝ) (s : ℂ) := s - (u:ℂ)*I
def along (χ : DirichletCharacter ℂ N) (u : ℝ) (s : ℂ) :=
  logDeriv (entireL χ) (displacement u s)
def cost (N : ℕ) (u : ℝ) := Real.log (200*N*ht u^2) + 128

@[simp] lemma displaced_re (u : ℝ) (s : ℂ) : (displacement u s).re = s.re := by
  simp [displacement]

lemma cost_log (u : ℝ) : 0 ≤ Real.log (200*N*ht u^2) := by
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) (one_le_pow₀ (ht_one u))

lemma cost_pos (N : ℕ) [NeZero N] (u : ℝ) : 0 < cost N u := by
  unfold cost; linarith [cost_log (N:=N) u]

theorem frequency_log (N : ℕ) [NeZero N] (u t : ℝ) :
    Real.log (200*N*ht (t-u)^2) ≤ cost N u * ht t ^ ((1:ℝ)/64) := by
  have hp : ht (t-u) ≤ ht t * ht u := by
    unfold ht
    linarith only [abs_sub t u,mul_nonneg (abs_nonneg t) (abs_nonneg u)]
  have ht' := ht_pos t
  have hu' := ht_pos u
  have htu := ht_pos (t-u)
  have hlog := Real.log_le_log htu hp
  rw [Real.log_mul ht'.ne' hu'.ne'] at hlog
  have h₁ := Real.log_le_rpow_div ht'.le (by norm_num : (0:ℝ) < 1/64)
  have h₂ := le_mul_of_one_le_right (cost_log (N:=N) u)
    (Real.one_le_rpow (ht_one t) (show (0:ℝ) ≤ 1/64 by norm_num))
  have he : Real.log (200*N*ht (t-u)^2) ≤ Real.log (200*N*ht u^2) + 2*Real.log (ht t) := by
    have hN : 0 < N := NeZero.pos N
    have hex (z : ℝ) : Real.log (200*N*ht z^2) = Real.log (200*N)+2*Real.log (ht z) := by
      have hz := ht_pos z
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      norm_num
    rw [hex,hex]
    linarith
  unfold cost
  linarith only [h₁,h₂,he]

theorem along_reg (h : ZeroFree) (u : ℝ) : Regular (along χ u) := by
  intro s hs
  have ha : 1/2 < (displacement u s).re := by rw [displaced_re]; exact edge_half.trans_le hs.1
  exact (analytic_ratio χ h ha).differentiableAt.comp s (by unfold displacement; fun_prop)

theorem along_bound (h : ZeroFree) (hc : c ∈ Icc edge 2) (t u : ℝ) :
    ‖along χ u (line c t)‖ ≤ 3072 * cost N u * ht t ^ ((1:ℝ)/64) := by
  have e : displacement u (line c t) = line c (t-u) := by unfold displacement line; push_cast; ring
  rw [along,e,mul_assoc]
  exact (disk_bound χ h hc (t-u)).trans (mul_le_mul_of_nonneg_left (frequency_log N u t) (by norm_num))

end PrimeCircle
#print axioms PrimeCircle.along_bound
