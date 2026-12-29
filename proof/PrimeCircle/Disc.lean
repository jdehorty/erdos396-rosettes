module

public import Mathlib

@[expose] public section

/-! # A fixed disk for the logarithmic derivative

Work in coordinates relative to 2 + it. The disk of radius 3/2 stays in the
open zero-free half plane. The innermost radius 23/16 reaches Re s = 9/16.
Only fixed radii are used, so the loss is one logarithm.
-/
open Complex Metric Filter Set
noncomputable section
namespace PrimeCircle

variable {f : ℂ → ℂ} {z : ℂ} {M : ℝ}

theorem disc_log (ha : ∀ z ∈ ball (0:ℂ) (3/2), AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0:ℂ) (3/2), f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ z ∈ ball (0:ℂ) (3/2),
      HasDerivAt g (logDeriv f z) z ∧ f z = f 0 * exp (g z) := by
  let S := ball (0:ℂ) (3/2)
  have h0 : (0:ℂ) ∈ S := mem_ball_self (by norm_num)
  have hl : DifferentiableOn ℂ (logDeriv f) S := by
    intro z hz
    have h := ha z hz
    exact ((h.deriv.div h (hn z hz)).differentiableAt).differentiableWithinAt
  obtain ⟨F,hF⟩ := hl.isExactOn_ball
  let g := fun z => F z - F 0
  have he : g 0 = 0 := sub_self _
  have hg (z : ℂ) (hz : z ∈ S) : HasDerivAt g (logDeriv f z) z :=
    (hF z hz).sub_const _
  let j := fun z => f z * exp (-g z)
  have hj (z : ℂ) (hz : z ∈ S) : HasDerivAt j 0 z := by
    have h := (ha z hz).differentiableAt.hasDerivAt.mul (hg z hz).neg.cexp
    have ht : deriv f z * exp (-g z) + f z * (exp (-g z) * -(logDeriv f z)) = 0 := by
      rw [logDeriv_apply]
      field_simp [hn z hz]
      ring
    rw [← ht]
    exact h
  refine ⟨g,he,fun z hz => ⟨hg z hz,?_⟩⟩
  have e : j z = j 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) (3/2)).isPreconnected
    (fun w hw => (hj w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hj w hw).deriv) hz h0
  simpa only [j,he,neg_zero,exp_zero,mul_one,mul_assoc,← exp_add,neg_add_cancel]
    using congrArg (fun w => w * exp (g z)) e

theorem disc_bound (ha : ∀ z ∈ ball (0:ℂ) (3/2), AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0:ℂ) (3/2), f z ≠ 0) (hm : 0 < M)
    (hsize : ∀ z ∈ ball (0:ℂ) (3/2), ‖f z‖ ≤ ‖f 0‖ * Real.exp M)
    (hz : ‖z‖ ≤ 23/16) :
    ‖logDeriv f z‖ ≤ 3072 * M := by
  obtain ⟨g,hg,h⟩ := disc_log ha hn
  have hd : DifferentiableOn ℂ g (ball 0 (3/2)) :=
    fun w hw => (h w hw).1.differentiableAt.differentiableWithinAt
  have hre : MapsTo g (ball 0 (3/2)) {w | w.re ≤ M} := by
    intro w hw
    have h1 := hsize w hw
    rw [(h w hw).2,norm_mul,norm_exp] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h1
      (norm_pos_iff.mpr (hn 0 (mem_ball_self (by norm_num)))))
  have hball : closedBall z (1/32) ⊆ ball 0 (3/2) := by
    intro w hw
    rw [mem_ball,dist_zero_right]
    have h₁ := mem_closedBall.mp hw
    rw [dist_eq_norm] at h₁
    linarith [norm_le_norm_sub_add w z]
  have hc : DiffContOnCl ℂ g (ball z (1/32)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z (by norm_num : (1:ℝ)/32 ≠ 0)]
    exact hd.mono hball
  have hlim (w : ℂ) (hw : w ∈ sphere z (1/32)) : ‖g w‖ ≤ 96 * M := by
    have hw' := hball (sphere_subset_closedBall hw)
    have hs := mem_sphere.mp hw
    rw [dist_eq_norm] at hs
    have hb : ‖w‖ ≤ 47/32 := by linarith [norm_le_norm_sub_add w z]
    refine (borelCaratheodory_zero hm hd hre (by norm_num) hw' hg).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith only [hm,mul_le_mul_of_nonneg_left hb hm.le]
  have hz' : z ∈ ball 0 (3/2) := mem_ball_zero_iff.mpr (by linarith)
  rw [← (h z hz').1.deriv]
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hc hlim).trans_eq (by ring)

end PrimeCircle
#print axioms PrimeCircle.disc_bound
