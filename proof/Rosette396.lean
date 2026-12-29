import RosetteExcess
import NumberRosette.Result

/-!
End-to-end application. The analytic input is the earlier smooth_affine
theorem. The transfer is Core396.rosetteH2. The elementary depth choice
4*k+6 comes from the previous private application.
-/
namespace NumberRosette396

theorem affine : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2.H1 :=
  RosetteSieve.smooth_affine

theorem depth (k : ℕ) : (k+1:ℝ)*(((4*k+6:ℕ):ℝ)+1) / 2^(4*k+6-1) < 1 := by
  have aux (j : ℕ) : (j+1:ℝ)*(4*j+7:ℝ) < 2^(4*j+5) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 4*(j+1)+5=4*j+5+4 by omega, pow_add]
      push_cast
      nlinarith [sq_nonneg (j:ℝ)]
  rw [div_lt_iff₀ (by positivity), one_mul, show 4*k+6-1=4*k+5 by omega]
  push_cast
  linarith only [aux k]

theorem witnesses (k : ℕ) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom ∧ k < n ∧
      ∀ i ≤ k, n-i ∣ (n-i).centralBinom := by
  have hl : 2 ≤ 4*k+6 := by omega
  have hs := depth k
  rw [mul_div_assoc] at hs
  exact Core396.rosetteH2 k (4*k+6) hl hs (affine _ hl)

theorem erdos396 : ∀ k : ℕ, ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  intro k
  obtain ⟨n,h,_⟩ := witnesses k
  exact ⟨n,h⟩

end NumberRosette396
#print axioms NumberRosette396.affine
#print axioms NumberRosette396.witnesses
#print axioms NumberRosette396.erdos396
#check NumberRosette396.witnesses
#check NumberRosette396.erdos396
