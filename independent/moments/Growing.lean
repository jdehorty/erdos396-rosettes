import PoolTransfer

open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne

/-- This estimate allows a common degree that depends on X. -/
theorem pooled_growing {Y k : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    (hY : ∀ᶠ X in atTop, Y X ≤ X) {S : ℕ → Finset ℕ}
    (hs : ∀ X, S X ⊆ X.primesLE) (ht : ∀ X, ∀ p ∈ S X, Y X < p)
    (hk : ∀ᶠ X in atTop, 0 < k X)
    (hc : Tendsto (fun X => (4:ℝ)^(k X) / budget X) atTop (𝓝 0))
    (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    Small (fun X => outside P fun q r =>
      excessPower X (S X) (k X) (k X) q r (cap X q r) -
      longPower X (S X) (k X) (k X) q r (cap X q r)) := by
  unfold outside
  apply finite_small
  intro q hq
  apply finite_small
  intro r hr
  obtain ⟨he,hr⟩ := mem_erase.mp hr
  have hv : Tendsto (fun X => (3 * log 4) * ((4:ℝ)^k X / budget X) +
      (Y X : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hc.const_mul (3 * log 4)).add
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hy).inv_tendsto_atTop)
  intro ε hε
  filter_upwards [hY,hy.eventually_ge_atTop q,hy.eventually_ge_atTop r,hk,
    hv.eventually (ge_mem_nhds hε)] with X hX hq' hr' hK h
  have hd : cap X q r ≤ X := (min_le_left ..).trans (Nat.div_le_self X q)
  have hb := budget_pos X
  have hl := log_pos (by norm_num : (1:ℝ) < 4)
  have hu : (2:ℝ)^(k X+k X-1) ≤ (4:ℝ)^k X := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (only_long_products (hp q hq).pos (hp r hr).pos he.symm hq' hr' hX hd (hs X) (ht X)
    (k X) (k X) (by omega)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) X))
  rw [add_mul]
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu (show 0 ≤ log 4 * (X:ℝ) / budget X by positivity))
      (by norm_num : (0:ℝ) ≤ 3))
    exact le_of_eq (by ring)
  · rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)

#print axioms pooled_growing
end ShiftOne
end
