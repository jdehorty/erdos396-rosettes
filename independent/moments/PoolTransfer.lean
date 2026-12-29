import LongProducts
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma errors_small {j k : ℕ} {Y : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    {f : ℕ → ℝ} (h : ∀ᶠ X : ℕ in atTop,
      |f X| ≤ 3 * ((2:ℝ)^(j+k-1) * (log 4 * (X:ℝ) / budget X)) + (X:ℝ) / Y X) :
    Small f := by
  intro ε he
  have hh := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (3 * (2:ℝ)^(j+k-1) * log 4 / (ε/2))
  have hu := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hy).eventually_ge_atTop (1/(ε/2))
  filter_upwards [h,hh,hu,hy.eventually_gt_atTop 0] with X hx hl hw ht
  have hB := budget_pos X
  have hb : 3 * (2:ℝ)^(j+k-1) * log 4 / (ε/2) ≤ budget X :=
    hl.trans (le_add_of_nonneg_right (log_pos (by norm_num : (1:ℝ) < 4)).le)
  have ht' : 1/(ε/2) ≤ (Y X:ℝ) := hw
  apply hx.trans
  rw [show ε*(X:ℝ) = ε/2*X + ε/2*X by ring]
  apply add_le_add
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hB]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos he)).mp hb) (Nat.cast_nonneg (α:=ℝ) X)]
  · rw [div_le_iff₀ (by positivity : 0 < (Y X:ℝ))]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos he)).mp ht') (Nat.cast_nonneg (α:=ℝ) X)]

theorem pooled_long {Y : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    (hY : ∀ᶠ X in atTop, Y X ≤ X) {S : ℕ → Finset ℕ}
    (hs : ∀ X, S X ⊆ X.primesLE) (ht : ∀ X, ∀ p ∈ S X, Y X < p)
    (j k : ℕ) (hj : 0 < j+k) (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    Small (fun X => outside P fun q r =>
      excessPower X (S X) j k q r (cap X q r) - longPower X (S X) j k q r (cap X q r)) := by
  unfold outside
  apply finite_small
  intro q hq
  apply finite_small
  intro r hr
  obtain ⟨he,hr⟩ := mem_erase.mp hr
  apply errors_small (j:=j) (k:=k) hy
  filter_upwards [hY,hy.eventually_ge_atTop q,hy.eventually_ge_atTop r] with X hX hq' hr'
  have hc : cap X q r ≤ X := (min_le_left ..).trans (Nat.div_le_self X q)
  exact (only_long_products (hp q hq).pos (hp r hr).pos he.symm hq' hr' hX hc (hs X) (ht X)
    j k hj).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)))

#print axioms pooled_long
end ShiftOne
end
end
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem pooled_truncated {Y W : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    (hY : ∀ᶠ X in atTop, Y X ≤ X) {S : ℕ → Finset ℕ}
    (hs : ∀ X, S X ⊆ X.primesLE) (ht : ∀ X, ∀ p ∈ S X, Y X < p)
    (j k : ℕ) (hj : 0 < j+k) (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime)
    (hw : ∀ᶠ X in atTop, 0 < W X ∧ W X ^ (j+k) ≤ X)
    (hu : ∀ X, ∀ p ∈ S X, p ≤ W X) :
    Small (fun X => outside P fun q r => excessPower X (S X) j k q r (cap X q r)) := by
  intro ε he
  filter_upwards [pooled_long hy hY hs ht j k hj P hp ε he, hw] with X hX h
  have hz (q r : ℕ) : longPower X (S X) j k q r (cap X q r) = 0 :=
    spin_zero_short (hu X) h.1 _ _ _ _ _ (by simpa [wordOf,sizeOfPair] using h.2)
  simpa only [hz,sub_zero] using hX

#print axioms pooled_truncated
end ShiftOne
end
end
