module

public import NumberRosette.Wheel

@[expose] public section
open Finset
noncomputable section
namespace RosetteSieve
variable {d q : ℕ}

theorem periodic_hit (hd : 0 < d) (co : d.Coprime q) (a : ℕ) :
    ∃ t : ℕ, ∀ i : ℕ, d ∣ a+q*i ↔ d ∣ t+i+1 := by
  obtain ⟨m,h₁,h₂⟩ := Nat.chineseRemainder co a 0
  obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h₂
  refine ⟨b+d-1,fun i => ?_⟩
  rw [← (h₁.add_right (q*i)).dvd_iff (dvd_refl d),← Nat.mul_add,co.dvd_mul_left,
    show b+d-1+i+1=d+(b+i) by omega]
  exact Nat.dvd_add_iff_right (dvd_refl d)

theorem round_cost (hd : 0 < d) (x : ℕ) :
    (↑(x/d):ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d < ↑(x/d) + 1 := by
  have h : 0 < (d:ℝ) := by positivity
  rw [le_div_iff₀ h,div_lt_iff₀ h,mul_comm,mul_comm _ (d:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le x d
  · exact_mod_cast Nat.lt_mul_div_succ x hd

theorem one_spoke (hd : 0 < d) (co : d.Coprime q) (a K : ℕ) :
    |(∑ i ∈ range K, if d ∣ a+q*i then (1:ℝ) else 0) - (K:ℝ)/d| ≤ 1 := by
  obtain ⟨t,ht⟩ := periodic_hit hd co a
  let g (n : ℕ) : ℝ := if d ∣ n+1 then 1 else 0
  have he (x : ℕ) : (∑ i ∈ range x, g i) = (↑(x/d):ℝ) := by
    unfold g; rw [sum_boole,Nat.card_multiples]
  have h := sum_range_add g t K
  rw [he,he] at h
  simp only [ht]
  change |(∑ i ∈ range K, g (t+i)) - (K:ℝ)/d| ≤ 1
  rw [eq_sub_iff_add_eq'.mpr h.symm]
  have hx := round_cost hd (t+K)
  rw [Nat.cast_add,add_div] at hx
  have hy := round_cost hd t
  rw [abs_le]; constructor <;> linarith

theorem coprime_wheel (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Coprime p q) :
    (wheel s).Coprime q := by
  induction s using Finset.induction_on with
  | empty => simp [wheel]
  | @insert p s hp ih =>
    rw [wheel,prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul_left (ih fun i hi => h i (mem_insert_of_mem hi))

theorem progression {M : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p ∈ P, ¬ p ∣ q) {a K : ℕ} (ha : 0 < a)
    (hb : ∀ i < K, a+q*i ≤ M) :
    |(∑ i ∈ range K, mask P (a+q*i)) - K * model P M| ≤ (active P M).card := by
  apply compare_counts hP (fun i => a+q*i) K
  · exact fun i hi => ⟨by omega,hb _ (mem_range.mp hi)⟩
  intro s hs
  have h := mem_powerset.mp (mem_filter.mp hs).1
  exact one_spoke (wheel_pos fun p hp => hP p (h hp))
    (coprime_wheel s fun p hp => (hP p (h hp)).coprime_iff_not_dvd.mpr (hc p (h hp))) a K
end RosetteSieve
#print axioms RosetteSieve.progression
