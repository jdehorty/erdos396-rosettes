import ShiftOne
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace ShiftOne
open RosetteSieve RosetteSieve.Twin Core396
theorem fixed_cancel {S : Finset ℕ} {L : ℕ} (h : Fixed S L)
    (A b : ℕ) (ha : 0 < A)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => ∑ t ∈ Icc 1 (u X), smooth L X (A*t+b)*err S L X (A*t+b)) := by
  let C := 2*A+b
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by unfold C; omega)
  let N := fun X => A*u X+b
  have hN : ∀ᶠ X : ℕ in atTop, N X ≤ C*X := by
    filter_upwards [hu,eventually_gt_atTop 0] with X hx hp
    unfold C N; linarith [Nat.mul_le_mul_left A hx,Nat.le_mul_of_pos_right b hp]
  intro ε he
  let γ := ε / (8*C)
  have hd : 0 < γ := by unfold γ; positivity
  have eδ : 8*γ*C = ε := by unfold γ; field_simp
  obtain ⟨P,hM,hp,hres,hpool⟩ := h A C ha N hN (1/γ^2) (ε^2/(4*C)) (by positivity)
  have hm : 0 < massP P := lt_trans (by positivity) hM
  have hm' : 1/γ ≤ γ*massP P := by
    apply (div_le_iff₀ hd).mpr
    linarith [(div_lt_iff₀ (by positivity : 0 < γ^2)).mp hM]
  have hp' (p) (h : p ∈ P) : p.Prime ∧ b < p := by
    have := (hp p h).2
    unfold C at this
    exact ⟨(hp p h).1,by omega⟩
  have hpow : ∀ᶠ X : ℕ in atTop, ∀ p ∈ P, p^L ≤ X :=
    (eventually_all_finset _).mpr fun p _ => eventually_ge_atTop _
  filter_upwards [hN,hpool,hpow,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (2*P.card/ε)] with X hn hh hw hx
  rw [← lane_sum S L X b (u X) ha]
  change |∑ n ∈ Icc 1 (N X), lane S L X A b n| ≤ _
  by_cases hbig : 2*P.card ≤ N X
  · have hb : (N X:ℝ) ≤ C*(X:ℝ) := by exact_mod_cast hn
    have hcs : (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|)^2 ≤ N X * energy S P L X (N X) := by
      simpa only [one_mul,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,
        sq_abs,energy] using sum_mul_sq_le_sq_mul_sq (Icc 1 (N X)) (fun _ => (1:ℝ))
          (fun t => |fan S P L X (N X) t|)
    have hsqrt : (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|) ≤ ε/2*massP P*X := by
      apply le_of_sq_le_sq _ (by positivity)
      apply hcs.trans
      apply (mul_le_mul hb hh (show 0 ≤ energy S P L X (N X) from sum_nonneg (fun _ _ => sq_nonneg _))
        (by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    apply (mul_le_mul_iff_right₀ hm).mp
    apply (amplify hp' hw hres hbig hd).trans
    have ht := mul_le_mul (add_le_add le_rfl hm') hb (Nat.cast_nonneg _) 
      (show 0 ≤ γ*(2*massP P)+γ*massP P by positivity)
    apply (add_le_add ht hsqrt).trans
    rw [← eδ]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hd.le hc.le) hm.le) (Nat.cast_nonneg (α:=ℝ) X)]
  · have h' := sum_le_card_nsmul (Icc 1 (N X)) (fun n => |lane S L X A b n|) 1
      (fun _ _ => lane_unit ..)
    rw [nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h'
    apply (abs_sum_le_sum_abs ..).trans
    apply h'.trans
    have hb : (N X:ℝ) ≤ 2*P.card := by exact_mod_cast (le_of_not_ge hbig)
    linarith [(div_le_iff₀ he).mp hx]
theorem fixed_step {S : Finset ℕ} {L : ℕ} (h : Fixed S L) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) : Good (insert 0 S) L := by
  intro a b ha u hu ε he
  have hz : 0 ∉ S := fun h => Nat.lt_irrefl _ (hs _ h)
  have eq (X : ℕ) : rows (insert 0 S) L X a b (u X) =
      (∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)*err S L X (a*t+b)) +
      base S L X * ((∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)) - (u X:ℝ)*rho L X) := by
    have e (t : ℕ) : word (insert 0 S) L X t = smooth L X t * word S L X t := by
      simp [word,prod_insert hz]
    rw [rows]
    simp_rw [e,err,mul_sub,sum_sub_distrib,← sum_mul,base,card_insert_of_notMem hz,pow_succ]
    ring
  filter_upwards [fixed_cancel h a b ha u hu _ (half_pos he),
    one hl ha b u hu _ (half_pos he)] with X h₁ h₂
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (base_range S L X).1]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (base_range S L X).2).trans
    h₂)).trans_eq (by ring)


theorem any_shift_to_adjacent {h : ℕ} (hh : 0 < h) (H : Fixed {h} 2) :
    Good {0,1} 2 := fixed_step (one_from_any hh H) le_rfl (by simp)
theorem adjacent_from_seats (H : SeatUpper) :
    Tendsto (fun X : ℕ => (Pair.pairs X - Pair.B X^2/X)/X) atTop (𝓝 0) := by
  apply Pair.adjacent_iff.mp
  have h := any_shift_to_adjacent Nat.one_pos (fixed_iff.mpr H) 1 0 Nat.one_pos
    (fun X => X-1) (Eventually.of_forall fun X => by omega)
  have ht := (Twin.small_iff _).mp h
  simpa only [Pair.adjacent,rows,word,base,prod_pair (by decide : (0:ℕ) ≠ 1),
    Nat.add_zero,one_mul,card_insert_of_notMem (by decide : (0:ℕ) ∉ ({1}:Finset ℕ)),
    card_singleton,Nat.card_Icc,Nat.add_sub_cancel] using ht
end ShiftOne
#print axioms ShiftOne.adjacent_from_seats
end
end
