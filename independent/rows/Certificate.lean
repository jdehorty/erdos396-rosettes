import Share
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace RowAudit
abbrev Reading := Finset ℕ → ℕ → ℕ → ℕ → ℝ
def deviation (f : Reading) (S P : Finset ℕ) (L X N : ℕ) :=
  ∑ t ∈ Icc 1 N, |∑ q ∈ P, if t ≤ N/q then f S L X (q*t) - base S L X else 0|

lemma stable (f g : Reading) (S P : Finset ℕ) (L X N : ℕ)
    {e : ℝ} (he : 0 ≤ e) (hg : ∀ n, |f S L X n - g S L X n| ≤ e) :
    deviation f S P L X N ≤ deviation g S P L X N + e * massP P * N := by
  let F (h : Reading) (t q : ℕ) := if t ≤ N/q then h S L X (q*t) - base S L X else 0
  let E (t q : ℕ) := if t ≤ N/q then e else 0
  have hrow (t : ℕ) :
      |∑ q ∈ P, F f t q| ≤ |∑ q ∈ P, F g t q| + ∑ q ∈ P, E t q := by
    rw [add_comm,← sub_le_iff_le_add]
    apply (abs_sub_abs_le_abs_sub ..).trans
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro q _
    unfold F E
    split
    · rw [sub_sub_sub_cancel_right]; exact hg _
    · simp
  have heq (q : ℕ) : (∑ t ∈ Icc 1 N, E t q) ≤ e * (1/(q:ℝ)) * N := by
    unfold E
    have hi : (Icc 1 N).filter (fun t => t ≤ N/q) = Icc 1 (N/q) := by
      ext t
      simp only [mem_filter,mem_Icc]
      have := Nat.div_le_self N q
      omega
    rw [← sum_filter,hi,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    calc
      _ ≤ ((N:ℝ)/q)*e := mul_le_mul_of_nonneg_right Nat.cast_div_le he
      _ = _ := by ring
  have h := sum_le_sum (s:=Icc 1 N) (fun t _ => hrow t)
  rw [sum_add_distrib] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [sum_comm,massP,mul_sum,sum_mul]
  exact sum_le_sum fun q _ => heq q

def Test (f : Reading) : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      ∀ᶠ X in atTop, deviation f S P L X (N X) ≤ δ * massP P * X

theorem transfer (f g : Reading) (ht : Test g)
    (ha : ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, ∀ K : ℕ, 0 < K →
       ∀ X : ℕ, K^L ≤ X → ∀ n, |f S L X n - g S L X n| ≤ 1/(K:ℝ)) : Test f := by
  intro L hl S hs A B hA N hn R δ hd
  obtain ⟨K,hk⟩ := exists_nat_gt (2*(B:ℝ)/δ)
  have hk' : 0 < (K:ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk0 : 0 < K := by exact_mod_cast hk'
  have hbudget : (1/(K:ℝ))*B ≤ δ/2 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hk']
    linarith [(div_lt_iff₀ hd).mp hk]
  obtain ⟨P,hM,hp,hr,he⟩ := ht L hl S hs A B hA N hn R (δ/2) (half_pos hd)
  refine ⟨P,hM,hp,hr,?_⟩
  have hm : 0 ≤ massP P := sum_nonneg fun _ _ => by positivity
  filter_upwards [he,hn,eventually_ge_atTop (K^L)] with X hx hnx hbig
  apply (stable f g S P L X (N X) (by positivity) (ha L hl S K hk0 X hbig)).trans
  have hb : (N X:ℝ) ≤ (B:ℝ)*X := by exact_mod_cast hnx
  apply (add_le_add hx (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 1/(K:ℝ) * massP P))).trans
  linarith [mul_le_mul_of_nonneg_right hbudget
    (by positivity : 0 ≤ massP P * X)]

theorem binary : Test word ↔ AbsLaw := Iff.rfl
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
theorem h1_iff_totient : H1 ↔ Test paint := by
  rw [h1_iff, equivalent, ← binary]
  constructor
  · exact fun h => transfer paint word h (fun _ _ S _ hk _ hx => approx hk hx S)
  · exact fun h => transfer word paint h (fun _ _ S _ hk _ hx n => by
      rw [abs_sub_comm]; exact approx hk hx S n)
#print axioms stable
#print axioms h1_iff_totient
end RowAudit
