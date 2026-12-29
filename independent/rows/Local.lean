import Bands
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace RowAudit

def block (S Q : Finset ℕ) (L B : ℕ) (N : ℕ → ℕ) (δ : ℝ) :=
  ∃ Y : ℕ, 0 < Y ∧ (∀ q ∈ Q, Y ≤ q ∧ q < 2*Y ∧ q.Prime) ∧
    4*((B:ℝ)+1)^2 ≤ δ^2 * Q.card ∧
    ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r →
    ∀ᶠ X : ℕ in atTop,
    (∑ t ∈ Icc 1 (N X), col S L X (N X) t q * col S L X (N X) t r)
      ≤ δ^2 / (8*((B:ℝ)+1)*Y) * X

lemma weight {Q : Finset ℕ} {Y : ℕ} (_hy : 0 < Y)
    (hp : ∀ q ∈ Q, Y ≤ q ∧ q < 2*Y ∧ q.Prime) :
    (Q.card:ℝ) ≤ 2 * Y * massP Q := by
  have h : (∑ _q ∈ Q, (1:ℝ)) ≤ ∑ q ∈ Q, (2:ℝ)*Y*(1/q) := by
    apply sum_le_sum
    intro q hq
    have he := hp q hq
    have hh : (0:ℝ)<q := by exact_mod_cast he.2.2.pos
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hh,one_mul]
    exact_mod_cast he.2.1.le
  simpa only [sum_const,nsmul_eq_mul,mul_one,← mul_sum,massP] using h

lemma budget {b y m n d : ℝ} (hb : 0 < b) (hy : 0 < y) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hs : n ≤ 2*y*m) (hd : 4*b^2 ≤ d^2*n) :
    m*b + n*(n*(d^2/(8*b*y))) ≤ (d*m)^2*y/b := by
  have h1 : m*b ≤ (d*m)^2*y/(2*b) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*b)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (hd.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg d))) hm]
  have h2 : n*(n*(d^2/(8*b*y))) ≤ (d*m)^2*y/(2*b) := by
    rw [← mul_assoc,← sq]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hs 2)
      (by positivity : 0 ≤ d^2/(8*b*y))).trans
    exact le_of_eq (by field_simp; ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

def NearLaw : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      pieces (fun Q => block S Q L B N δ) P

lemma near_bands (h : NearLaw) : BandTest word := by
  intro L hl S hs A B ha N hn R δ hd
  obtain ⟨P,hm,hp,hr,hQ⟩ := h L hl S hs A B ha N hn R δ hd
  refine ⟨P,hm,hp,hr,?_⟩
  intro C good merge
  apply hQ C _ merge
  intro Q hq
  obtain ⟨Y,hy,hpr,hsz,hc⟩ := hq
  apply good
  refine ⟨Y,hy,fun q h => ⟨(hpr q h).1,(hpr q h).2.1⟩,?_⟩
  have hall : ∀ᶠ X : ℕ in atTop, ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r →
      (∑ t ∈ Icc 1 (N X), col S L X (N X) t q * col S L X (N X) t r)
      ≤ δ^2 / (8*((B:ℝ)+1)*Y) * X := by
    apply (eventually_all_finset _).mpr
    intro q hq
    apply (eventually_all_finset _).mpr
    intro r hr
    by_cases he : q = r
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (hc q hq r hr he).mono fun _ h _ => h
  filter_upwards [hn,hall] with X hx hh
  have hb : (N X:ℝ) ≤ ((B:ℝ)+1)*X := by exact_mod_cast hx.trans (Nat.mul_le_mul_right X (Nat.le_succ B))
  have hm' : 0 ≤ massP Q := sum_nonneg fun _ _ => by positivity
  have hw := weight hy hpr
  have hu := budget (by positivity : 0 < (B:ℝ)+1) (by positivity : (0:ℝ)<Y)
    hm' (by positivity) hw hsz
  change (∑ t ∈ Icc 1 (N X), (fan S Q L X (N X) t)^2) ≤ _
  apply (gram_bound (fun q h => (hpr q h).2.2) (by positivity) hh).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hb hm') le_rfl).trans
  have hz := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) X)
  convert hz using 1 <;> ring

open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
theorem h1_of_near (h : NearLaw) : H1 :=
  absolute_solve (binary.mp (test_of_bands (near_bands h)))
#print axioms h1_of_near
end RowAudit
