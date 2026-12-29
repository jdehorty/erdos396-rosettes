import Certificate
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace RowAudit
def row (f : Reading) (S P : Finset ℕ) (L X N t : ℕ) :=
  ∑ q ∈ P, if t ≤ N/q then f S L X (q*t) - base S L X else 0

def bandEnergy (f : Reading) (S P : Finset ℕ) (L X N : ℕ) :=
  ∑ t ∈ Icc 1 N, (row f S P L X N t)^2

theorem localCS (f : Reading) (S P : Finset ℕ) (L X N Y : ℕ)
    (hy : 0 < Y) (hp : ∀ q ∈ P, Y ≤ q) :
    (deviation f S P L X N)^2 ≤ (N:ℝ)/Y * bandEnergy f S P L X N := by
  let a (t : ℕ) := if t ≤ N/Y then (1:ℝ) else 0
  let b (t : ℕ) := |row f S P L X N t|
  have h (t : ℕ) : a t * b t = b t := by
    by_cases ht : t ≤ N/Y
    · simp [a,ht]
    have hz : row f S P L X N t = 0 := by
      apply sum_eq_zero
      intro q hq
      exact ite_eq_right fun h => ht (h.trans (Nat.div_le_div_left (hp q hq) hy))
    simp [b,hz]
  have ha : (∑ t ∈ Icc 1 N, a t ^ 2) ≤ (N:ℝ)/Y := by
    have hi : (Icc 1 N).filter (fun t => t ≤ N/Y) = Icc 1 (N/Y) := by
      ext t
      simp only [mem_filter,mem_Icc]
      have := Nat.div_le_self N Y
      omega
    simp only [a,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,hi,
      sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    exact Nat.cast_div_le
  have cs := sum_mul_sq_le_sq_mul_sq (Icc 1 N) a b
  simp_rw [h] at cs
  have c := cs.trans (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [b,sq_abs] at c
  exact c

lemma join (f : Reading) (S P Q : Finset ℕ) (L X N : ℕ) (h : Disjoint P Q) :
    deviation f S (P ∪ Q) L X N ≤ deviation f S P L X N + deviation f S Q L X N := by
  unfold deviation
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [sum_union h]
  exact abs_add_le .. 

def Cheap (f : Reading) (S P : Finset ℕ) (L : ℕ) (N : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, deviation f S P L X (N X) ≤ δ * massP P * X

theorem combine {f : Reading} {S P Q : Finset ℕ} {L : ℕ} {N : ℕ → ℕ} {δ : ℝ}
    (hd : Disjoint P Q) (hp : Cheap f S P L N δ) (hq : Cheap f S Q L N δ) :
    Cheap f S (P ∪ Q) L N δ := by
  filter_upwards [hp,hq] with X h₁ h₂
  apply (join f S P Q L X (N X) hd).trans
  apply (add_le_add h₁ h₂).trans
  simp only [massP,sum_union hd,mul_add,add_mul,le_refl]

def pieces (good : Finset ℕ → Prop) : Finset ℕ → Prop :=
  fun P => ∀ C : Finset ℕ → Prop, (∀ Q, good Q → C Q) →
    (∀ U V, Disjoint U V → C U → C V → C (U ∪ V)) → C P

def BandTest (f : Reading) : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      pieces (fun Q => ∃ Y : ℕ, 0 < Y ∧ (∀ q ∈ Q, Y ≤ q ∧ q < 2*Y) ∧
        ∀ᶠ X : ℕ in atTop, bandEnergy f S Q L X (N X) ≤
          (δ * massP Q)^2 * Y * X / ((B:ℝ)+1)) P

theorem test_of_bands {f : Reading} (h : BandTest f) : Test f := by
  intro L hl S hs A B ha N hn R δ hd
  obtain ⟨P,hm,hp,hr,hg⟩ := h L hl S hs A B ha N hn R δ hd
  refine ⟨P,hm,hp,hr,hg (fun Q => Cheap f S Q L N δ) ?_ (fun _ _ => combine)⟩
  intro Q hQ
  obtain ⟨Y,hy,hq,he⟩ := hQ
  filter_upwards [he,hn] with X hx hnx
  have hb : (N X:ℝ) ≤ ((B:ℝ)+1)*X := by exact_mod_cast hnx.trans (Nat.mul_le_mul_right X (Nat.le_succ B))
  have hm' : 0 ≤ massP Q := sum_nonneg fun _ _ => by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply (localCS f S Q L X (N X) Y hy (fun q ht => (hq q ht).1)).trans
  have hn' := div_le_div_of_nonneg_right hb (by positivity : (0:ℝ) ≤ Y)
  have nn : 0 ≤ bandEnergy f S Q L X (N X) := sum_nonneg fun _ _ => sq_nonneg _
  apply (mul_le_mul hn' hx nn (by positivity)).trans
  exact le_of_eq (by field_simp)

open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
theorem h1_of_bands (h : BandTest paint) : H1 := h1_iff_totient.mpr (test_of_bands h)
#print axioms h1_of_bands
end RowAudit
