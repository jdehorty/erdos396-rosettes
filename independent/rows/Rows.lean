import LongWheel
/- Private Number Rosette investigation. Bridge adapted from the local LongWheel proof. -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def AbsLaw : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      ∀ᶠ X in atTop, (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|) ≤ δ * massP P * X

theorem absolute_cancel {S : Finset ℕ} {L : ℕ} (h : AbsLaw) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) (A b : ℕ) (ha : 0 < A)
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
  obtain ⟨P,hM,hp,hres,hpool⟩ := h L hl S hs A C ha N hN (1/γ^2) (ε/2) (by positivity)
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
    have hsqrt := hh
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
end Twin
#print axioms Twin.absolute_cancel
end RosetteSieve
end
end

/-! ## Bridge -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
theorem absolute_step {S : Finset ℕ} {L : ℕ} (h : AbsLaw) (hl : 2 ≤ L)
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
  filter_upwards [absolute_cancel h hl hs a b ha u hu _ (half_pos he),
    one hl ha b u hu _ (half_pos he)] with X h₁ h₂
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (base_range S L X).1]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (base_range S L X).2).trans
    h₂)).trans_eq (by ring)

theorem absolute_prog {L : ℕ} (h : AbsLaw) (hl : 2 ≤ L) (S : Finset ℕ) :
    Good S L := by
  suffices h' : ∀ n, ∀ T : Finset ℕ, T.card ≤ n → Good T L from h' _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro T ht a b ha u hu ε he
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    filter_upwards with X
    simp [hz,rows,word,base]; positivity
  | succ n ih =>
    intro T ht
    by_cases hT : T.Nonempty
    · let m := T.min' hT
      have hm : m ∈ T := T.min'_mem hT
      let R := T.erase m
      let U := R.image (fun z => z-m)
      have hmin (i : ℕ) (hi : i ∈ R) : m < i := lt_of_le_of_ne
        (T.min'_le i (mem_erase.mp hi).2) (Ne.symm (mem_erase.mp hi).1)
      have hsub : Set.InjOn (fun z => z-m) (R : Set ℕ) := by
        intro i hi j hj he
        have := hmin _ hi; have := hmin _ hj
        dsimp only at he; omega
      have hpos (x) (hx : x ∈ U) : 0 < x := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact Nat.sub_pos_of_lt (hmin _ hi)
      have he : U.card+1 = T.card :=
        congrArg (·+1) (card_image_of_injOn hsub) |>.trans (card_erase_add_one hm)
      have h₀ := absolute_step h hl hpos
      intro a b ha u hu
      have ew (X t : ℕ) : word T L X t = word (insert 0 U) L X (t+m) := by
        unfold word
        rw [prod_insert (by exact fun hh => Nat.lt_irrefl _ (hpos 0 hh) : 0 ∉ U), Nat.add_zero,
          ← prod_erase_mul T _ hm, mul_comm]
        congr 1
        unfold U
        rw [prod_image hsub]
        exact prod_congr rfl fun i hi => by rw [show t+m+(i-m)=t+i by have := hmin i hi; omega]
      have eq (X) : rows T L X a b (u X) = rows (insert 0 U) L X a (b+m) (u X) := by
        unfold rows base
        simp_rw [ew, Nat.add_assoc, card_insert_of_notMem
          (show 0 ∉ U from fun hh => Nat.lt_irrefl _ (hpos 0 hh)),he]
      simp_rw [eq]
      exact h₀ _ _ ha u hu
    · rw [not_nonempty_iff_eq_empty.mp hT]
      exact ih ∅ (by simp)
end Twin
end RosetteSieve
end
end
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

lemma absolute_prefix {L : ℕ} (h : AbsLaw) (hl : 2 ≤ L) {ι : Type} {s : Finset ι}
    {a b : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => discrepancy s a b L X 1 (u X)) := by
  let A := ∏ i ∈ s, a i
  let k := fun i => A/a i
  let r := fun i => k i * b i
  have hp : 0 < A := prod_pos ha
  have hk {i} (hi : i ∈ s) : k i * a i = A := Nat.div_mul_cancel (dvd_prod_of_mem a hi)
  have hk' {i} (hi : i ∈ s) : 0 < k i :=
    Nat.pos_of_mul_pos_right ((hk hi).symm ▸ hp : 0 < k i * a i)
  have hr : Set.InjOn r (s:Set ι) := by
    intro i hi j hj he
    by_contra hne
    apply hab i hi j hj hne
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      A * (a i * b j) = (a i*a j) * r j := by rw [← hk hj]; unfold r; ring
      _ = (a i*a j) * r i := by rw [he]
      _ = A * (a j * b i) := by rw [← hk hi]; unfold r; ring
  intro ε he
  filter_upwards [eventually_ge_atTop (A^L),
    absolute_prog h hl (s.image r) A 0 hp u hu ε he] with X hX hx
  have eq (n : ℕ) : test s a b L X n = word (s.image r) L X (A*n+0) := by
    rw [test,word,prod_image hr,Nat.add_zero]
    refine prod_congr rfl fun i hi => ?_
    have hle : k i ≤ A := Nat.div_le_self _ _
    rw [← preserve (hk' hi) ((Nat.pow_le_pow_left hle L).trans hX) (a i*n+b i),
      Nat.mul_add,← Nat.mul_assoc,hk hi]
  simp only [rows,base,card_image_of_injOn hr] at hx
  simpa only [discrepancy,eq,Nat.card_Icc,Nat.add_sub_cancel] using hx

theorem absolute_solve (h : AbsLaw) : H1 := by
  intro L hl f ι s a b ha hab lo hi hu
  change Tendsto (fun X => discrepancy s a b L X (lo X) (hi X)/(X:ℝ)) atTop (𝓝 0)
  apply (small_iff _).mp
  intro ε he
  have ht : 0 < ε/3 := by positivity
  let v := fun X => min (hi X) (lo X-1)
  filter_upwards [absolute_prefix h hl ha hab hi hu _ ht, absolute_prefix h hl ha hab v
    (hu.mono fun X hx => le_trans (min_le_left ..) hx) _ ht,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (6/ε)] with X h₁ h₂ hx
  have hh := abs_sub_abs_le_abs_sub (discrepancy s a b L X (lo X) (hi X))
    (discrepancy s a b L X (max 1 (lo X)) (hi X))
  have hb := hh.trans (zero_cost ..)
  rw [diff_windows] at hb
  change |discrepancy s a b L X 1 (v X)| ≤ _ at h₂
  unfold v at h₂
  linarith [(div_le_iff₀ he).mp hx,abs_sub (discrepancy s a b L X 1 (hi X))
    (discrepancy s a b L X 1 (min (hi X) (lo X-1)))]

theorem absolute_long (h : AbsLaw) : LongWheelLaw := h1_iff.mp (absolute_solve h)
end Twin
#print axioms Twin.absolute_long
end RosetteSieve
end
end

open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace RowAudit
theorem reverse (h : PoolLaw) : AbsLaw := by
  intro L hl S hs A B ha N hn R δ hd
  obtain ⟨P,hm,hp,hr,he⟩ := h L hl S hs A B ha N hn (max R 0) (δ^2/(B+1)) (by positivity)
  refine ⟨P,(le_max_left ..).trans_lt hm,hp,hr,?_⟩
  have hM : 0 < massP P := (le_max_right ..).trans_lt hm
  filter_upwards [hn,he] with X hx hy
  have hb : (N X:ℝ) ≤ ((B:ℝ)+1)*X := by
    exact_mod_cast hx.trans (Nat.mul_le_mul_right X (Nat.le_succ B))
  have hcs : (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|)^2 ≤ N X * energy S P L X (N X) := by
    simpa only [one_mul,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,
      sq_abs,energy] using sum_mul_sq_le_sq_mul_sq (Icc 1 (N X)) (fun _ => (1:ℝ))
        (fun t => |fan S P L X (N X) t|)
  apply le_of_sq_le_sq _ (by positivity)
  apply hcs.trans
  apply (mul_le_mul hb hy (show 0 ≤ energy S P L X (N X) from sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)).trans
  exact le_of_eq (by field_simp)
theorem equivalent : LongWheelLaw ↔ AbsLaw :=
  ⟨fun h => reverse (pool_equivalence.mp h), absolute_long⟩
#print axioms equivalent
end RowAudit
