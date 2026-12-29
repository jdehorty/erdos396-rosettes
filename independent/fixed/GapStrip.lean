import ShiftOne
/-! Fixed-shift separation of two large prime labels. -/

/-! ## Strip -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma squeeze_product {X q r t p s a b H : ℕ}
    (h₁ : q*t+1 = p*a) (h₂ : r*t+1 = s*b) (hu : r*t+1 ≤ X+1)
    (hp : s ≤ X+1) (hd : p ≤ s+H) (he : r*a < q*b) :
    p*s ≤ q*(H+1)*(X+1) := by
  have h : p + p*(r*a) ≤ p*(q*b) := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt he)
    rw [Nat.mul_succ] at this; omega
  have e : p ≤ q*(1+H*b) := by
    have hf := Nat.mul_le_mul_right (q*b) hd
    have hg := congrArg (r*·) h₁
    have hh := congrArg (q*·) h₂
    linarith only [hf,hg,hh,h,Nat.zero_le r]
  calc
    _ ≤ q*(1+H*b)*s := Nat.mul_le_mul_right _ e
    _ = q*(s+H*(s*b)) := by ring
    _ ≤ q*((X+1)+H*(X+1)) := Nat.mul_le_mul_left _
      (Nat.add_le_add hp (Nat.mul_le_mul_left _ (h₂.ge.trans hu)))
    _ = _ := by ring

theorem repulsion {X q r p s H : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (hv : (p,s) ∈ physical X q r) (h₁ : p ≤ s+H) (h₂ : s ≤ p+H) :
    p*s ≤ max q r*(H+1)*(X+1) := by
  obtain ⟨h,_,t,ht,hp,hs⟩ := mem_filter.mp hv
  obtain ⟨hu,hv⟩ := row_window ht
  obtain ⟨u,v⟩ := mem_product.mp h
  have hpu := (mem_Icc.mp (mem_filter.mp u).1).2
  have hsv := (mem_Icc.mp (mem_filter.mp v).1).2
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hs
  change q*t+1=p*a at ha
  change r*t+1=s*b at hb
  have hne : r*a ≠ q*b := by
    intro h'
    have hd : q ∣ r*a := h'.symm ▸ dvd_mul_right q b
    have hd' := (Nat.coprime_primes hq hr |>.mpr he).dvd_of_dvd_mul_left hd
    have hf : q ∣ q*t+1 := by rw [ha]; exact dvd_mul_of_dvd_right hd' p
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub hf (dvd_mul_right q t))
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact (squeeze_product ha hb (mem_Icc.mp hv).2 hsv h₁ hl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))
  · rw [mul_comm p s]
    exact (squeeze_product hb ha (mem_Icc.mp hu).2 hpu h₂ hl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
#print axioms repulsion
end ShiftOne
end
end

/-! ## StripCount -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def narrow (X q r H : ℕ) :=
  (physical X q r).filter fun v => v.1 ≤ v.2+H ∧ v.2 ≤ v.1+H

theorem narrow_bound (X H : ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r) :
    #(narrow X q r H) ≤ Nat.sqrt (max q r*(H+1)*(X+1)) * (2*H+1) := by
  let K := max q r*(H+1)*(X+1)
  let code := fun v : ℕ × ℕ => (min v.1 v.2, v.1+H-v.2)
  let Z := Icc 1 (Nat.sqrt K) ×ˢ range (2*H+1)
  have hh : #Z = Nat.sqrt K*(2*H+1) := by simp [Z]
  rw [← hh]
  apply card_le_card_of_injOn code
  · rintro ⟨p,s⟩ h
    obtain ⟨hv,hd,hf⟩ := mem_filter.mp h
    obtain ⟨hp,hs⟩ := mem_product.mp (mem_filter.mp hv).1
    have hm : 1 ≤ min p s := le_min (mem_Icc.mp (mem_filter.mp hp).1).1
      (mem_Icc.mp (mem_filter.mp hs).1).1
    have hg : min p s ≤ Nat.sqrt K :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul (min_le_left ..) (min_le_right ..)).trans
        (repulsion hq hr he hv hd hf))
    change (min p s,p+H-s) ∈ Icc 1 (Nat.sqrt K) ×ˢ range (2*H+1)
    dsimp only at hd hf
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hm,hg⟩,mem_range.mpr (by dsimp only; omega)⟩
  · rintro ⟨p,s⟩ hv ⟨a,b⟩ hw hg
    obtain ⟨hd,hf⟩ := (mem_filter.mp hv).2
    obtain ⟨hd',hf'⟩ := (mem_filter.mp hw).2
    simp only [code,Prod.mk.injEq] at hg ⊢
    dsimp only at hd hf hd' hf'
    omega

theorem narrow_sq {X q r : ℕ} (H : ℕ) (hx : 0 < X) (hq : q.Prime) (hr : r.Prime) (he : q ≠ r) :
    (#(narrow X q r H):ℝ)^2 ≤ 8*(max q r:ℕ)*((H:ℝ)+1)^3*X := by
  let K := max q r*(H+1)*(X+1)
  have ht := (narrow_bound X H hq hr he).trans
    (Nat.mul_le_mul_left (Nat.sqrt K) (by omega : 2*H+1 ≤ 2*(H+1)))
  have hg : #(narrow X q r H)^2 ≤ (max q r*(H+1)*(2*X)) * (2*(H+1))^2 := by
    apply (Nat.pow_le_pow_left ht 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ ((Nat.sqrt_le' K).trans
      (Nat.mul_le_mul_left _ (by omega : X+1 ≤ 2*X)))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hg
  push_cast at hh ⊢
  linarith

theorem narrow_small {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (H : ℕ → ℕ) (hh : Small (fun X => ((H X:ℝ)+1)^3)) :
    Small (fun X => (#(narrow X q r (H X)):ℝ)) := by
  intro ε hε
  have hp : 0 < (max q r : ℕ) := hq.pos.trans_le (le_max_left ..)
  have hp' : 0 < ((max q r : ℕ):ℝ) := Nat.cast_pos.mpr hp
  filter_upwards [hh _ (by positivity : 0 < ε^2/(8*(max q r:ℕ))),eventually_gt_atTop 0] with X h hx
  rw [Nat.abs_cast]
  apply le_of_sq_le_sq _ (by positivity)
  apply (narrow_sq (H X) hx hq hr he).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have h₀ := (le_abs_self _).trans (show _ ≤ _ from
    (le_div_iff₀ (by positivity : 0 < 8*((max q r:ℕ):ℝ))).mpr h)
  rw [le_div_iff₀ (by positivity)] at h₀
  linarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) X)]
#print axioms narrow_small
end ShiftOne
end
end

/-! ## Recover -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def witness (X q r p s b : ℕ) : Prop :=
    (p,s) ∈ physical X q r ∧ ∃ t ∈ Icc 1 (cap X q r), p ∣ q*t+1 ∧ r*t+1 = s*b

lemma key_congr {X q r p s b H : ℕ} (hw : witness X q r p s b) (h : p ≤ s+H) :
    q*b*(s+H-p)+r ≡ q*b*H+q [MOD p] := by
  obtain ⟨_,t,_,hp,hs⟩ := hw
  have he : q*b*(s+H-p)+r+q*b*p = r*(q*t+1)+(q*b*H+q) := by
    have e := congrArg (q*b*·) (Nat.sub_add_cancel h)
    have f := congrArg (q*·) hs
    linarith
  have h₁ : q*b*p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have h₂ : r*(q*t+1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp _)
  calc
    _ ≡ q*b*(s+H-p)+r+q*b*p [MOD p] := by simp
    _ ≡ q*b*H+q [MOD p] := by rw [he]; simpa using (h₂.add_right (q*b*H+q))

lemma small_cofactor {X q r p s b : ℕ} (hw : witness X q r p s b) :
    1 ≤ b ∧ b ≤ Nat.sqrt (X+1) := by
  obtain ⟨h,t,ht,_,hb⟩ := hw
  have hu := (mem_Icc.mp (row_window ht).2).2
  have hs := (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).2).2.2
  change X < s^2 at hs
  rw [hb] at hu
  have h₀ : 0 < s := by nlinarith
  have hh : b ≤ s := Nat.le_of_mul_le_mul_left
    (hu.trans (show X+1 ≤ s*s by rw [← sq]; exact hs)) h₀
  exact ⟨Nat.pos_of_mul_pos_left (show 0 < s*b by omega),
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_right b hh).trans hu)⟩

lemma unique_key {X q r p s p' s' b H : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (hw : witness X q r p s b) (hw' : witness X q r p' s' b)
    (ha : p ≤ s+H) (hb : p' ≤ s'+H) (hd : s ≤ p+H)
    (hgap : s+H-p = s'+H-p')
    (hsize : q * Nat.sqrt (X+1) * (2*H) + q+r ≤ X) :
    (p,s) = (p',s') := by
  let U := q*b*(s+H-p)+r
  let V := q*b*H+q
  have hn : U ≠ V := by
    intro h
    have hz : q ∣ q*b*H+q := dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_refl q)
    have hx : q ∣ q*b*(s+H-p)+r := by change q ∣ U; rw [h]; exact hz
    exact he ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right q b) (s+H-p))).mpr hx))
  have hg := Nat.mul_le_mul_left q (small_cofactor hw).2
  have hu : U ≤ X := by
    have := Nat.mul_le_mul hg (show s+H-p ≤ 2*H by omega)
    unfold U; omega
  have hv : V ≤ X := by
    have := Nat.mul_le_mul hg (show H ≤ 2*H by omega)
    unfold V; omega
  have e₁ : U ≡ V [MOD p] := key_congr hw ha
  have e₂ : U ≡ V [MOD p'] := by unfold U; rw [hgap]; exact key_congr hw' hb
  have hpp : p = p' := by
    by_contra hne
    have h₁ := (mem_filter.mp (mem_product.mp (mem_filter.mp hw.1).1).1).2
    have h₂ := (mem_filter.mp (mem_product.mp (mem_filter.mp hw'.1).1).1).2
    have hc := (Nat.coprime_primes h₁.1 h₂.1).mpr hne
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨e₁,e₂⟩
    have hx : X < p*p' := by
      rcases le_total p p' with h|h
      · exact h₁.2.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ h)
      · exact h₂.2.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ h)
    exact hn (hm.eq_of_lt_of_lt (hu.trans_lt hx) (hv.trans_lt hx))
  exact Prod.ext hpp (by dsimp; omega)
#print axioms unique_key
end ShiftOne
end
end

/-! ## Wide -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
theorem strip_bound {X q r H : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (hsize : q * Nat.sqrt (X+1) * (2*H) + q+r ≤ X) :
    #(narrow X q r H) ≤ Nat.sqrt (X+1)*(2*H+1) := by
  have hw (v : ℕ × ℕ) (h : v ∈ narrow X q r H) : ∃ b, witness X q r v.1 v.2 b := by
    have h₁ := (mem_filter.mp h).1
    obtain ⟨_,_,t,ht,hp,b,hb⟩ := mem_filter.mp h₁
    exact ⟨b,h₁,t,ht,hp,hb⟩
  choose! b hb using hw
  let key := fun v : ℕ × ℕ => (b v,v.2+H-v.1)
  have hn : #(Icc 1 (Nat.sqrt (X+1)) ×ˢ range (2*H+1)) = Nat.sqrt (X+1)*(2*H+1) := by simp
  rw [← hn]
  apply card_le_card_of_injOn key
  · intro v h
    have h₁ := (mem_filter.mp h).2
    exact mem_product.mpr ⟨mem_Icc.mpr (small_cofactor (hb v h)),
      mem_range.mpr (by dsimp [key]; omega)⟩
  · intro u hu v hv h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    have h₃ := hb v hv
    rw [← h₁] at h₃
    exact unique_key hq hr he (hb u hu) h₃ hu'.1 hv'.1 hu'.2 h₂ hsize

def Thin (H : ℕ → ℕ) := Small (fun X => ((H X:ℝ)+1)^2)
lemma strip_mass {H : ℕ → ℕ} (hh : Thin H) :
    Small (fun X => (Nat.sqrt (X+1):ℝ) * (2*H X+1)) := by
  intro ε he
  filter_upwards [hh _ (show 0 < ε^2/8 by positivity),eventually_gt_atTop 0] with X hx hX
  have h₁ : (Nat.sqrt (X+1):ℝ)^2 ≤ 2*X := by
    exact_mod_cast (Nat.sqrt_le' (X+1)).trans (show X+1 ≤ 2*X by omega)
  have h₂ : (2*(H X:ℝ)+1)^2 ≤ (ε^2/2)*X := by
    have hz := (le_abs_self _).trans hx
    nlinarith [Nat.cast_nonneg (α:=ℝ) (H X)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem thin_vanish {H : ℕ → ℕ} (hh : Thin H) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r) :
    Small (fun X => (#(narrow X q r (H X)):ℝ)) := by
  intro ε hε
  have hp := hq.pos
  filter_upwards [strip_mass hh ε hε,strip_mass hh _ (show 0 < 1/(2*(q:ℝ)) by positivity),
    eventually_ge_atTop (2*(q+r))] with X hx hg ht
  have h₁ : q * Nat.sqrt (X+1) * (2*H X) + q + r ≤ X := by
    have h₂ := (le_abs_self _).trans hg
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h₂
    have h₃ : 2*((q:ℝ)+r) ≤ X := by exact_mod_cast ht
    have h₄ : (q:ℝ) * Nat.sqrt (X+1) * (2*H X) + q+r ≤ X := by
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (X+1)))]
    exact_mod_cast h₄
  rw [Nat.abs_cast]
  apply le_trans _ ((le_abs_self _).trans hx)
  exact_mod_cast strip_bound hq hr he h₁
#print axioms thin_vanish
end ShiftOne
end
end

/-! ## Key -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma local_key {X q r p s p' s' b H : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (hw : witness X q r p s b) (hw' : witness X q r p' s' b)
    (ha : p ≤ s+H) (hb : p' ≤ s'+H) (hd : s ≤ p+H)
    (hgap : s+H-p = s'+H-p')
    (hsize : q * b * (2*H) + q+r ≤ X) :
    (p,s) = (p',s') := by
  let U := q*b*(s+H-p)+r
  let V := q*b*H+q
  have hn : U ≠ V := by
    intro h
    have hz : q ∣ q*b*H+q := dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_refl q)
    have hx : q ∣ q*b*(s+H-p)+r := by change q ∣ U; rw [h]; exact hz
    exact he ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right q b) (s+H-p))).mpr hx))
  have hg : q*b ≤ q*b := le_rfl
  have hu : U ≤ X := by
    have := Nat.mul_le_mul hg (show s+H-p ≤ 2*H by omega)
    unfold U; omega
  have hv : V ≤ X := by
    have := Nat.mul_le_mul hg (show H ≤ 2*H by omega)
    unfold V; omega
  have e₁ : U ≡ V [MOD p] := key_congr hw ha
  have e₂ : U ≡ V [MOD p'] := by unfold U; rw [hgap]; exact key_congr hw' hb
  have hpp : p = p' := by
    by_contra hne
    have h₁ := (mem_filter.mp (mem_product.mp (mem_filter.mp hw.1).1).1).2
    have h₂ := (mem_filter.mp (mem_product.mp (mem_filter.mp hw'.1).1).1).2
    have hc := (Nat.coprime_primes h₁.1 h₂.1).mpr hne
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨e₁,e₂⟩
    have hx : X < p*p' := by
      rcases le_total p p' with h|h
      · exact h₁.2.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ h)
      · exact h₂.2.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ h)
    exact hn (hm.eq_of_lt_of_lt (hu.trans_lt hx) (hv.trans_lt hx))
  exact Prod.ext hpp (by dsimp; omega)
#print axioms local_key
end ShiftOne
end
end

/-! ## BandKey -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def near (X q r J : ℕ) := (physical X q r).filter fun v =>
  ∃ b, witness X q r v.1 v.2 b ∧ v.1 ≤ v.2+J/b ∧ v.2 ≤ v.1+J/b

theorem near_count {X q r J : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r)
    (hsize : 2*q*J + q+r ≤ X) :
    (#(near X q r J):ℝ) ≤ 3*(J:ℝ)*(1+log J) := by
  have hw (v : ℕ × ℕ) (h : v ∈ near X q r J) :
      ∃ b, witness X q r v.1 v.2 b ∧ v.1 ≤ v.2+J/b ∧ v.2 ≤ v.1+J/b :=
    (mem_filter.mp h).2
  choose! b hb using hw
  let key := fun v : ℕ × ℕ => (⟨b v,v.2+J/b v-v.1⟩ : Σ _ : ℕ, ℕ)
  let T := (Icc 1 J).sigma (fun j => range (2*(J/j)+1))
  have hi : #(near X q r J) ≤ #T := by
    apply card_le_card_of_injOn key
    · intro v h
      obtain ⟨hv,h₁,h₂⟩ := hb v h
      have h₃ := (mem_filter.mp hv.1).2.1
      have h₄ := (small_cofactor hv).1
      have h₅ : 1 ≤ J/b v := by omega
      have h₆ : b v ≤ J := by simpa using (Nat.le_div_iff_mul_le h₄).mp h₅
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₄,h₆⟩, mem_range.mpr (by dsimp [key]; omega)⟩
    · intro u hu v hv h
      have h₁ : b u = b v := congrArg Sigma.fst h
      have h₂ : u.2+J/b u-u.1=v.2+J/b v-v.1 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
      obtain ⟨hu',h₃,h₄⟩ := hb u hu
      obtain ⟨hv',h₅,_⟩ := hb v hv
      rw [← h₁] at hv' h₅ h₂
      have hs : q*b u*(2*(J/b u))+q+r ≤ X := by
        linarith [Nat.mul_le_mul_left (2*q) (Nat.mul_div_le J (b u))]
      exact local_key hq hr he hu' hv' h₃ h₅ h₄ h₂ hs
  apply (Nat.cast_le.mpr hi).trans
  unfold T
  rw [card_sigma,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J)
    (by positivity : 0 ≤ 3*(J:ℝ)))
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rw [card_range,Rat.cast_inv,Rat.cast_natCast]
  apply le_trans (b:=3*((J/j:ℕ):ℝ))
  · have := Nat.div_pos h₂ h₁
    exact_mod_cast (show 2*(J/j)+1 ≤ 3*(J/j) by omega)
  · rw [mul_assoc,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
#print axioms near_count
end ShiftOne
end
end

/-! ## Relative -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def width (X : ℕ) := ⌊(X:ℝ)/(1+log X)^2⌋₊
theorem width_limit : Small (fun X => (width X:ℝ)*(1+log X)) := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1/ε)]
    with X hx h
  have hn := Real.log_natCast_nonneg X
  have hi : 1 ≤ ε*(1+log X) := by
    change 1/ε ≤ log X at h
    linarith [(div_le_iff₀ he).mp h]
  rw [abs_of_nonneg (by positivity)]
  have hg : (width X:ℝ) ≤ X/(1+log X)^2 := Nat.floor_le (by positivity)
  apply (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 1+log X)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (X:ℝ)*(1+log X))]

theorem near_small {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r) :
    Small (fun X => (#(near X q r (width X)):ℝ)) := by
  intro ε hε
  have hp := hq.pos
  filter_upwards [width_limit _ (show 0 < ε/3 by positivity),
    width_limit _ (show 0 < 1/(4*(q:ℝ)) by positivity),eventually_ge_atTop (2*(q+r))]
    with X h g hx
  have hl := Real.log_natCast_nonneg X
  have hv : (width X:ℝ) ≤ |(width X:ℝ)*(1+log X)| :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 1+log X)).trans (le_abs_self _)
  have hb : 4*(q:ℝ)*width X ≤ X := by
    have := hv.trans g
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at this
    linarith
  have hsize : 2*q*width X+q+r ≤ X := by
    have hg : 4*q*width X ≤ X := by exact_mod_cast hb
    linarith
  rw [Nat.abs_cast]
  apply (near_count hq hr he hsize).trans
  have hu : log (width X) ≤ log X := by
    by_cases hh : width X = 0
    · simpa [hh] using hl
    apply log_le_log (by positivity)
    exact (show (width X:ℝ) ≤ X/(1+log X)^2 from Nat.floor_le (by positivity)).trans
      (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)))
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (width X)),(le_abs_self _).trans h]

def closeLabels (X q r : ℕ) := (physical X q r).filter fun v =>
  2*(Nat.dist v.1 v.2:ℝ)*(1+log X)^2 ≤ v.2
theorem close_small {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (he : q ≠ r) :
    Small (fun X => (#(closeLabels X q r):ℝ)) := by
  intro ε hε
  filter_upwards [near_small hq hr he ε hε,eventually_ge_atTop 1] with X hx hX
  rw [Nat.abs_cast] at hx ⊢
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨p,s⟩ hh
  obtain ⟨hv,hg⟩ := mem_filter.mp hh
  obtain ⟨_,_,t,ht,hp,b,hb⟩ := mem_filter.mp hv
  change r*t+1=s*b at hb
  have hu := (mem_Icc.mp (row_window ht).2).2
  have h₁ : (s:ℝ)*b ≤ 2*X := by exact_mod_cast (show s*b ≤ 2*X by omega)
  have h₂ : 0 < b := Nat.pos_of_mul_pos_left (show 0 < s*b by omega)
  have hl := Real.log_natCast_nonneg X
  have hw : Nat.dist p s ≤ width X / b := by
    rw [Nat.le_div_iff_mul_le h₂]
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),Nat.cast_mul]
    dsimp only at hg
    linarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) b)]
  refine mem_filter.mpr ⟨hv,b,⟨hv,t,ht,hp,hb⟩,?_⟩
  unfold Nat.dist at hw
  dsimp only
  omega
#print axioms close_small
end ShiftOne
end
end

/-! ## Last -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def remote (X q r : ℕ) :=
  (physical X q r).filter fun v => (v.2:ℝ) < 2*(Nat.dist v.1 v.2:ℝ)*(1+log X)^2
def farExcess (X : ℕ) (P : Finset ℕ) :=
  outside P (fun q r => (#(remote X q r):ℝ) - (cap X q r:ℝ)*(Pair.B X/(X:ℝ))^2)

theorem remove_close {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) :
    Small (fun X => raw X P - farExcess X P) := by
  simp only [raw,farExcess,outside,← sum_sub_distrib,sub_sub_sub_cancel_right]
  apply finite_small P
  intro q hq
  apply finite_small (P.erase q)
  intro r hr
  have ht (X : ℕ) : (#(physical X q r):ℝ)- #(remote X q r) = #(closeLabels X q r) := by
    apply sub_eq_iff_eq_add.mpr
    have hh := card_filter_add_card_filter_not (s:=physical X q r)
      (fun v => 2*(Nat.dist v.1 v.2:ℝ)*(1+log X)^2 ≤ v.2)
    simp only [not_le] at hh
    rw [← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n:ℝ)) hh.symm
  simp_rw [ht]
  exact close_small (hp _ hq) (hp _ (mem_erase.mp hr).2) (Ne.symm (mem_erase.mp hr).1)

def FarUpper : Prop := ∀ A B : ℕ, 0 < A → ∀ R δ : ℝ, 0 < δ →
  ∃ P : Finset ℕ, R < massP P ∧ (∀ q ∈ P, q.Prime ∧ B < q) ∧
    (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
    ∀ᶠ X : ℕ in atTop, farExcess X P ≤ δ * (massP P)^2 * X

theorem far_iff : Fixed {1} 2 ↔ FarUpper := by
  rw [fixed_iff]
  constructor
  · intro h A B ha R δ he
    obtain ⟨P,hm,hp,hr,hx⟩ := h A B ha (max R 0) _ (half_pos he)
    refine ⟨P,(le_max_left ..).trans_lt hm,hp,hr,?_⟩
    filter_upwards [hx] with X hX
    apply le_trans _ (hX.trans (by
      have := mul_nonneg (sq_nonneg (massP P)) (Nat.cast_nonneg (α:=ℝ) X)
      linarith [mul_nonneg he.le this] : δ/2*(massP P)^2*X ≤ δ*(massP P)^2*X))
    unfold farExcess raw outside
    apply sum_le_sum; intro q _
    apply sum_le_sum; intro r _
    exact sub_le_sub (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl
  · intro h A B ha R δ he
    obtain ⟨P,hm,hp,hr,hx⟩ := h A B ha (max R 0) _ (half_pos he)
    have h₁ : 0 < massP P := (le_max_right ..).trans_lt hm
    refine ⟨P,(le_max_left ..).trans_lt hm,hp,hr,?_⟩
    filter_upwards [hx,remove_close (fun q hq => (hp q hq).1)
      _ (by positivity : 0 < δ/2*(massP P)^2)] with X hX hh
    linarith [(abs_le.mp hh).2]
#print axioms remove_close
#print axioms far_iff
#print FarUpper
end ShiftOne
end
end
