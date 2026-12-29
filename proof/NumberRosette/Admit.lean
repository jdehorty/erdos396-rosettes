module

public import NumberRosette.Tuples

@[expose] public section

/-! # The exact marked Dirichlet polynomial at every admissible location -/
open Finset Filter Real Chowla Chowla.Ladder Chowla.Mellin
noncomputable section
namespace RosetteSieve

variable {S : Finset ℕ} {L N P Q h J : ℕ} {X x U D c a b B C : ℝ}

theorem band_log (hp : 0 < P) (hr : 1 ≤ R U) {w : ℝ} (hb : log P ≤ w * R U)
    {p : ℕ} (h : p ∈ Law.primes P) : log p ≤ (1+w) * R U := by
  obtain ⟨⟨_,hu⟩,hpr⟩ := Law.mem_primes.mp h
  have e := log_le_log (Nat.cast_pos.mpr hpr.pos) (show (p:ℝ) ≤ 2*P by exact_mod_cast hu.le)
  rw [log_mul (by norm_num) (by positivity)] at e
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem bundle (hp : 0 < P) (hr : 1 ≤ R U) (hb : log P ≤ R U)
    (hS : S ⊆ Law.primes P) (v : Fin J → ↥S) :
    0 < divisor v ∧ log (divisor v) ≤ 2*J * R U := by
  have hpos (i : Fin J) : 0 < (v i:ℕ) :=
    (Law.mem_primes.mp (hS (v i).property)).2.pos
  refine ⟨prod_pos (fun i _ => hpos i),?_⟩
  rw [divisor,Nat.cast_prod,log_prod (fun i _ => (Nat.cast_pos.mpr (hpos i)).ne')]
  have hg (i : Fin J) := band_log hp hr (w:=1) (by simpa) (hS (v i).property)
  apply (sum_le_card_nsmul _ _ _ (fun i _ => hg i)).trans_eq
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem supply [σ : Selection] (s : Scale L N D U) (hP : 0 < P) (hQ : 0 < Q) (hb : log P ≤ R U)
    (hu : log Q ≤ |B| * R U) (hS : S ⊆ Law.primes P)
    (hD : 1 + |B| + 2*J ≤ D) :
    @WindowInput (row L N) S (Law.primes Q) U Q J := by
  have hr := s.loglog
  have hr' := zero_le_one.trans hr
  have hj := Nat.cast_nonneg (α:=ℝ) J
  have hB := abs_nonneg B
  let _ : Brush := row L N
  refine ⟨?_,?_,?_⟩
  · intro p hp n
    have he := (Law.mem_primes.mp hp).2.pos
    exact spin_bit he (s.ok he ((band_log hQ hr hu hp).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr'))) n
  · intro g hg hgs n
    exact spin_bit hg (s.tiny hg hgs) n
  intro g hg hgs q inst hq χ t ht
  have hu' := zero_lt_one.trans s.base
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hQ' : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  apply marks s (by positivity) _ (NeZero.pos q) hq χ ht
  intro v
  obtain ⟨hd,hdu⟩ := bundle hP hr hb hS v
  refine ⟨hd,s.ok hd (hdu.trans (mul_le_mul_of_nonneg_right (by linarith) hr')),?_⟩
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hQ'.ne',
    log_div hu'.ne' hg'.ne',abs_le]
  have hgl := log_nonneg (show (1:ℝ) ≤ g by exact_mod_cast hg)
  have hql := log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hQ)
  have hdl := log_nonneg (show (1:ℝ) ≤ divisor v by exact_mod_cast hd)
  constructor
  · linarith only [s.log_save hg hgs,hu,hdu,mul_le_mul_of_nonneg_right hD hr']
  linarith only [hgl,hql,hdl,mul_nonneg (zero_le_one.trans s.width) hr']

theorem located (hc : 1 ≤ c) (hx : 0 < X) (hn : Close c X N) :
    0 < N ∧ |log N-log X| ≤ c := by
  have hc' := zero_lt_one.trans_le hc
  have hn' : 0 < (N:ℝ) := pos_of_mul_pos_right (hx.trans_le hn.1) hc'.le
  have h₁ := log_le_log hx hn.1
  have h₂ := log_le_log hn' hn.2
  rw [log_mul hc'.ne' hn'.ne'] at h₁
  rw [log_mul hc'.ne' hx.ne'] at h₂
  refine ⟨Nat.cast_pos.mp hn',abs_le.mpr ?_⟩
  constructor <;> linarith [log_le_self hc'.le]

def radius (c B : ℝ) (J : ℕ) := c + |B| + 20*((J:ℝ)+10) + 100

theorem across (hc : 1 ≤ c) (hx : 1 < X) (hn : Close c X N)
    (hu : X/8 ≤ U) (hu' : 1 ≤ log U) (hr : 1 ≤ R U)
    (ht : log U ≤ log X + ((J:ℝ)+10)*R X + 1) :
    |log N-log U| ≤ radius c B J * R U := by
  obtain ⟨_,h⟩ := located hc (zero_lt_one.trans hx) hn
  have hb : 0 < U := by linarith
  have h1 := log_le_log (zero_lt_one.trans hx) (show X ≤ 8*U by linarith)
  rw [log_mul (by positivity) hb.ne'] at h1
  have h2 : log X ≤ 9*log U := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 8)]
  have h3 := log_le_log (log_pos hx) h2
  rw [log_mul (by positivity) (by linarith : log U ≠ 0)] at h3
  change R X ≤ log 9 + R U at h3
  have h4 : R X ≤ 10 * R U := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 9)]
  have hr' := zero_le_one.trans hr
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (J:ℝ)+10 by positivity)
  have h6 := le_mul_of_one_le_right (zero_le_one.trans hc) hr
  have h7 := mul_nonneg (abs_nonneg B) hr'
  have h8 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) hr'
  unfold radius
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,log_le_self (by norm_num : (0:ℝ) ≤ 8)]

theorem everywhere [σ : Selection] (hl : 2 ≤ L) (hc : 1 ≤ c) (a b B C : ℝ) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ N, Close c X N →
    ∀ x : ℝ, X/8 ≤ x → log x ≤ log X + ((J:ℝ)+10)*R X →
    ∀ P Q h S, TerminalWindow x P Q h S a b B C →
      Admissible (row L N) x S Q J := by
  let D := radius c B J
  have hD : 1 + |B| + 2*J ≤ D := by unfold D radius; linarith [Nat.cast_nonneg (α:=ℝ) J]
  have hd : 1 ≤ D := by linarith [abs_nonneg B,Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨A,hA⟩ := eventually_atTop.1 (enough hl hd)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (8*A)] with X hx hX
  intro N hn x hx' hh P Q h S hw
  let U : ℝ := ⌈x⌉₊
  have hx₁ := hw.large
  have hx₂ := zero_lt_one.trans hx₁
  have hu : x ≤ U := Nat.le_ceil _
  have hu' : U ≤ 2*x := by
    have ha := Nat.ceil_lt_add_one hx₂.le
    unfold U; linarith
  have hr := hw.scale.trans (R_mono hw.large hu)
  have hlu : 1 ≤ log U := hr.trans (log_le_self (log_pos (hx₁.trans_le hu)).le)
  have he := log_le_log (hx₂.trans_le hu) hu'
  rw [log_mul (by norm_num) hx₂.ne'] at he
  have hloc := across (B:=B) hc hx hn (hx'.trans hu) hlu hr (J:=J)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have s := hA U (by linarith) N (located hc (zero_lt_one.trans hx) hn).1 hloc
  apply supply (B:=B) s (by have := hw.posP; omega) (by have := hw.posQ; omega)
    (hw.upperP.trans (R_mono hw.large hu)) _ hw.primes hD
  exact hw.upperQ.trans (mul_le_mul (le_abs_self _) (R_mono hw.large hu)
    (zero_le_one.trans hw.scale) (abs_nonneg _))

end RosetteSieve
#print axioms RosetteSieve.everywhere
