/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Ladder.TerminalRanges

/-! # From the dyadic estimate to the final sliding estimate -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The analytic input needed for a specific pair of powers and depth. -/
def AtDepth (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
    ∀ r : Brush, Admissible r x S Q J →
    OnDyadic W (fun n => (@F r S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a ∧
      ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x := by
  obtain ⟨B₀,hB₀,h⟩ := hm
  obtain ⟨a,B,hp⟩ := choose_powers b (show 1 ≤ 2*B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a/2) (2*B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J,⟨hJ,hJ'⟩,h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a,2*B₀,B,J,hp,hJ,hJ',?_⟩
  unfold AtDepth
  rw [show 2*B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

theorem FixedBands.sliding [σr : Brush] (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hr : ∀ x : ℝ, X/8 ≤ x → AtDepth W a A B J x)
    (hact : ∀ x : ℝ, X/8 ≤ x → Real.log x ≤ Real.log X + ((J:ℝ)+10)*R X →
      ∀ p q t s, TerminalWindow x p q t s (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
        Admissible σr x s q J)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z*(i:ℝ)^(J-1)) (3*(H*i^(J-1))) (1*(Real.log i)^(-(1:ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  have he := d.window e h hd hd' hj hh hh' hi hk
  have hlx : Real.log x ≤ Real.log X + ((J:ℝ)+10)*R X := by
    have hX : 0 < X := lt_trans zero_lt_one e.gt
    have hT := e.height_pos
    have h₁ : x ≤ (8*X*(height X:ℝ))*(i:ℝ)^(J-1) := by
      have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (i:ℝ)^(J-1))
      linarith
    have h₂ := Real.log_le_log (lt_trans zero_lt_one h.gt) h₁
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h₂
    linarith [log_power_bound (J := J) e.pos.le hu,Real.log_le_self
      (by norm_num : (0:ℝ)≤8),e.large,e.log_height]
  exact ⟨hr x h.far _ _ _ _ he σr (hact x h.far hlx _ _ _ _ he),by
    rw [one_mul,Real.rpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
      (by linarith [h.lo,d.positive])⟩

end Chowla.Ladder
