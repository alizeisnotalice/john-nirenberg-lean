module

public import JohnNirenberg.EntropyPolynomial

@[expose] public section

/-! The first inequality of (13), allowing all three boundary faces. -/
noncomputable section
namespace JohnNirenberg.Three.Entropy
open Real

lemma rescale {m w : ℝ} (hm : 0 < m) (hw : 0 ≤ 1+w) :
    m * P w + (m*(1+w)) * log m ≤ m*(1+w) * log (m*(1+w)) := by
  have hp := mul_le_mul_of_nonneg_left (minorant hw) hm.le
  rw [add_sub_cancel_left] at hp
  rcases hw.eq_or_lt with h|h
  · rw [← h] at hp ⊢
    simpa using hp
  · rw [log_mul hm.ne' h.ne']
    linear_combination hp

lemma algebra (t w : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ((1+t)*(1+w)-1)^2 + ((1+t)*(1+ -w)-1)^2 ≤
    2*((1+t)*(P w + P (-w)) + 2*P t + P (-2*t)) := by
  have h₁ : 0 ≤ (1+t)/3 * (w^2-3*t)^2 := by positivity
  have h₂ : 0 ≤ (1-t)*t^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h₃ : 0 ≤ 3*t^4*(1+t) := by positivity
  unfold P
  linear_combination h₁ + h₂ + h₃

theorem triple {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hs : x+y+c = 3) (hxy : 2 ≤ x+y) :
    (x-1)^2 + (y-1)^2 ≤ 2 * (x*log x + y*log y + c*log c) := by
  let t := (x+y)/2-1
  let w := (x-y)/(x+y)
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1/2 := by unfold t; linarith
  have hm : 0 < 1+t := by positivity
  have h₀ : 0 < x+y := by linarith
  have ex : (1+t)*(1+w) = x := by unfold t w; field_simp; ring
  have ey : (1+t)*(1+ -w) = y := by unfold t w; field_simp; ring
  have hw : 0 ≤ 1+w := nonneg_of_mul_nonneg_right (hx.trans ex.ge) hm
  have hw' : 0 ≤ 1+ -w := nonneg_of_mul_nonneg_right (hy.trans ey.ge) hm
  have h₁ := rescale hm hw
  have h₂ := rescale hm hw'
  rw [ex] at h₁
  rw [ey] at h₂
  have h₃ := minorant hm.le
  rw [add_sub_cancel_left] at h₃
  have h₄ := minorant hc
  rw [show c-1 = -2*t by unfold t; linarith] at h₄
  have h₅ := algebra t w ht ht'
  rw [ex, ey] at h₅
  have he : (x+y)*log (1+t) = 2*(1+t)*log (1+t) := by unfold t; ring
  linear_combination h₅ + 2*h₁ + 2*h₂ + 4*h₃ + 2*h₄ - 2*he

end JohnNirenberg.Three.Entropy
