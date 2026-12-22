module

public import JohnNirenberg.FiniteLaw
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Nonnegativity of the second variation of the Jensen gap, including
coordinates that are identically zero on the segment. -/
noncomputable section
namespace JohnNirenberg.Law

private lemma tangent_square {x v : ℝ} (hx : 0 ≤ x) (hzero : x = 0 → v = 0)
    (p c : ℝ) :
    2 * c * v - c^2 * x^(2-p) ≤ x^(p-2) * v^2 := by
  rcases hx.eq_or_lt with hz | hp
  · rw [hzero hz.symm]
    nlinarith [mul_nonneg (sq_nonneg c) (Real.rpow_nonneg hx (2-p))]
  · have ht := Real.rpow_pos_of_pos hp (2-p)
    rw [show p-2 = -(2-p) by ring, Real.rpow_neg hx]
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    nlinarith only [sq_nonneg (v - c * x^(2-p))]

variable {ι : Type} [Fintype ι] (P : Law ι)

theorem curvature {p : ℝ} (h₁ : 1 < p) (h₂ : p < 2) {X Y : ι → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hz : ∀ i, X i = 0 → Y i = 0) :
    (P.avg X)^(p-2) * (P.avg Y)^2 ≤ P.avg (fun i => X i^(p-2) * Y i^2) := by
  have hm := P.avg_nonneg hx
  have hr : 0 ≤ 2-p := by linarith
  have hq : 2-p ≤ 1 := by linarith
  let c := P.avg Y / (P.avg X)^(2-p)
  have ht := P.avg_mono (fun i => tangent_square (hx i) (hz i) p c)
  rw [avg_sub, avg_smul, avg_smul] at ht
  have h := P.avg_concave hr hq hx
  apply le_trans _ ht
  apply le_trans _ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg c)))
  rw [show p-2 = -(2-p) by ring, Real.rpow_neg hm]
  unfold c
  by_cases he : (P.avg X)^(2-p) = 0
  · simp [he]
  · apply le_of_eq
    field_simp
    ring

end JohnNirenberg.Law
