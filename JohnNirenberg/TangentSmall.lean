module

public import JohnNirenberg.TangentGap

@[expose] public section

/-! The lower range of (7). Convexity leaves two power comparisons. -/
noncomputable section
namespace JohnNirenberg.Three.Tangent
open Mesh Set
variable {t x A : ℝ}

lemma phi_le (hx : x ∈ Icc (0:ℝ) 1) : Φ x ≤ x ^ (13/10:ℝ) := by
  have hz := Real.rpow_le_one hx.1 hx.2 (by norm_num : (0:ℝ) ≤ 1/2)
  unfold Φ z
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1 _)
    (by linarith [mul_le_mul_of_nonneg_left hz eps_pos.le])

lemma endpoint {r l : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hxr : x ≤ r*A^2) (hxt : t ≤ l*x)
    (hp : r ^ (3/10:ℝ) ≤ 5/14 * (1-l)) :
    x ^ (13/10:ℝ) ≤ 5/14 * A ^ (3/5:ℝ) * (x-t) := by
  have h := Real.rpow_le_rpow hx hxr (by norm_num : (0:ℝ) ≤ 3/10)
  rw [Real.mul_rpow hr (sq_nonneg _), ← Real.rpow_natCast_mul ha,
    show (↑(2:ℕ):ℝ)*(3/10) = 3/5 by norm_num] at h
  have he := h.trans (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg ha _))
  rw [show (13/10:ℝ) = 3/10 + 1 by norm_num, Real.rpow_add_one' hx (by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_right he hx)
  have hm := mul_le_mul_of_nonneg_left hxt (Real.rpow_nonneg ha (3/5:ℝ))
  linarith

lemma small (ha : 0 < A) (ha' : A ≤ 7/8) (ht : 0 < t) (hrt : t ≤ A^2/2^15)
    (hx : x ∈ Icc (0:ℝ) 1) (hl : 147/128*t ≤ x) (hr : x ≤ A^2/32) :
    Φ x ≤ C A * A^(3/5:ℝ) * (x-t) := by
  let a := 147/128*t
  let b := A^2/32
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have h₁ : a ^ (13/10:ℝ) ≤ 5/14 * A^(3/5:ℝ) * (a-t) := by
    apply endpoint (r := 147/128/2^15) (l := 128/147) ha.le ha₀
      (by norm_num) (by unfold a; linarith) (by unfold a; linarith)
    apply PowerBounds.upper 3 10 <;> norm_num
  have h₂ : b ^ (13/10:ℝ) ≤ 5/14 * A^(3/5:ℝ) * (b-t) := by
    apply endpoint (r := 1/32) (l := 1/2^10) ha.le hb₀
      (by norm_num) (by unfold b; linarith) (by unfold b; linarith)
    apply PowerBounds.upper 3 10 <;> norm_num
  have hp := Real.rpow_nonneg ha.le (3/5:ℝ)
  have hc := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 13/10)).sub
    (ConcaveOn.smul (show 0 ≤ 5/14 * A^(3/5:ℝ) by positivity)
      (concaveOn_id (convex_Ici (0:ℝ))))
  have hm : x ∈ segment ℝ a b := by rw [segment_eq_Icc (hl.trans hr)]; exact ⟨hl,hr⟩
  have h := hc.le_on_segment (show a ∈ Ici (0:ℝ) from ha₀) (show b ∈ Ici (0:ℝ) from hb₀) hm
  simp only [Pi.sub_apply, id_eq, smul_eq_mul] at h
  apply le_trans (phi_le hx)
  apply le_trans (b := 5/14 * A^(3/5:ℝ) * (x-t))
  · rcases le_total (a^(13/10:ℝ) - 5/14*A^(3/5:ℝ)*a)
        (b^(13/10:ℝ) - 5/14*A^(3/5:ℝ)*b) with hab|hab
    · rw [max_eq_right hab] at h
      linarith
    · rw [max_eq_left hab] at h
      linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (C_lower ha') hp)
    (by linarith)

end JohnNirenberg.Three.Tangent
