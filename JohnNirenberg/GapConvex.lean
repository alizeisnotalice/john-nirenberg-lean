module

public import JohnNirenberg.GapCurvature

@[expose] public section

/-! Convexity in the two input functions of the centered p-moment.
The proof uses derivatives only at interior points of the segment. -/
noncomputable section
open Set
namespace JohnNirenberg.Law

def blend (x y t : ℝ) := t * x + (1-t) * y
private def path (p x y t : ℝ) := (blend x y t)^p
private def slope (p x y t : ℝ) := (x-y)*p*(blend x y t)^(p-1)
private def accel (p x y t : ℝ) := p*(p-1)*((blend x y t)^(p-2)*(x-y)^2)

private lemma blend_deriv (x y t : ℝ) : HasDerivAt (blend x y) (x-y) t := by
  have a := (hasDerivAt_id' t).mul_const x
  have b := ((hasDerivAt_id' t).const_sub 1).mul_const y
  have h := a.add b
  rw [show 1*x + -1*y = x-y by ring] at h
  exact h

private lemma path_deriv {p : ℝ} (hp : 1 < p) (x y t : ℝ) :
    HasDerivAt (path p x y) (slope p x y t) t :=
  (blend_deriv x y t).rpow_const (Or.inr hp.le)

private lemma zero_pair {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : blend x y t = 0) : x - y = 0 := by
  have h₁ := mul_nonneg ht.1.le hx
  have h₂ := mul_nonneg (sub_nonneg.mpr ht.2.le) hy
  unfold blend at h
  have he : t*x = 0 := by linarith
  have he' : (1-t)*y = 0 := by linarith
  rw [(mul_eq_zero.mp he).resolve_left ht.1.ne',
    (mul_eq_zero.mp he').resolve_left (sub_pos.mpr ht.2).ne', sub_self]

private lemma slope_deriv {x y t : ℝ} (p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slope p x y) (accel p x y t) t := by
  by_cases hz : blend x y t = 0
  · have he := zero_pair hx hy ht hz
    unfold slope accel
    simp only [he, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    exact hasDerivAt_const _ _
  · have h := (blend_deriv x y t).rpow_const (p := p-1) (Or.inl hz)
    unfold slope accel
    convert h.const_mul ((x-y)*p) using 1
    rw [show p-1-1 = p-2 by ring]
    ring

variable {ι : Type} [Fintype ι] (P : Law ι)

private def variation (g : ℝ → ℝ → ℝ → ℝ) (X Y : ι → ℝ) (t : ℝ) : ℝ :=
  P.avg (fun i => g (X i) (Y i) t) - g (P.avg X) (P.avg Y) t

private lemma variation_deriv {g g' : ℝ → ℝ → ℝ → ℝ} {X Y : ι → ℝ} {t : ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hd : ∀ x y, 0 ≤ x → 0 ≤ y → HasDerivAt (g x y) (g' x y t) t) :
    HasDerivAt (P.variation g X Y) (P.variation g' X Y t) t := by
  have h := P.avg_deriv (X := fun u i => g (X i) (Y i) u) (Y := fun i => g' (X i) (Y i) t)
    (t := t) (fun i => hd _ _ (hx i) (hy i))
  exact h.sub (hd _ _ (P.avg_nonneg hx) (P.avg_nonneg hy))

lemma avg_blend (X Y : ι → ℝ) (t : ℝ) :
    P.avg (fun i => blend (X i) (Y i) t) = blend (P.avg X) (P.avg Y) t := by
  unfold blend
  rw [avg_add, avg_smul, avg_smul]

private lemma variation_convex {p : ℝ} (h₁ : 1 < p) (h₂ : p < 2) {X Y : ι → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    ConvexOn ℝ (Icc 0 1) (P.variation (path p) X Y) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := P.variation (slope p) X Y)
    (f'' := P.variation (accel p) X Y) (convex_Icc 0 1)
  · intro t _
    exact (P.variation_deriv (g := path p) (g' := slope p) hx hy
      (fun x y _ _ => path_deriv h₁ x y t)).continuousAt.continuousWithinAt
  · intro t _
    exact (P.variation_deriv hx hy (fun x y _ _ => path_deriv h₁ x y t)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (P.variation_deriv hx hy (fun _ _ hu hv => slope_deriv p hu hv ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hc := P.curvature h₁ h₂ (X := fun i => blend (X i) (Y i) t) (Y := fun i => X i - Y i)
      (fun i => add_nonneg (mul_nonneg ht.1.le (hx i))
        (mul_nonneg (sub_nonneg.mpr ht.2.le) (hy i))) (fun i => zero_pair (hx i) (hy i) ht)
    rw [P.avg_blend, P.avg_sub] at hc
    unfold variation accel
    rw [avg_smul, sub_nonneg]
    exact mul_le_mul_of_nonneg_left hc (mul_nonneg (zero_le_one.trans h₁.le) (sub_nonneg.mpr h₁.le))

theorem gap_convex {p : ℝ} (h₁ : 1 < p) (h₂ : p < 2) {X Y : ι → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    P.gap p (fun i => u * X i + v * Y i) ≤ u * P.gap p X + v * P.gap p Y := by
  have h := (P.variation_convex h₁ h₂ hx hy).2 (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) hu hv huv
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, variation, path, blend,
    one_mul, sub_self, sub_zero, zero_mul, zero_add, show (1:ℝ)-u=v by linarith] at h
  unfold gap
  rw [P.avg_add, P.avg_smul, P.avg_smul]
  exact h

end JohnNirenberg.Law
