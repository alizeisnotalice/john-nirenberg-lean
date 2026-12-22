module

public import JohnNirenberg.GapConvex
public import JohnNirenberg.Comparison

@[expose] public section

/-! The two-restriction estimate before (5c). In a vanishing branch
the scaled function is assigned zero, in agreement with division in ℝ. -/
noncomputable section
open Set
namespace JohnNirenberg
namespace Law
variable {ι : Type} [Fintype ι] (P : Law ι)

lemma eq_zero_of_avg_zero (hp : ∀ i, 0 < P.mass i) {X : ι → ℝ} (hx : ∀ i, 0 ≤ X i)
    (he : P.avg X = 0) (i : ι) : X i = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => P.mass j * X j) (fun j _ => mul_nonneg (P.nonneg j) (hx j))).mp he
  exact (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hp i).ne'

private lemma weight_identity {u C : ℝ} (hu : 0 ≤ u) (hc : 0 < C) (g : ℝ) :
    u / (2*C) * ((C/u)^(13/9:ℝ) * g) = C^(4/9:ℝ) / 2 * (g / u^(4/9:ℝ)) := by
  have e (x : ℝ) (hx : 0 ≤ x) : x^(13/9:ℝ) = x^(4/9:ℝ) * x := by
    rw [show (13/9:ℝ) = 4/9+1 by norm_num, Real.rpow_add_one' hx (by norm_num)]
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [Real.zero_rpow (by norm_num : (4/9:ℝ) ≠ 0)]
    simp
  · rw [Real.div_rpow hc.le hu, e C hc.le, e u hu]
    have hpu := Real.rpow_pos_of_pos h (4/9)
    field_simp

theorem split_gap {X Y : ι → ℝ} (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < C) (he : u+v=2*C)
    (xu : u = 0 → ∀ i, X i = 0) (yv : v = 0 → ∀ i, Y i = 0) :
    P.gap (13/9) (fun i => (X i + Y i) / 2) ≤
    C^(4/9:ℝ) / 2 * (P.gap (13/9) X / u^(4/9:ℝ) + P.gap (13/9) Y / v^(4/9:ℝ)) := by
  have h₁ : 0 ≤ u/(2*C) := by positivity
  have h₂ : 0 ≤ v/(2*C) := by positivity
  have h₃ : u/(2*C)+v/(2*C) = 1 := by
    rw [← add_div, he, div_self (by positivity)]
  have hh := P.gap_convex (by norm_num : (1:ℝ) < 13/9) (by norm_num)
    (X := fun i => C/u * X i) (Y := fun i => C/v * Y i)
    (fun i => mul_nonneg (by positivity) (hx i)) (fun i => mul_nonneg (by positivity) (hy i))
    h₁ h₂ h₃
  have eq (r z : ℝ) (hz : r = 0 → z = 0) : r/(2*C)*(C/r*z) = z/2 := by
    by_cases hr : r = 0
    · simp [hz hr]
    · field_simp
  have heq : (fun i => u/(2*C)*(C/u*X i) + v/(2*C)*(C/v*Y i)) =
      (fun i => (X i+Y i)/2) := by
    funext i
    rw [eq u (X i) (fun hr => xu hr i), eq v (Y i) (fun hr => yv hr i), add_div]
  rw [heq, gap_smul _ (by positivity) hx, gap_smul _ (by positivity) hy,
    weight_identity hu hc, weight_identity hv hc, ← mul_add] at hh
  exact hh

end Law
namespace Mesh

def Φ (x : ℝ) : ℝ := x ^ (13/10:ℝ) * (1 - ε + z x)

lemma Φ_shift {x u e : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (he : 0 ≤ e) (he' : e ≤ 2/5) :
    Φ (x*u) / u^e =
      x^(13/10:ℝ) * ((1-ε)*u^(13/10-e) + z x*u^(9/5-e)) := by
  have hpow (r : ℝ) (hr : e < r) : u^r / u^e = u^(r-e) := by
    rcases hu.eq_or_lt with h | h
    · subst u
      rw [Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (by linarith : r-e ≠ 0), zero_div]
    · exact (Real.rpow_sub h _ _).symm
  have h₁ : u^(13/10:ℝ) * u^(1/2:ℝ) = u^(9/5:ℝ) := by
    rw [← Real.rpow_add' hu (by norm_num : (13/10:ℝ) + 1/2 ≠ 0)]
    norm_num
  unfold Φ z
  rw [Real.mul_rpow hx hu, Real.mul_rpow hx hu,
    ← hpow (13/10) (by linarith), ← hpow (9/5) (by linarith), ← h₁]
  ring

lemma mean_shift {x u e : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (_he : 0 ≤ e) (he' : e ≤ 2/5) :
    (x*u)^(13/9:ℝ) / u^e = x^(13/10:ℝ) * (y x*u^(13/9-e)) := by
  have hh : x^(13/9:ℝ) = x^(13/10:ℝ) * y x := by
    unfold y
    rw [← Real.rpow_add' hx (by norm_num : (13/10:ℝ) + 13/90 ≠ 0)]
    norm_num
  rw [Real.mul_rpow hx hu, hh]
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [Real.zero_rpow (by norm_num : (13/9:ℝ) ≠ 0), Real.zero_rpow (by linarith : 13/9-e ≠ 0)]
    ring
  · rw [Real.rpow_sub h]
    ring

end Mesh
end JohnNirenberg
