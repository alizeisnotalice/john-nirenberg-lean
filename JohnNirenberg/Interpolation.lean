module

public import JohnNirenberg.MeshProof
public import JohnNirenberg.ZeroEndpoint
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Interpolation of (5c). The coefficient of z is nonnegative for all the
auxiliary exponents used here, by two elementary lower bounds from V. -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

def comparison (a x h : ℝ) : ℝ :=
  1/4 * ((1-ε)*F (13/10) h + z x * F (9/5) h) +
    3/4 * (y x + (F a h)^(4/9:ℝ) * bracket F a x h) - (1-ε+z x)

lemma eps_pos : 0 < ε := by unfold ε; positivity
lemma eps_le : ε ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

lemma comparison_identity (a x h : ℝ) (hh : 0 < h) :
    comparison a x h = h^2 * residual a x h := by
  unfold comparison residual J bracket V
  simp only [ite_eq_right hh.ne']
  field_simp
  ring

theorem nonzero_endpoint {i d : ℕ} (hr : admissible i d)
    {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : comparison (i/10) (density d) h ≤ 0 := by
  rcases hh.1.eq_or_lt with he | hp
  · subst h
    simp only [comparison, bracket, F_zero, Real.one_rpow]
    exact le_of_eq (by ring)
  rw [comparison_identity _ _ _ hp]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    ((residual_neg hr ⟨hp,hh.2⟩).le.trans (by norm_num))

theorem endpoint_zero {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : comparison (9/10) 0 h ≤ 0 := by
  have hy : y 0 = 0 := Real.zero_rpow (by norm_num)
  have hz : z 0 = 0 := by unfold z; rw [Real.zero_rpow (by norm_num), mul_zero]
  have he : (F (9/10) h) ^ (13/9:ℝ) = (F (9/10) h) ^ (4/9:ℝ) * F (9/10) h := by
    rw [show (13/9:ℝ) = 4/9+1 by norm_num,
      Real.rpow_add_one' (F_nonneg _ hh) (by norm_num)]
  have h₀ := zero_endpoint hh
  rw [he] at h₀
  unfold comparison bracket
  rw [hz, hy, show (13/10:ℝ)-4/9*(9/10) = 9/10 by norm_num]
  have hx := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr eps_le)
  linear_combination hx / 4

private lemma F_low {r h : ℝ} (hr : r ∈ Icc (1:ℝ) 2) (hh : h ∈ Icc (0:ℝ) 1) :
    1 + h^2 * (r * (r-1)/2) ≤ F r h := by
  have hv := V_mono hr.1 hr.2 (left_mem_Icc.mpr zero_le_one) hh hh.1
  rw [F_as_V]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by simpa [V] using hv) (sq_nonneg h)) _

private lemma F_low_small {a h : ℝ} (ha : a = 0 ∨ a ∈ Icc (1/2:ℝ) (9/10))
    (hh : h ∈ Icc (0:ℝ) 1) : 1 - h^2 / 3 ≤ F a h := by
  rcases ha with he | ha
  · subst a
    simp only [F,Real.rpow_zero]
    nlinarith [sq_nonneg h]
  have hap : 0 < a := by linarith [ha.1]
  have hb : 4/3 ≤ (2:ℝ)^a :=
    (show 4/3 ≤ (2:ℝ)^(1/2:ℝ) by apply PowerBounds.lower 1 2 <;> norm_num).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ha.1)
  have hl : -(1/3:ℝ) ≤ V a 1 := by
    norm_num [V, F, Real.zero_rpow hap.ne']
    linarith
  have hg := V_anti hap.le (by linarith [ha.2] : a ≤ 1)
    hh (right_mem_Icc.mpr zero_le_one) hh.2
  rw [F_as_V]
  linarith [mul_le_mul_of_nonneg_left (hl.trans hg) (sq_nonneg h)]

def zCoeff (a h : ℝ) : ℝ :=
  F (9/5) h / 4 + 3/4 * (F a h)^(4/9:ℝ) * F (9/5-4/9*a) h - 1

lemma zCoeff_nonneg {a h : ℝ} (ha : a = 0 ∨ a ∈ Icc (1/2:ℝ) (9/10))
    (hh : h ∈ Icc (0:ℝ) 1) : 0 ≤ zCoeff a h := by
  have ht := sq_nonneg h
  have hsq : h^2 ≤ 1 := by nlinarith [hh.1, hh.2]
  have hF := F_low (by constructor <;> norm_num : (9/5:ℝ) ∈ Icc 1 2) hh
  let r : ℝ := 9/5 - 4/9*a
  have hr : 7/5 ≤ r ∧ r ≤ 2 := by
    unfold r
    rcases ha with he | ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hl : 1 + 7/25*h^2 ≤ F r h := by
    apply le_trans _ (F_low ⟨by linarith [hr.1], hr.2⟩ hh)
    have he : 7/25 ≤ r*(r-1)/2 := by nlinarith [hr.1]
    linarith [mul_le_mul_of_nonneg_left he ht]
  have hs : 1 - h^2/3 ≤ (F a h)^(4/9:ℝ) := by
    have hp : 0 ≤ 1 - h^2/3 := by linarith
    apply (Real.self_le_rpow_of_le_one hp (by linarith) (by norm_num : (4/9:ℝ) ≤ 1)).trans
    exact Real.rpow_le_rpow hp (F_low_small ha hh) (by norm_num)
  have hmul := mul_le_mul hs hl (by linarith) (by linarith)
  change 0 ≤ F (9/5) h / 4 + 3/4 * (F a h)^(4/9:ℝ) * F r h - 1
  nlinarith only [hF, hmul, mul_le_mul_of_nonneg_right hsq ht, ht]

private def curve (a h t : ℝ) : ℝ :=
  1/4 * ((1-ε)*F (13/10) h) +
  3/4 * (t + (F a h)^(4/9:ℝ)*((1-ε)*F (13/10-4/9*a) h - t*F (13/9-4/9*a) h)) -
  (1-ε) + zCoeff a h * ε * t^(45/13:ℝ)

private lemma comparison_curve {x : ℝ} (hx : 0 ≤ x) (a h : ℝ) :
    comparison a x h = curve a h (y x) := by
  have hz : z x = ε * (y x)^(45/13:ℝ) := by
    unfold y z
    rw [← Real.rpow_mul hx, show (13/90:ℝ)*(45/13) = 1/2 by norm_num]
  unfold curve comparison bracket zCoeff
  rw [hz]
  ring

private lemma curve_convex {a h : ℝ} (ha : a = 0 ∨ a ∈ Icc (1/2:ℝ) (9/10))
    (hh : h ∈ Icc (0:ℝ) 1) : ConvexOn ℝ (Ici 0) (curve a h) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hpow := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 45/13)).2 hx hy hu hv huv
  simp only [smul_eq_mul] at hpow ⊢
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg (zCoeff_nonneg ha hh) eps_pos.le)
  unfold curve
  linear_combination hmul +
    ((1-ε)*F (13/10) h / 4 + 3/4*(F a h)^(4/9:ℝ)*(1-ε)*F (13/10-4/9*a) h - (1-ε)) *
      (Eq.symm huv)

lemma interpolate {a l x u h : ℝ} (ha : a = 0 ∨ a ∈ Icc (1/2:ℝ) (9/10))
    (hh : h ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) (hlx : l ≤ x) (hxu : x ≤ u)
    (hL : comparison a l h ≤ 0) (hU : comparison a u h ≤ 0) : comparison a x h ≤ 0 := by
  have hx := hl.trans hlx
  have hu := hx.trans hxu
  rw [comparison_curve hl] at hL
  rw [comparison_curve hu] at hU
  rw [comparison_curve hx]
  exact ((curve_convex ha hh).le_max_of_mem_Icc (Real.rpow_nonneg hl _)
    (Real.rpow_nonneg hu _) ⟨Real.rpow_le_rpow hl hlx (by norm_num),
      Real.rpow_le_rpow hx hxu (by norm_num)⟩).trans (max_le hL hU)

end JohnNirenberg.Mesh
