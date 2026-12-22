module

public import JohnNirenberg.Grid

@[expose] public section

/-! Kernel-checked dyadic enclosures for the finite descent. Each inequality
in the 10, 15 and 20 steps is checked at its actual grid point. -/
noncomputable section
namespace JohnNirenberg.Three.Grid
open Mesh

structure Data where
  t : ℕ
  a : ℕ
  b : ℕ
  t24 : ℕ
  T4 : ℕ
  a5 : ℕ
  b3 : ℕ

def leftBox (c : Data) : Box :=
  let h := ((Box.exactQ 1).sub epsBox).add (epsBox.mul (binary c.a))
  (binary c.t24).mul (((binary c.T4).mul (binary c.b3)).add
    ((h.mul (binary c.a5)).scale (1 + 1/2^10)))

def check (m i : ℕ) (c : Data) : Prop :=
  powerOK (1/2) (85+(i+1)) 5 (binary c.t) ∧
  powerOK (1/2) (index m (i+1)) 640 (binary c.a) ∧
  powerOK (1/2) (index m i) 640 (binary c.b) ∧
  powerOK (1/2) (85+(i+1)) 120 (binary c.t24) ∧
  powerOK (1/2) (85+i) 20 (binary c.T4) ∧
  powerOK (binary c.a).hi 3 5 (binary c.a5) ∧
  powerOK (binary c.b).hi 1 3 (binary c.b3) ∧
  (binary c.a).hi ≤ 7/8 ∧
  (binary c.t).hi ≤ (binary c.a).lo^2/2^15 ∧
  1/2^17 ≤ (binary c.a).lo^2/(3*2^11) ∧
  (leftBox c).hi < (binary c.a).lo

instance (m i : ℕ) (c : Data) : Decidable (check m i c) := by unfold check; infer_instance

private lemma box_cap {u : Box} {a : ℝ} {j k n : ℕ} (ha : 0 ≤ a) (hx : u.Holds a)
    (h : powerOK u.hi j k (binary n)) :
    a ^ ((j:ℝ)/k) ≤ ((binary n).hi:ℝ) :=
  (Real.rpow_le_rpow ha hx.2 (by positivity)).trans (power_sound h).2

private lemma contraction {t T A B : ℝ} (c : Data) (ha : (binary c.a).Holds A)
    (hb : (binary c.b).Holds B)
    (ht : (binary c.t24).Holds (t^(1/24:ℝ))) (hT : (binary c.T4).Holds (T^(1/4:ℝ)))
    (ht₀ : 0 < t) (hT₀ : 0 < T) (ha₀ : 0 < A) (hb₀ : 0 < B)
    (h₁ : powerOK (binary c.a).hi 3 5 (binary c.a5))
    (h₂ : powerOK (binary c.b).hi 1 3 (binary c.b3))
    (h : (leftBox c).hi < (binary c.a).lo) :
    t^(1/24:ℝ) * (T^(1/4:ℝ) * B^(1/3:ℝ) +
      star * ((1-ε+ε*A) * A^(3/5:ℝ))) < A := by
  have hi (n : ℕ) : (binary n).Holds ((binary n).hi : ℝ) := by
    refine ⟨Rat.cast_le.mpr ?_, le_rfl⟩
    unfold binary
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hh := ((Box.point 1).sub eps_sound).add (eps_sound.mul ha)
  have he := (ht.mul ((hT.mul (hi c.b3)).add
    ((hh.mul (hi c.a5)).scale (1+1/2^10)))).cap h
  have h₃ := box_cap ha₀.le ha h₁
  have h₄ := box_cap hb₀.le hb h₂
  push_cast at he h₃ h₄
  have hs := star_pos
  have hh' := add_nonneg (sub_nonneg.mpr eps_le) (mul_nonneg eps_pos.le ha₀.le)
  refine lt_of_le_of_lt ?_ (he.trans_le ha.1)
  unfold star
  gcongr

theorem check_sound {m i : ℕ} {c : Data} (h : check m i c) :
    GridStep (threshold (i+1)) (threshold i) (cap m (i+1)) (cap m i) := by
  obtain ⟨ht,ha,hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have ha' : (binary c.a).Holds (cap m (i+1)) := half_box ha
  have hb' : (binary c.b).Holds (cap m i) := half_box hb
  have ht' : (binary c.t).Holds (threshold (i+1)) := half_box ht
  have hp : 0 ≤ ((binary c.a).lo:ℝ) := by unfold binary; positivity
  have hs := pow_le_pow_left₀ hp ha'.1 2
  refine ⟨half_pos _ _, threshold_grow _, threshold_upper _, half_pos _ _, ?_, ?_, ?_,
    half_pos _ _, ?_⟩
  · have hh := Rat.cast_le (K := ℝ) |>.mpr h₅
    push_cast at hh
    exact ha'.2.trans hh
  · have hh := Rat.cast_le (K := ℝ) |>.mpr h₆
    push_cast at hh
    exact ht'.2.trans (hh.trans (div_le_div_of_nonneg_right hs (by norm_num)))
  · have hh := Rat.cast_le (K := ℝ) |>.mpr h₇
    push_cast at hh
    exact hh.trans (div_le_div_of_nonneg_right hs (by norm_num))
  · refine contraction c ha' hb' ?_ ?_ (half_pos _ _) (half_pos _ _) (half_pos _ _)
      (half_pos _ _) h₃ h₄ h₈
    · unfold threshold halfPower
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      convert half_box h₁ using 2
      unfold halfPower
      congr 1
      push_cast
      ring
    · unfold threshold halfPower
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      convert half_box h₂ using 2
      unfold halfPower
      congr 1
      push_cast
      ring

end JohnNirenberg.Three.Grid
