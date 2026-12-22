module

public import JohnNirenberg.PowerBounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The constants of (24)–(26). All fractional powers are real powers. -/
noncomputable section

namespace JohnNirenberg.Three
open PowerBounds

def R : ℝ := 2 ^ 20
def L : ℝ := 2 ^ 12
def shift (m : ℕ) : ℝ := 2 ^ (m - 1) + 4 * L
def coeff : ℝ := 2 ^ (-(3 / 8) : ℝ)
def decay (s : ℝ) : ℝ := 2 ^ (-s / R)

lemma R_pos : 0 < R := by norm_num [R]
lemma L_pos : 0 < L := by norm_num [L]
lemma coeff_pos : 0 < coeff := Real.rpow_pos_of_pos (by norm_num) _
lemma decay_pos (s : ℝ) : 0 < decay s := Real.rpow_pos_of_pos (by norm_num) _

/-- The strict test (26) with the enlarged ordinary crossing term. -/
theorem trial :
    (2 : ℝ) ^ (1 / 64 : ℝ) *
      (coeff * (3 / 4 * (2 : ℝ) ^ (1 / 4 : ℝ) +
        3 / 16 * (2 : ℝ) ^ (1 / 2 : ℝ) + 1 / 8) + 1 / L) < 1 := by
  unfold coeff L
  calc
    _ ≤ (66250 / 65536 : ℝ) *
        (50536 / 65536 * (3 / 4 * (77936 / 65536) +
          3 / 16 * (92682 / 65536) + 1 / 8) + 1 / 2 ^ 12) := by
      gcongr
      · exact two_one_64
      · exact two_neg_three_eighths
      · exact two_one_quarter
      · exact two_one_half
    _ < 1 := by norm_num

def step (x y z : ℝ) : ℝ :=
  coeff * (3 / 4 * x + 3 / 16 * y + 1 / 16 * z) + z / (2 * L)

lemma step_mono {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    step x y z ≤ step x' y' z' := by
  have hc := coeff_pos
  have hl := L_pos
  unfold step
  gcongr

lemma decay_shift (s : ℝ) (m : ℕ) (u : ℝ) (hu : shift m / R = 1 / 64 + u) :
    decay (s - shift m) = decay s * (2 : ℝ) ^ (1 / 64 : ℝ) * (2 : ℝ) ^ u := by
  unfold decay
  rw [show -(s - shift m) / R = -s / R + (1 / 64 + u) by rw [← hu]; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
    mul_assoc]

theorem step_decay (s : ℝ) :
    step (decay (s - shift 19)) (decay (s - shift 20)) (decay (s - shift 21)) ≤
      decay s := by
  rw [decay_shift s 19 (1 / 4) (by norm_num [shift, R, L]),
      decay_shift s 20 (1 / 2) (by norm_num [shift, R, L]),
      decay_shift s 21 1 (by norm_num [shift, R, L]), Real.rpow_one]
  have h := mul_le_mul_of_nonneg_left trial.le (decay_pos s).le
  unfold step
  convert h using 1 <;> ring

end JohnNirenberg.Three
