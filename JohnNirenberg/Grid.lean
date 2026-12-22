module

public import JohnNirenberg.FlowStep

@[expose] public section

/-! Exact grid values. At index zero we only use the elementary first-moment bound.
The other caps equal A_m times the square root of the relative cutoff. -/
noncomputable section
namespace JohnNirenberg.Three.Grid
open Masks Mesh

def index (m i : ℕ) : ℕ := if i = 0 then 0 else 5*(1007-47*m)+64*i
def halfPower (a n : ℕ) : ℝ := (1/2:ℝ)^((a:ℝ)/n)
def threshold (i : ℕ) := halfPower (85+i) 5
def cap (m i : ℕ) := halfPower (index m i) 640
def length (m : ℕ) := 5*(m-17)
def endpoint (m : ℕ) := cap m (length m)

lemma half_pos (a n : ℕ) : 0 < halfPower a n := by unfold halfPower; positivity
lemma half_box {a n y : ℕ} (h : powerOK (1/2) a n (binary y)) :
    (binary y).Holds (halfPower a n) := by
  have ht := power_sound h
  push_cast at ht
  exact ht

lemma threshold_zero : threshold 0 = σ := by
  unfold threshold halfPower σ
  rw [show ((↑(85+0:ℕ):ℝ)/↑(5:ℕ)) = ↑(17:ℕ) by norm_num, Real.rpow_natCast]
  norm_num

lemma cap_zero (m : ℕ) : cap m 0 = 1 := by simp [cap, halfPower, index]

lemma threshold_upper (i : ℕ) : threshold i ≤ σ := by
  rw [← threshold_zero]
  unfold threshold halfPower
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])

lemma threshold_grow (i : ℕ) : 147/128 * threshold (i+1) ≤ threshold i := by
  have hb : (147:ℝ)/128 ≤ 2^(1/5:ℝ) := by apply PowerBounds.lower 1 5 <;> norm_num
  apply le_trans (mul_le_mul_of_nonneg_right hb (half_pos _ _).le)
  unfold threshold halfPower
  rw [one_div (2:ℝ), Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num), ← div_eq_mul_inv,
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by push_cast; ring))

lemma threshold_end {m : ℕ} (h : 17 ≤ m) : threshold (length m) = δ m := by
  unfold threshold halfPower length δ
  rw [show (↑(85+5*(m-17)):ℝ) / ↑(5:ℕ) = ↑m by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h]; push_cast; ring,
    Real.rpow_natCast, div_pow, one_pow]

def Valid (m : ℕ) := ∀ i : Fin (length m),
  GridStep (threshold (i.val+1)) (threshold i.val) (cap m (i.val+1)) (cap m i.val)

lemma induction {d m : ℕ} {u : Sign d → ℝ} (h : Valid m) (hu : Boolean u) (v : Mask d)
    (i : ℕ) (hi : i ≤ length m) (n : ℕ) :
    acc n (flow u (threshold i) σ (3/2)) v ≤ cap m i * project u v := by
  induction i generalizing n with
  | zero =>
    rw [threshold_zero, cap_zero, one_mul]
    exact flow_basic hu σ_pos.le le_rfl (by norm_num) n v
  | succ i ih =>
    exact (h ⟨i,hi⟩).iterate hu v (ih (by omega)) n

lemma final_bound {d m : ℕ} {u : Sign d → ℝ} (hm : 17 ≤ m) (h : Valid m)
    (hu : Boolean u) (v : Mask d) (n : ℕ) :
    acc n (flow u (δ m) σ (3/2)) v ≤ endpoint m * project u v := by
  rw [← threshold_end hm]
  exact induction h hu v _ le_rfl n

end JohnNirenberg.Three.Grid
