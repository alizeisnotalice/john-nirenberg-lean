module

public import JohnNirenberg.PowerBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Small interval calculus for (5d). Every inclusion has a real-valued
soundness theorem. Only rational operations are needed on the endpoints. -/

namespace JohnNirenberg.Mesh

structure Box where
  lo : ℚ
  hi : ℚ

namespace Box

def exactQ (x : ℚ) : Box := ⟨x, x⟩
def hull (u v : Box) : Box := ⟨min u.lo v.lo, max u.hi v.hi⟩
def neg (u : Box) : Box := ⟨-u.hi, -u.lo⟩
def add (u v : Box) : Box := ⟨u.lo + v.lo, u.hi + v.hi⟩
def sub (u v : Box) : Box := add u (neg v)
def mul (u v : Box) : Box :=
  ⟨min (min (u.lo * v.lo) (u.lo * v.hi)) (min (u.hi * v.lo) (u.hi * v.hi)),
   max (max (u.lo * v.lo) (u.lo * v.hi)) (max (u.hi * v.lo) (u.hi * v.hi))⟩
def scale (q : ℚ) (u : Box) : Box := mul (exactQ q) u

def Holds (u : Box) (x : ℝ) : Prop := (u.lo : ℝ) ≤ x ∧ x ≤ u.hi

variable {u v : Box} {x y z : ℝ}
theorem point (q : ℚ) : Holds (exactQ q) q := ⟨le_rfl, le_rfl⟩

theorem Holds.add (hx : Holds u x) (hy : Holds v y) : Holds (add u v) (x+y) := by
  simp only [Holds, Box.add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Holds.neg (hx : Holds u x) : Holds (neg u) (-x) := by
  simp only [Holds, Box.neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem Holds.sub (hx : Holds u x) (hy : Holds v y) : Holds (sub u v) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Holds.hull (hx : Holds u x) (hy : Holds v y)
    (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) : Holds (hull u v) z := by
  simp only [Holds, Box.hull, Rat.cast_min, Rat.cast_max]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨(min_le_left _ _).trans (hx.1.trans h₁), (h₂.trans hy.2).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hy.1.trans h₁), (h₂.trans hx.2).trans (le_max_left _ _)⟩

private lemma edges {a b c d : ℝ} (hc : c ≤ y) (hd : y ≤ d) (ha : a ≤ x) (hb : x ≤ b) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have side (w : ℝ) : min (w*c) (w*d) ≤ w*y ∧ w*y ≤ max (w*c) (w*d) := by
    rcases le_total 0 w with hw | hw
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc hw),
        (mul_le_mul_of_nonneg_left hd hw).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd hw),
        (mul_le_mul_of_nonpos_left hc hw).trans (le_max_left _ _)⟩
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans ((side a).1.trans (mul_le_mul_of_nonneg_right ha hy)),
      (mul_le_mul_of_nonneg_right hb hy).trans ((side b).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((side b).1.trans (mul_le_mul_of_nonpos_right hb hy)),
      (mul_le_mul_of_nonpos_right ha hy).trans ((side a).2.trans (le_max_left _ _))⟩

theorem Holds.mul (hx : Holds u x) (hy : Holds v y) : Holds (mul u v) (x*y) := by
  simp only [Holds, Box.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact edges hy.1 hy.2 hx.1 hx.2

theorem Holds.scale (hx : Holds u x) (q : ℚ) : Holds (scale q u) ((q : ℝ) * x) :=
  (point q).mul hx

theorem Holds.cap (hx : Holds u x) {q : ℚ} (h : u.hi < q) : x < (q : ℝ) :=
  hx.2.trans_lt (Rat.cast_lt.mpr h)

end Box

/-- A power with exponent m/n. The data supplying the interval need not be trusted. -/
def powerOK (x : ℚ) (m n : ℕ) (B : Box) : Prop :=
  0 ≤ x ∧ 0 < n ∧ 0 ≤ B.hi ∧ B.lo^n ≤ x^m ∧ x^m ≤ B.hi^n

instance (x : ℚ) (m n : ℕ) (B : Box) : Decidable (powerOK x m n B) := by
  unfold powerOK
  infer_instance

theorem power_sound {x : ℚ} {m n : ℕ} {B : Box} (h : powerOK x m n B) :
    B.Holds ((x : ℝ) ^ ((m : ℝ) / n)) := by
  obtain ⟨hx, hn, hb, hlo, hhi⟩ := h
  have hx' : (0:ℝ) ≤ x := Rat.cast_nonneg.mpr hx
  have he : ((x : ℝ) ^ ((m : ℝ) / n)) ^ n = (x : ℝ) ^ m := by
    rw [← Real.rpow_mul_natCast hx', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
      Real.rpow_natCast]
  constructor
  · apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg hx' _)
    rw [he]
    exact_mod_cast hlo
  · apply le_of_pow_le_pow_left₀ hn.ne' (Rat.cast_nonneg.mpr hb)
    rw [he]
    exact_mod_cast hhi

end JohnNirenberg.Mesh
