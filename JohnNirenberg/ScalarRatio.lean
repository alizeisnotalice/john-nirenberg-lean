module

public import JohnNirenberg.ExpSandwich
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Inequality (18) in cross-multiplied form on 0 ≤ v ≤ 3.
The polynomial is concave in r = exp(-v), so its two Padé endpoints suffice. -/
noncomputable section
namespace JohnNirenberg.Three.Scalar
open Real

def poly (v r : ℝ) :=
  24*v*(1-(1+v)*r^2) - (24*v+12-v^2)*(1+r^2)*(1-r)^2

def scaled (v a d : ℝ) :=
  24*v*(d^2-(1+v)*a^2)*d^2 - (24*v+12-v^2)*(d^2+a^2)*(d-a)^2

variable {v r a d : ℝ}

lemma of_scaled (hd : 0 < d) (h : 0 ≤ scaled v a d) : 0 ≤ poly v (a/d) := by
  have he : poly v (a/d) = scaled v a d / d^4 := by
    unfold poly scaled
    field_simp
  rw [he]
  exact div_nonneg h (by positivity)

lemma quadratic (v : ℝ) {a b c : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*c) :
    0 ≤ a*v^2 - b*v + c := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4*a by positivity)).mp
  linarith [sq_nonneg (2*a*v-b)]

lemma second (hv : 0 ≤ v) (hu : v ≤ 3) : 0 ≤ poly v (N₂ v / Q₂ v) := by
  apply of_scaled (Q₂_pos hv)
  have h : 0 ≤ 60-v^2 := by nlinarith
  have hh : 0 ≤ 1872*v^2 - 10368*v + 17280 := quadratic v (by norm_num) (by norm_num)
  have he : scaled v (N₂ v) (Q₂ v) =
      24*v^4*((60-v^2)*v^4 + (1872*v^2 - 10368*v + 17280)) := by
    unfold scaled N₂ Q₂
    ring
  rw [he]
  positivity

lemma third (hv : 0 ≤ v) (hu : v ≤ 3) : 0 ≤ poly v (N₃ v / Q₃ v) := by
  apply of_scaled (Q₃_pos hv)
  have h₁ : 0 ≤ 330-12*v-v^2 := by nlinarith
  have h₂ : 0 ≤ 9600-2880*v := by linarith
  have h₃ : 0 ≤ 30000*v^2 - 259200*v + 600000 := quadratic v (by norm_num) (by norm_num)
  have h₄ : 0 ≤ 1956000*v^2 - 10368000*v + 15000000 := quadratic v (by norm_num) (by norm_num)
  have h₅ : 0 ≤ 30360000*v^2 - 155520000*v + 259200000 := quadratic v (by norm_num) (by norm_num)
  have he : scaled v (N₃ v) (Q₃ v) =
      16*v^4*((330-12*v-v^2)*v^8 + (9600-2880*v)*v^6 +
      (30000*v^2 - 259200*v + 600000)*v^4 +
      (1956000*v^2 - 10368000*v + 15000000)*v^2 +
      (30360000*v^2 - 155520000*v + 259200000)) := by
    unfold scaled N₃ Q₃
    ring
  rw [he]
  positivity

lemma weight (hv : 0 ≤ v) (hu : v ≤ 3) : 0 ≤ 24*v+12-v^2 := by nlinarith

lemma secant (hv : 0 ≤ v) (hu : v ≤ 3) (ha : a ≤ r) (hd : r ≤ d)
    (hl : 0 ≤ poly v a) (hr : 0 ≤ poly v d) : 0 ≤ poly v r := by
  rcases (ha.trans hd).eq_or_lt with he|hlt
  · rwa [show r = a by linarith]
  let z := ((a+r+d-3/2)^2 + (a-1/2)^2 + (r-1/2)^2 + (d-1/2)^2 + 1)/2
  have hz : 0 ≤ z := by unfold z; positivity
  have hh := weight hv hu
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hd
  have he : (d-a)*poly v r = (d-r)*poly v a + (r-a)*poly v d +
      (r-a)*(d-r)*(d-a)*(24*v*(1+v)+(24*v+12-v^2)*z) := by
    unfold poly z
    ring
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp
  rw [mul_zero, he]
  have := sub_nonneg.mpr hlt.le
  positivity

theorem ratio (hv : 0 ≤ v) (hu : v ≤ 3) :
    (24*v+12-v^2)*(1+exp (-v)^2)*(1-exp (-v))^2 ≤
      24*v*(1-(1+v)*exp (-v)^2) :=
  sub_nonneg.mp (secant hv hu (exp_lower hv) (exp_upper hv) (third hv hu) (second hv hu))

end JohnNirenberg.Three.Scalar
