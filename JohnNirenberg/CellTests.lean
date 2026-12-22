module

public import JohnNirenberg.Selection

@[expose] public section

/-! Local inequalities behind (23). A low-mean cell with sufficient selected
density pays for all of its remaining gaps from the deficit on that cell. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks
variable {d : ℕ} {Q P U : Cube d} {f : Point d → ℝ} {s : ℝ} {i : ℕ} {m : Mask d}

def inside (f : Point d → ℝ) (s : ℝ) (i : ℕ) :=
  (level f s i).indicator (fun _ => (1:ℝ))

def miss (f : Point d → ℝ) (s : ℝ) (i : ℕ) (x : Point d) := 1 - inside f s i x

lemma int_inside (hf : IntegrableOn f U.carrier volume) (s : ℝ) (i : ℕ) :
    IntegrableOn (inside f s i) U.carrier volume := integrable_unit hf s i

lemma int_miss (hf : IntegrableOn f U.carrier volume) (s : ℝ) (i : ℕ) :
    IntegrableOn (miss f s i) U.carrier volume :=
  Integrable.sub (integrableOn_const U.finite) (int_inside hf s i)

lemma inside_value (f : Point d → ℝ) (s : ℝ) (i : ℕ) (x : Point d) :
    inside f s i x = if height s i < f x then 1 else 0 := by
  by_cases h : height s i < f x <;> simp [inside, level, Set.indicator, h]

lemma miss_unit (f : Point d → ℝ) (s : ℝ) (i : ℕ) (x : Point d) :
    miss f s i x ∈ Icc (0:ℝ) 1 := by
  rw [miss, inside_value]
  split <;> norm_num

lemma parent_level (hp : mean P f ≤ s - shift 21) (hi : i ≤ 21) :
    mean P f ≤ height s i - L := by
  have he : shift i ≤ shift 21 :=
    add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le_sub_right hi 1)) _
  unfold height
  linarith

lemma inside_small (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hp : mean P f ≤ s - shift 21) (hi : i ≤ 21) : mean P (inside f s i) ≤ 1/(2*L) := by
  have hg := hf.integrable.mono_set hP
  have hh (x : Point d) : L * inside f s i x ≤ excess f (mean P f) x := by
    rw [inside_value]
    split
    next h => linarith [parent_level hp hi, sub_le_excess f (mean P f) x]
    next _ => rw [mul_zero]; exact excess_nonneg _ _ _
  have h := (mean_mono (Integrable.const_mul (int_inside hg s i) L)
    (integrable_excess hg _) hh).trans (mean_pospart hf hP)
  rw [mean_mul] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two L_pos)]
  linarith

lemma miss_small (hf : Normalized Q f) (hU : U.carrier ⊆ Q.carrier)
    (hg : height s i + L ≤ mean U f) : mean U (miss f s i) ≤ 1/(2*L) := by
  have hh (x : Point d) : L * miss f s i x ≤ excess (-f) (-(mean U f)) x := by
    rw [miss, inside_value]
    split
    next _ => simpa using excess_nonneg (-f) (-(mean U f)) x
    next h =>
      have he := sub_le_excess (-f) (-(mean U f)) x
      rw [Pi.neg_apply] at he
      linarith
  have h := (mean_mono (Integrable.const_mul (int_miss (hf.integrable.mono_set hU) s i) L)
    (integrable_excess (hf.neg.integrable.mono_set hU) _) hh).trans (mean_negpart hf hU)
  rw [mean_mul] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two L_pos)]
  linarith

lemma threshold_gap (s : ℝ) (hi : 1 ≤ i) :
    s - L - (height s i + L) = L + 1/(2*δ i) := by
  have h : (2:ℝ)^i = 2^(i-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hi]
  unfold height shift δ
  rw [h]
  field_simp
  ring

lemma deficit_point (hi : 1 ≤ i) (hg : mean U f ≤ height s i + L) (P : Cube d) (x : Point d) :
    (L + 1/(2*δ i)) * pick P f s (bits P x) ≤
      deficit P f s x + excess f (mean U f) x := by
  unfold deficit
  rcases pick_boolean P f s (bits P x) with h|h
  · rw [h, mul_zero, zero_mul, zero_add]
    exact excess_nonneg _ _ _
  · rw [h, mul_one, one_mul, ← threshold_gap s hi]
    have he := sub_le_excess (-f) (-(s-L)) x
    rw [Pi.neg_apply] at he
    linarith [sub_le_excess f (mean U f) x]

lemma bad_cell (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hU : U.carrier ⊆ P.carrier) (h : State P U m) (hi : 1 ≤ i)
    (ha : δ i ≤ project (pick P f s) m) (hg : mean U f ≤ height s i + L) :
    L * project (pick P f s) m ≤ mean U (deficit P f s) := by
  have hq := hU.trans hP
  have h₁ := (integrable_bits P (pick P f s)).mono_set hU
  have h₂ := (int_deficit hf hP s).mono_set hU
  have h₃ := integrable_excess (hf.integrable.mono_set hq) (mean U f)
  have hh := mean_mono (g := fun x => deficit P f s x + excess f (mean U f) x)
    (Integrable.const_mul h₁ (L + 1/(2*δ i))) (Integrable.add h₂ h₃)
    (deficit_point hi hg P)
  rw [mean_mul, h.density, mean_add h₂ h₃] at hh
  have h₄ : 1/2 ≤ 1/(2*δ i)*project (pick P f s) m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos zero_lt_two (δ_pos _))]
    linarith
  linarith [mean_pospart hf hq]

end JohnNirenberg.Three
