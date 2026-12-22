module

public import JohnNirenberg.CellFunction

@[expose] public section

/-! The dyadic selection for one parent and the total deficit on it. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks
variable {d : ℕ} {Q P U : Cube d} {f : Point d → ℝ} {s : ℝ}

def pick (P : Cube d) (f : Point d → ℝ) (s : ℝ) (v : Sign d) : ℝ :=
  if s-L < mean (half P v) f then 1 else 0

def deficit (P : Cube d) (f : Point d → ℝ) (s : ℝ) (x : Point d) :=
  pick P f s (bits P x) * excess (-f) (-(s-L)) x

lemma pick_boolean (P : Cube d) (f : Point d → ℝ) (s : ℝ) : Boolean (pick P f s) := by
  intro v
  unfold pick
  split <;> simp

lemma selected_eq (P : Cube d) (f : Point d → ℝ) (s : ℝ) :
    selected f s P = density (pick P f s) * volume.real P.carrier := by
  rw [density, Law.avg, Finset.sum_mul]
  symm
  apply Fintype.sum_equiv (halves d)
  intro v
  have he : (fair.tensor d).mass v = (1/(2:ℝ))^d := by simp [fair, Law.tensor]
  rw [he, pick, half, Cube.child_real]
  push_cast
  split <;> ring

lemma density_le (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hp : mean P f ≤ s - shift 21) : density (pick P f s) ≤ b := by
  have hh := selected_bound hf hP hp
  rw [selected_eq, mul_div_cancel_right₀ _ P.real_pos.ne'] at hh
  exact hh.trans ((δ_le (by decide)).trans σ_lt_b.le)

lemma deficit_nonneg (P : Cube d) (f : Point d → ℝ) (s : ℝ) (x : Point d) :
    0 ≤ deficit P f s x :=
  mul_nonneg ((pick_boolean _ _ _).nonneg _) (excess_nonneg _ _ _)

lemma int_deficit (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier) (s : ℝ) :
    IntegrableOn (deficit P f s) P.carrier volume :=
  integrable_bits_mul (integrable_excess (hf.neg.integrable.mono_set hP) _) _

lemma mean_pospart (hf : Normalized Q f) (hU : U.carrier ⊆ Q.carrier) :
    mean U (excess f (mean U f)) ≤ 1/2 := by
  rw [mean_eq, div_le_iff₀ U.real_pos]
  apply (half_deviation (hf.integrable.mono_set hU) (hf.bound _ hU)).trans
  exact le_of_eq (by ring)

lemma mean_negpart (hf : Normalized Q f) (hU : U.carrier ⊆ Q.carrier) :
    mean U (excess (-f) (-(mean U f))) ≤ 1/2 := by
  rw [← mean_neg]
  exact mean_pospart hf.neg hU

lemma excess_anti {a c : ℝ} (h : a ≤ c) (f : Point d → ℝ) (x : Point d) :
    excess f c x ≤ excess f a x := by
  have hh : |f x-c| ≤ |f x-a| + |a-c| := abs_sub_le _ _ _
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
  unfold excess
  linarith

lemma deficit_bound (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier) (s : ℝ) :
    mean P (deficit P f s) ≤ density (pick P f s) / 2 := by
  rw [mean_half (int_deficit hf hP s), density, ← Law.avg_div]
  apply Law.avg_mono
  intro v
  let U := half P v
  have hU := (half_subset P v).trans hP
  have he : mean U (deficit P f s) =
      mean U (fun x => pick P f s v * excess (-f) (-(s-L)) x) := by
    apply mean_congr
    intro x hx
    simp only [deficit, bits_half P v hx]
  rw [he, mean_mul, pick]
  split
  next hh =>
    rw [one_mul]
    have hg := hf.neg.integrable.mono_set hU
    exact (mean_mono (integrable_excess hg _) (integrable_excess hg _)
      (excess_anti (neg_le_neg hh.le) (-f))).trans (mean_negpart hf hU)
  next _ => simp

end JohnNirenberg.Three
