module

public import JohnNirenberg.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Cubes, full BMO, and normalization without changing the ambient cube. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace JohnNirenberg

variable {d : ℕ} {Q R : Cube d} {f : Point d → ℝ}

theorem Cube.box (Q : Cube d) :
    Q.carrier = univ.pi (fun i => Icc (Q.center i - Q.radius) (Q.center i + Q.radius)) := by
  simp only [carrier, closedBall_pi _ Q.pos.le, Real.closedBall_eq_Icc]

theorem Cube.measurable (Q : Cube d) : MeasurableSet Q.carrier := measurableSet_closedBall

theorem Cube.volume_eq (Q : Cube d) :
    volume Q.carrier = ENNReal.ofReal ((2 * Q.radius) ^ d) := by
  simpa only [carrier, Point, Fintype.card_fin] using Real.volume_pi_closedBall Q.center Q.pos.le

theorem Cube.finite (Q : Cube d) : volume Q.carrier ≠ ∞ := by
  rw [Q.volume_eq]
  exact ENNReal.ofReal_ne_top

theorem Cube.nonzero (Q : Cube d) : volume Q.carrier ≠ 0 := by
  rw [Q.volume_eq]
  exact (ENNReal.ofReal_pos.mpr (pow_pos (mul_pos zero_lt_two Q.pos) d)).ne'

theorem Cube.real_pos (Q : Cube d) : 0 < volume.real Q.carrier :=
  ENNReal.toReal_pos Q.nonzero Q.finite

theorem Cube.real_eq (Q : Cube d) : volume.real Q.carrier = (2 * Q.radius) ^ d := by
  rw [Measure.real, Q.volume_eq,
    ENNReal.toReal_ofReal (pow_pos (mul_pos zero_lt_two Q.pos) d).le]

theorem mean_eq (Q : Cube d) (f : Point d → ℝ) :
    mean Q f = (∫ x in Q.carrier, f x ∂volume) / volume.real Q.carrier := by
  rw [mean, setAverage_eq, smul_eq_mul, div_eq_inv_mul]

theorem mean_neg (Q : Cube d) (f : Point d → ℝ) :
    mean Q (-f) = -mean Q f := by
  rw [mean_eq, mean_eq]
  simp only [Pi.neg_apply, integral_neg, neg_div]

theorem mean_div (Q : Cube d) (f : Point d → ℝ) (b : ℝ) :
    mean Q (fun x => f x / b) = mean Q f / b := by
  rw [mean_eq, mean_eq, integral_div]
  ring

theorem mean_center (hf : IntegrableOn f Q.carrier volume) (c : ℝ) :
    mean Q (fun x => f x - c) = mean Q f - c := by
  have hc : IntegrableOn (fun _ : Point d => c) Q.carrier volume := integrableOn_const Q.finite
  have he := setAverage_sub hf hc
  rw [setAverage_const Q.nonzero Q.finite] at he
  exact he

theorem oscillation_le_bmo (hR : R.carrier ⊆ Q.carrier) (hfin : bmo Q f < ∞) :
    oscillation R f ≤ (bmo Q f).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
  exact le_iSup_of_le R (le_iSup_of_le hR le_rfl)

def rescale (f : Point d → ℝ) (c b : ℝ) (x : Point d) : ℝ := (f x - c) / b

theorem mean_rescale (hf : IntegrableOn f Q.carrier volume) (c b : ℝ) :
    mean Q (rescale f c b) = (mean Q f - c) / b := by
  unfold rescale
  rw [mean_div, mean_center hf]

theorem oscillation_rescale (hf : IntegrableOn f Q.carrier volume) (c : ℝ)
    {b : ℝ} (hb : 0 < b) :
    oscillation Q (rescale f c b) = oscillation Q f / b := by
  unfold oscillation
  rw [mean_rescale hf, ← mean_div]
  congr 1
  funext x
  rw [rescale, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hb]

structure Normalized (Q : Cube d) (g : Point d → ℝ) : Prop where
  integrable : IntegrableOn g Q.carrier volume
  centered : mean Q g = 0
  bound : ∀ R : Cube d, R.carrier ⊆ Q.carrier → oscillation R g ≤ 1

theorem normalize (hf : IntegrableOn f Q.carrier volume)
    (hp : 0 < bmo Q f) (hfin : bmo Q f < ∞) :
    Normalized Q (rescale f (mean Q f) (bmo Q f).toReal) := by
  have hb := ENNReal.toReal_pos hp.ne' hfin.ne
  constructor
  · have hc : IntegrableOn (fun _ : Point d => mean Q f) Q.carrier volume :=
      integrableOn_const Q.finite
    exact (Integrable.sub hf hc).div_const _
  · rw [mean_rescale hf, sub_self, zero_div]
  · intro R hR
    rw [oscillation_rescale (hf.mono_set hR) _ hb, div_le_one hb]
    exact oscillation_le_bmo hR hfin

theorem Normalized.neg (hf : Normalized Q f) : Normalized Q (-f) := by
  refine ⟨hf.integrable.neg, by rw [mean_neg, hf.centered, neg_zero], ?_⟩
  intro R hR
  have he : oscillation R (-f) = oscillation R f := by
    unfold oscillation
    rw [mean_neg]
    simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (mean R f)]
  exact he.le.trans (hf.bound R hR)

theorem tail_rescale (hf : IntegrableOn f Q.carrier volume) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    tail Q (rescale f (mean Q f) b) (t / b) = tail Q f t := by
  unfold tail
  rw [mean_rescale hf, sub_self, zero_div]
  simp only [rescale, sub_zero, abs_div, abs_of_pos hb, div_lt_div_iff_of_pos_right hb]

theorem tail_le_one (Q : Cube d) (f : Point d → ℝ) (t : ℝ) : tail Q f t ≤ 1 := by
  apply (div_le_one Q.real_pos).mpr
  exact measureReal_mono (fun _ h => h.1) Q.finite

end JohnNirenberg
