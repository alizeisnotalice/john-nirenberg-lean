module

public import JohnNirenberg.MaskLetter
public import JohnNirenberg.BooleanMoment

@[expose] public section

/-! Comparison (5) for every cutoff and dimension, by direct tensorization. -/
noncomputable section
open Set
namespace JohnNirenberg
namespace Law

lemma avg_comm {α β : Type} [Fintype α] [Fintype β] (P : Law α) (S : Law β)
    (Z : α → β → ℝ) :
    P.avg (fun i => S.avg (Z i)) = S.avg (fun j => P.avg (fun i => Z i j)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Law
namespace Masks
variable {d : ℕ} {s t : Icc (0:ℝ) 1} {p q : ℝ}

def clip (c x : ℝ) : ℝ := max (x-c) 0

lemma clip_nonneg (c x : ℝ) : 0 ≤ clip c x := le_max_right _ _

lemma clip_mid (c x y : ℝ) : clip c ((x+y)/2) ≤ (clip c x+clip c y)/2 := by
  unfold clip
  exact max_le (by linarith [le_max_left (x-c) 0, le_max_left (y-c) 0])
    (by linarith [le_max_right (x-c) 0, le_max_right (y-c) 0])

def maskedBranch (u : Sign (d+1) → ℝ) : Option Bool → Sign d → ℝ
  | some b => branch u b
  | none => fun v => (branch u true v + branch u false v)/2

lemma project_masked (u : Sign (d+1) → ℝ) (a : Option Bool) (m : Mask d) :
    project u (Fin.cons a m) = project (maskedBranch u a) m := by
  cases a with
  | some b => exact project_visible u b m
  | none =>
    rw [project_hidden]
    simp only [maskedBranch, project, Law.avg_div, Law.avg_add]

/-- Power form of (5). Positivity is built into the cutoff. -/
theorem Change.walsh (h : Change s t p q) (c : ℝ) (u : Sign d → ℝ) :
    ((letter s).tensor d).avg (fun m => clip c (project u m)^q) ≤
      (((letter t).tensor d).avg (fun m => clip c (project u m)^p))^(q/p) := by
  induction d with
  | zero =>
    rw [Law.tensor_zero, Law.tensor_zero, h.power_eq (clip_nonneg _ _)]
  | succ n ih =>
    let P := (letter s).tensor n
    let T := (letter t).tensor n
    let W := fun (m : Mask n) (a : Option Bool) => clip c (project u (Fin.cons a m))
    let Z := fun m a => W m a ^ p
    have hn (m a) : 0 ≤ W m a := clip_nonneg _ _
    have hz (m a) : 0 ≤ Z m a := Real.rpow_nonneg (hn m a) _
    have hm (m) : W m none ≤ (W m (some true) + W m (some false))/2 := by
      unfold W
      rw [project_hidden, project_visible, project_visible]
      exact clip_mid _ _ _
    have ha (a) : P.lp (q/p) (fun m => Z m a) ≤ T.avg (fun m => Z m a) := by
      rw [Law.lp_le_iff_of_nonneg _ h.ratio_pos (fun m => hz m a)
        (T.avg_nonneg (fun m => hz m a))]
      have he (m) : (Z m a)^(q/p) = (W m a)^q := h.power_eq (hn m a)
      simp_rw [he]
      simp only [Z, W, project_masked]
      exact ih (maskedBranch u a)
    rw [Law.tensor_cons, Law.tensor_cons, Law.avg_comm (letter s)]
    apply le_trans (P.avg_mono (fun m => h.one_letter (hn m) (hm m)))
    have ht (a) : 0 ≤ T.avg (fun m => Z m a) := T.avg_nonneg fun m => hz m a
    apply (P.lp_le_iff_of_nonneg h.ratio_pos
      (fun m => (letter t).avg_nonneg (hz m)) ((letter t).avg_nonneg ht)).mp
    exact (P.lp_avg (letter t) h.ratio hz).trans ((letter t).avg_mono ha)

/-- Norm form, with the exponents as in (5). -/
theorem Change.norm_bound (h : Change s t p q) (c : ℝ) (u : Sign d → ℝ) :
    ((letter s).tensor d).lp q (fun m => clip c (project u m)) ≤
      ((letter t).tensor d).lp p (fun m => clip c (project u m)) := by
  have hq := zero_lt_one.trans h.qlo
  have ha := Real.rpow_le_rpow
    (Law.avg_nonneg _ (fun m => Real.rpow_nonneg (clip_nonneg _ _) _))
    (h.walsh c u) (one_div_nonneg.mpr hq.le)
  rw [← Real.rpow_mul (Law.avg_nonneg _ (fun m => Real.rpow_nonneg (clip_nonneg _ _) _)),
    show q/p*(1/q) = 1/p by field_simp] at ha
  exact ha

end Masks
end JohnNirenberg
