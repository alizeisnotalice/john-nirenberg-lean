module

public import JohnNirenberg.Walsh

@[expose] public section

/-! Specialize (5) at the four exponent pairs needed in (6). -/
noncomputable section
open Set
namespace JohnNirenberg.Masks

def reveal : Icc (0:ℝ) 1 := ⟨2/3, by constructor <;> norm_num⟩
def combined : Icc (0:ℝ) 1 := ⟨3/4, by constructor <;> norm_num⟩
def full : Icc (0:ℝ) 1 := ⟨1, by constructor <;> norm_num⟩

variable {d : ℕ} {u : Sign d → ℝ} {s t : Icc (0:ℝ) 1} {p q r c : ℝ}

def moment (s : Icc (0:ℝ) 1) (c p : ℝ) (u : Sign d → ℝ) : ℝ :=
  ((letter s).tensor d).avg (fun m => clip c (project u m)^p)

lemma moment_nonneg (s : Icc (0:ℝ) 1) (c p : ℝ) (u : Sign d → ℝ) :
    0 ≤ moment s c p u :=
  Law.avg_nonneg _ (fun _ => Real.rpow_nonneg (clip_nonneg _ _) _)

lemma clip_le {x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : clip c x ≤ x :=
  max_le (sub_le_self _ hc) hx

lemma moment_le (hc : 0 ≤ c) (hp : 0 ≤ p) (hu : Boolean u) (s : Icc (0:ℝ) 1) :
    moment s c p u ≤ ((letter s).tensor d).avg (fun m => (project u m)^p) :=
  Law.avg_mono _ fun m => Real.rpow_le_rpow (clip_nonneg _ _)
    (clip_le hc (project_nonneg hu.nonneg m)) hp

lemma full_moment (hp : 0 < p) (hu : Boolean u) :
    ((letter full).tensor d).avg (fun m => (project u m)^p) = density u := by
  induction d with
  | zero =>
    unfold project density
    rw [Law.tensor_zero, Law.tensor_zero, Law.tensor_zero, Subsingleton.elim
      (fill (d := 0) Fin.elim0 Fin.elim0) Fin.elim0]
    rcases hu Fin.elim0 with he|he
    · rw [he, Real.zero_rpow hp.ne']
    · rw [he, Real.one_rpow]
  | succ n ih =>
    rw [Law.tensor_cons, letter_avg, fair_cons]
    simp_rw [project_visible, ih (hu.branch true), ih (hu.branch false)]
    change (1-(1:ℝ))*_ + 1/2*_ = _
    ring

lemma density_bound (h : Change s full p q) (hc : 0 ≤ c) (hu : Boolean u) :
    moment s c q u ≤ density u ^ (q/p) :=
  (h.walsh c u).trans (Real.rpow_le_rpow (moment_nonneg full c p u)
    ((moment_le hc h.ppos.le hu full).trans_eq (full_moment h.ppos hu)) h.ratio_pos.le)

lemma compare (h : Change s t p q) (h' : Change t full r p) (hc : 0 ≤ c)
    (hu : Boolean u) :
    moment s c q u ≤ density u ^ ((q-p)/r) * moment t c p u := by
  have hm := moment_nonneg t c p u
  have hh := Real.rpow_le_rpow hm (density_bound h' hc hu) (sub_nonneg.mpr h.ratio)
  rw [← Real.rpow_mul hu.density_mem.1, show p/r * (q/p-1) = (q-p)/r by
    have := h.ppos; have := h'.ppos; field_simp] at hh
  have he : moment t c p u ^ (q/p) = moment t c p u ^ (q/p-1) * moment t c p u := by
    rw [← Real.rpow_add_one' hm (by linarith [h.ratio]), sub_add_cancel]
  exact (h.walsh c u).trans (he.le.trans (mul_le_mul_of_nonneg_right hh hm))

theorem compare_first (hc : 0 ≤ c) (hu : Boolean u) :
    moment reveal c (3/2) u ≤ density u ^ (1/24:ℝ) * moment combined c (13/9) u := by
  have h : Change reveal combined (13/9) (3/2) := by constructor <;> norm_num [reveal, combined]
  have h' : Change combined full (4/3) (13/9) := by constructor <;> norm_num [combined, full]
  rw [show (1/24:ℝ) = (3/2-13/9)/(4/3) by norm_num]
  exact compare h h' hc hu

theorem compare_second (hc : 0 ≤ c) (hu : Boolean u) :
    moment quarter c (13/9) u ≤ density u ^ (1/4:ℝ) * moment reveal c (7/6) u := by
  have h : Change quarter reveal (7/6) (13/9) := by constructor <;> norm_num [quarter, reveal]
  have h' : Change reveal full (10/9) (7/6) := by constructor <;> norm_num [reveal, full]
  rw [show (1/4:ℝ) = (13/9-7/6)/(10/9) by norm_num]
  exact compare h h' hc hu

end JohnNirenberg.Masks
