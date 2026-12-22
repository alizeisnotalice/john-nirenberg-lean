module

public import JohnNirenberg.MomentStep
public import JohnNirenberg.Masks

@[expose] public section

/-! The strengthened random-mask bound (5b) for every Boolean function. -/
noncomputable section
namespace JohnNirenberg.Masks
open Set

variable {d : ℕ} {u : Sign d → ℝ}

def Boolean (u : Sign d → ℝ) : Prop := ∀ v, u v = 0 ∨ u v = 1

lemma Boolean.nonneg (h : Boolean u) (v : Sign d) : 0 ≤ u v := by
  rcases h v with h' | h' <;> simp [h']

lemma Boolean.le_one (h : Boolean u) (v : Sign d) : u v ≤ 1 := by
  rcases h v with h' | h' <;> simp [h']

lemma Boolean.density_mem (h : Boolean u) : density u ∈ Icc (0:ℝ) 1 :=
  ⟨(fair.tensor d).avg_nonneg h.nonneg, ((fair.tensor d).avg_mono (Y := fun _ => 1)
    h.le_one).trans ((fair.tensor d).avg_const 1).le⟩

lemma Boolean.branch {u : Sign (d+1) → ℝ} (h : Boolean u) (b : Bool) :
    Boolean (Masks.branch u b) := fun v => h (Fin.cons b v)

lemma moment_cons (u : Sign (d+1) → ℝ) :
    Mesh.moment ((letter quarter).tensor (d+1)) (project u) =
      Mesh.mixture ((letter quarter).tensor d)
        (project (branch u true)) (project (branch u false)) := by
  unfold Mesh.mixture Mesh.moment
  rw [Law.tensor_cons, letter_avg]
  simp_rw [project_hidden, project_visible]
  change (1 - (1/4:ℝ)) * _ + 1/4/2 * _ = _
  ring

theorem boolean_moment (hu : Boolean u) :
    ((letter quarter).tensor d).avg (fun m => (project u m)^(13/9:ℝ)) ≤ Mesh.Φ (density u) := by
  change Mesh.moment _ _ ≤ _
  induction d with
  | zero =>
    have ha : project u Fin.elim0 = u Fin.elim0 := by
      unfold project
      rw [Law.tensor_zero]
      exact congrArg u (Subsingleton.elim _ _)
    unfold Mesh.moment density
    rw [Law.tensor_zero, Law.tensor_zero, ha]
    rcases hu Fin.elim0 with hz | ho
    · rw [hz, Mesh.Φ, Real.zero_rpow (by norm_num : (13/9:ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (13/10:ℝ) ≠ 0), zero_mul]
    · rw [ho, Mesh.Φ, Mesh.z, Real.one_rpow, Real.one_rpow, Real.one_rpow]
      linarith
  | succ n ih =>
    have he (b : Bool) : Mesh.moment ((letter quarter).tensor n) (project (branch u b)) ≤
        Mesh.Φ (((letter quarter).tensor n).avg (project (branch u b))) := by
      rw [project_avg]
      exact ih (hu.branch b)
    have hle := hu.density_mem.2
    rw [fair_cons] at hle
    have hm := Mesh.mixture_bound (quarter_pos n)
      (project_nonneg (hu.branch true).nonneg) (project_nonneg (hu.branch false).nonneg)
      (by simpa only [project_avg] using hle) (he true) (he false)
    rw [project_avg, project_avg] at hm
    rw [moment_cons, fair_cons]
    exact hm

end JohnNirenberg.Masks
