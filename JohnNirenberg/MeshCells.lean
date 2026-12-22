module

public import JohnNirenberg.PowerShape
public import JohnNirenberg.Enclosure

@[expose] public section

/-! Verified enclosures for all points of a closed h-cell. Each natural number
in the input stands for a proposed lower numerator on the grid of step 2⁻⁴⁸. -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

def binary (i : ℕ) : Box :=
  ⟨(i:ℚ)/2^48, ((i:ℚ)+1)/2^48⟩

def mesh (j : ℕ) : ℚ := 1 - (1 - (j:ℚ) / 32)^3

def expon (m : ℕ) : ℝ := (m : ℝ) / 90

structure Sample where
  plus : ℕ
  minus : ℕ

structure Ends where
  left : Sample
  right : Sample

def sampleOK (m : ℕ) (t : ℚ) (a : Sample) : Prop :=
  powerOK (1+t) m 90 (binary a.plus) ∧ powerOK (1-t) m 90 (binary a.minus)

instance (m : ℕ) (t : ℚ) (a : Sample) : Decidable (sampleOK m t a) := by
  unfold sampleOK; infer_instance

def sampleV (m : ℕ) (t : ℚ) (a : Sample) : Box :=
  let r := (m:ℚ) / 90
  if t = 0 then Box.exactQ (r * (r-1) / 2)
  else Box.scale (1 / t^2)
    ((Box.scale (1/2) ((binary a.plus).add (binary a.minus))).sub (Box.exactQ 1))

lemma sample_sound {m : ℕ} {a : Sample} {t : ℚ} (h : sampleOK m t a) :
    (sampleV m t a).Holds (V (expon m) t) := by
  by_cases ht : t = 0
  · subst t
    simp [sampleV, Box.Holds, Box.exactQ, V, expon]
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have h₁ := power_sound h.1
  have h₂ := power_sound h.2
  have h₃ := ((((h₁.add h₂).scale (1/2)).sub (Box.point 1))).scale (1/t^2)
  simp only [sampleV, ite_eq_right ht, V, ite_eq_right ht', F, expon]
  push_cast at h₃
  convert h₃ using 1; ring

def endsOK (m j : ℕ) (a : Ends) : Prop :=
  m ≤ 180 ∧ sampleOK m (mesh j) a.left ∧ sampleOK m (mesh (j+1)) a.right

instance (m j : ℕ) (a : Ends) : Decidable (endsOK m j a) := by
  unfold endsOK; infer_instance

def vBox (m j : ℕ) (a : Ends) : Box :=
  (sampleV m (mesh j) a.left).hull (sampleV m (mesh (j+1)) a.right)

def fBox (m j : ℕ) (a : Ends) : Box :=
  (Box.exactQ 1).add ((Box.mul ⟨(mesh j)^2, (mesh (j+1))^2⟩ (vBox m j a)))

def jBox (m j : ℕ) (a : Ends) : Box :=
  let t := (vBox m j a).neg
  (t.scale (4/9)).hull t

structure InCell (j : ℕ) (h : ℝ) : Prop where
  lo : 0 ≤ (mesh j : ℝ)
  left : (mesh j : ℝ) ≤ h
  right : h ≤ (mesh (j+1) : ℝ)
  hi : (mesh (j+1) : ℝ) ≤ 1
  pos : 0 < h

variable {m j : ℕ} {a : Ends} {h : ℝ}

theorem v_sound (hg : InCell j h) (ha : endsOK m j a) :
    (vBox m j a).Holds (V (expon m) h) := by
  have hl : (mesh j : ℝ) ∈ Icc (0:ℝ) 1 := ⟨hg.lo, hg.left.trans (hg.right.trans hg.hi)⟩
  have hr : (mesh (j+1) : ℝ) ∈ Icc (0:ℝ) 1 := ⟨hg.pos.le.trans hg.right, hg.hi⟩
  have hh : h ∈ Icc (0:ℝ) 1 := ⟨hg.pos.le, hg.right.trans hg.hi⟩
  apply (sample_sound ha.2.1).hull (sample_sound ha.2.2)
  rcases le_total 1 (expon m) with he | he
  · have h₂ : expon m ≤ 2 := by
      have h₀ : (m:ℝ) ≤ 180 := by exact_mod_cast ha.1
      unfold expon
      linarith
    exact Or.inl ⟨V_mono he h₂ hl hh hg.left, V_mono he h₂ hh hr hg.right⟩
  · have h₀ : 0 ≤ expon m := by unfold expon; positivity
    exact Or.inr ⟨V_anti h₀ he hh hr hg.right, V_anti h₀ he hl hh hg.left⟩

theorem f_sound (hg : InCell j h) (ha : endsOK m j a) :
    (fBox m j a).Holds (F (expon m) h) := by
  have hs : Box.Holds ⟨(mesh j)^2, (mesh (j+1))^2⟩ (h^2) := by
    simp only [Box.Holds, Rat.cast_pow]
    exact ⟨pow_le_pow_left₀ hg.lo hg.left 2, pow_le_pow_left₀ hg.pos.le hg.right 2⟩
  rw [F_as_V]
  unfold fBox
  simpa only [Rat.cast_one] using (Box.point 1).add (hs.mul (v_sound hg ha))

theorem j_sound (hg : InCell j h) (ha : endsOK m j a) (hm : m ≤ 90) :
    (jBox m j a).Holds (J (expon m) h) := by
  have ht := (v_sound hg ha).neg
  have h₁ : expon m ∈ Icc (0:ℝ) 1 := by
    have he : (m:ℝ) ≤ 90 := by exact_mod_cast hm
    unfold expon
    exact ⟨by positivity, by linarith⟩
  apply (ht.scale (4/9)).hull ht
  left
  push_cast
  exact J_bounds h₁ ⟨hg.pos, hg.right.trans hg.hi⟩

lemma mesh_range (j : ℕ) (hj : j ≤ 32) : (mesh j : ℝ) ∈ Icc (0:ℝ) 1 := by
  have hj' : (j:ℝ) ≤ 32 := by exact_mod_cast hj
  unfold mesh
  push_cast
  have hl : 0 ≤ 1 - (j:ℝ)/32 := by linarith
  have hu : 1 - (j:ℝ)/32 ≤ 1 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
  have hc := pow_le_pow_left₀ hl hu 3
  constructor <;> linarith [pow_nonneg hl 3]

theorem coverage (hh : h ∈ Ioc (0:ℝ) 1) : ∃ j : Fin 32, InCell j.val h := by
  have hx : ∃ n : ℕ, n ≤ 32 ∧ h ≤ (mesh n : ℝ) := by
    refine ⟨32, le_rfl, ?_⟩
    norm_num [mesh]
    exact hh.2
  have key : ∀ n : ℕ, n ≤ 32 → h ≤ (mesh n : ℝ) → ∃ j : Fin 32, InCell j.val h := by
    intro n
    induction n with
    | zero =>
      intro _ hz
      norm_num [mesh] at hz
      exact (not_lt_of_ge hz hh.1).elim
    | succ n ih =>
      intro hn hu
      rcases le_total h (mesh n : ℝ) with h₁ | h₁
      · exact ih (by omega) h₁
      · exact ⟨⟨n, by omega⟩, (mesh_range n (by omega)).1, h₁, hu, (mesh_range _ hn).2, hh.1⟩
  obtain ⟨n, hn, ht⟩ := hx
  exact key n hn ht

end JohnNirenberg.Mesh
