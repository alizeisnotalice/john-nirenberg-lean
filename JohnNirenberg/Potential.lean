module

public import JohnNirenberg.Loss

@[expose] public section

/-! The ternary potential (3) and the losses below each of the three cutoffs.
All formulas hold on restrictions, including the empty selection. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Set Grid
variable {d : ℕ} {u : Sign d → ℝ} {x : ℝ}

def φ (x : ℝ) := (1-b)*x - clip b x
def potential (u : Sign d → ℝ) (m : Mask d) := φ (project u m)
def gap (u : Sign d → ℝ) (m : Mask d) :=
  potential u m - observe reveal (potential u) m
def kept (u : Sign d → ℝ) (l : ℝ) (m : Mask d) :=
  if l ≤ project u m then gap u m else 0

lemma φ_small (h : x ≤ b) : φ x = (1-b)*x := by
  rw [φ, clip, max_eq_right (sub_nonpos.mpr h), sub_zero]

lemma φ_large (h : b ≤ x) : φ x = b*(1-x) := by
  rw [φ, clip, max_eq_left (sub_nonneg.mpr h)]
  ring

lemma φ_mem (hx : x ∈ Icc (0:ℝ) 1) : φ x ∈ Icc (0:ℝ) (b*(1-b)) := by
  rcases le_total x b with h|h
  · rw [φ_small h, mul_comm (1-b) x]
    exact ⟨mul_nonneg hx.1 (sub_nonneg.mpr b_lt_one.le),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr b_lt_one.le)⟩
  · rw [φ_large h]
    exact ⟨mul_nonneg b_pos.le (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left (sub_le_sub_left h _) b_pos.le⟩

lemma φ_le (hx : 0 ≤ x) : φ x ≤ x := by
  unfold φ
  linarith [clip_nonneg b x, mul_nonneg b_pos.le hx]

lemma gap_clip (u : Sign d → ℝ) (m : Mask d) :
    gap u m = observe reveal (fun n => clip b (project u n)) m - clip b (project u m) := by
  unfold gap potential φ
  rw [obs_sub, obs_smul, observe_project]
  ring

lemma gap_nonneg (u : Sign d → ℝ) (m : Mask d) : 0 ≤ gap u m := by
  rw [gap_clip]
  exact (flow_nonneg _ _ _ _ _).trans (flow_one u b m)

lemma gap_le (hu : Boolean u) (m : Mask d) : gap u m ≤ potential u m :=
  sub_le_self _ (obs_nonneg _ (fun a => (φ_mem (project_mem hu a)).1) _)

lemma gap_mem (hu : Boolean u) (m : Mask d) : gap u m ∈ Icc (0:ℝ) (b*(1-b)) :=
  ⟨gap_nonneg u m, (gap_le hu m).trans (φ_mem (project_mem hu _)).2⟩

lemma kept_nonneg (u : Sign d → ℝ) (l : ℝ) (m : Mask d) : 0 ≤ kept u l m := by
  unfold kept
  split
  · exact gap_nonneg _ _
  · exact le_rfl

lemma kept_le (u : Sign d → ℝ) (l : ℝ) (m : Mask d) : kept u l m ≤ gap u m := by
  unfold kept
  split
  · exact le_rfl
  · exact gap_nonneg _ _

lemma gap_sum (u : Sign d → ℝ) (n : ℕ) (m : Mask d) :
    acc n (gap u) m = potential u m - endAvg n (potential u) m :=
  acc_telescopes _ _ _

lemma acc_le (hu : Boolean u) (n : ℕ) (m : Mask d) :
    acc n (gap u) m ≤ potential u m := by
  rw [gap_sum]
  exact sub_le_self _ (end_nonneg _ (fun a => (φ_mem (project_mem hu a)).1) _)

lemma acc_density (hu : Boolean u) (n : ℕ) (m : Mask d) :
    acc n (gap u) m ≤ project u m :=
  (acc_le hu n m).trans (φ_le (project_mem hu _).1)

lemma one_loss (u : Sign d → ℝ) {l : ℝ} (hl : l ≤ b) (m : Mask d) :
    gap u m - kept u l m ≤ loss * flow u l σ (3/2) m := by
  by_cases h : l ≤ project u m
  · rw [kept, ite_eq_left h, sub_self]
    exact mul_nonneg loss_pos.le (flow_nonneg _ _ _ _ _)
  have hx := le_of_not_ge h
  rw [kept, ite_eq_right h, sub_zero, gap_clip, clip, max_eq_right (sub_nonpos.mpr (hx.trans hl)),
    sub_zero, flow, ite_eq_left hx, ← obs_smul]
  exact obs_mono reveal (fun a => loss_bound (project u a)) m

lemma δ_pos (m : ℕ) : 0 < δ m := by unfold δ; positivity

lemma δ_le {m : ℕ} (hm : 17 ≤ m) : δ m ≤ σ :=
  one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)

lemma total_loss (hu : Boolean u) {i : ℕ} (hi : 19 ≤ i ∧ i ≤ 21) (n : ℕ) (m : Mask d) :
    acc n (gap u) m - acc n (kept u (δ i)) m ≤ loss * (endpoint i * project u m) := by
  have hs : δ i ≤ b := (δ_le (by omega)).trans σ_lt_b.le
  have hh := acc_mono n (one_loss u hs) m
  rw [acc_sub, acc_smul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (grid_bound hu hi m n) loss_pos.le)

theorem mass_at_depth (hu : Boolean u) (n : ℕ) (m : Mask d)
    (hs : project u m ≤ b) (ht : endAvg n (potential u) m ≤ slack * project u m) :
    massFloor * project u m ≤ acc n (kept u (δ 19)) m / 2 + acc n (kept u (δ 20)) m / 4 +
      acc n (kept u (δ 21)) m / 4 := by
  have he := gap_sum u n m
  rw [potential, φ_small hs] at he
  linarith only [he, ht, mul_le_mul_of_nonneg_right weighted_loss (project_mem hu m).1,
    total_loss hu (i := 19) (by decide) n m, total_loss hu (i := 20) (by decide) n m,
    total_loss hu (i := 21) (by decide) n m]

end JohnNirenberg.Three
