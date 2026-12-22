module

public import JohnNirenberg.Tangent
public import JohnNirenberg.Occupation

@[expose] public section

/-! A finite-horizon form of the sums in Section 2.4, before division by the
initial density. No positivity assumption on that density is needed. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Set
variable {d : ℕ} {u : Sign d → ℝ} {t c p : ℝ}

def flow (u : Sign d → ℝ) (t c p : ℝ) (m : Mask d) :=
  if project u m ≤ t then observe reveal (fun a => clip c (project u a)^p) m else 0

lemma flow_nonneg (u : Sign d → ℝ) (t c p : ℝ) (m : Mask d) : 0 ≤ flow u t c p m := by
  unfold flow
  split
  · exact obs_nonneg reveal (fun _ => Real.rpow_nonneg (clip_nonneg _ _) _) _
  · exact le_rfl

lemma flow_one (u : Sign d → ℝ) (t : ℝ) (m : Mask d) :
    flow u t t 1 m ≤ observe reveal (fun a => clip t (project u a)) m - clip t (project u m) := by
  unfold flow
  split
  next h =>
    simp only [Real.rpow_one, clip, max_eq_right (sub_nonpos.mpr h), sub_zero, le_refl]
  next _ =>
    apply sub_nonneg.mpr
    apply max_le _ (obs_nonneg _ (fun _ => clip_nonneg _ _) _)
    have hm := obs_mono reveal (X := fun a => project u a-t)
      (Y := fun a => clip t (project u a)) (fun _ => le_max_left _ _) m
    rw [obs_sub, observe_project, obs_const] at hm
    exact hm

lemma flow_power (hu : Boolean u) (ht : 0 ≤ t) (htc : t ≤ c) (hp : 1 ≤ p) (m : Mask d) :
    flow u t c p m ≤ flow u t t 1 m := by
  unfold flow
  split
  · apply obs_mono
    intro a
    rw [Real.rpow_one]
    have hx := project_mem hu a
    have hl := (clip_le (ht.trans htc) hx.1).trans hx.2
    exact (Real.rpow_le_self_of_le_one (clip_nonneg _ _) hl hp).trans
      (max_le_max (sub_le_sub_left htc _) le_rfl)
  · exact le_rfl

lemma flow_basic (hu : Boolean u) (ht : 0 ≤ t) (htc : t ≤ c) (hp : 1 ≤ p)
    (n : ℕ) (m : Mask d) : acc n (flow u t c p) m ≤ project u m := by
  apply le_trans (acc_mono n (fun a => (flow_power hu ht htc hp a).trans (flow_one u t a)) m)
  let X := fun a => clip t (project u a)
  have he := acc_telescopes n X m
  rw [acc_sub] at he
  rw [acc_sub]
  have hb := end_mono n (X := X) (Y := project u)
    (fun a => clip_le ht (project_mem hu a).1) m
  rw [end_project] at hb
  change acc n (observe reveal X) m - acc n X m ≤ project u m
  linarith [show 0 ≤ X m from clip_nonneg _ _]

/-- Weighted Young inequality with adjustable scale B. -/
lemma flow_young {B x : ℝ} (hb : 0 < B) (hx : 0 ≤ x) :
    x^(7/6:ℝ) ≤ (1/3*B^(-2/3:ℝ))*x^(3/2:ℝ) + (2/3*B^(1/3:ℝ))*x := by
  have hm := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3)
    (show 0 ≤ B^(-2/3:ℝ)*x^(3/2:ℝ) by positivity)
    (show 0 ≤ B^(1/3:ℝ)*x by positivity) (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hx,
    ← Real.rpow_mul hb.le, ← Real.rpow_mul hx, ← Real.rpow_mul hb.le,
    mul_mul_mul_comm, ← Real.rpow_add hb, ← Real.rpow_add' hx (by norm_num),
    show (-2/3:ℝ)*(1/3) + 1/3*(2/3) = 0 by norm_num, Real.rpow_zero, one_mul,
    show (3/2:ℝ)*(1/3) + 2/3 = 7/6 by norm_num] at hm
  linarith

lemma flow_interp {B : ℝ} (hu : Boolean u) (ht : 0 ≤ t) (htc : t ≤ σ) (hb : 0 < B)
    (n : ℕ) (m : Mask d) (h : acc n (flow u t σ (3/2)) m ≤ B * project u m) :
    acc n (flow u t σ (7/6)) m ≤ B^(1/3:ℝ) * project u m := by
  let a := (1/3:ℝ)*B^(-2/3:ℝ)
  let b := (2/3:ℝ)*B^(1/3:ℝ)
  have hh (v : Mask d) : flow u t σ (7/6) v ≤
      a * flow u t σ (3/2) v + b * flow u t σ 1 v := by
    unfold flow
    split
    · simp only [Real.rpow_one, ← obs_smul, ← obs_add]
      exact obs_mono reveal (fun _ => flow_young hb (clip_nonneg _ _)) _
    · simp
  have he := acc_mono n hh m
  rw [acc_add, acc_smul, acc_smul] at he
  apply he.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h (by unfold a; positivity))
    (mul_le_mul_of_nonneg_left (flow_basic hu ht htc le_rfl n m) (by unfold b; positivity)))
  have hp : B^(-2/3:ℝ)*B = B^(1/3:ℝ) := by
    rw [← Real.rpow_add_one hb.ne', show (-2/3:ℝ)+1 = 1/3 by norm_num]
  unfold a b
  linear_combination (project u m / 3) * hp

end JohnNirenberg.Three
