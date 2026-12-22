module

public import JohnNirenberg.CutoffFlow

@[expose] public section

/-! From the conditional mask comparisons to the affine recurrence (8). -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Mesh Set

structure GridStep (t T A B : ℝ) : Prop where
  tpos : 0 < t
  grow : 147/128*t ≤ T
  upper : T ≤ σ
  apos : 0 < A
  amax : A ≤ 7/8
  ratio : t ≤ A^2/2^15
  offset : σ ≤ A^2/(3*2^11)
  bpos : 0 < B
  contraction : t^(1/24:ℝ) * (T^(1/4:ℝ) * B^(1/3:ℝ) +
    star * ((1-ε+ε*A) * A^(3/5:ℝ))) < A

namespace GridStep
variable {d : ℕ} {u : Sign d → ℝ} {t T A B : ℝ} (g : GridStep t T A B)
include g

lemma bigger : t < T := by linarith [g.grow, g.tpos]
lemma Tpos : 0 < T := g.tpos.trans g.bigger
lemma cpos : 0 ≤ C A := le_trans (by norm_num) (C_lower g.amax)

lemma split (hu : Boolean u) (m : Mask d) :
    observe quarter (fun a => clip σ (project u a)^(13/9:ℝ)) m ≤
      T^(1/4:ℝ) * flow u T σ (7/6) m +
      star * (C A*A^(3/5:ℝ)*clip t (project u m) +
        D₀ A*A^(-2/5:ℝ)*clip σ (project u m)^(3/2:ℝ)) := by
  obtain ⟨_,h₂,h₃⟩ := comparisons hu σ_pos.le m
  have ha := g.apos
  have hc := g.cpos
  have hd := D₀_nonneg ha.le
  have hs := star_pos
  have hx := project_mem hu m
  rcases le_total (project u m) T with h|h
  · apply le_trans h₂
    rw [flow, ite_eq_left h]
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 h (by norm_num))
        (obs_nonneg reveal (fun _ => Real.rpow_nonneg (clip_nonneg _ _) _) _)
    · have := clip_nonneg t (project u m)
      have := clip_nonneg σ (project u m)
      positivity
  · have hl := g.grow.trans h
    have he : clip t (project u m) = project u m - t :=
      max_eq_left (sub_nonneg.mpr (g.bigger.le.trans h))
    rw [he]
    apply le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg g.Tpos.le _)
      (flow_nonneg _ _ _ _ _))
    apply le_trans _ (h₃.trans (tangent g.tpos ha g.amax g.ratio g.offset hx hl))
    exact obs_mono quarter (fun a => Real.rpow_le_rpow (clip_nonneg _ _)
      (clip_le σ_pos.le (project_mem hu a).1) (by norm_num)) m

lemma single (hu : Boolean u) (m : Mask d) :
    flow u t σ (3/2) m ≤ t^(1/24:ℝ) *
      (T^(1/4:ℝ) * observe reveal (flow u T σ (7/6)) m +
       star * (C A*A^(3/5:ℝ)*flow u t t 1 m + D₀ A*A^(-2/5:ℝ)*flow u t σ (3/2) m)) := by
  have ht := g.tpos
  have hT := g.Tpos
  have hp := obs_nonneg reveal (flow_nonneg u T σ (7/6)) m
  by_cases hm : project u m ≤ t
  · have hh := (comparisons hu σ_pos.le m).1
    have h₁ := obs_mono reveal (g.split hu) m
    rw [obs_add, obs_smul, obs_smul, obs_add, obs_smul, obs_smul] at h₁
    simp only [flow, ite_eq_left hm, Real.rpow_one]
    apply le_trans hh
    exact mul_le_mul (Real.rpow_le_rpow (project_mem hu m).1 hm (by norm_num)) h₁
      (obs_nonneg _ (obs_nonneg _ (fun _ => Real.rpow_nonneg (clip_nonneg _ _) _)) _)
      (Real.rpow_nonneg ht.le _)
  · simp only [flow, ite_eq_right hm, mul_zero, add_zero]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (Real.rpow_nonneg hT.le _) hp)

lemma recurrence (hu : Boolean u) (n : ℕ) (m : Mask d)
    (h : acc (n+1) (flow u T σ (3/2)) m ≤ B * project u m) :
    acc n (flow u t σ (3/2)) m ≤ t^(1/24:ℝ) *
      (T^(1/4:ℝ) * (B^(1/3:ℝ) * project u m) +
       star * (C A*A^(3/5:ℝ)*project u m + D₀ A*A^(-2/5:ℝ)*acc n (flow u t σ (3/2)) m)) := by
  have h₁ := acc_mono n (g.single hu) m
  rw [acc_smul, acc_add, acc_smul, acc_smul, acc_add, acc_smul, acc_smul] at h₁
  have h₂ := (acc_shift_le n (flow_nonneg u T σ (7/6)) m).trans
    (flow_interp hu g.Tpos.le g.upper g.bpos (n+1) m h)
  have h₃ := flow_basic hu g.tpos.le le_rfl le_rfl n m
  apply h₁.trans
  have ht := g.tpos
  have hT := g.Tpos
  have hc := g.cpos
  have ha := g.apos
  have hs := star_pos
  gcongr

omit g in
private lemma absorb {a l A x F : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hx : 0 ≤ x)
    (h : a+l*A < A) (hf : F ≤ a*x+l*F) : F ≤ A*x := by
  have hl : l < 1 := (mul_lt_mul_iff_left₀ hA).mp (by linarith)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hl)).mp
  linarith [mul_le_mul_of_nonneg_right h.le hx]

theorem iterate (hu : Boolean u) (m : Mask d)
    (h : ∀ n, acc n (flow u T σ (3/2)) m ≤ B * project u m) (n : ℕ) :
    acc n (flow u t σ (3/2)) m ≤ A * project u m := by
  let a := t^(1/24:ℝ) * (T^(1/4:ℝ) * B^(1/3:ℝ) + star * (C A*A^(3/5:ℝ)))
  let l := t^(1/24:ℝ) * star * (D₀ A*A^(-2/5:ℝ))
  have ha := g.apos
  have hc := g.cpos
  have ht := g.tpos
  have hT := g.Tpos
  have hb := g.bpos
  have hs := star_pos
  have he : A^(-2/5:ℝ) * A = A^(3/5:ℝ) := by
    rw [← Real.rpow_add_one ha.ne', show (-2/5:ℝ)+1 = 3/5 by norm_num]
  apply absorb (l := l) (a := a) (by unfold a; positivity) ha (project_mem hu m).1
  · unfold a l
    rw [mul_assoc _ (D₀ A * _), mul_assoc (D₀ A), he]
    apply lt_of_eq_of_lt _ g.contraction
    unfold C D₀
    ring
  · apply (g.recurrence hu n m (h (n+1))).trans
    unfold a l
    exact le_of_eq (by ring)

end GridStep
end JohnNirenberg.Three
