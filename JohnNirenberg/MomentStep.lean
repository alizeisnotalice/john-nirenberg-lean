module

public import JohnNirenberg.GapSplit

@[expose] public section

/-! Induction step for the strengthened Boolean moment inequality (5b). -/
noncomputable section
open Set
namespace JohnNirenberg.Mesh

variable {ι : Type} [Fintype ι] {P : Law ι} {X Y : ι → ℝ} {x h : ℝ}

def moment (P : Law ι) (X : ι → ℝ) := P.avg (fun i => (X i) ^ (13/9:ℝ))

def mixture (P : Law ι) (X Y : ι → ℝ) : ℝ :=
  (moment P X + moment P Y)/8 + 3/4 * moment P (fun i => (X i + Y i) / 2)

private lemma gap_upper {u a : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (ha : a ∈ Icc (0:ℝ) (9/10))
    (hm : P.avg X = x*u) (hmom : moment P X ≤ Φ (P.avg X)) :
    P.gap (13/9) X / (u^a)^(4/9:ℝ) ≤
      x^(13/10:ℝ) * ((1-ε)*u^(13/10-4/9*a) + z x*u^(9/5-4/9*a) - y x*u^(13/9-4/9*a)) := by
  have he : 0 ≤ 4/9*a := by linarith [ha.1]
  have he' : 4/9*a ≤ 2/5 := by linarith [ha.2]
  rw [← Real.rpow_mul hu, mul_comm a]
  apply (div_le_div_of_nonneg_right (sub_le_sub hmom
    (le_refl ((P.avg X)^(13/9:ℝ)))) (Real.rpow_nonneg hu _)).trans
  rw [hm, sub_div, Φ_shift hx hu he he', mean_shift hx hu he he', mul_sub (x^(13/10:ℝ))]

private lemma gap_average (hp : ∀ i, 0 < P.mass i)
    (hx : 0 ≤ x) (hh : h ∈ Icc (0:ℝ) 1) {a : ℝ} (ha : a ∈ Icc (0:ℝ) (9/10))
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hmX : P.avg X = x*(1+h)) (hmY : P.avg Y = x*(1-h))
    (h₁ : moment P X ≤ Φ (P.avg X)) (h₂ : moment P Y ≤ Φ (P.avg Y)) :
    moment P (fun i => (X i + Y i)/2) ≤
      x^(13/10:ℝ) * (y x + (F a h)^(4/9:ℝ) * bracket F a x h) := by
  have ht : 0 < 1+h := by linarith [hh.1]
  have hb := sub_nonneg.mpr hh.2
  have ha₁ := Real.rpow_pos_of_pos ht a
  have ha₂ := Real.rpow_nonneg hb a
  have hc : 0 < F a h := by unfold F; positivity
  have hz : (1-h)^a = 0 → ∀ i, Y i = 0 := by
    intro he
    have hu : 1-h = 0 := by
      by_contra hn
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hb (Ne.symm hn)) a).ne' he
    exact P.eq_zero_of_avg_zero hp hY (by rw [hmY, hu, mul_zero])
  have hs := P.split_gap hX hY ha₁.le ha₂ hc (by unfold F; ring)
    (fun he => (ha₁.ne' he).elim) hz
  have hmain := hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add (gap_upper hx ht.le ha hmX h₁) (gap_upper hx hb ha hmY h₂))
    (by positivity))
  have hm : P.avg (fun i => (X i+Y i)/2) = x := by
    rw [P.avg_div, P.avg_add, hmX, hmY]
    ring
  have he : x^(13/9:ℝ) = x^(13/10:ℝ)*y x := by
    unfold y
    rw [← Real.rpow_add' hx (by norm_num : (13/10:ℝ) + 13/90 ≠ 0)]
    norm_num
  unfold Law.gap at hmain
  rw [hm, he] at hmain
  unfold moment bracket F
  unfold F at hmain
  linear_combination hmain

lemma mixture_ordered (hp : ∀ i, 0 < P.mass i)
    (hx : x ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hmX : P.avg X = x*(1+h)) (hmY : P.avg Y = x*(1-h))
    (h₁ : moment P X ≤ Φ (P.avg X)) (h₂ : moment P Y ≤ Φ (P.avg Y)) :
    mixture P X Y ≤ Φ x := by
  obtain ⟨a,ha,hcomp⟩ := comparison_all hx
  have hh₁ := gap_average hp hx.1 hh ha hX hY hmX hmY h₁ h₂
  have hh₂ := mul_le_mul_of_nonneg_left (hcomp h hh) (Real.rpow_nonneg hx.1 (13/10))
  rw [hmX] at h₁
  rw [hmY] at h₂
  have shift₀ (u : ℝ) (hu : 0 ≤ u) :
      Φ (x*u) = x^(13/10:ℝ) * ((1-ε)*u^(13/10:ℝ) + z x*u^(9/5:ℝ)) := by
    simpa only [Real.rpow_zero, div_one, sub_zero] using
      Φ_shift hx.1 hu le_rfl (by norm_num : (0:ℝ) ≤ 2/5)
  rw [shift₀ _ (by linarith [hh.1])] at h₁
  rw [shift₀ _ (sub_nonneg.mpr hh.2)] at h₂
  unfold comparison at hh₂
  unfold F at hh₁ hh₂
  unfold mixture Φ
  linear_combination h₁/8 + h₂/8 + 3/4 * hh₁ + hh₂

lemma split_means {A B : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A) :
    ∃ h ∈ Icc (0:ℝ) 1, A = (A+B)/2*(1+h) ∧ B = (A+B)/2*(1-h) := by
  by_cases he : A+B = 0
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_, ?_⟩ <;> linarith
  have hp : 0 < A+B := lt_of_le_of_ne (by linarith) (Ne.symm he)
  refine ⟨(A-B)/(A+B), ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_, ?_⟩
    <;> field_simp <;> ring

theorem mixture_bound (hp : ∀ i, 0 < P.mass i)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hx : (P.avg X + P.avg Y)/2 ≤ 1)
    (h₁ : moment P X ≤ Φ (P.avg X)) (h₂ : moment P Y ≤ Φ (P.avg Y)) :
    mixture P X Y ≤ Φ ((P.avg X + P.avg Y)/2) := by
  have hA := P.avg_nonneg hX
  have hB := P.avg_nonneg hY
  rcases le_total (P.avg Y) (P.avg X) with h | h
  · obtain ⟨u,hu,he,hf⟩ := split_means hB h
    exact mixture_ordered hp ⟨by positivity,hx⟩ hu hX hY he hf h₁ h₂
  · obtain ⟨u,hu,he,hf⟩ := split_means hA h
    rw [add_comm (P.avg X)] at hx ⊢
    have hcomm : mixture P X Y = mixture P Y X := by
      unfold mixture
      rw [add_comm (moment P X), show (fun i => (X i + Y i)/2) =
        (fun i => (Y i + X i)/2) by funext i; rw [add_comm]]
    rw [hcomm]
    exact mixture_ordered hp ⟨by positivity,hx⟩ hu hY hX he hf h₂ h₁

end JohnNirenberg.Mesh
