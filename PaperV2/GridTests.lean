import PaperV2.GridCore

noncomputable section
namespace JohnNirenberg.PaperV2
open MeasureTheory Set Three Masks Three.Tensor
variable {d n i : ℕ} {Q P U : Cube d} {f : Point d→ ℝ} {s : ℝ} {m : Mask d} {u : Sign d→ ℝ}

lemma deficit_bound_grid (hf : GridNormalized Q f) (hP : Desc Q P) (s : ℝ) :
    mean P (deficit P f s) ≤ density (pick P f s) / 2 := by
  rw [mean_half (int_deficit_grid hf hP s), density, ← Law.avg_div]
  apply Law.avg_mono
  intro v
  let U := half P v
  have hU : Desc Q U := Desc.child hP (halves d v)
  have he : mean U (deficit P f s) =
      mean U (fun x => pick P f s v * excess (-f) (-(s-L)) x) := by
    apply mean_congr
    intro x hx
    simp only [deficit, bits_half P v hx]
  rw [he, mean_mul, pick]
  split
  next hh =>
    rw [one_mul]
    have hg := hf.neg.integrable.mono_set hU.subset
    exact (mean_mono (integrable_excess hg _) (integrable_excess hg _)
      (excess_anti (neg_le_neg hh.le) (-f))).trans (mean_negpart_grid hf hU TriDesc.root)
  next _ => simp

lemma inside_small_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hp : mean P f ≤ s - shift 21) (hi : i ≤ 21) : mean P (inside f s i) ≤ 1/(2*L) := by
  have hg := hf.integrable.mono_set hP.subset
  have hh (x : Point d) : L * inside f s i x ≤ excess f (mean P f) x := by
    rw [inside_value]
    split
    next h => linarith [parent_level hp hi, sub_le_excess f (mean P f) x]
    next _ => rw [mul_zero]; exact excess_nonneg _ _ _
  have h := (mean_mono (Integrable.const_mul (int_inside hg s i) L)
    (integrable_excess hg _) hh).trans (mean_pospart_grid hf hP TriDesc.root)
  rw [mean_mul] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two L_pos)]
  linarith

lemma miss_small_grid (hf : GridNormalized Q f) (hP : Desc Q P) (hU : TriDesc P U)
    (hg : height s i + L ≤ mean U f) : mean U (miss f s i) ≤ 1/(2*L) := by
  have hh (x : Point d) : L * miss f s i x ≤ excess (-f) (-(mean U f)) x := by
    rw [miss, inside_value]
    split
    next _ => simpa using excess_nonneg (-f) (-(mean U f)) x
    next h =>
      have he := sub_le_excess (-f) (-(mean U f)) x
      rw [Pi.neg_apply] at he
      linarith
  have h := (mean_mono (Integrable.const_mul (int_miss (hf.integrable.mono_set (hU.subset.trans hP.subset)) s i) L)
    (integrable_excess (hf.neg.integrable.mono_set (hU.subset.trans hP.subset)) _) hh).trans (mean_negpart_grid hf hP hU)
  rw [mean_mul] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two L_pos)]
  linarith

lemma bad_cell_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hU : TriDesc P U) (h : State P U m) (hi : 1 ≤ i)
    (ha : δ i ≤ project (pick P f s) m) (hg : mean U f ≤ height s i + L) :
    L * project (pick P f s) m ≤ mean U (deficit P f s) := by
  have hq := hU.subset.trans hP.subset
  have h₁ := (integrable_bits P (pick P f s)).mono_set hU.subset
  have h₂ := (int_deficit_grid hf hP s).mono_set hU.subset
  have h₃ := integrable_excess (hf.integrable.mono_set hq) (mean U f)
  have hh := mean_mono (g := fun x => deficit P f s x + excess f (mean U f) x)
    (Integrable.const_mul h₁ (L + 1/(2*δ i))) (Integrable.add h₂ h₃)
    (deficit_point hi hg P)
  rw [mean_mul, h.density, mean_add h₂ h₃] at hh
  have h₄ : 1/2 ≤ 1/(2*δ i)*project (pick P f s) m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos zero_lt_two (δ_pos _))]
    linarith
  linarith [mean_pospart_grid hf hP hU]

lemma current_miss_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hU : TriDesc P U) (hgood : δ i ≤ project (pick P f s) m → height s i + L ≤ mean U f) :
    kept (pick P f s) (δ i) m * mean U (miss f s i) ≤ gap (pick P f s) m / (2*L) := by
  rw [kept]
  split
  next h =>
    have h₁ := miss_small_grid hf hP hU (hgood h)
    apply (mul_le_mul_of_nonneg_left h₁ (gap_nonneg _ _)).trans
    exact le_of_eq (by ring)
  next _ => rw [zero_mul]; exact div_nonneg (gap_nonneg _ _) (mul_pos zero_lt_two L_pos).le

theorem tested_miss_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hU : TriDesc P U) (h : State P U m) (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    tested U (miss f s i) (kept (pick P f s) (δ i)) n m ≤
      mean U (deficit P f s) / L + acc n (gap (pick P f s)) m / (2*L) := by
  have hg := int_miss (hf.integrable.mono_set (hU.subset.trans hP.subset)) s i
  have hd := mean_nonneg U (deficit_nonneg P f s)
  have hu := pick_boolean P f s
  induction n generalizing U m with
  | zero =>
    have hz : tested U (miss f s i) (kept (pick P f s) (δ i)) 0 m = 0 := by
      simp only [tested, total, zero_mul, mean_const]
    rw [hz, acc, zero_div, add_zero]
    exact div_nonneg hd L_pos.le
  | succ n ih =>
    by_cases hb : δ i ≤ project (pick P f s) m ∧ mean U f ≤ height s i+L
    · apply le_add_of_le_of_nonneg
      · apply (tested_le hg (fun _ => (miss_unit _ _ _ _).2) (kept_nonneg _ _) _ _).trans
        apply (acc_mono _ (kept_le _ _) m).trans
        apply (acc_density hu _ _).trans
        rw [le_div_iff₀ L_pos, mul_comm]
        exact bad_cell_grid hf hP hU h hi hb.1 hb.2
      · exact div_nonneg (acc_nonneg _ (gap_nonneg _) _) (mul_pos zero_lt_two L_pos).le
    have hcur := current_miss_grid hf hP hU (m := m) (i := i) (s := s)
      (fun ha => le_of_not_ge (fun hh => hb ⟨ha,hh⟩))
    have hnext := (ternary d).avg_mono (fun a => ih (show TriDesc P (tile U a) from TriDesc.child hU (thirds d a)) (h.next a)
      (hg.mono_set (tile_subset U a)) (mean_nonneg _ (deficit_nonneg _ _ _)))
    rw [Law.avg_add, Law.avg_div, Law.avg_div, ← mean_tile ((int_deficit_grid hf hP s).mono_set hU.subset)] at hnext
    rw [tested_succ hg, acc]
    apply (add_le_add hcur hnext).trans
    unfold observe ternary
    exact le_of_eq (by ring)

lemma discarded_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    tested P (miss f s i) (kept (pick P f s) (δ i)) n (Masks.hidden d) ≤
      density (pick P f s) / L := by
  apply (tested_miss_grid hf hP TriDesc.root (initial P) hi s n).trans
  have h₁ := deficit_bound_grid hf hP s
  have h₂ := acc_density (pick_boolean P f s) n (Masks.hidden d)
  rw [project_hidden_all] at h₂
  have hl := L_pos
  apply (mul_le_mul_iff_right₀ hl).mp
  field_simp
  linarith

lemma gain_test_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    pathMean (kept (pick P f s) (δ i)) gain n (Masks.hidden d) ≤
      mean P (fun x => G (pick P f s) n (word P n x) * inside f s i x) +
      ρ * (density (pick P f s)/L) := by
  let u := pick P f s
  let T := total (kept u (δ i)) n (Masks.hidden d)
  have hg := hf.integrable.mono_set hP.subset
  have h₁ := integrable_word_mul (int_inside hg s i) (G u n)
  have h₂ := integrable_word_mul (int_miss hg s i) T
  rw [← mean_path P]
  have h := mean_mono (g := fun x => G u n (word P n x) * inside f s i x +
    ρ * (T (word P n x) * miss f s i x)) (integrable_word P (fun w => gain (T w)))
    (Integrable.add h₁ (Integrable.const_mul h₂ ρ)) (gain_test_point P u n)
  rw [mean_add h₁ (Integrable.const_mul h₂ _), mean_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (discarded_grid hf hP hi s n) ρ_pos.le))

lemma bias_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hp : mean P f ≤ s - shift 21) (hi : i ≤ 21) (hu : Boolean u) (n : ℕ) :
    (paths d n).avg (G u n) * mean P (inside f s i) ≤ ρ * density u * (1/(2*L)) := by
  have h₁ : (paths d n).avg (G u n) ≤ ρ * density u :=
    (mean_gain_le (gap u) n (Masks.hidden d)).trans
      (mul_le_mul_of_nonneg_left (acc_density hu _ _) ρ_pos.le)
  have h₂ : 0 ≤ mean P (inside f s i) :=
    mean_nonneg _ fun x => by rw [inside_value]; split <;> norm_num
  exact mul_le_mul h₁ (inside_small_grid hf hP hp hi) h₂ (mul_nonneg ρ_pos.le hu.density_mem.1)

theorem pairing_lower_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hp : mean P f ≤ s - shift 21) (hi : 19 ≤ i ∧ i ≤ 21) (n : ℕ) :
    retained (pick P f s) n i * volume.real P.carrier -
      3*k/(2*L)*selected f s P/b ≤ pairing Q f s (weight f s n P) i := by
  rw [weight, W, pair_centered hf.integrable hP.subset, selected_eq]
  have h₁ := gain_test_grid hf hP (show 1 ≤ i by omega) s n
  have h₂ := bias_grid hf hP hp hi.2 (pick_boolean P f s) n
  unfold retained
  unfold ρ at h₁ h₂
  have hv := P.real_pos
  linear_combination volume.real P.carrier * h₁ + volume.real P.carrier * h₂

theorem local_bounds_grid (hf : GridNormalized Q f) (hP : Desc Q P)
    (hp : mean P f ≤ s - shift 21) (hi : 19 ≤ i ∧ i ≤ 21) (n : ℕ) :
    LocalBound (cost f s n P) (selected f s P) (pairing Q f s (weight f s n P) i)
      (μ (pick P f s) n i) i := by
  refine ⟨retained (pick P f s) n i * volume.real P.carrier, ?_, pairing_lower_grid hf hP hp hi n⟩
  have hu := pick_boolean P f s
  have h := parent_energy hu (i := i) (by omega) n (Masks.hidden d)
  rw [project_hidden_all, ← μ_mul hu] at h
  rw [cost, selected_eq, retained]
  have hv := P.real_pos
  linear_combination volume.real P.carrier * h

end JohnNirenberg.PaperV2
