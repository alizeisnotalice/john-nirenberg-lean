module

public import JohnNirenbergStatement.Challenge
public import JohnNirenberg

@[expose] public section

/-! Identification of the product-of-intervals statement with the Lean library. -/

noncomputable section
namespace JohnNirenbergStatement
open MeasureTheory JohnNirenberg
open scoped ENNReal

variable {d : ℕ}

theorem region_eq (U : Cube d) : cube U.center U.radius = U.carrier := U.box.symm

theorem average_eq (U : Cube d) (f : Point d → ℝ) :
    average U.carrier f = mean U f := (mean_eq U f).symm

theorem deviation_eq (U : Cube d) (f : Point d → ℝ) :
    average (cube U.center U.radius) (fun x => |f x - average (cube U.center U.radius) f|) =
      oscillation U f := by
  rw [region_eq, average_eq, average_eq, oscillation]

theorem seminorm_eq (U : Cube d) (f : Point d → ℝ) :
    seminorm U.carrier f = bmo U f := by
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun s => iSup_le fun hs => iSup_le fun h => ?_
    let V : Cube d := ⟨a,s,hs⟩
    have hV : V.carrier ⊆ U.carrier := by rw [← region_eq V]; exact h
    exact (congrArg ENNReal.ofReal (deviation_eq V f)).le.trans
      (le_iSup_of_le V (le_iSup_of_le hV le_rfl))
  · refine iSup_le fun V => iSup_le fun hV => ?_
    have h : cube V.center V.radius ⊆ U.carrier := by rw [region_eq]; exact hV
    exact le_iSup_of_le V.center (le_iSup_of_le V.radius (le_iSup_of_le V.pos
      (le_iSup_of_le h (congrArg ENNReal.ofReal (deviation_eq V f)).ge)))

theorem explicit_bound : Explicit := by
  intro d hd c r hr f hf hp hb t ht
  let Q : Cube d := ⟨c,r,hr⟩
  have hQ : cube c r = Q.carrier := region_eq Q
  rw [hQ] at hf hp hb ⊢
  rw [seminorm_eq] at hp hb ⊢
  rw [average_eq]
  exact johnNirenberg d hd Q f hf hp hb t ht

theorem answer : Question :=
  ⟨2, Real.log 2 / 2^20, zero_lt_two, rate_pos, explicit_bound⟩

end JohnNirenbergStatement

/-- info: 'JohnNirenbergStatement.explicit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JohnNirenbergStatement.explicit_bound

/-- info: 'JohnNirenbergStatement.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JohnNirenbergStatement.answer
