import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58769
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [6, 11]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.not, [5]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58769

theorem PEqualNP.Outside.L_meta_58769 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893749 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58769.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58769.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
