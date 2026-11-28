import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58681
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.and, [3, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.and, [18, 17]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58681

theorem PEqualNP.Outside.L_meta_58681 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270552893 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58681.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58681.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
