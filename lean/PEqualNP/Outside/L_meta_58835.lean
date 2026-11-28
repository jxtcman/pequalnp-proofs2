import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58835
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.and, [14, 16]⟩,
        ⟨GateOp.or, [13, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58835

theorem PEqualNP.Outside.L_meta_58835 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115004 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58835.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58835.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
