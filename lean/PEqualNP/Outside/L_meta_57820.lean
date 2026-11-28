import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57820
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.and, [6, 12]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57820

theorem PEqualNP.Outside.L_meta_57820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114716 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57820.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57820.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
