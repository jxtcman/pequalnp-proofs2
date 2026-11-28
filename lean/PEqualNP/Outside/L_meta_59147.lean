import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59147
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [1, 12]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [11, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [10, 17]⟩,
        ⟨GateOp.or, [20, 15]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59147

theorem PEqualNP.Outside.L_meta_59147 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376636 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59147.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59147.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
