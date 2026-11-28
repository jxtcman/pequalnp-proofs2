import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57842
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [14, 0]⟩,
        ⟨GateOp.and, [13, 16]⟩,
        ⟨GateOp.not, [5]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57842

theorem PEqualNP.Outside.L_meta_57842 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116663 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57842.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57842.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
