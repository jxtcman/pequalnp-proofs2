import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58020
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.and, [11, 2]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.or, [16, 14]⟩,
        ⟨GateOp.and, [7, 17]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58020

theorem PEqualNP.Outside.L_meta_58020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198580 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58020.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58020.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
