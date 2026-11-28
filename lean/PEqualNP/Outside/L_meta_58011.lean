import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58011
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.and, [6, 6]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58011

theorem PEqualNP.Outside.L_meta_58011 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198192 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58011.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58011.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
