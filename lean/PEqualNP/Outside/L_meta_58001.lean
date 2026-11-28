import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58001
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [3, 10]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [7, 12]⟩,
        ⟨GateOp.or, [13, 2]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58001

theorem PEqualNP.Outside.L_meta_58001 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182460 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58001.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58001.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
