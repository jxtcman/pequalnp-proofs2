import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58010
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [4, 10]⟩,
        ⟨GateOp.and, [1, 11]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.or, [4, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [7, 16]⟩,
        ⟨GateOp.and, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58010

theorem PEqualNP.Outside.L_meta_58010 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198189 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58010.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58010.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
