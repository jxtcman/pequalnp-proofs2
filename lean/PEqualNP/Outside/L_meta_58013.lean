import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58013
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [4, 11]⟩,
        ⟨GateOp.or, [3, 13]⟩,
        ⟨GateOp.and, [12, 10]⟩,
        ⟨GateOp.and, [7, 14]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58013

theorem PEqualNP.Outside.L_meta_58013 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198201 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58013.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58013.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
