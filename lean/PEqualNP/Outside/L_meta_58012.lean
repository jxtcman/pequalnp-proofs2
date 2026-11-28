import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58012
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [10, 15]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.or, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58012

theorem PEqualNP.Outside.L_meta_58012 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198195 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58012.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58012.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
