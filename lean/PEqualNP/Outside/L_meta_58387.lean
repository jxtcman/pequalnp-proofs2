import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58387
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [4, 0]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [9, 5]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.and, [14, 5]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58387

theorem PEqualNP.Outside.L_meta_58387 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114578 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58387.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58387.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
