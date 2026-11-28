import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57515
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.and, [12, 12]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57515

theorem PEqualNP.Outside.L_meta_57515 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376631 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57515.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57515.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
