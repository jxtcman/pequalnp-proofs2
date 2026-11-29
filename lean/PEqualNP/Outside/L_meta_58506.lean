import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58506
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.and, [9, 4]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [1, 16]⟩,
        ⟨GateOp.and, [18, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58506

theorem PEqualNP.Outside.L_meta_58506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181808 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58506.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58506.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
