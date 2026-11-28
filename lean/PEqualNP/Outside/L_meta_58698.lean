import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58698
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [5, 11]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [8, 14]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [16, 14]⟩,
        ⟨GateOp.and, [10, 15]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_meta_58698

theorem PEqualNP.Outside.L_meta_58698 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585022 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58698.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58698.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
