import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58973
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.and, [12, 13]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.or, [8, 18]⟩,
        ⟨GateOp.or, [16, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58973

theorem PEqualNP.Outside.L_meta_58973 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442298 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58973.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58973.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
