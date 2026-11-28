import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57454
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [15, 8]⟩,
        ⟨GateOp.or, [12, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57454

theorem PEqualNP.Outside.L_meta_57454 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311866 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57454.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57454.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
