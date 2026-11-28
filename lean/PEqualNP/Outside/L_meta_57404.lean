import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57404
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [14, 4]⟩,
        ⟨GateOp.and, [13, 8]⟩,
        ⟨GateOp.or, [16, 11]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57404

theorem PEqualNP.Outside.L_meta_57404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2296886 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57404.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57404.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
