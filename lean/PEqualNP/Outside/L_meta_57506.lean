import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57506
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.and, [6, 1]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [10, 4]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.or, [16, 8]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57506

theorem PEqualNP.Outside.L_meta_57506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375615 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57506.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57506.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
