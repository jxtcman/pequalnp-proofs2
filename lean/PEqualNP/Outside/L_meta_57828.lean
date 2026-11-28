import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57828
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.and, [2, 0]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.or, [14, 0]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57828

theorem PEqualNP.Outside.L_meta_57828 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114988 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57828.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57828.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
