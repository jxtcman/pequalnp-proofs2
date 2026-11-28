import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57839
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.and, [4, 14]⟩,
        ⟨GateOp.and, [1, 15]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.and, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57839

theorem PEqualNP.Outside.L_meta_57839 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115508 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57839.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57839.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
