import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58684
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [12, 13]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.or, [9, 15]⟩,
        ⟨GateOp.and, [16, 17]⟩,
        ⟨GateOp.not, [18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58684

theorem PEqualNP.Outside.L_meta_58684 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583842 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58684.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58684.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
