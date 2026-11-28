import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58836
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [3, 10]⟩,
        ⟨GateOp.or, [10, 3]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.and, [16, 12]⟩,
        ⟨GateOp.and, [19, 15]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58836

theorem PEqualNP.Outside.L_meta_58836 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115006 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58836.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58836.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
