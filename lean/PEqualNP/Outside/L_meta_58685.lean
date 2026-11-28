import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58685
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.and, [10, 13]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.and, [15, 9]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [12, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58685

theorem PEqualNP.Outside.L_meta_58685 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583980 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58685.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58685.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
