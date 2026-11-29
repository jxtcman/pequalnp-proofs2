import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58579
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [11, 14]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [12, 13]⟩,
        ⟨GateOp.or, [17, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58579

theorem PEqualNP.Outside.L_meta_58579 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310713 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58579.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58579.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
