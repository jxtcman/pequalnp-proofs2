import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58379
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.and, [14, 17]⟩,
        ⟨GateOp.or, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58379

theorem PEqualNP.Outside.L_meta_58379 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17084 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58379.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58379.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
