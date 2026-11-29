import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58536
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.and, [3, 1]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.and, [7, 0]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [17, 16]⟩,
        ⟨GateOp.or, [15, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58536

theorem PEqualNP.Outside.L_meta_58536 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198196 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58536.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58536.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
