import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59143
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [12, 15]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [14, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.and, [16, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59143

theorem PEqualNP.Outside.L_meta_59143 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376502 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59143.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59143.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
