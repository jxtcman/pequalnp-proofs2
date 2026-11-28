import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59134
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [10, 8]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.and, [8, 14]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.and, [16, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59134

theorem PEqualNP.Outside.L_meta_59134 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313402 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59134.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59134.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
