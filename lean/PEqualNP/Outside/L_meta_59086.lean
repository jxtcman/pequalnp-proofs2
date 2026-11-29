import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59086
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [5, 7]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [17, 12]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.not, [18]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_59086

theorem PEqualNP.Outside.L_meta_59086 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104958 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59086.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59086.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
