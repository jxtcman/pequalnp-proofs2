import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59355
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.or, [9, 1]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.and, [6, 1]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [8, 3]⟩,
        ⟨GateOp.or, [17, 14]⟩,
        ⟨GateOp.or, [0, 19]⟩,
        ⟨GateOp.and, [2, 17]⟩,
        ⟨GateOp.or, [15, 21]⟩,
        ⟨GateOp.or, [22, 21]⟩,
        ⟨GateOp.and, [20, 23]⟩ ],
    output := 24 }

end PEqualNP.Outside.L_meta_59355

theorem PEqualNP.Outside.L_meta_59355 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551358 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59355.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59355.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
