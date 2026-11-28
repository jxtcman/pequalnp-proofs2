import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59359
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [8, 14]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.or, [10, 17]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [13, 19]⟩,
        ⟨GateOp.not, [21]⟩,
        ⟨GateOp.and, [16, 6]⟩,
        ⟨GateOp.or, [22, 18]⟩ ],
    output := 24 }

end PEqualNP.Outside.L_meta_59359

theorem PEqualNP.Outside.L_meta_59359 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682670 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59359.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59359.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
