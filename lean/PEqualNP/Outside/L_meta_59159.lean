import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59159
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.and, [4, 1]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.and, [13, 9]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.and, [1, 17]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [0, 19]⟩,
        ⟨GateOp.and, [20, 17]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59159

theorem PEqualNP.Outside.L_meta_59159 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549182 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59159.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59159.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
