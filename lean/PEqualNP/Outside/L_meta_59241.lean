import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59241
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [7, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [4, 14]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [14, 17]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59241

theorem PEqualNP.Outside.L_meta_59241 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104694 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59241.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59241.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
