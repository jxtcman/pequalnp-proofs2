import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57561
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [10, 3]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.or, [7, 13]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.and, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57561

theorem PEqualNP.Outside.L_meta_57561 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491837 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57561.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57561.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
