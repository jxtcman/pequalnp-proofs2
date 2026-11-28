import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57791
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [17, 14]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57791

theorem PEqualNP.Outside.L_meta_57791 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (18108 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57791.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57791.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
