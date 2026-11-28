import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57995
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [10, 8]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.or, [13, 0]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [15, 9]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57995

theorem PEqualNP.Outside.L_meta_57995 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182205 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57995.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57995.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
