import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57998
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.or, [10, 1]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [7, 13]⟩,
        ⟨GateOp.and, [13, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57998

theorem PEqualNP.Outside.L_meta_57998 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182333 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57998.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57998.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
