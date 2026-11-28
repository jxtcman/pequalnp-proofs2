import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57810
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.and, [11, 6]⟩,
        ⟨GateOp.or, [14, 9]⟩,
        ⟨GateOp.and, [0, 16]⟩,
        ⟨GateOp.or, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57810

theorem PEqualNP.Outside.L_meta_57810 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113978 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57810.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57810.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
