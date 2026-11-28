import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57799
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [9, 2]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.and, [15, 14]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [10, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57799

theorem PEqualNP.Outside.L_meta_57799 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50345 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57799.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57799.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
