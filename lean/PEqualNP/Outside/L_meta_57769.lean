import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57769
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.and, [11, 5]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.and, [10, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57769

theorem PEqualNP.Outside.L_meta_57769 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815975351 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57769.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57769.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
