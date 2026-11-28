import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57588
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [9, 2]⟩,
        ⟨GateOp.and, [4, 12]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57588

theorem PEqualNP.Outside.L_meta_57588 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549922 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57588.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57588.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
