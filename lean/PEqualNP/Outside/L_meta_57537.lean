import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57537
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.and, [8, 13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [11, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57537

theorem PEqualNP.Outside.L_meta_57537 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409653 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57537.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57537.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
