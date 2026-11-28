import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57774
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.and, [5, 13]⟩,
        ⟨GateOp.not, [15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57774

theorem PEqualNP.Outside.L_meta_57774 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34630288279 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57774.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57774.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
