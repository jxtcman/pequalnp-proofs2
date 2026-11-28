import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58776
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [9, 4]⟩,
        ⟨GateOp.and, [8, 3]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58776

theorem PEqualNP.Outside.L_meta_58776 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910654 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58776.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58776.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
