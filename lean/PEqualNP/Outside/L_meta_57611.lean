import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57611
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57611

theorem PEqualNP.Outside.L_meta_57611 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583201 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57611.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57611.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
