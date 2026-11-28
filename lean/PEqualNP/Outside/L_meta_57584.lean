import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57584
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [5, 11]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.or, [13, 0]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57584

theorem PEqualNP.Outside.L_meta_57584 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549410 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57584.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57584.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
