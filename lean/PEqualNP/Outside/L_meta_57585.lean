import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57585
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [10, 1]⟩,
        ⟨GateOp.and, [6, 11]⟩,
        ⟨GateOp.or, [12, 7]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [15, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57585

theorem PEqualNP.Outside.L_meta_57585 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549414 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57585.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57585.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
