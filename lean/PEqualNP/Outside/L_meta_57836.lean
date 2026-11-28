import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57836
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [16, 12]⟩,
        ⟨GateOp.and, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57836

theorem PEqualNP.Outside.L_meta_57836 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115389 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57836.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57836.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
