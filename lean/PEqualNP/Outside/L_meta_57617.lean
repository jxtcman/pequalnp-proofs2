import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57617
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.or, [10, 1]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57617

theorem PEqualNP.Outside.L_meta_57617 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583863 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57617.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57617.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
