import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57609
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [11, 5]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57609

theorem PEqualNP.Outside.L_meta_57609 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551989 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57609.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57609.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
