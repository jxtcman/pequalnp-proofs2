import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57437
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [7, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.and, [10, 7]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57437

theorem PEqualNP.Outside.L_meta_57437 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310947 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57437.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57437.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
