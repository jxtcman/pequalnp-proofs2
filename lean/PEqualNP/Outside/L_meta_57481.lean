import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57481
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57481

theorem PEqualNP.Outside.L_meta_57481 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4377278 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57481.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57481.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
