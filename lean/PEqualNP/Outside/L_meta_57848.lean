import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57848
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.and, [0, 9]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [0, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [10, 15]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57848

theorem PEqualNP.Outside.L_meta_57848 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57848.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57848.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
