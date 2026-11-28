import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57749
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.or, [3, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [12, 2]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.and, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57749

theorem PEqualNP.Outside.L_meta_57749 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281235261 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57749.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57749.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
