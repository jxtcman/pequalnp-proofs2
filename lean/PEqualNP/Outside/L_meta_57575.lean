import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57575
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.or, [1, 12]⟩,
        ⟨GateOp.or, [9, 15]⟩,
        ⟨GateOp.and, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57575

theorem PEqualNP.Outside.L_meta_57575 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799159 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57575.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57575.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
