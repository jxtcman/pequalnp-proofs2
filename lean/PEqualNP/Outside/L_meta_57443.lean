import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57443
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [3, 9]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [15, 13]⟩,
        ⟨GateOp.or, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57443

theorem PEqualNP.Outside.L_meta_57443 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311469 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57443.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57443.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
