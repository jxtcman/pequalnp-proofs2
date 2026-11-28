import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57776
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [14, 3]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_meta_57776

theorem PEqualNP.Outside.L_meta_57776 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34630289325 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57776.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57776.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
