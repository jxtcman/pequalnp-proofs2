import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57973
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.and, [10, 10]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.and, [6, 12]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57973

theorem PEqualNP.Outside.L_meta_57973 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181040 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57973.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57973.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
