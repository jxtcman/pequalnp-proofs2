import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57560
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [4, 13]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.or, [0, 15]⟩,
        ⟨GateOp.and, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57560

theorem PEqualNP.Outside.L_meta_57560 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491579 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57560.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57560.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
