import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57529
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.or, [9, 4]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.and, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57529

theorem PEqualNP.Outside.L_meta_57529 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409399 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57529.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57529.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
