import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57568
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [13, 12]⟩,
        ⟨GateOp.or, [15, 3]⟩,
        ⟨GateOp.and, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57568

theorem PEqualNP.Outside.L_meta_57568 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508093 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57568.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57568.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
