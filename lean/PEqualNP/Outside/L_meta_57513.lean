import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57513
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [0, 9]⟩,
        ⟨GateOp.and, [10, 1]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [11, 6]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.or, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57513

theorem PEqualNP.Outside.L_meta_57513 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376382 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57513.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57513.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
