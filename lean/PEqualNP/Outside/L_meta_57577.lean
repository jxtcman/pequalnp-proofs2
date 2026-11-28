import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57577
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.and, [16, 11]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57577

theorem PEqualNP.Outside.L_meta_57577 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799677 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57577.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57577.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
