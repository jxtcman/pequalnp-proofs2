import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57574
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [5, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.and, [12, 13]⟩,
        ⟨GateOp.or, [7, 14]⟩,
        ⟨GateOp.and, [12, 15]⟩,
        ⟨GateOp.or, [6, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57574

theorem PEqualNP.Outside.L_meta_57574 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799155 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57574.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57574.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
