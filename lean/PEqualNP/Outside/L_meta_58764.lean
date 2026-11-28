import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58764
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [9, 11]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [15, 2]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [18, 17]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58764

theorem PEqualNP.Outside.L_meta_58764 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893614 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58764.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58764.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
