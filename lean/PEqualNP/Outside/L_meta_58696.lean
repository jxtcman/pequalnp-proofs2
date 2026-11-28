import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58696
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [10, 13]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.or, [18, 12]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58696

theorem PEqualNP.Outside.L_meta_58696 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585014 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58696.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58696.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
