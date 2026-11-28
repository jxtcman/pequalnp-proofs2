import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58000
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [10, 4]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.and, [11, 7]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [15, 13]⟩,
        ⟨GateOp.or, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58000

theorem PEqualNP.Outside.L_meta_58000 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182458 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58000.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58000.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
