import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58895
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [4, 10]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.or, [2, 13]⟩,
        ⟨GateOp.and, [3, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [9, 17]⟩,
        ⟨GateOp.and, [14, 18]⟩,
        ⟨GateOp.and, [16, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58895

theorem PEqualNP.Outside.L_meta_58895 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181938 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58895.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58895.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
