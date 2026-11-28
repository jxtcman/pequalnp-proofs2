import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58833
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.and, [0, 10]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58833

theorem PEqualNP.Outside.L_meta_58833 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114872 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58833.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58833.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
