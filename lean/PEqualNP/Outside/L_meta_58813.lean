import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58813
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [4, 5]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [9, 2]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [12, 17]⟩,
        ⟨GateOp.and, [3, 8]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58813

theorem PEqualNP.Outside.L_meta_58813 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (551767219 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58813.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58813.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
