import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59140
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [10, 14]⟩,
        ⟨GateOp.and, [15, 7]⟩,
        ⟨GateOp.or, [17, 16]⟩,
        ⟨GateOp.or, [13, 18]⟩,
        ⟨GateOp.or, [11, 6]⟩,
        ⟨GateOp.not, [5]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59140

theorem PEqualNP.Outside.L_meta_59140 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375614 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59140.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59140.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
