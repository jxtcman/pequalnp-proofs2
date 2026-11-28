import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58701
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.and, [7, 12]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.or, [15, 5]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [13, 2]⟩,
        ⟨GateOp.or, [17, 13]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58701

theorem PEqualNP.Outside.L_meta_58701 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585276 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58701.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58701.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
