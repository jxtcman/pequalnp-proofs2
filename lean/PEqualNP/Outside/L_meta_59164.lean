import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59164
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.and, [14, 8]⟩,
        ⟨GateOp.or, [14, 8]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [15, 4]⟩,
        ⟨GateOp.or, [19, 15]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59164

theorem PEqualNP.Outside.L_meta_59164 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551228 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59164.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59164.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
