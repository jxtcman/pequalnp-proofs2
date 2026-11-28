import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58017
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [13, 8]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [12, 10]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58017

theorem PEqualNP.Outside.L_meta_58017 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198449 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58017.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58017.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
