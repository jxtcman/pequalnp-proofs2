import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58007
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.and, [13, 3]⟩,
        ⟨GateOp.and, [9, 14]⟩,
        ⟨GateOp.or, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58007

theorem PEqualNP.Outside.L_meta_58007 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197302 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58007.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58007.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
