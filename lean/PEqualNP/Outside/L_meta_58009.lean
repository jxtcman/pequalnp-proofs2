import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58009
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [12, 4]⟩,
        ⟨GateOp.or, [13, 8]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [17, 10]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58009

theorem PEqualNP.Outside.L_meta_58009 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197429 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58009.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58009.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
