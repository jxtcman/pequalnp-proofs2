import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58844
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.and, [11, 7]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [1, 10]⟩,
        ⟨GateOp.or, [15, 13]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [17, 12]⟩,
        ⟨GateOp.and, [13, 11]⟩,
        ⟨GateOp.or, [17, 7]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58844

theorem PEqualNP.Outside.L_meta_58844 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116788 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58844.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58844.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
