import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58777
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [1, 7]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [5, 10]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [4, 12]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.and, [9, 2]⟩,
        ⟨GateOp.or, [15, 5]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [13, 17]⟩,
        ⟨GateOp.or, [14, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58777

theorem PEqualNP.Outside.L_meta_58777 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910778 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58777.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58777.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
