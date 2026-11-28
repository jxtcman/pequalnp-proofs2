import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58705
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.and, [9, 11]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.or, [13, 6]⟩,
        ⟨GateOp.and, [5, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [16, 15]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58705

theorem PEqualNP.Outside.L_meta_58705 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649505 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58705.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58705.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
