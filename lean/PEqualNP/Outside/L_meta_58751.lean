import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58751
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.or, [13, 9]⟩,
        ⟨GateOp.and, [5, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [5, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58751

theorem PEqualNP.Outside.L_meta_58751 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876585 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58751.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58751.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
