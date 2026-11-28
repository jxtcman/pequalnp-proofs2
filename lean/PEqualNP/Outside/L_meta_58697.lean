import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58697
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [3, 9]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.or, [0, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [16, 17]⟩,
        ⟨GateOp.or, [7, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58697

theorem PEqualNP.Outside.L_meta_58697 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585020 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58697.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58697.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
