import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58790
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [14, 16]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.not, [3]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58790

theorem PEqualNP.Outside.L_meta_58790 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277008189 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58790.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58790.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
