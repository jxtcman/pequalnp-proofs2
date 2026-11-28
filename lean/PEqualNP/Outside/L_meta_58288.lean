import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58288
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [15, 8]⟩,
        ⟨GateOp.and, [14, 1]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58288

theorem PEqualNP.Outside.L_meta_58288 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699449 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58288.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58288.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
