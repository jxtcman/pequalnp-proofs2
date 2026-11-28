import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58956
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [1, 15]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [16, 17]⟩,
        ⟨GateOp.or, [10, 18]⟩,
        ⟨GateOp.not, [6]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58956

theorem PEqualNP.Outside.L_meta_58956 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375866 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58956.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58956.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
