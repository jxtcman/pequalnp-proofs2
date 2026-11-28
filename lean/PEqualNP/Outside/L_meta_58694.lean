import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58694
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [17, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58694

theorem PEqualNP.Outside.L_meta_58694 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584627 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58694.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58694.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
