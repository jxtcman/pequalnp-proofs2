import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58284
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.and, [10, 4]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 6]⟩,
        ⟨GateOp.or, [17, 13]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58284

theorem PEqualNP.Outside.L_meta_58284 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699327 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58284.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58284.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
