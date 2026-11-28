import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59235
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 5]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.and, [10, 4]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.and, [10, 0]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [16, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59235

theorem PEqualNP.Outside.L_meta_59235 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071166 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59235.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59235.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
