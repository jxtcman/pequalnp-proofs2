import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59179
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.or, [11, 17]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.and, [19, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59179

theorem PEqualNP.Outside.L_meta_59179 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59179.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59179.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
