import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59233
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [6, 1]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [10, 7]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [9, 11]⟩,
        ⟨GateOp.and, [13, 10]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [4, 18]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59233

theorem PEqualNP.Outside.L_meta_59233 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59233.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59233.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
