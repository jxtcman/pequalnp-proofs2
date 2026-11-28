import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59145
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [4, 14]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [13, 8]⟩,
        ⟨GateOp.and, [15, 9]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [6, 16]⟩,
        ⟨GateOp.or, [17, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59145

theorem PEqualNP.Outside.L_meta_59145 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376510 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59145.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59145.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
