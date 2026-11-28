import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59219
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [4, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [12, 6]⟩,
        ⟨GateOp.and, [15, 10]⟩,
        ⟨GateOp.and, [13, 12]⟩,
        ⟨GateOp.or, [18, 19]⟩,
        ⟨GateOp.and, [18, 17]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59219

theorem PEqualNP.Outside.L_meta_59219 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59219.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59219.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
