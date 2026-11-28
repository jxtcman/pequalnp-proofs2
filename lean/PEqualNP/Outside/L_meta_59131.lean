import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59131
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [4, 4]⟩,
        ⟨GateOp.or, [2, 2]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [7, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [13, 13]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.and, [14, 6]⟩,
        ⟨GateOp.or, [19, 18]⟩,
        ⟨GateOp.not, [4]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59131

theorem PEqualNP.Outside.L_meta_59131 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297012 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59131.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59131.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
