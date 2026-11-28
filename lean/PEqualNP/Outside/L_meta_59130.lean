import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59130
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.and, [10, 1]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [14, 2]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.or, [15, 11]⟩,
        ⟨GateOp.and, [17, 2]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [15, 0]⟩,
        ⟨GateOp.or, [17, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59130

theorem PEqualNP.Outside.L_meta_59130 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215092 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59130.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59130.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
