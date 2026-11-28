import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59136
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 1]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [14, 14]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.and, [15, 17]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59136

theorem PEqualNP.Outside.L_meta_59136 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343993 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59136.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59136.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
