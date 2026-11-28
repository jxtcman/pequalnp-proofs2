import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59133
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [3, 11]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [8, 16]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [13, 17]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59133

theorem PEqualNP.Outside.L_meta_59133 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313400 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59133.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59133.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
