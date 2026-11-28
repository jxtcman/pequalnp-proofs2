import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59148
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [1, 7]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [4, 10]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [5, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [14, 17]⟩,
        ⟨GateOp.or, [15, 6]⟩,
        ⟨GateOp.or, [19, 13]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59148

theorem PEqualNP.Outside.L_meta_59148 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376757 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59148.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59148.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
