import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59220
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [5, 5]⟩,
        ⟨GateOp.or, [4, 10]⟩,
        ⟨GateOp.or, [9, 4]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [13, 8]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.and, [16, 17]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [19, 15]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59220

theorem PEqualNP.Outside.L_meta_59220 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877110 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59220.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59220.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
