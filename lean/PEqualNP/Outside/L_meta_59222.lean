import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59222
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.and, [11, 8]⟩,
        ⟨GateOp.or, [11, 4]⟩,
        ⟨GateOp.and, [8, 13]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.or, [6, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [11, 18]⟩,
        ⟨GateOp.and, [19, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59222

theorem PEqualNP.Outside.L_meta_59222 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877230 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59222.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59222.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
