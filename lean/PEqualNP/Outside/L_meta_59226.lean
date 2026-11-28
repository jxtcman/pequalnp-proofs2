import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59226
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [9, 2]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [4, 13]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [4, 15]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.and, [18, 10]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.or, [20, 7]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59226

theorem PEqualNP.Outside.L_meta_59226 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (276990909 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59226.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59226.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
