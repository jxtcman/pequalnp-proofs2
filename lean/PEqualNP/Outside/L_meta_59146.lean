import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59146
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.and, [13, 9]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.and, [2, 15]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [17, 15]⟩,
        ⟨GateOp.and, [3, 1]⟩,
        ⟨GateOp.and, [18, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59146

theorem PEqualNP.Outside.L_meta_59146 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376630 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59146.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59146.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
