import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59232
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.and, [10, 2]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [1, 7]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [17, 2]⟩,
        ⟨GateOp.and, [7, 9]⟩,
        ⟨GateOp.and, [19, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59232

theorem PEqualNP.Outside.L_meta_59232 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007931 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59232.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59232.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
