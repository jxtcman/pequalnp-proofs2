import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59170
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.and, [7, 5]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [5, 14]⟩,
        ⟨GateOp.and, [1, 14]⟩,
        ⟨GateOp.or, [16, 10]⟩,
        ⟨GateOp.or, [16, 11]⟩,
        ⟨GateOp.or, [7, 12]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.or, [20, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59170

theorem PEqualNP.Outside.L_meta_59170 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584106 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59170.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59170.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
