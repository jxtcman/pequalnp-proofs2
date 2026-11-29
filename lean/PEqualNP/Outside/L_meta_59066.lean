import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59066
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 0]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.and, [13, 12]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [10, 10]⟩,
        ⟨GateOp.or, [16, 4]⟩,
        ⟨GateOp.and, [18, 4]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59066

theorem PEqualNP.Outside.L_meta_59066 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876858 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59066.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59066.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
