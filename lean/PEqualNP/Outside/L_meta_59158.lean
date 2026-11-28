import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59158
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.and, [4, 1]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.or, [5, 11]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [11, 6]⟩,
        ⟨GateOp.or, [13, 17]⟩,
        ⟨GateOp.or, [18, 12]⟩,
        ⟨GateOp.and, [19, 16]⟩,
        ⟨GateOp.or, [7, 17]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59158

theorem PEqualNP.Outside.L_meta_59158 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507704 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59158.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59158.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
