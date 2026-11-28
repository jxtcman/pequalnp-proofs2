import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59166
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [5, 9]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.and, [4, 14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.or, [1, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [10, 18]⟩,
        ⟨GateOp.or, [13, 19]⟩,
        ⟨GateOp.or, [12, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59166

theorem PEqualNP.Outside.L_meta_59166 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583854 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59166.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59166.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
