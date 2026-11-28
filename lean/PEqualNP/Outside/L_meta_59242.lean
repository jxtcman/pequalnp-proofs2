import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59242
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 16]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.or, [10, 4]⟩,
        ⟨GateOp.or, [5, 1]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59242

theorem PEqualNP.Outside.L_meta_59242 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104823 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59242.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59242.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
