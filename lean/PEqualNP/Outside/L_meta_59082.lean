import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59082
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [1, 16]⟩,
        ⟨GateOp.or, [4, 10]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.or, [15, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59082

theorem PEqualNP.Outside.L_meta_59082 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072573 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59082.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59082.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
