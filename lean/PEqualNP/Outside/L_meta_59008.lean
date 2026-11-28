import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59008
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [1, 13]⟩,
        ⟨GateOp.and, [2, 14]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.and, [14, 6]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [16, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59008

theorem PEqualNP.Outside.L_meta_59008 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585278 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59008.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59008.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
