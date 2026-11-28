import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57817
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [3, 3]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.or, [11, 16]⟩,
        ⟨GateOp.not, [17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57817

theorem PEqualNP.Outside.L_meta_57817 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114615 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57817.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57817.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
