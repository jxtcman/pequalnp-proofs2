import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57815
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [7, 0]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [16, 12]⟩,
        ⟨GateOp.or, [17, 11]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57815

theorem PEqualNP.Outside.L_meta_57815 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114593 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57815.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57815.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
