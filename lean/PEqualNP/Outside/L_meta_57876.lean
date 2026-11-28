import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57876
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57876

theorem PEqualNP.Outside.L_meta_57876 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149820 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57876.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57876.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
