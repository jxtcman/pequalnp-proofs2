import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57916
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [13, 0]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.or, [12, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57916

theorem PEqualNP.Outside.L_meta_57916 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165429 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57916.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57916.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
