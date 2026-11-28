import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57915
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [5, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.and, [0, 0]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [10, 10]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57915

theorem PEqualNP.Outside.L_meta_57915 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165428 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57915.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57915.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
