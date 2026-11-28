import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57852
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.or, [13, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [16, 15]⟩,
        ⟨GateOp.and, [8, 3]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57852

theorem PEqualNP.Outside.L_meta_57852 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147505 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57852.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57852.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
