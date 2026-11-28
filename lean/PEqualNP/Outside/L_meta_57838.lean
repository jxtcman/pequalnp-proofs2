import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57838
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57838

theorem PEqualNP.Outside.L_meta_57838 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115506 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57838.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57838.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
