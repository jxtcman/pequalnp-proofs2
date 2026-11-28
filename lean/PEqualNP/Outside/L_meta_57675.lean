import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57675
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [12, 2]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57675

theorem PEqualNP.Outside.L_meta_57675 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699959 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57675.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57675.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
