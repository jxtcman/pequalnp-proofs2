import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57992
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [14, 10]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.or, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57992

theorem PEqualNP.Outside.L_meta_57992 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181950 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57992.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57992.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
