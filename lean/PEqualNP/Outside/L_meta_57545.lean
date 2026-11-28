import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57545
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.and, [7, 0]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.and, [14, 1]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57545

theorem PEqualNP.Outside.L_meta_57545 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442813 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57545.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57545.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
