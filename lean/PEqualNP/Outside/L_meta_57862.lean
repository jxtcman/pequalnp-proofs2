import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57862
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57862

theorem PEqualNP.Outside.L_meta_57862 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147762 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57862.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57862.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
