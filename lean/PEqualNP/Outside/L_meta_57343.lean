import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57343
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.and, [9, 2]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [6, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57343

theorem PEqualNP.Outside.L_meta_57343 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197164 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57343.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57343.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
