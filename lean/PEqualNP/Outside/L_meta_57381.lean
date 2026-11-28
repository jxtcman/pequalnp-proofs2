import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57381
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.and, [12, 11]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57381

theorem PEqualNP.Outside.L_meta_57381 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198973 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57381.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57381.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
