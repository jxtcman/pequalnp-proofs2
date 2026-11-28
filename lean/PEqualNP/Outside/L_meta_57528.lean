import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57528
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [10, 14]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.or, [12, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57528

theorem PEqualNP.Outside.L_meta_57528 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409278 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57528.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57528.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
