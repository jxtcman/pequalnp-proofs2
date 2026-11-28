import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57362
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [8, 3]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.or, [9, 4]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57362

theorem PEqualNP.Outside.L_meta_57362 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198199 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57362.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57362.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
