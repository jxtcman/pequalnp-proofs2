import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57457
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [13, 9]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.or, [16, 10]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57457

theorem PEqualNP.Outside.L_meta_57457 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312636 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57457.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57457.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
