import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57441
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [7, 12]⟩,
        ⟨GateOp.or, [2, 14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.and, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57441

theorem PEqualNP.Outside.L_meta_57441 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311215 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57441.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57441.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
