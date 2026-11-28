import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57631
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57631

theorem PEqualNP.Outside.L_meta_57631 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584883 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57631.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57631.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
