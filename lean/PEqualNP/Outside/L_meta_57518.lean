import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57518
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.or, [12, 5]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_meta_57518

theorem PEqualNP.Outside.L_meta_57518 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6377405 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57518.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57518.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
