import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57550
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [13, 3]⟩,
        ⟨GateOp.and, [15, 0]⟩,
        ⟨GateOp.and, [15, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57550

theorem PEqualNP.Outside.L_meta_57550 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474935 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57550.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57550.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
