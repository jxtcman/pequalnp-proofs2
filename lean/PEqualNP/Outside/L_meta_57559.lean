import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57559
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.and, [7, 9]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [14, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57559

theorem PEqualNP.Outside.L_meta_57559 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491575 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57559.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57559.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
