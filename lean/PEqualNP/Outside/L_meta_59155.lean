import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59155
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [11, 2]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.and, [13, 0]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [15, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59155

theorem PEqualNP.Outside.L_meta_59155 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491313 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59155.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59155.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
