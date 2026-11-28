import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57546
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [7, 1]⟩ ],
    output := 15 }

end PEqualNP.Outside.L_meta_57546

theorem PEqualNP.Outside.L_meta_57546 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442941 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57546.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57546.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
