import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57873
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.or, [10, 5]⟩,
        ⟨GateOp.and, [8, 12]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [14, 8]⟩,
        ⟨GateOp.or, [15, 10]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [17, 13]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57873

theorem PEqualNP.Outside.L_meta_57873 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149688 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57873.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57873.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
