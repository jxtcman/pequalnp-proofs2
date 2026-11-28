import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57914
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [8, 12]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [15, 13]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [16, 14]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57914

theorem PEqualNP.Outside.L_meta_57914 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165420 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57914.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57914.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
