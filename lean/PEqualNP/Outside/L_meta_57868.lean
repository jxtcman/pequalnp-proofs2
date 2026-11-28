import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57868
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.and, [15, 10]⟩,
        ⟨GateOp.or, [16, 15]⟩,
        ⟨GateOp.or, [11, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57868

theorem PEqualNP.Outside.L_meta_57868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149427 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57868.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57868.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
