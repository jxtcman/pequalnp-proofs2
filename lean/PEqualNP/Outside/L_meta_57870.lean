import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57870
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.or, [7, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.or, [0, 16]⟩,
        ⟨GateOp.and, [12, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57870

theorem PEqualNP.Outside.L_meta_57870 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149556 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57870.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57870.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
