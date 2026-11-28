import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57827
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.or, [4, 16]⟩,
        ⟨GateOp.and, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57827

theorem PEqualNP.Outside.L_meta_57827 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114873 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57827.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57827.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
