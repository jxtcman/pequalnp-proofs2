import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58555
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.and, [11, 11]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [0, 0]⟩,
        ⟨GateOp.or, [8, 14]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.or, [14, 17]⟩,
        ⟨GateOp.and, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58555

theorem PEqualNP.Outside.L_meta_58555 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214971 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58555.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58555.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
