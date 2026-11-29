import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58184
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.or, [3, 12]⟩,
        ⟨GateOp.or, [2, 12]⟩,
        ⟨GateOp.and, [12, 11]⟩,
        ⟨GateOp.or, [15, 10]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [17, 14]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58184

theorem PEqualNP.Outside.L_meta_58184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507707 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58184.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58184.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
