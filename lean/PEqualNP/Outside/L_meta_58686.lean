import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58686
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.and, [9, 5]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.or, [10, 8]⟩,
        ⟨GateOp.and, [7, 13]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.and, [16, 17]⟩,
        ⟨GateOp.or, [13, 14]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58686

theorem PEqualNP.Outside.L_meta_58686 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583982 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58686.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58686.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
