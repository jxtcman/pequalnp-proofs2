import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57782
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.or, [17, 9]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57782

theorem PEqualNP.Outside.L_meta_57782 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17048 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57782.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57782.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
