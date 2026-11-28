import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57913
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [4, 11]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [11, 14]⟩,
        ⟨GateOp.or, [6, 16]⟩,
        ⟨GateOp.or, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57913

theorem PEqualNP.Outside.L_meta_57913 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165179 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57913.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57913.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
