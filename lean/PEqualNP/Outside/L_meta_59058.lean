import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59058
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.and, [1, 10]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [8, 16]⟩,
        ⟨GateOp.and, [15, 17]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.or, [18, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59058

theorem PEqualNP.Outside.L_meta_59058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860335 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59058.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59058.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
