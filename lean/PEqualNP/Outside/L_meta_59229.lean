import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59229
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [14, 1]⟩,
        ⟨GateOp.and, [12, 1]⟩,
        ⟨GateOp.or, [11, 17]⟩,
        ⟨GateOp.or, [9, 15]⟩,
        ⟨GateOp.or, [19, 18]⟩,
        ⟨GateOp.not, [20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59229

theorem PEqualNP.Outside.L_meta_59229 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007033 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59229.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59229.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
