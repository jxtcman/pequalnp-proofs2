import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59343
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.or, [15, 4]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [15, 19]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59343

theorem PEqualNP.Outside.L_meta_59343 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682942 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59343.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59343.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
