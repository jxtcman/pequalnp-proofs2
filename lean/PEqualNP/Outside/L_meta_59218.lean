import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59218
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [8, 8]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [7, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.and, [8, 16]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59218

theorem PEqualNP.Outside.L_meta_59218 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860855 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59218.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59218.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
