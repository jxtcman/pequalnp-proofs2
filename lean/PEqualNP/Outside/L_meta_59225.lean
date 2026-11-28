import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59225
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.and, [14, 16]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.or, [2, 12]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59225

theorem PEqualNP.Outside.L_meta_59225 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910398 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59225.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59225.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
