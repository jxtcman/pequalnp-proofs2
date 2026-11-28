import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59348
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [13, 6]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [17, 11]⟩,
        ⟨GateOp.or, [18, 9]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.or, [14, 20]⟩,
        ⟨GateOp.or, [13, 6]⟩,
        ⟨GateOp.or, [15, 21]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59348

theorem PEqualNP.Outside.L_meta_59348 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699708 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59348.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59348.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
