import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59351
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 0]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [11, 4]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.and, [9, 5]⟩,
        ⟨GateOp.or, [14, 5]⟩,
        ⟨GateOp.or, [16, 6]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [17, 12]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [20, 21]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59351

theorem PEqualNP.Outside.L_meta_59351 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071162 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59351.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59351.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
