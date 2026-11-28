import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59137
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [10, 16]⟩,
        ⟨GateOp.or, [14, 17]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [16, 6]⟩,
        ⟨GateOp.and, [11, 13]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_59137

theorem PEqualNP.Outside.L_meta_59137 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344497 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59137.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59137.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
