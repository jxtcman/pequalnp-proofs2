import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59182
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.or, [14, 14]⟩,
        ⟨GateOp.and, [0, 13]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 18]⟩,
        ⟨GateOp.and, [1, 17]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59182

theorem PEqualNP.Outside.L_meta_59182 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650170 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59182.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59182.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
