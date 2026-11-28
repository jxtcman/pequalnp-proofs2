import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59231
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.and, [5, 3]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [18, 17]⟩,
        ⟨GateOp.or, [20, 12]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59231

theorem PEqualNP.Outside.L_meta_59231 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007930 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59231.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59231.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
