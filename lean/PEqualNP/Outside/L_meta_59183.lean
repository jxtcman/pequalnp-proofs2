import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59183
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.and, [7, 5]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [14, 1]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.or, [17, 17]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [19, 17]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59183

theorem PEqualNP.Outside.L_meta_59183 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666022 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59183.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59183.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
