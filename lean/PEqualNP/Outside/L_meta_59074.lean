import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59074
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.or, [15, 4]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [12, 17]⟩,
        ⟨GateOp.and, [10, 18]⟩,
        ⟨GateOp.or, [19, 4]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59074

theorem PEqualNP.Outside.L_meta_59074 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274909882 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59074.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59074.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
