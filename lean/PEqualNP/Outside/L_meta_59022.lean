import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59022
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [15, 14]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [11, 1]⟩,
        ⟨GateOp.or, [19, 17]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59022

theorem PEqualNP.Outside.L_meta_59022 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650174 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59022.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59022.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
