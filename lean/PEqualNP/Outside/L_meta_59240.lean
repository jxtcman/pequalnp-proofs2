import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59240
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [12, 7]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [2, 2]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.or, [18, 17]⟩,
        ⟨GateOp.and, [19, 15]⟩,
        ⟨GateOp.and, [6, 13]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59240

theorem PEqualNP.Outside.L_meta_59240 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072574 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59240.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59240.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
