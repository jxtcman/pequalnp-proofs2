import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59344
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [10, 4]⟩,
        ⟨GateOp.and, [5, 12]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [18, 17]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.not, [20]⟩,
        ⟨GateOp.and, [19, 22]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59344

theorem PEqualNP.Outside.L_meta_59344 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683706 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59344.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59344.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
