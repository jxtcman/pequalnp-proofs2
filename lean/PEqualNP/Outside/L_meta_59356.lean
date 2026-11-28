import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59356
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [8, 1]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.or, [17, 17]⟩,
        ⟨GateOp.and, [12, 15]⟩,
        ⟨GateOp.or, [18, 5]⟩,
        ⟨GateOp.not, [20]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.or, [21, 19]⟩,
        ⟨GateOp.or, [20, 7]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59356

theorem PEqualNP.Outside.L_meta_59356 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551854 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59356.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59356.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
