import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59357
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.or, [12, 8]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.and, [16, 3]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [20, 15]⟩,
        ⟨GateOp.and, [22, 14]⟩,
        ⟨GateOp.or, [13, 10]⟩ ],
    output := 23 }

end PEqualNP.Outside.L_meta_59357

theorem PEqualNP.Outside.L_meta_59357 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551870 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59357.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59357.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
