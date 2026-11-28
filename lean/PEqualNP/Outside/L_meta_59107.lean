import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59107
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.or, [9, 4]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [12, 8]⟩,
        ⟨GateOp.and, [4, 13]⟩,
        ⟨GateOp.and, [10, 10]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [7, 10]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [18, 4]⟩,
        ⟨GateOp.or, [19, 17]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59107

theorem PEqualNP.Outside.L_meta_59107 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165172 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59107.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59107.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
