import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59154
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.and, [12, 11]⟩,
        ⟨GateOp.or, [12, 3]⟩,
        ⟨GateOp.or, [2, 13]⟩,
        ⟨GateOp.and, [15, 9]⟩,
        ⟨GateOp.or, [9, 15]⟩,
        ⟨GateOp.and, [15, 3]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [19, 16]⟩,
        ⟨GateOp.not, [20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59154

theorem PEqualNP.Outside.L_meta_59154 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442172 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59154.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59154.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
