import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59138
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [3, 3]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.or, [1, 14]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.or, [13, 18]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59138

theorem PEqualNP.Outside.L_meta_59138 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374590 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59138.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59138.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
