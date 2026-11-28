import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59153
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.or, [12, 3]⟩,
        ⟨GateOp.and, [15, 3]⟩,
        ⟨GateOp.or, [17, 10]⟩,
        ⟨GateOp.or, [6, 17]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.and, [16, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59153

theorem PEqualNP.Outside.L_meta_59153 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442166 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59153.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59153.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
