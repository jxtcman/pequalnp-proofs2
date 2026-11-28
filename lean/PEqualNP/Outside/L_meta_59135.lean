import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59135
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.and, [9, 1]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [12, 8]⟩,
        ⟨GateOp.or, [7, 13]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.and, [15, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59135

theorem PEqualNP.Outside.L_meta_59135 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311209 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59135.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59135.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
