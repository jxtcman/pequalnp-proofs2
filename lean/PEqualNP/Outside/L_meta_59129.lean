import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59129
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [14, 18]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59129

theorem PEqualNP.Outside.L_meta_59129 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182334 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59129.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59129.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
