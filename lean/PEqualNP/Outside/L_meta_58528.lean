import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58528
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.and, [9, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.or, [16, 11]⟩,
        ⟨GateOp.or, [14, 3]⟩,
        ⟨GateOp.and, [17, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58528

theorem PEqualNP.Outside.L_meta_58528 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182712 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58528.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58528.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
