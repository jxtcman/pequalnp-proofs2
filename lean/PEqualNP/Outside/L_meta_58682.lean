import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58682
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.and, [13, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.and, [15, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58682

theorem PEqualNP.Outside.L_meta_58682 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270552895 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58682.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58682.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
