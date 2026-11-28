import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57989
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or, [10, 4]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.or, [17, 8]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57989

theorem PEqualNP.Outside.L_meta_57989 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181943 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57989.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57989.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
