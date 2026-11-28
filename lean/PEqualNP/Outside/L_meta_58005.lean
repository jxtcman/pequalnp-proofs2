import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58005
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [10, 13]⟩,
        ⟨GateOp.and, [2, 1]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_meta_58005

theorem PEqualNP.Outside.L_meta_58005 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197174 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58005.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58005.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
