import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58002
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [9, 11]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 13]⟩,
        ⟨GateOp.and, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58002

theorem PEqualNP.Outside.L_meta_58002 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182716 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58002.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58002.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
