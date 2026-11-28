import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57993
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.and, [8, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57993

theorem PEqualNP.Outside.L_meta_57993 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182064 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57993.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57993.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
