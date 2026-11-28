import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57841
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 9]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.or, [7, 12]⟩,
        ⟨GateOp.and, [8, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [11, 15]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57841

theorem PEqualNP.Outside.L_meta_57841 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116658 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57841.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57841.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
