import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57829
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.and, [8, 15]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57829

theorem PEqualNP.Outside.L_meta_57829 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114990 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57829.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57829.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
