import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57807
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.and, [11, 1]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.and, [7, 0]⟩,
        ⟨GateOp.or, [3, 13]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [10, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57807

theorem PEqualNP.Outside.L_meta_57807 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (117425 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57807.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57807.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
