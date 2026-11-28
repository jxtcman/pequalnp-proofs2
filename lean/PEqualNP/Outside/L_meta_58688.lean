import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58688
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.and, [12, 9]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 9]⟩,
        ⟨GateOp.or, [16, 1]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.or, [9, 9]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58688

theorem PEqualNP.Outside.L_meta_58688 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583986 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58688.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58688.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
