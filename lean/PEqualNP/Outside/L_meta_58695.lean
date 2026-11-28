import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58695
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.and, [9, 4]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [8, 14]⟩,
        ⟨GateOp.and, [10, 3]⟩,
        ⟨GateOp.or, [16, 12]⟩,
        ⟨GateOp.or, [15, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58695

theorem PEqualNP.Outside.L_meta_58695 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584631 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58695.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58695.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
