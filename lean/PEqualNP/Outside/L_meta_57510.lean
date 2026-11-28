import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57510
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.and, [9, 1]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57510

theorem PEqualNP.Outside.L_meta_57510 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376371 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57510.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57510.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
