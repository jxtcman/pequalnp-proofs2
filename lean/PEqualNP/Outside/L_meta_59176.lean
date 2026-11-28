import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59176
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.and, [14, 10]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [12, 8]⟩,
        ⟨GateOp.or, [16, 8]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_59176

theorem PEqualNP.Outside.L_meta_59176 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649658 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59176.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59176.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
