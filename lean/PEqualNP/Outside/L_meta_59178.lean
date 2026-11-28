import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59178
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [10, 0]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [8, 6]⟩,
        ⟨GateOp.or, [14, 17]⟩,
        ⟨GateOp.and, [16, 19]⟩,
        ⟨GateOp.or, [18, 4]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59178

theorem PEqualNP.Outside.L_meta_59178 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649902 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59178.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59178.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
