import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59237
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [5, 6]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [12, 0]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [15, 12]⟩,
        ⟨GateOp.and, [16, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [16, 12]⟩,
        ⟨GateOp.or, [18, 17]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59237

theorem PEqualNP.Outside.L_meta_59237 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071678 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59237.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59237.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
