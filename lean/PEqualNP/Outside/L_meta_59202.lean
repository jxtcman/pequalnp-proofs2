import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59202
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.or, [13, 7]⟩,
        ⟨GateOp.and, [8, 14]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.or, [6, 13]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [15, 18]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.not, [3]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59202

theorem PEqualNP.Outside.L_meta_59202 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699321 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59202.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59202.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
