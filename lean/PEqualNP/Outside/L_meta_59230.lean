import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59230
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 3]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [8, 6]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.and, [12, 8]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [14, 1]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [17, 13]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.and, [19, 16]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59230

theorem PEqualNP.Outside.L_meta_59230 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277007290 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59230.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59230.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
