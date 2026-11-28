import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59157
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.or, [10, 1]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.and, [5, 6]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [16, 15]⟩,
        ⟨GateOp.or, [17, 13]⟩,
        ⟨GateOp.and, [16, 3]⟩,
        ⟨GateOp.or, [18, 4]⟩,
        ⟨GateOp.and, [20, 12]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59157

theorem PEqualNP.Outside.L_meta_59157 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491324 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59157.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59157.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
