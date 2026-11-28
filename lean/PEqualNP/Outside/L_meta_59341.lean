import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59341
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.and, [14, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [18, 0]⟩,
        ⟨GateOp.or, [0, 13]⟩,
        ⟨GateOp.and, [15, 19]⟩,
        ⟨GateOp.or, [2, 2]⟩,
        ⟨GateOp.not, [22]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59341

theorem PEqualNP.Outside.L_meta_59341 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682302 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59341.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59341.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
