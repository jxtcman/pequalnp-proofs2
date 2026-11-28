import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59221
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.and, [1, 11]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.or, [16, 19]⟩,
        ⟨GateOp.not, [20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59221

theorem PEqualNP.Outside.L_meta_59221 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877116 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59221.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59221.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
