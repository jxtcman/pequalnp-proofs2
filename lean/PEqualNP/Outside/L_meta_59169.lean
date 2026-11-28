import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59169
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.and, [17, 16]⟩,
        ⟨GateOp.or, [13, 1]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.and, [15, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59169

theorem PEqualNP.Outside.L_meta_59169 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584102 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59169.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59169.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
