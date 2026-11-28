import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59186
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [4, 0]⟩,
        ⟨GateOp.or, [4, 4]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.or, [7, 16]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [13, 19]⟩,
        ⟨GateOp.or, [15, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59186

theorem PEqualNP.Outside.L_meta_59186 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666541 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59186.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59186.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
