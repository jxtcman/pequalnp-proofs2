import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59340
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.and, [12, 8]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.or, [2, 14]⟩,
        ⟨GateOp.or, [16, 15]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [16, 15]⟩,
        ⟨GateOp.or, [21, 18]⟩,
        ⟨GateOp.not, [15]⟩ ],
    output := 22 }

end PEqualNP.Outside.L_meta_59340

theorem PEqualNP.Outside.L_meta_59340 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666550 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59340.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59340.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
