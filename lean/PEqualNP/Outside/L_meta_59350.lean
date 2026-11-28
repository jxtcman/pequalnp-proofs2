import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59350
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [12, 4]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [19, 13]⟩,
        ⟨GateOp.and, [19, 14]⟩,
        ⟨GateOp.and, [21, 16]⟩,
        ⟨GateOp.or, [10, 15]⟩ ],
    output := 22 }

end PEqualNP.Outside.L_meta_59350

theorem PEqualNP.Outside.L_meta_59350 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59350.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59350.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
