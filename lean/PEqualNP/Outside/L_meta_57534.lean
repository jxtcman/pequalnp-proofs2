import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57534
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57534

theorem PEqualNP.Outside.L_meta_57534 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409532 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57534.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57534.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
