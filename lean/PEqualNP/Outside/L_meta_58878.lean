import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58878
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.and, [4, 11]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.or, [9, 1]⟩,
        ⟨GateOp.and, [12, 15]⟩,
        ⟨GateOp.or, [8, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.or, [18, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58878

theorem PEqualNP.Outside.L_meta_58878 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180792 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58878.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58878.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
