import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59203
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [2, 0]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [11, 5]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.and, [12, 9]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.and, [17, 13]⟩,
        ⟨GateOp.and, [18, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59203

theorem PEqualNP.Outside.L_meta_59203 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699323 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59203.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59203.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
