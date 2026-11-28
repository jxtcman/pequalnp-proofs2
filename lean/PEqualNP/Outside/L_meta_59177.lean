import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59177
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.or, [14, 16]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.and, [17, 19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59177

theorem PEqualNP.Outside.L_meta_59177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649662 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59177.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59177.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
