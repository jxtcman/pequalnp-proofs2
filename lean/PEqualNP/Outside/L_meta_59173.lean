import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59173
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [5, 6]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [2, 12]⟩,
        ⟨GateOp.and, [16, 15]⟩,
        ⟨GateOp.and, [17, 6]⟩,
        ⟨GateOp.or, [17, 13]⟩,
        ⟨GateOp.or, [19, 11]⟩,
        ⟨GateOp.not, [8]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59173

theorem PEqualNP.Outside.L_meta_59173 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649406 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59173.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59173.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
