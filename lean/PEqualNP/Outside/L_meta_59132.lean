import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59132
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.or, [14, 16]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59132

theorem PEqualNP.Outside.L_meta_59132 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297020 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59132.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59132.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
