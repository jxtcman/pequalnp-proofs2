import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59165
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [8, 3]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [4, 12]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [17, 0]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.and, [18, 19]⟩,
        ⟨GateOp.or, [2, 3]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59165

theorem PEqualNP.Outside.L_meta_59165 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551482 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59165.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59165.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
