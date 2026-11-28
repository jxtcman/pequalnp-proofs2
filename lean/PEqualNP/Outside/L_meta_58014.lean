import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58014
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [12, 3]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.or, [17, 9]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58014

theorem PEqualNP.Outside.L_meta_58014 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198204 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58014.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58014.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
