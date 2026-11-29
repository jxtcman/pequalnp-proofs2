import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57497
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [13, 11]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57497

theorem PEqualNP.Outside.L_meta_57497 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375333 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57497.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57497.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
