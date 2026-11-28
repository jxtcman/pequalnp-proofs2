import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57984
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.or, [7, 10]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.or, [13, 5]⟩,
        ⟨GateOp.or, [3, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [16, 12]⟩,
        ⟨GateOp.or, [17, 11]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57984

theorem PEqualNP.Outside.L_meta_57984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181692 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57984.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57984.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
