import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59345
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [13, 12]⟩,
        ⟨GateOp.or, [16, 11]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.and, [19, 20]⟩,
        ⟨GateOp.or, [21, 14]⟩,
        ⟨GateOp.and, [20, 19]⟩ ],
    output := 22 }

end PEqualNP.Outside.L_meta_59345

theorem PEqualNP.Outside.L_meta_59345 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683710 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59345.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59345.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
