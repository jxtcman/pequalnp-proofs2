import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57908
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [13, 7]⟩,
        ⟨GateOp.or, [2, 11]⟩,
        ⟨GateOp.and, [10, 15]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57908

theorem PEqualNP.Outside.L_meta_57908 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165161 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57908.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57908.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
