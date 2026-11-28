import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57871
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [7, 0]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.and, [1, 11]⟩,
        ⟨GateOp.or, [14, 8]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [16, 13]⟩,
        ⟨GateOp.and, [2, 9]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57871

theorem PEqualNP.Outside.L_meta_57871 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149564 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57871.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57871.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
