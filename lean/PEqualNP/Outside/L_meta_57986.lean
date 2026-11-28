import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57986
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.and, [12, 10]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57986

theorem PEqualNP.Outside.L_meta_57986 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181806 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57986.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57986.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
