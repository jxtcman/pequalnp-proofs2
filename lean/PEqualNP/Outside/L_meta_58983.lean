import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58983
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.and, [4, 0]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [3, 11]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.and, [12, 11]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.and, [18, 3]⟩,
        ⟨GateOp.and, [18, 16]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_58983

theorem PEqualNP.Outside.L_meta_58983 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507706 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58983.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58983.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
