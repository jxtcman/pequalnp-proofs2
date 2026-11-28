import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59079
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [1, 13]⟩,
        ⟨GateOp.or, [17, 10]⟩,
        ⟨GateOp.and, [18, 16]⟩,
        ⟨GateOp.not, [16]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59079

theorem PEqualNP.Outside.L_meta_59079 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277008062 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59079.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59079.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
