import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59149
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [4, 7]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 11]⟩,
        ⟨GateOp.and, [7, 14]⟩,
        ⟨GateOp.and, [18, 17]⟩,
        ⟨GateOp.or, [3, 11]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59149

theorem PEqualNP.Outside.L_meta_59149 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408372 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59149.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59149.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
