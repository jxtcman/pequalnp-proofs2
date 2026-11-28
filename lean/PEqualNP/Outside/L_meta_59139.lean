import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59139
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.and, [7, 9]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.and, [5, 9]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.or, [5, 11]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.and, [15, 14]⟩,
        ⟨GateOp.or, [16, 5]⟩,
        ⟨GateOp.or, [12, 18]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59139

theorem PEqualNP.Outside.L_meta_59139 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374834 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59139.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59139.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
