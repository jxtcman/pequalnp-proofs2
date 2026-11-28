import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59181
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [7, 14]⟩,
        ⟨GateOp.or, [12, 2]⟩,
        ⟨GateOp.or, [16, 5]⟩,
        ⟨GateOp.or, [17, 9]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [18, 15]⟩,
        ⟨GateOp.or, [4, 17]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59181

theorem PEqualNP.Outside.L_meta_59181 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650166 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59181.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59181.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
