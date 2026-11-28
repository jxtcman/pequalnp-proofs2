import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59204
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [9, 1]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [18, 15]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.and, [16, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59204

theorem PEqualNP.Outside.L_meta_59204 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699326 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59204.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59204.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
