import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59243
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [4, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [16, 15]⟩,
        ⟨GateOp.or, [14, 9]⟩,
        ⟨GateOp.or, [3, 18]⟩,
        ⟨GateOp.or, [17, 11]⟩,
        ⟨GateOp.and, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59243

theorem PEqualNP.Outside.L_meta_59243 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104826 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59243.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59243.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
