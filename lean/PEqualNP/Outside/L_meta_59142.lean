import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59142
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [7, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.and, [11, 5]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [4, 16]⟩,
        ⟨GateOp.or, [17, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [12, 18]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59142

theorem PEqualNP.Outside.L_meta_59142 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375860 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59142.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59142.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
