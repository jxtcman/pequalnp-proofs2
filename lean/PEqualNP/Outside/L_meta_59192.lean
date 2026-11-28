import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59192
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [8, 6]⟩,
        ⟨GateOp.and, [2, 0]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [6, 6]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.and, [14, 7]⟩,
        ⟨GateOp.and, [3, 15]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [17, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59192

theorem PEqualNP.Outside.L_meta_59192 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682558 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59192.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59192.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
