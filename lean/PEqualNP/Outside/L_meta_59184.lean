import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59184
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.and, [12, 7]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59184

theorem PEqualNP.Outside.L_meta_59184 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666031 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59184.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59184.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
