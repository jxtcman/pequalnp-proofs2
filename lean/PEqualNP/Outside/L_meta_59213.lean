import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59213
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [12, 6]⟩,
        ⟨GateOp.or, [0, 16]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.and, [13, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59213

theorem PEqualNP.Outside.L_meta_59213 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716094 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59213.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59213.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
