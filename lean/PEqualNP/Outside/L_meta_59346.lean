import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59346
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [14, 7]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [17, 16]⟩,
        ⟨GateOp.or, [16, 15]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.or, [20, 17]⟩,
        ⟨GateOp.or, [5, 14]⟩ ],
    output := 22 }

end PEqualNP.Outside.L_meta_59346

theorem PEqualNP.Outside.L_meta_59346 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699190 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59346.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59346.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
