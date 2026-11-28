import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59168
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [13, 11]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [10, 14]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [6, 12]⟩,
        ⟨GateOp.or, [18, 19]⟩,
        ⟨GateOp.and, [17, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59168

theorem PEqualNP.Outside.L_meta_59168 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583990 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59168.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59168.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
