import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59128
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 5]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.or, [4, 11]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 16]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.or, [10, 17]⟩,
        ⟨GateOp.and, [12, 18]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59128

theorem PEqualNP.Outside.L_meta_59128 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182206 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59128.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59128.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
