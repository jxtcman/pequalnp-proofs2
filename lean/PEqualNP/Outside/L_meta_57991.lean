import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57991
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [2, 12]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.or, [6, 13]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57991

theorem PEqualNP.Outside.L_meta_57991 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181947 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57991.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57991.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
