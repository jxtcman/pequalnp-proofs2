import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57393
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [0, 9]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.and, [12, 13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [11, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57393

theorem PEqualNP.Outside.L_meta_57393 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214974 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57393.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57393.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
