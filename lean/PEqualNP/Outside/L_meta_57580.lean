import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57580
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [0, 0]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57580

theorem PEqualNP.Outside.L_meta_57580 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (14896571 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57580.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57580.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
