import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57565
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [9, 15]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57565

theorem PEqualNP.Outside.L_meta_57565 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507711 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57565.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57565.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
