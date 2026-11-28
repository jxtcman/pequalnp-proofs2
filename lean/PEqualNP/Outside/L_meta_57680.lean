import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57680
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [1, 10]⟩,
        ⟨GateOp.or, [9, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.or, [2, 15]⟩,
        ⟨GateOp.and, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57680

theorem PEqualNP.Outside.L_meta_57680 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715571 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57680.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57680.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
