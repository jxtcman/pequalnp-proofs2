import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57436
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.or, [7, 10]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57436

theorem PEqualNP.Outside.L_meta_57436 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4310945 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57436.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57436.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
