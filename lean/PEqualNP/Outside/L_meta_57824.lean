import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57824
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.or, [5, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.or, [12, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57824

theorem PEqualNP.Outside.L_meta_57824 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114860 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57824.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57824.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
