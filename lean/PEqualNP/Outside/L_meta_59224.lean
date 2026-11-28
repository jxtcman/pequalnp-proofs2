import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59224
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [14, 0]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.and, [16, 15]⟩,
        ⟨GateOp.or, [18, 16]⟩,
        ⟨GateOp.or, [18, 17]⟩,
        ⟨GateOp.and, [9, 18]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59224

theorem PEqualNP.Outside.L_meta_59224 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893619 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59224.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59224.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
