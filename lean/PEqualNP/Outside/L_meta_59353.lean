import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59353
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.and, [6, 13]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [15, 1]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.and, [9, 16]⟩,
        ⟨GateOp.or, [17, 10]⟩,
        ⟨GateOp.and, [18, 12]⟩,
        ⟨GateOp.or, [0, 16]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [20, 22]⟩ ],
    output := 24 }

end PEqualNP.Outside.L_meta_59353

theorem PEqualNP.Outside.L_meta_59353 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551342 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59353.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59353.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
