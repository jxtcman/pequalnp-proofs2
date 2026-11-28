import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59347
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [8, 8]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [3, 10]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.and, [14, 7]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [20, 17]⟩,
        ⟨GateOp.or, [21, 19]⟩,
        ⟨GateOp.or, [20, 2]⟩ ],
    output := 22 }

end PEqualNP.Outside.L_meta_59347

theorem PEqualNP.Outside.L_meta_59347 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699315 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59347.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59347.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
