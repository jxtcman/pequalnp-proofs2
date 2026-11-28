import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59352
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.and, [8, 12]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [10, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [5, 10]⟩,
        ⟨GateOp.and, [13, 16]⟩,
        ⟨GateOp.or, [2, 15]⟩,
        ⟨GateOp.and, [19, 17]⟩,
        ⟨GateOp.or, [21, 7]⟩,
        ⟨GateOp.and, [4, 9]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59352

theorem PEqualNP.Outside.L_meta_59352 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279072058 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59352.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59352.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
