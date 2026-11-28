import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59161
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [9, 14]⟩,
        ⟨GateOp.or, [15, 8]⟩,
        ⟨GateOp.and, [13, 11]⟩,
        ⟨GateOp.or, [16, 1]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [19, 17]⟩,
        ⟨GateOp.and, [18, 8]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59161

theorem PEqualNP.Outside.L_meta_59161 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551075 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59161.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59161.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
