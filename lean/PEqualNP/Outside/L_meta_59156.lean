import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59156
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.or, [8, 16]⟩,
        ⟨GateOp.or, [9, 17]⟩,
        ⟨GateOp.and, [4, 17]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59156

theorem PEqualNP.Outside.L_meta_59156 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491317 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59156.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59156.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
