import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59160
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [12, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.and, [6, 18]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59160

theorem PEqualNP.Outside.L_meta_59160 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551074 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59160.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59160.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
