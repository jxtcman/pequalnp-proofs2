import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59152
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [3, 11]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [13, 19]⟩,
        ⟨GateOp.or, [16, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59152

theorem PEqualNP.Outside.L_meta_59152 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442038 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59152.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59152.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
