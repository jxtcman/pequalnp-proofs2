import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59068
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.and, [12, 7]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.or, [15, 11]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.or, [17, 7]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [18, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59068

theorem PEqualNP.Outside.L_meta_59068 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877370 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59068.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59068.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
