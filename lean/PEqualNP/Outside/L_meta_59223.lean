import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59223
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [1, 13]⟩,
        ⟨GateOp.or, [14, 6]⟩,
        ⟨GateOp.and, [11, 15]⟩,
        ⟨GateOp.and, [4, 4]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.or, [19, 10]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59223

theorem PEqualNP.Outside.L_meta_59223 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877246 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59223.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59223.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
