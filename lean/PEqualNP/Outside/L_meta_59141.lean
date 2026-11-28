import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59141
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.and, [6, 1]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.or, [9, 2]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.or, [12, 4]⟩,
        ⟨GateOp.and, [14, 4]⟩,
        ⟨GateOp.or, [17, 15]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59141

theorem PEqualNP.Outside.L_meta_59141 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375858 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59141.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59141.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
