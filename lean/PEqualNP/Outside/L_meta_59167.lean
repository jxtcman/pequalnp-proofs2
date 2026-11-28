import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59167
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [5, 5]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [12, 0]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [17, 16]⟩,
        ⟨GateOp.or, [19, 13]⟩,
        ⟨GateOp.and, [8, 14]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59167

theorem PEqualNP.Outside.L_meta_59167 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583862 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59167.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59167.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
