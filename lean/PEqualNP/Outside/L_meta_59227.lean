import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59227
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.or, [13, 4]⟩,
        ⟨GateOp.and, [12, 4]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [14, 1]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [10, 14]⟩,
        ⟨GateOp.or, [19, 8]⟩,
        ⟨GateOp.and, [20, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59227

theorem PEqualNP.Outside.L_meta_59227 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (276990910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59227.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59227.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
