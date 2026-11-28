import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57990
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.and, [11, 2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.or, [16, 1]⟩,
        ⟨GateOp.and, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57990

theorem PEqualNP.Outside.L_meta_57990 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181944 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57990.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57990.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
