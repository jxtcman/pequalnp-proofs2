import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59238
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.or, [14, 1]⟩,
        ⟨GateOp.and, [15, 4]⟩,
        ⟨GateOp.and, [14, 11]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.or, [17, 12]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59238

theorem PEqualNP.Outside.L_meta_59238 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071932 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59238.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59238.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
