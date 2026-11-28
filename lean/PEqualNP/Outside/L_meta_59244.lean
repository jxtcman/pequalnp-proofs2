import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59244
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [9, 2]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.and, [14, 11]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [11, 6]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.or, [4, 2]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_59244

theorem PEqualNP.Outside.L_meta_59244 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279104827 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59244.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59244.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
