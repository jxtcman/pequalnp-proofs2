import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68572

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [16, 9]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [18, 7]⟩, ⟨GateOp.and, [0, 18]⟩, ⟨GateOp.and, [1, 19]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [25, 22]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 24]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24261988089 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_68572

theorem PEqualNP.Outside.L_meta_68572 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24261988089 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68572.C0, PEqualNP.Outside.L_meta_68572.m0, PEqualNP.Outside.L_meta_68572.r0, by decide, PEqualNP.Outside.L_meta_68572.e0⟩
