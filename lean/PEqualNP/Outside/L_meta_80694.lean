import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80694

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩], 29⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47766840937 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80694

theorem PEqualNP.Outside.L_meta_80694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47766840937 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80694.C0, PEqualNP.Outside.L_meta_80694.m0, PEqualNP.Outside.L_meta_80694.r0, by decide, PEqualNP.Outside.L_meta_80694.e0⟩
