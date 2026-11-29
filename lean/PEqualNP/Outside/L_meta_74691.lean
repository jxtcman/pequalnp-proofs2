import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74691

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 11]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74691

theorem PEqualNP.Outside.L_meta_74691 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74691.C0, PEqualNP.Outside.L_meta_74691.m0, PEqualNP.Outside.L_meta_74691.r0, by decide, PEqualNP.Outside.L_meta_74691.e0⟩
