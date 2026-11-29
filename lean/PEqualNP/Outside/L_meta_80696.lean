import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80696

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [18, 10]⟩, ⟨GateOp.and, [19, 11]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [26, 22]⟩, ⟨GateOp.or, [27, 23]⟩, ⟨GateOp.or, [28, 24]⟩, ⟨GateOp.or, [29, 25]⟩], 30⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18064861554 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_80696

theorem PEqualNP.Outside.L_meta_80696 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18064861554 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80696.C0, PEqualNP.Outside.L_meta_80696.m0, PEqualNP.Outside.L_meta_80696.r0, by decide, PEqualNP.Outside.L_meta_80696.e0⟩
