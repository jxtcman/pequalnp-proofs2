import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73871

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690145 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_73871

theorem PEqualNP.Outside.L_meta_73871 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690145 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73871.C0, PEqualNP.Outside.L_meta_73871.m0, PEqualNP.Outside.L_meta_73871.r0, by decide, PEqualNP.Outside.L_meta_73871.e0⟩
