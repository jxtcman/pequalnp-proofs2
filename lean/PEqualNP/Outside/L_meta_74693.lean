import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74693

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [12, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553903 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_74693

theorem PEqualNP.Outside.L_meta_74693 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553903 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74693.C0, PEqualNP.Outside.L_meta_74693.m0, PEqualNP.Outside.L_meta_74693.r0, by decide, PEqualNP.Outside.L_meta_74693.e0⟩
