import Mathlib
import PEqualNP.Defs

-- Forward: with every probe of size at most 3 present, two oriented comparisons x < y and z < w with different
-- starts and different ends are impossible: some probe built from at most three of four witness coordinates
-- (a symmetric difference of singletons) separates x|y, z|w and x|z, and its flip state is then contradictory.
-- So comparisons inside pieces all pass through one word c, and the other words sit in distinct pieces.
-- One pair (flip set = enc x minus enc y) plus singletons gives the cover. Backward: if the triple {i,j,h} is
-- missing, the pairs 0 < {i} and {h} < {h,j} are both oriented by the flip set enc {h} minus enc {h,j}.

namespace PEqualNP.Outside.L_pcx_474

open scoped symmDiff

def X4 (c1 c2 c3 c4 a1 a2 a3 a4 : Bool) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (c1 && a1) (c2 && a2)) (c3 && a3)) (c4 && a4)

theorem X4_lin : ∀ c1 c2 c3 c4 a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
    Bool.xor (X4 c1 c2 c3 c4 a1 a2 a3 a4) (X4 c1 c2 c3 c4 b1 b2 b3 b4) =
      X4 c1 c2 c3 c4 (Bool.xor a1 b1) (Bool.xor a2 b2) (Bool.xor a3 b3) (Bool.xor a4 b4) := by
  decide +kernel

theorem X4_solve : ∀ u1 v1 s1 u2 v2 s2 u3 v3 s3 u4 v4 s4 : Bool,
    u1 = true → v2 = true → s3 = true → Bool.xor (Bool.xor u4 v4) s4 = true →
    ∃ c1 c2 c3 c4 : Bool, (c1 && c2 && c3 && c4) = false ∧
      X4 c1 c2 c3 c4 u1 u2 u3 u4 = true ∧ X4 c1 c2 c3 c4 v1 v2 v3 v4 = true ∧
      X4 c1 c2 c3 c4 s1 s2 s3 s4 = true := by
  decide +kernel

theorem xor3_id : ∀ a b c d : Bool,
    Bool.xor (Bool.xor (Bool.xor a b) (Bool.xor c d)) (Bool.xor a c) = Bool.xor b d := by
  decide

theorem xor_true_ne : ∀ a b : Bool, Bool.xor a b = true → a ≠ b := by decide

theorem bne_iff : ∀ a b : Bool, a ≠ b → ¬ (a = true ↔ b = true) := by decide

theorem toNat4 : ∀ c1 c2 c3 c4 : Bool, (c1 && c2 && c3 && c4) = false →
    c1.toNat + c2.toNat + c3.toNat + c4.toNat ≤ 3 := by decide

theorem xor_dec (p q : Prop) [Decidable p] [Decidable q] (h : ¬ (p ↔ q)) :
    Bool.xor (decide p) (decide q) = true := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem xor_par (c ca cb i : ℕ) (h : c + 2 * i = ca + cb) :
    decide (c % 2 = 1) = Bool.xor (decide (ca % 2 = 1)) (decide (cb % 2 = 1)) := by
  by_cases h1 : ca % 2 = 1 <;> by_cases h2 : cb % 2 = 1 <;> simp [h1, h2] <;> omega

section gen
variable {α : Type} [DecidableEq α]

def β (x T : Finset α) : Bool := decide ((x ∩ T).card % 2 = 1)

theorem β_iff (x T : Finset α) : β x T = true ↔ (x ∩ T).card % 2 = 1 := by
  unfold β
  exact decide_eq_true_iff

theorem card_symm (a b : Finset α) : (a ∆ b).card + 2 * (a ∩ b).card = a.card + b.card := by
  have h1 : (a ∆ b).card = (a \ b).card + (b \ a).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := Finset.card_sdiff_add_card_inter a b
  have h3 := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at h3
  omega

theorem β_symm (x S T : Finset α) : β x (S ∆ T) = Bool.xor (β x S) (β x T) := by
  unfold β
  have h := card_symm (x ∩ S) (x ∩ T)
  have e : x ∩ (S ∆ T) = (x ∩ S) ∆ (x ∩ T) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  rw [← e] at h
  exact xor_par _ _ _ _ h

theorem β_ite (x : Finset α) (i : α) (c : Bool) :
    β x (if c = true then {i} else ∅) = (c && decide (i ∈ x)) := by
  cases c
  · simp [β]
  · by_cases h : i ∈ x <;> simp [β, h]

def T4 (c1 c2 c3 c4 : Bool) (i1 i2 i3 i4 : α) : Finset α :=
  (((if c1 = true then {i1} else ∅) ∆ (if c2 = true then {i2} else ∅)) ∆
    (if c3 = true then {i3} else ∅)) ∆ (if c4 = true then {i4} else ∅)

theorem β_T4 (x : Finset α) (c1 c2 c3 c4 : Bool) (i1 i2 i3 i4 : α) :
    β x (T4 c1 c2 c3 c4 i1 i2 i3 i4) =
      X4 c1 c2 c3 c4 (decide (i1 ∈ x)) (decide (i2 ∈ x)) (decide (i3 ∈ x)) (decide (i4 ∈ x)) := by
  unfold T4 X4
  rw [β_symm, β_symm, β_symm, β_ite, β_ite, β_ite, β_ite]

theorem card_ite (c : Bool) (i : α) : (if c = true then ({i} : Finset α) else ∅).card = c.toNat := by
  cases c <;> simp

theorem card_T4 (c1 c2 c3 c4 : Bool) (i1 i2 i3 i4 : α) (h : (c1 && c2 && c3 && c4) = false) :
    (T4 c1 c2 c3 c4 i1 i2 i3 i4).card ≤ 3 := by
  have a1 := card_symm (if c1 = true then ({i1} : Finset α) else ∅) (if c2 = true then {i2} else ∅)
  have a2 := card_symm ((if c1 = true then ({i1} : Finset α) else ∅) ∆ (if c2 = true then {i2} else ∅))
    (if c3 = true then {i3} else ∅)
  have a3 := card_symm (((if c1 = true then ({i1} : Finset α) else ∅) ∆
    (if c2 = true then {i2} else ∅)) ∆ (if c3 = true then {i3} else ∅)) (if c4 = true then {i4} else ∅)
  rw [card_ite] at a1 a2 a3
  rw [card_ite] at a1
  have hb := toNat4 c1 c2 c3 c4 h
  unfold T4
  omega

theorem ne_wit {x y : Finset α} (h : x ≠ y) : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
  by_contra hc
  push_neg at hc
  exact h (Finset.ext hc)

theorem par (x y z w : Finset α) (hxy : x ≠ y) (hzw : z ≠ w) (hxz : x ≠ z) (hyw : y ≠ w) :
    ∃ T : Finset α, T.card ≤ 3 ∧ β x T ≠ β y T ∧ β z T ≠ β w T ∧ β x T ≠ β z T := by
  obtain ⟨i1, h1⟩ := ne_wit hxy
  obtain ⟨i2, h2⟩ := ne_wit hzw
  obtain ⟨i3, h3⟩ := ne_wit hxz
  obtain ⟨i4, h4⟩ := ne_wit hyw
  obtain ⟨c1, c2, c3, c4, hall, hu, hv, hs⟩ := X4_solve
    (Bool.xor (decide (i1 ∈ x)) (decide (i1 ∈ y))) (Bool.xor (decide (i1 ∈ z)) (decide (i1 ∈ w)))
    (Bool.xor (decide (i1 ∈ x)) (decide (i1 ∈ z)))
    (Bool.xor (decide (i2 ∈ x)) (decide (i2 ∈ y))) (Bool.xor (decide (i2 ∈ z)) (decide (i2 ∈ w)))
    (Bool.xor (decide (i2 ∈ x)) (decide (i2 ∈ z)))
    (Bool.xor (decide (i3 ∈ x)) (decide (i3 ∈ y))) (Bool.xor (decide (i3 ∈ z)) (decide (i3 ∈ w)))
    (Bool.xor (decide (i3 ∈ x)) (decide (i3 ∈ z)))
    (Bool.xor (decide (i4 ∈ x)) (decide (i4 ∈ y))) (Bool.xor (decide (i4 ∈ z)) (decide (i4 ∈ w)))
    (Bool.xor (decide (i4 ∈ x)) (decide (i4 ∈ z)))
    (xor_dec _ _ h1) (xor_dec _ _ h2) (xor_dec _ _ h3)
    (by rw [xor3_id]; exact xor_dec _ _ h4)
  refine ⟨T4 c1 c2 c3 c4 i1 i2 i3 i4, card_T4 _ _ _ _ _ _ _ _ hall, ?_, ?_, ?_⟩
  · rw [β_T4, β_T4]
    apply xor_true_ne
    rw [X4_lin]
    exact hu
  · rw [β_T4, β_T4]
    apply xor_true_ne
    rw [X4_lin]
    exact hv
  · rw [β_T4, β_T4]
    apply xor_true_ne
    rw [X4_lin]
    exact hs

def le (P X Y : Finset α) : Prop := ∀ T, (T ∉ P → T ∈ X → T ∈ Y) ∧ (T ∈ P → T ∈ Y → T ∈ X)

theorem le_meet_left (P X Y : Finset α) : le P (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) X := by
  intro T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem le_join_left (P X Y : Finset α) : le P X (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) := by
  intro T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem le_meet_right (P X Y : Finset α) : le P (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) Y := by
  intro T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem le_join_right (P X Y : Finset α) : le P Y (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) := by
  intro T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem meet_self (P X : Finset α) : ((X ∩ X) \ P) ∪ ((X ∪ X) ∩ P) = X := by
  ext T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem join_self (P X : Finset α) : ((X ∪ X) \ P) ∪ ((X ∩ X) ∩ P) = X := by
  ext T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem meet_pair (X Y : Finset α) : ((X ∩ Y) \ (X \ Y)) ∪ ((X ∪ Y) ∩ (X \ Y)) = X := by
  ext T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem join_pair (X Y : Finset α) : ((X ∪ Y) \ (X \ Y)) ∪ ((X ∩ Y) ∩ (X \ Y)) = Y := by
  ext T
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem pair_closed (P X Y : Finset α) (hm : ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) = X)
    (hj : ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) = Y) (V W : Finset α)
    (hV : V = X ∨ V = Y) (hW : W = X ∨ W = Y) :
    ((((V ∩ W) \ P) ∪ ((V ∪ W) ∩ P) = X) ∨ (((V ∩ W) \ P) ∪ ((V ∪ W) ∩ P) = Y)) ∧
    ((((V ∪ W) \ P) ∪ ((V ∩ W) ∩ P) = X) ∨ (((V ∪ W) \ P) ∪ ((V ∩ W) ∩ P) = Y)) := by
  rcases hV with hV | hV <;> rcases hW with hW | hW <;> rw [hV, hW]
  · rw [meet_self, join_self]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rw [hm, hj]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · rw [Finset.inter_comm Y X, Finset.union_comm Y X, hm, hj]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · rw [meet_self, join_self]
    exact ⟨Or.inr rfl, Or.inr rfl⟩

theorem surj_fin {γ : Type} (s : Finset γ) (b : ℕ) (hne : s.Nonempty) (hc : s.card ≤ b) :
    ∃ g : Fin b → γ, ∀ z, z ∈ s ↔ ∃ j, g j = z := by
  have hcard : Fintype.card {z // z ∈ s} ≤ Fintype.card (Fin b) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hc
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨z0, hz0⟩ := hne
  haveI : Nonempty {z // z ∈ s} := ⟨⟨z0, hz0⟩⟩
  refine ⟨fun j => (Function.invFun emb j).1, fun z => ⟨fun hz => ⟨emb ⟨z, hz⟩, ?_⟩, ?_⟩⟩
  · show (Function.invFun emb (emb ⟨z, hz⟩)).1 = z
    rw [Function.leftInverse_invFun emb.injective]
  · rintro ⟨j, rfl⟩
    exact (Function.invFun emb j).2

end gen

section fin
variable {k : ℕ} [DecidableEq (Fin k)] [DecidableEq (Finset (Fin k))]
  [DecidableEq (Finset (Finset (Fin k)))]

theorem Klem (Q : Finset (Finset (Fin k))) (E : Finset (Fin k) → Finset (Finset (Fin k)))
    (hE : ∀ x T, T ∈ E x ↔ T ∈ Q ∧ β x T = true)
    (hQ : ∀ T : Finset (Fin k), T.card ≤ 3 → T ∈ Q) (P : Finset (Finset (Fin k)))
    (x y z w : Finset (Fin k)) (hxy : le P (E x) (E y)) (hzw : le P (E z) (E w))
    (n1 : x ≠ y) (n2 : z ≠ w) (n3 : x ≠ z) (n4 : y ≠ w) : False := by
  obtain ⟨T, hc, d1, d2, d3⟩ := par x y z w n1 n2 n3 n4
  have hT := hQ T hc
  have hne : ∀ u v : Finset (Fin k), β u T ≠ β v T → ¬ (T ∈ E u ↔ T ∈ E v) := by
    intro u v h hc
    rw [hE, hE] at hc
    apply bne_iff _ _ h
    constructor
    · intro q
      exact (hc.1 ⟨hT, q⟩).2
    · intro q
      exact (hc.2 ⟨hT, q⟩).2
  have e1 := hne x y d1
  have e2 := hne z w d2
  have e3 := hne x z d3
  have a := hxy T
  have b := hzw T
  by_cases hp : T ∈ P
  · have a2 := a.2 hp
    have b2 := b.2 hp
    tauto
  · have a1 := a.1 hp
    have b1 := b.1 hp
    tauto

theorem hard (Q : Finset (Finset (Fin k))) (E : Finset (Fin k) → Finset (Finset (Fin k)))
    (hE : ∀ x T, T ∈ E x ↔ T ∈ Q ∧ β x T = true)
    (hQ : ∀ T : Finset (Fin k), T.card ≤ 3 → T ∈ Q)
    (A : Finset (Finset (Fin k))) (b : ℕ) (P : Finset (Finset (Fin k)))
    (F : Fin b → Finset (Finset (Finset (Fin k))))
    (hU : ∀ W, W ∈ A.image E ↔ ∃ j, W ∈ F j)
    (hclos : ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
      ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧ ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j) :
    A.card ≤ b + 1 := by
  have K := fun x y z w => Klem Q E hE hQ P x y z w
  have hcomp : ∀ j x y, E x ∈ F j → E y ∈ F j → x ≠ y →
      le P (E x) (E y) ∨ le P (E y) (E x) := by
    intro j x y hxj hyj hxy
    obtain ⟨hM, hJ⟩ := hclos j _ hxj _ hyj
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 ((hU _).2 ⟨j, hM⟩)
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 ((hU _).2 ⟨j, hJ⟩)
    have lMX : le P (E m) (E x) := by rw [hm]; exact le_meet_left P _ _
    have lMY : le P (E m) (E y) := by rw [hm]; exact le_meet_right P _ _
    have lXJ : le P (E x) (E n) := by rw [hn]; exact le_join_left P _ _
    have lYJ : le P (E y) (E n) := by rw [hn]; exact le_join_right P _ _
    by_cases h1 : m = x
    · left
      rw [← h1]
      exact lMY
    · by_cases h2 : n = x
      · right
        rw [← h2]
        exact lYJ
      · exact (K m x x n lMX lXJ h1 (Ne.symm h2) h1 (Ne.symm h2)).elim
  have hR : ∀ x y z w : Finset (Fin k),
      (x ≠ y ∧ le P (E x) (E y) ∧ ∃ j, E x ∈ F j ∧ E y ∈ F j) →
      (z ≠ w ∧ le P (E z) (E w) ∧ ∃ j, E z ∈ F j ∧ E w ∈ F j) → x = z ∨ y = w := by
    intro x y z w h1 h2
    by_contra hc
    push_neg at hc
    exact K x y z w h1.2.1 h2.2.1 h1.1 h2.1 hc.1 hc.2
  have hcen : ∃ c : Finset (Fin k), ∀ x y : Finset (Fin k),
      (x ≠ y ∧ le P (E x) (E y) ∧ ∃ j, E x ∈ F j ∧ E y ∈ F j) → x = c ∨ y = c := by
    by_cases he : ∃ x0 y0 : Finset (Fin k),
        (x0 ≠ y0 ∧ le P (E x0) (E y0) ∧ ∃ j, E x0 ∈ F j ∧ E y0 ∈ F j)
    · obtain ⟨x0, y0, h0⟩ := he
      by_cases hs : ∀ x y : Finset (Fin k),
          (x ≠ y ∧ le P (E x) (E y) ∧ ∃ j, E x ∈ F j ∧ E y ∈ F j) → x = x0
      · exact ⟨x0, fun x y h => Or.inl (hs x y h)⟩
      · push_neg at hs
        obtain ⟨x1, y1, h1, hne⟩ := hs
        have hy1 : y1 = y0 := (hR x1 y1 x0 y0 h1 h0).resolve_left hne
        refine ⟨y0, fun x y h => ?_⟩
        right
        by_contra hy
        have hx : x = x0 := (hR x y x0 y0 h h0).resolve_right hy
        rcases hR x1 y1 x y h1 h with q | q
        · exact hne (q.trans hx)
        · exact hy (q.symm.trans hy1)
    · exact ⟨∅, fun x y h => (he ⟨x, y, h⟩).elim⟩
  obtain ⟨c, hc⟩ := hcen
  have hj : ∀ x ∈ A, ∃ j, E x ∈ F j := fun x hx => (hU _).1 (Finset.mem_image_of_mem E hx)
  choose g hg using hj
  have hinj : Function.Injective
      (fun x : {x // x ∈ A.erase c} => g x.1 (Finset.mem_of_mem_erase x.2)) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    by_contra hne
    have hxy : x ≠ y := fun e => hne (Subtype.ext e)
    have hxj := hg x (Finset.mem_of_mem_erase hx)
    have hyj := hg y (Finset.mem_of_mem_erase hy)
    have heq' : g x (Finset.mem_of_mem_erase hx) = g y (Finset.mem_of_mem_erase hy) := heq
    rw [← heq'] at hyj
    rcases hcomp _ x y hxj hyj hxy with l | l
    · rcases hc x y ⟨hxy, l, _, hxj, hyj⟩ with q | q
      · exact Finset.ne_of_mem_erase hx q
      · exact Finset.ne_of_mem_erase hy q
    · rcases hc y x ⟨hxy.symm, l, _, hyj, hxj⟩ with q | q
      · exact Finset.ne_of_mem_erase hy q
      · exact Finset.ne_of_mem_erase hx q
  have h1 := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Fintype.card_fin] at h1
  have h2 := Finset.pred_card_le_card_erase (s := A) (a := c)
  omega

theorem easy (Q : Finset (Finset (Fin k))) (E : Finset (Fin k) → Finset (Finset (Fin k)))
    (hEQ : ∀ x, E x ⊆ Q) (A : Finset (Finset (Fin k))) (b : ℕ) (hA : 2 ≤ A.card)
    (hb : A.card ≤ b + 1) :
    ∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧ (∀ W, W ∈ A.image E ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧ ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hA
  have hyA' : y ∈ A.erase x := Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩
  have hcard : (A.erase x).card ≤ b := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨g, hg⟩ := surj_fin (A.erase x) b ⟨y, hyA'⟩ hcard
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Fin b → Finset (Finset (Finset (Fin k))),
      (∀ j, g j = y → F j = {E x, E y}) ∧ (∀ j, g j ≠ y → F j = {E (g j)}) :=
    ⟨fun j => if g j = y then {E x, E y} else {E (g j)},
      fun j h => by simp only [h, if_true], fun j h => by simp only [h, if_false]⟩
  refine ⟨E x \ E y, F, Finset.sdiff_subset.trans (hEQ x), ?_, ?_⟩
  · intro W
    constructor
    · intro hW
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hW
      by_cases hzx : z = x
      · obtain ⟨j, hj⟩ := (hg y).1 hyA'
        refine ⟨j, ?_⟩
        rw [hF1 j hj, hzx]
        exact Finset.mem_insert_self _ _
      · obtain ⟨j, hj⟩ := (hg z).1 (Finset.mem_erase.2 ⟨hzx, hz⟩)
        refine ⟨j, ?_⟩
        by_cases hzy : z = y
        · rw [hF1 j (hj.trans hzy), hzy]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [hF2 j (fun e => hzy (hj.symm.trans e)), hj]
          exact Finset.mem_singleton_self _
    · rintro ⟨j, hj⟩
      by_cases hgy : g j = y
      · rw [hF1 j hgy, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_image_of_mem E hx
        · exact Finset.mem_image_of_mem E hy
      · rw [hF2 j hgy, Finset.mem_singleton] at hj
        rw [hj]
        exact Finset.mem_image_of_mem E (Finset.mem_of_mem_erase ((hg (g j)).2 ⟨j, rfl⟩))
  · intro j X hX Y hY
    by_cases hgy : g j = y
    · rw [hF1 j hgy, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rw [hF1 j hgy, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      exact pair_closed _ _ _ (meet_pair _ _) (join_pair _ _) X Y hX hY
    · rw [hF2 j hgy, Finset.mem_singleton] at hX hY
      rw [hX, hY, meet_self, join_self, hF2 j hgy]
      exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

theorem β_sing (i : Fin k) (T : Finset (Fin k)) : β {i} T = decide (i ∈ T) := by
  by_cases h : i ∈ T <;> simp [β, h]

theorem β_pair (h j : Fin k) (T : Finset (Fin k)) (hh : h ∈ T) (hj : j ∉ T) :
    β {h, j} T = true := by
  have e : ({h, j} : Finset (Fin k)) ∩ T = {h} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q | q, ha⟩
      · exact q
      · rw [q] at ha
        exact absurd ha hj
    · intro q
      rw [q]
      exact ⟨Or.inl rfl, hh⟩
  simp [β, e]

theorem counter (Q : Finset (Finset (Fin k))) (E : Finset (Fin k) → Finset (Finset (Fin k)))
    (hE : ∀ x T, T ∈ E x ↔ T ∈ Q ∧ β x T = true) (h3 : ∀ T ∈ Q, T.card ≤ 3)
    (i j h : Fin k) (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h)
    (hno : ({i, j, h} : Finset (Fin k)) ∉ Q) :
    ∃ (P : Finset (Finset (Fin k))) (F : Fin 2 → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧
      (∀ W, W ∈ ({∅, {i}, {h}, {h, j}} : Finset (Finset (Fin k))).image E ↔ ∃ t, W ∈ F t) ∧
      ∀ t, ∀ X ∈ F t, ∀ Y ∈ F t,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F t ∧ ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F t := by
  have hEQ : ∀ x, E x ⊆ Q := fun x T hT => ((hE x T).1 hT).1
  have h0 : E ∅ = ∅ := by
    ext T
    rw [hE]
    simp [β]
  have hdis : ∀ T, T ∈ E {i} → T ∉ E {h} \ E {h, j} := by
    intro T hT hP
    rw [Finset.mem_sdiff] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hTQ := ((hE _ T).1 hT).1
    have hiT : i ∈ T := by
      have := ((hE _ T).1 hT).2
      rw [β_sing] at this
      exact of_decide_eq_true this
    have hhT : h ∈ T := by
      have := ((hE _ T).1 hP1).2
      rw [β_sing] at this
      exact of_decide_eq_true this
    have hjT : j ∈ T := by
      by_contra hj
      exact hP2 ((hE _ T).2 ⟨hTQ, β_pair h j T hhT hj⟩)
    have hsub : ({i, j, h} : Finset (Fin k)) ⊆ T := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hiT
      · exact hjT
      · exact hhT
    have hc3 : ({i, j, h} : Finset (Fin k)).card = 3 :=
      Finset.card_eq_three.2 ⟨i, j, h, hij, hih, hjh, rfl⟩
    have heq : ({i, j, h} : Finset (Fin k)) = T :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; exact h3 T hTQ)
    exact hno (heq ▸ hTQ)
  have hm : ((E ∅ ∩ E {i}) \ (E {h} \ E {h, j})) ∪ ((E ∅ ∪ E {i}) ∩ (E {h} \ E {h, j})) = E ∅ := by
    rw [h0]
    ext T
    have := hdis T
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty] at this ⊢
    tauto
  have hj : ((E ∅ ∪ E {i}) \ (E {h} \ E {h, j})) ∪ ((E ∅ ∩ E {i}) ∩ (E {h} \ E {h, j})) = E {i} := by
    rw [h0]
    ext T
    have := hdis T
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty] at this ⊢
    tauto
  obtain ⟨F, hF0, hF1⟩ : ∃ F : Fin 2 → Finset (Finset (Finset (Fin k))),
      F 0 = {E ∅, E {i}} ∧ F 1 = {E {h}, E {h, j}} :=
    ⟨![{E ∅, E {i}}, {E {h}, E {h, j}}], rfl, rfl⟩
  refine ⟨E {h} \ E {h, j}, F, Finset.sdiff_subset.trans (hEQ _), ?_, ?_⟩
  · intro W
    rw [Fin.exists_fin_two, hF0, hF1]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · rw [Fin.forall_fin_two, hF0, hF1]
    constructor
    · intro X hX Y hY
      rw [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rw [Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
      exact pair_closed _ _ _ hm hj X Y hX hY
    · intro X hX Y hY
      rw [Finset.mem_insert, Finset.mem_singleton] at hX hY
      rw [Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
      exact pair_closed _ _ _ (meet_pair _ _) (join_pair _ _) X Y hX hY

theorem card4 (i j h : Fin k) (hih : i ≠ h) (hjh : j ≠ h) :
    ({∅, {i}, {h}, {h, j}} : Finset (Finset (Fin k))).card = 4 := by
  have hp : ∀ a : Fin k, ({a} : Finset (Fin k)) ≠ {h, j} := by
    intro a e
    have := congrArg Finset.card e
    rw [Finset.card_singleton, Finset.card_pair (Ne.symm hjh)] at this
    omega
  have m2 : ({i} : Finset (Fin k)) ∉ ({{h}, {h, j}} : Finset (Finset (Fin k))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact hih (Finset.singleton_injective e)
    · exact hp i e
  have m1 : (∅ : Finset (Fin k)) ∉ ({{i}, {h}, {h, j}} : Finset (Finset (Fin k))) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact Finset.singleton_ne_empty i e.symm
    · exact Finset.singleton_ne_empty h e.symm
    · exact Finset.insert_ne_empty h {j} e.symm
  rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_pair (hp h)]

theorem main (k : ℕ) (Q : Finset (Finset (Fin k))) [DecidableEq (Fin k)]
    [DecidableEq (Finset (Fin k))] [DecidableEq (Finset (Finset (Fin k)))]
    (d4 : ∀ x T : Finset (Fin k), Decidable ((x ∩ T).card % 2 = 1))
    (h2 : ∀ T : Finset (Fin k), T.card ≤ 2 → T ∈ Q) (h3 : ∀ T ∈ Q, T.card ≤ 3) :
    (∀ T : Finset (Fin k), T.card = 3 → T ∈ Q) ↔
      ∀ A : Finset (Finset (Fin k)), 2 ≤ A.card → ∀ b : ℕ,
        (∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
          P ⊆ Q ∧
          (∀ W, W ∈ A.image (fun x : Finset (Fin k) =>
            @Finset.filter _ (fun T => (x ∩ T).card % 2 = 1) (fun T => d4 x T) Q) ↔
              ∃ j, W ∈ F j) ∧
          ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
            ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧ ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j) ↔
          A.card ≤ b + 1 := by
  have hE : ∀ x T : Finset (Fin k),
      T ∈ @Finset.filter _ (fun T => (x ∩ T).card % 2 = 1) (fun T => d4 x T) Q ↔
        T ∈ Q ∧ β x T = true := by
    intro x T
    refine (@Finset.mem_filter _ (fun T => (x ∩ T).card % 2 = 1) (fun T => d4 x T) Q T).trans ?_
    exact and_congr_right (fun _ => (β_iff x T).symm)
  constructor
  · intro hT A hA b
    constructor
    · rintro ⟨P, F, -, hU, hclos⟩
      refine hard Q _ hE ?_ A b P F hU hclos
      intro T hc
      by_cases h : T.card = 3
      · exact hT T h
      · exact h2 T (by omega)
    · intro hb
      exact easy Q _ (fun x T hT => ((hE x T).1 hT).1) A b hA hb
  · intro H T hT3
    by_contra hTQ
    obtain ⟨i, j, h, hij, hih, hjh, rfl⟩ := Finset.card_eq_three.1 hT3
    have hc4 := card4 i j h hih hjh
    have hcov := counter Q _ hE h3 i j h hij hih hjh hTQ
    have := (H _ (by rw [hc4]; norm_num) 2).1 hcov
    rw [hc4] at this
    omega

end fin

end PEqualNP.Outside.L_pcx_474

theorem PEqualNP.Outside.L_pcx_474 : letI : ∀ H : Prop, Decidable H := Classical.propDecidable
∀ (k : Nat) (Q : Finset (Finset (Fin k))),
  (∀ T : Finset (Fin k), T.card ≤ 2 → T ∈ Q) →
  (∀ T ∈ Q, T.card ≤ 3) →
  let enc := fun (x : Finset (Fin k)) =>
    Q.filter (fun T => (x ∩ T).card % 2 = 1)
  let coverable := fun (A : Finset (Finset (Fin k))) (b : Nat) =>
    ∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
      P ⊆ Q ∧
      (∀ W, W ∈ A.image enc ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
        ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧
        ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j
  (∀ T : Finset (Fin k), T.card = 3 → T ∈ Q) ↔
    ∀ A : Finset (Finset (Fin k)), 2 ≤ A.card →
      ∀ b : Nat, coverable A b ↔ A.card ≤ b + 1 := by
  intro k Q h2 h3 enc coverable
  exact @PEqualNP.Outside.L_pcx_474.main k Q (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun x T => Classical.propDecidable _) h2 h3
