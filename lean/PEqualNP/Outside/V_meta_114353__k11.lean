import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

-- Generic RunD engine (backward kernel search over masked truth vectors), reused verbatim from the
-- public accepted-layout proofs of foudress (PR 108020 and siblings). Per-row data below is computed
-- by our own native search from the row statement.

namespace PEqualNP.Outside.V_meta_114353__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_c0 : Nat := 0x22222222222222222222222222222222
def goal_c0 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c0
def pairsG : List (Nat × Nat) := [(21, 85), (25, 89), (29, 61), (29, 93), (33, 97), (37, 101), (41, 105), (45, 61), (45, 109), (49, 113), (53, 61), (53, 117), (57, 61), (57, 121), (65, 97), (69, 85), (69, 101), (73, 89), (73, 105), (77, 93), (77, 109), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [21, 25, 29, 29, 33, 37, 41, 45, 45, 49, 53, 53, 57, 57, 65, 69, 69, 73, 73, 77, 77, 81, 81, 81]
def r2sG : List Nat := [85, 89, 61, 93, 97, 101, 105, 61, 109, 113, 61, 117, 61, 121, 97, 85, 101, 89, 105, 93, 109, 85, 89, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c0.map (· &&& dom_c0)
def goalM : Nat := goal_c0 &&& dom_c0
def NN : Nat → Nat
  | 2 => 6
  | 3 => 138
  | 4 => 464
  | 5 => 368
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe77dba36c7ff1eeec758c6d24732c345258c7e031ebf5995
  | 3, 0 => 0x774ea8d3714c4f236f61c77769866df4696c2d0062a748225f707ce25f31f5245e3fa97e5cdcb5ee5a39a535553c4b5454d785925323b5c6513750c14ed6cda649b67346484273704594bc5944b39610428897474237dc1641259a1a3ff666093ecfe8f63d65b6913b8920c83ad5b3453a8f94753a3a25e43a0251df3916cba3385e8caa35fe9f3334c2873030aff1ef30603e622eff155326547ead254a742f23a78ced225a27da2251137a205931631fe8c2351c5ba3011b98108a1ac0b4e31a688d7316284ab6155d90bd14a1fdbf130c1ac8102f85080ecf073a0d43ec0c0d3d99b209be609d0691dd5d06523e92063f804b02b4c7df00c4ecc6007ef15e
  | 3, 1 => 0xf0868d6be8db70cfe5e28dc0e5d17b1de50feb62e435af73e267b9b8e2047a49e06d3c0ee069f2fcdfa7fb8dddcf4628dc946c84dc39f4c0da2e19b8d668424fd2aa494accad0a43c88e402ac76bbad4c697d7acc66ac0ccc55dcd97c3384b2fbca1d48cbc7f6e22bc34d642bc2eecfabb2f30adb38f7e98adbc3164a470951da28fade2a20712c6a15850c1a0bfe6fea06b93479bc453a19979d3c298fa1f3e98effca594435631917be63a8e91e3db8e8f453e8d7e0ee38b753f7c8ac7b24f8977c49e87ba88af862e0b1e861f2b7f831b060082ca767d81d9aaaf7e54a7e07dd0ab237ce9ffb87bfa62877bdecf307b3ffbab78a7cfbe77d4418a77b8bbf8
  | 3, 2 => 0xfbe24647fb991255f8823d4cf756fe74f6f5dbbbf685aee1f63f9011f5e9a4a5f3ce078ff2c78852
  | 4, 0 => 0x29002fd828fbd05e28e8689828b249d12874341c2830cb2d26c16b7926b844bb26547ead263fb41d25b06ec725ad74d4258d22f325048915240cc31f23fd66fb22ed103b213bbc6121346bc820bfab4a205931631fe8c2351e7885ec1d501bee1b7180451a9a31f71a7ed6d01a72ce281946ae5018fefe4e18ca868718b03aad182966891818d6cc17ee2758163ea9b71505c3cd14a9138413b3798b12fd066512e0d72d12bc3f66112814891122ca34107e2f800fe4bd530e3adec70d3b227a0d09f0080c09d62d0bf5eb620a6ccde40a681e7f09cc911e06f1320706a3465905d7cc7b04a1528a04435b9e038a894c02ed18ab02981a99011f6d66007ef15e
  | 4, 1 => 0x4870b6bb484b81de47f59672478c1f87473947aa4719f65d46f3bb1b46912ece45d9f95c45d8ef9145b8db5c457384d443f4f7ab42c4fab442532197422d6402422d5cfb41723aa740dda9e440dd0693405a2c173eda15883dc97c9f3d9133953cbb02bc3c3cb50c3c1a94233b8159c33b6cd3c93ad5b3453aaf30593a8f94753a2ee00239f8eda939eb19dc3918524138644af3382878f037b8f88a36f7456836536a0e35e80b8634fc40a63473ab8534258abb34232a5d34106c1633ad19fa323d66b43163b1c9315f585f3055d2992f2befc42f11eb032eff15532e95d8912e151ecc2e029cca2da4af9e2d5f230f2b0f426e2ac459ae2a3cb8a929b33212
  | 4, 2 => 0x69866df467d33daa6769828a673d149f66edf1a966adef8c662f787565ed03cb65d4ef14652ccf0f6518afe66511b25d642ab4246409f60d62ea30a362a84cce629372fb6135eaa2605871105fd442f05fa3c9845f7ee43a5f4fddd95f405b445ea36f8c5cd0011e5c637ef25b96c9fa5af3816d5a4bad9958f917e858dd18a7589dcf2a585e305f570c43ca569e932c5690adc25668687055f240ee55df272e55113f0854d785925490d89b5488a9e7540de3b4534bc82a530524fe526a98f652352fb85164681451306eb4510fd7c04f7ca3924f5697034dee38144dbd1de44db9a8574c3e34ca4b74744e4b2ca4ac4968fc554962f0414914bf954891a0ae
  | 4, 3 => 0x8aada1b98a56d87289f33a7d89d70b7b89556c82880a9100870a92ae86a325fb862e51ca8607989a84e7ee8983a8d030831b06008273bfae825df934814ea5f880c247bb804d9d7d7ed1474b7eb86dee7e54a7e07d181ea97ca2ec447c787d547c516f5c7b2eb5d47ab6ab287a9f057d7a1e0b017a1a75fd78758f1f78732ec178568301783807987823b09d7822e67c77ecb0f077d22a75775665fc77425b5d767035ba7618aa0575f334b174e7d6a1737bf4287371a9787342967d728481db71f4b4027108dbb770e26c966ef685e56ef14b746e17f0e86e0336766d67a9156c80cf916c42b3966b54fc5f6b41a30e6a884a926a674e106a1844ad69de3c1b
  | 4, 4 => 0xac23420eab87b4adab40c848aabaeb83aa8e611ea9ec09dda9916f33a94a2eb0a8b1151ca7ae5012a733ef1da6c903f4a678bb89a5b369aea5a52d55a52fa793a5114319a4fd4dbda343428ea3006a3fa2f373f0a28fade2a288be10a2757e97a0f9c113a02fce859d2d1d0b9cc3f6d29c58281f9c4dd1449bee37549a98c2339a4e653d9a3c447e9a2e3ab3999799a298155fb597acaf7a979bcc8e975759bf96d029ab95751fab954da5c394fcd50393aaff2b918a363b9151d8a290d6f369908e392e8f7ca9108f6d6e0a8e91e3db8e4064fe8e001a778dfc21388cf13e528c251ece8c1095498c0e43ac8befd7818b22bd708b00fb7c8ae133328abf1d00
  | 4, 5 => 0xd001137ecfc65cb6cfa910bacf66f7c2cf519af0cf293c8ccf1623c7ce90d2c9cd9168cdcd880266ccdf1c4accd6e2b4cc242ab5ca6a3631c9ac97bcc89656c4c7a5e6fec6ec8424c6cb0b09c6181a1bc534c715c49da1e1c43dc795c35840f0c18919b3c02f775abfaabcc0bf06af8cbe6a7a61be075420bde5742cbd6d1e2fbd059a9abc161deebbe11a3ebb925fc1bb6d8ce0bb4e4534baf6d260ba96cf56ba433915b93a4f66b937db05b8989e1ab7ef8344b563e657b4f0dcdeb3fef6e9b34eaff1b30b905eb13de6f1b0ebf1cbb09b6248b092b7fab06f6becb04b9b4bafec151cafe7ef76afbf5711af91a772af6169eeae556360ae504a04ae1518d9
  | 4, 6 => 0xf65f2bf5f5c4e886f53ca69ff426a13bf4130493f40162b8f3ee6087f334390ef2d7ca6ef1ac11c1ef960b64eee0d9cfee6be413ed9d00c8ecd97778ecbacef5ec4a5fc7eb31b16dea79fc98ea53201dea0ef130e9804ea2e9681c1de8fb0cb3e8dd80b1e5aaf831e431e67ee3c17750e2ce6831e2684057e241e6b4e1945e1ce1606a63e0a6f584e09dd5a8dfbcbebbdf7c507adf6edbb4de726f60de3a82badd4649e6dd0b9f7bdcd5d0bedcd14504dc93cc8fdc88ae2edc059179dba75e23db804f8adb0bd0c2d9c67a7cd94cd967d82b1d4cd7c829aad77d6155d680f127d54ccf08d536a653d3ba2235d38ed2fdd2b63c82d2589f79d197135fd06099ad
  | 4, 7 => 0xff914edcff215a09fd03389bfc913bfffc1ea88ffbfcd863fbde8c12fb60b2e5fa5dcfc6fa350685f997be23f8afa2a0f738d0aaf72f7a01f6bac85cf665ce60
  | 5, 0 => 0x288ce2f427e2ab28278798d02758c0d52711cd0d26b844bb25ad74d4256fa020255ab57a2509bc7524c22e4f240cc31f23ef1c0723a3052c228bf0b9220e5d0021e0474021d24e8320a8b6391f31fcb91f2220d81e301c821bb889891aaa63431a96d7081a411d8b18e9f42318ab28231832edd818240be817c23ccb17a59d33166ea9ee15215a6e12c6d5b2129c5ee50c435b2b0be4c14b0b4641330a681e7f0a2ae00a08c725620878f25c07c32f8807960fda076e95f206fcceab06a66f400627f1d505aec84a059eaca205991575057bacc6055aa1be0517822b05141136031478d602c695bf01d0e9a701cb48de018e5e39016a4de00087284d00210aa6
  | 5, 1 => 0x54219e8f5411912754109fe8532b5f335304c38d50935f8f4ff4d9c64dcbef984c69c1934a2308a149e919d94944c277476dbf3746d2afcf45fa525445e9c29744d72cb14466607c43b8038e43a3f8ef429123094203b9e340c1173a408a94273fdd91ba3ee569453e9b5f803e5651943db5a91e3cf63bcf3c85ee653c364ee63c1ae2fd3bcd87eb3b1b10783aaf30593a403f3e3a3de1133a226a7b39dac1f839c6d72d3930e20c39154dd638e26d23384a6be537174d36365eb7c4361af19e361a9bdc35e80b86349834f73474322433deb247339eb231307e612d303c68732e6e48f42d5f230f2c9f76842be2ac072b5b3f952946614828e6e14f28cbfee5
  | 5, 2 => 0x7c787d547b8e09af7b65384e7b0c21a57b011f0d7af45a657aa51eca7a60abfb79776bbd79456019792339f378f6af6e78732ec177eb110777425b5d7636b00774c4a6e674621a99743aa77473c8a89a7389c727737bf4287347ae2e73405d95722e187b71f4b40271edcdf471d951ce712e6c3e7095e67f6ffe4fcd6f5511826e8d211c6e0336766d72f8c96c80cf916c7ebff56a24c89969866df4697468e36959c0d9673d149f6711b59a663536be64c831336409f60d63fd6a20614f591f60d1be145efa67a75cefd6c05cd0011e5c2fe15f5bd388955b300eda58f917e858e02e3958d58a1e5742d0c4570c43ca56b954635668687056131ba654fa46e7
  | 5, 3 => 0xa8c2a9a4a88796f3a81db383a7282995a608f363a4c5207aa4412185a2f373f0a2b8c26ca0a625549ee485dd9e9bb1fd9d30329d9d2d1d0b9b0958c799b04d8c9925e82a989d209b9887ffe19859365d983839db97c664c5979bcc8e977f76a1975759bf967276b495053f0694fcd50394d0ec81943955cf93d9c89992e99bb19273143390bb1c6e90b1433490ac6ec5908e392e8fe264bb8c7e90a78c745b578ae133328aa3fe3a8a703cc08a39c6fb8a346abd89f33a7d8921161488d0343288610c3388551bfb881c996487f3fd5387bb420e86a325fb859978978543eb2884be67b7835f174a8261c46680e9c9327f403e547eb86dee7d1b343b7cd7d893
  | 5, 4 => 0xdba4a1cddb0bd0c2d9d7842fd84cae73d5594eccd50b20d2d499efbfd37ef152d2ce3988d1e5437fd0d1560ad0ce950bd0c45fbbd0a65304d060a0b4d06099add001137ecee11d87cc6c9dc8ca385a47c8e6d4fec8b3dd91c861930fc7ff267ec7a8b442c756a35ac6f3c86ec6d3ab85c57d9b45c36a03f7c3460b76c31e918ec0b0cdb7bfeb12c7beb0b05fbd4d94dbbd3e59d5bc943c5fbbd10642bb925fc1ba433915b937db05b8f9e376b8d1e747b8b21efdb4f62270b4e5eae3b44e5431b3d7e747b1ed2b0cb175b5e3b0ebf1cbb0af6159af91a772af505d45ae556360ae1e8948ae1518d9acff733aacb9754cac579f66ac23420eaae90a74aa853b22
  | 5, 5 => 0xff914edcfd21ebabfc865e4afc826e9df9c0c0a1f8d4f5c1f820eba4f77d8387f576d2c9f53b28c1f50c5c0cf4bd6feff305b2e0f26e8dacf20f1266f20eb360f0759f16f06e60b1eef811cceecfaa21ed9d00c8ecd79b57eca4b400ec2b0a00e98629efe81682fbe7fa5c5de7811178e76859afe7599790e70b3b31e708c6d0e59cd5fee4fd9e1ce39cef1de2eadfbbe2c1c8a9e1e81000e11f9bbce09dd5a8e00c0c44dff7964bdef250b7de62406dddbe1c01dd0ced49dca93ac1dba75e23
  | 6, 0 => 0xfd21ebabf0759f16e708c6d0dca93ac1dba75e23d50b20d2d0ce950bd0c45fbbcc6c9dc8beb0b05fbb925fc1b8b21efdb4e5eae3b44e5431aa853b229d30329d9b0958c7975759bf8a39c6fb87f3fd536959c0d95efa67a75b300eda44d72cb13bcd87eb2b5b3f952711cd0d256fa02018e9f42315215a6e07960fda076e95f200210aa6
  | 7, 0 => 0xdba75e23
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888880000000080808080000000022220000222200002222000022220000888088808880888000000000000000022200000222000002220000022200000888888880000000080008000000000022222222000000002222222200000000888888888888888800000000000000022200000222000002000000020000000
  | 0, 1 => 0x808000008080000080800000808000022000000220000002200000022000000888888880000000000000000000000020200000202000002020000000000000880000008800000088000000000000022200000222000002020000020200000888888880000000088008800000000022200000222000002200000022000000
  | 0, 2 => 0x808080808080000080808080808000020202000202020002020200020202000808080808080808080808080808080822002200220000002200220022000000880088008800880088008800880088022222222222200000000000000000000880080008800800088008000880080020002000200020002000200020002000
  | 0, 3 => 0x880088008800880080008000800080022222222222222222000200020002000800080000000000080008000000000020000000200000002000000020000000888800008888000088880000000000022220000222200000000000000000000888888880000000088880000000000022220000000000002222000000000000
  | 0, 4 => 0x880088008800800088008800880080022222222222220200000000000000000888088808880888088808880888088822220000222200002000000020000000888088808880888080008000800080022220000222000002222000022200000888888888880888000000000000000020202020202020202000200020002000
  | 0, 5 => 0x888888888888000088888888000000022222222202000002222222200000000888888880000000080800000000000022000000220000002000000020000000888888888888888880800000808000020200000202000000000000000000000888888888080000088888888808000020200000000000002020000000000000
  | 0, 6 => 0x808000008080000080000000800000022222222222222222200000022000000880000008800000000000000000000022222222220000002222222222000000880000000000000088000000000000022222222202000002020000020200000888888888800000088888888000000022002200220000002200220000000000
  | 0, 7 => 0x880000008800000088008800880088022220000220000002200000022000000880088008800000088000000880000022202200222022002020000020200000880088000000000088008800000000022222222220000002200000022000000888888888888888888888888000000022222222000000002200000000000000
  | 0, 8 => 0x888800008880000088000000880000022220000222200002020000020200000888888888080808000000000000000022002000220020002000200020002000888080808880808088000000880000022002000220020002200000022000000880080008800000088008000880000020202020000000002020202000000000
  | 0, 9 => 0x808080808080000080800000808000020202020202000002020202000000000808080808080800080808080808080022222222222222000000000000000000888088808880888088008800880088022222222222222222020202020202020808080808080808000000000000000022220000222200002020000000000000
  | 0, 10 => 0x888800008880000080800000808000022220000222200002200000022000000888888888800880000000000000000020202000202020002000200020002000808080008080800080800000808000020202000202000002020200020200000808000008080000080808080808080822220000202000002020000020200000
  | 0, 11 => 0x808000008880000080800000888000022000000222000002200000022200000880088008800880088000000880000020202020202020202020000020200000888088808880888080808080808080822222222222222222200220022002200880088008800880000000000000000022220000222200002200000000000000
  | 0, 12 => 0x888888888080808088888888808080822222222222200002222222222220000888880808888808088888080888880822222222222200002222000000000000888888888800880088008800880088020202020202020202020202000000000880088008800880088008800000000022222222202020202020202020202020
  | 0, 13 => 0x8888080888880808888808088888080a20002002200020022000200220002008888888888880000888800008888000222222222222222222220000222200008800888888008888880088888800888a0202222202022222020222220202222888888888800880088888888880088022222200222222002222220022222200
  | 0, 14 => 0x888800008888000088800000888000022222222222022202222222222202220888800088888000888880008888800082020202020202020202020202020202888808088888000088880808888800022022202220022002202220222002200880088000800080088008800080008002020000020200000202000002020000
  | 0, 15 => 0x888888880000000088888080000000022002200220022002200200022002000888888888888808088888888888880822002202220022022200220222002202888080808880808088808080888080822202200222022002220220022202200888880008888800088888000888880022222222000000002220222000000000
  | 1, 0 => 0x88888800888888008888880088888802200220022002200220022002200228888008888880088888800888888008800022220000222200002222000022228880880088808800880088008800880220022002200220020000000200000000808888808088888080888880808888a2222020222220200000000000000000
  | 1, 1 => 0x888880808888808088880000888800022222020222200002222202022220000888800008888000088888888888888880000000222200000000000022220000888888008888000088888800888800022220000220000002222000022000000000000000000000088888888888888880000000222222220000000022222222
  | 1, 2 => 0x888088808800880088008800880088022002200220022002000200000000000888888888888888880808080000000022220000202000002222000020200000888888888880888088008800880088022220000222200002222000020200000880088008800880088008800800080022222020222220202020202020202020
  | 1, 3 => 0x88000000880000008800000088000202000202020002020200020202000200800080008000800880088008800880222222220000000022222222020202028888000088880000888808088888080a2002200220022002202220222022202888888888080808088888888000000022222020222200002222000022220000
  | 1, 4 => 0x8888880088888800000000000000000222222220000000022222200000000008080808080808080808080008080800222222222222220022222222222222008080808880808088808080888080808a2220022222200002222002222220000808880888080808080888088808080820202020002000202020202000200020
  | 1, 5 => 0x888888888888888888008800000000022222222222022202020202020202020888800008888000088880000880000020202020202020202020202020002000888888008888880088008800880088022222200222222002222000022220000888080808880808080808080808080820202020202020202000000020000000
  | 1, 6 => 0x80008000800080808080808080808222222220000000022222222002200228888000088880000888800888888008a0202020202020202022202220222022888888888800880088888888000000022202220202020202020202020202020888888008888000088880000888800020202020202020202000200000000000
  | 1, 7 => 0x8800880088008888880088008800888a0202020202022222020202020202222880088888800888888008800880088020202222202022222020202020202020880088888800880088008888880088020202222202020202020222220202020808088808080888080808880808088822002220220022202200222022002220
  | 1, 8 => 0x888888008800880088008800880088022222020202020202020202020202020880088008800880088000000000000020202020202020202020000000000000888888888888888888880000000000022002200220022002200220022000000808080808080808080808080808000022222222222222220000000000002222
  | 1, 9 => 0x8000800080808080800080008080808220000002222000022000000222200008800880088808880880088008880888202000002222000020200000222200008000800088008800800080008800880222222220000000022222222000022228800880088008800880088888800888a0202020202020202020222220202222
  | 1, 10 => 0x88008800880088008800880000000002020202020202020202020208888000088880000888800008888888a20022002200220022002200222222228080808080808080808080808888888a2000000220022002200000022002200808000008080808080800000808080820202020222022202020202022202220
  | 1, 11 => 0x800080008000800080008000800082020202020202020000000000000000888888888888888808080808080808082020202000000000202020200000000888888880808080888888888080808082000200020002000200020002000200880888088808880888088808880888080000000222200002222000022220000
  | 1, 12 => 0x8888808000000000888880800000000000002020000020200000202000002028000800080008000000000000000000222222222000200022222222200020000888088808880888088808880888088a2222222222222222220222022202220888088800000000088808880000000022222220222222202222222022222220
  | 1, 13 => 0x80808080808080a02020200000000000000000000000008880888088008800888088808800880020202022222222202020202222222228800880080008000880088008000800222222222222222222222222202020200000000008080808000000000808080a2222222222222222222202022222020
  | 1, 14 => 0x880000008800000088000000880220022002200220000000000000000888888888888888800880088008800880220022000000000022002200000000888888880088008888888888008800880200020002000200020002000200020808880888088808880888088808880882020202020202022222222222222222
  | 1, 15 => 0x8880888080808080888088808080808220022000000000000000000000000000088008888888888008800888888888a0202020200020002020202020002000888888888888888888888888880088000000000002200220000000000220022888888888888888888888800888888022222200000000002222220000000000
  | 2, 0 => 0x88880000888800000000000000022222222222222220000222200002222000088880000000000008888000000022222222000022222222222200002222000088000000880000008800000088000002020000020200000202000002020008800880088008888888888888888880000000000000000022002200220022
  | 2, 1 => 0x88880000888888888888888888880000000000000000000222200002222888888008800880088888800880088022222020202020202222202020202020888800000000000000000000000000000002222222222220000222222222222888888888888888888888888888800000000000000022220000000000002222
  | 2, 2 => 0x8888888800000002222222200000000000000008888888888888888000000008888888a2220000222222222222000022222222000000008800880000000000880088022002200222222222200220022222222000000008080808000000000808080820202020222222222020202022222222
  | 2, 3 => 0x88888888000000022222222000000002222222222222222000000000000000088880000888800000000000000000002200220022002200880088008800880088888888888888880000000000000002020202020202020808080808080808088888888888888880000000222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x20a049834180b302004066010401cc0c0501980802003
  | 3, 0, 0 => 0x304c0a07401168020a407804040b407808241440103802534031644009401054024740083c68334011289208401168b20a40103c02444078041c1940a838241840a964ac094010041c3740985434194
  | 3, 0, 1 => 0x7004040c40983c5e0d4010041c0a403004960740a808243d4008081c1640985424184010041e2c400810041d40a868043a4010940224400808081040083c04144030088a1f407004044e40a8381a1b4
  | 3, 0, 2 => 0x98541a48407804043a401128020840a808980e4098541a6440a8100209401038023c40a808245d4010049646409808245c4031243e074098541a1b4010042a08409834c01b4078041c0740083c04414
  | 3, 0, 3 => 0x1010021f40780426314098088a464008081e0e40983c342d403004b60940985424194078040430407808240e407004045040a8385e0d4008089e3d401004260a407804043e4078041c3140986804324
  | 3, 0, 4 => 0x1040020a40103c0243401038025140083c683b40083804174008a4800e4010ec020a40983c041240a868ba194010380254401010021e40a84c1a58409868b8194008081c4d407008241740104002084
  | 3, 0, 5 => 0xa838041240103c02424008a4500e40083c5c0e4030540a09401018022340080820224070040432403008aa20400808081c40101002204008081e114099248c07401004103740a808aa5640083804524
  | 3, 0, 6 => 0xa834c21b40309402034078380209407004044f40a834360b4011000208409834360c409834c41b40a848301440a8383438409810020740983c34194008081e2740083c1c2d409854342d401004b6564
  | 3, 0, 7 => 0x1004142c40100410204010ac540e40a834c61b40a8045c0e400808180b4078041c3840983c24184010043e0a40a8383419403034c461400808265f40a84c3438409808244f4010180a1e40103c023f4
  | 3, 0, 8 => 0x7838720d40984830174008082a5e407804043d403008421040983c1a1b4010041e0840103c6c354098084c0f40104c02574
  | 4, 0, 0 => 0x1004265b052804040e34059402020a9e81ca06010540297509854020236a84c0202301b5404010a84c10a010a838cc185030541a3930a8080c100096d426020a80530a060119c021f509854040d0da854040600b094020f0103868a000985434194
  | 4, 0, 1 => 0xa838040109283c1c01010e5404130d1b0b8a020300426b450083c04660a28081e010317540413030ac54a01098082acc5098182a0117284c1e010106d404060085534a0203054027e5008540413672800020240839026150306832a010305404275
  | 4, 0, 2 => 0x10181e010fa8041e0209a294020f0980868a060a84d5e0d5000040404082000020f0105100202031e838a01010182a7c509854cc120c28540c0e00825404150d1b0baa010103c267b50105402592b28182a390698d404060981494a020084c2a0a5
  | 4, 0, 3 => 0x4040f43a0040c25010754040f0700512a0109854042250105402061fa8040c0f348ed404060096440a0109854cc1850004c2a120c2004041507251426060a8045aa01010184a1050304c024903a84c0c15009fd404060085496a1300808da4f5
  | 4, 0, 4 => 0x98080c0162281826010134d404152c968aca010104cf20f50303c020230a8080c4a0092d40001010382c8020300426375008080c040828042a02520394020f0101828a01010541e0e5008081e8607280802131015940215010197ea130303c720d5
  | 4, 0, 5 => 0x104c0c2b24a84c2a1a3606540406249283ea130a80404d550103c024a0728081e010995940c010a87c0ea1507004041b50103802062e2804040f09839404060083950a15030041c38501018020f41284c1e0103065426150901830a020980492465
  | 4, 0, 6 => 0x98541e02092818041300ac94260f0d0081aa020084c0c5350a808cc012ea8080c592d0814260233004b8a02098042a9b5008080c0e0b284c040600b19404060987892a01010540c6e50084c080220280026150686d00c150084c12a00010042a084
  | 4, 0, 7 => 0x304cce0103a80802150302140415030d86aa060a89402095008080c170a2808260f00a354020e010542ea010103cd00e5098182a0213280802150f919402020aa7c1ca0209805000f503038020231280404250783940c0f00808c6a01011d01e0e5
  | 4, 0, 8 => 0x983c020217a8040c15011c940202031ec38a130a8080cc050084c1c020ba80802152582142a06070e41aa020a8054e0e50084c040668a8080c0f2d165404150700556a01010381e045098040c022728540202030f540415030d8b2a130a8340c1b5
  | 4, 0, 9 => 0x10040c152228541c0103065426150080836a020a804345d509808ce01232808260103171404010a91858a060105402965010182601542800040109829002020a9e41ca150304c023850104c021a2e2804040f031ad402150300976a01010541e115
  | 4, 0, 10 => 0x100426060528080c100092d426150130c34a130a998021950304c04452528080c150f16540215030d066a060a80404d750083c04660728040406098594041500838aca02030043e5b5008081e1308a804040f420394041500818baa020983cd81a5
  | 4, 0, 11 => 0x4040f07204c0c0f0081d42a060080816a02030042a1f50104c1e01482854040609051426060080818a130105402485010540c015ea81826010135942a0e0d0081aa150304c02a650305404af2ca8182601011894020f0700876a060990002605
  | 4, 0, 12 => 0x85404060a2818041300ac14041502004b4a0203004263c50a84c1c0209284c2a18009b540c130a8e41aa06098e41a605008182a691da8080c0107a0d40415070051aa010104c080f500808200f0728082a0e00aa9402130a808e6a020303802205
  | 4, 0, 13 => 0x305404552d28041c023305d42a01011b47aa010300826cf5098082a01492808021524821404010a81858a010103c0c0e50a838020217a84c2a010d065404130083c8ca0207804340e503054020230a84c1e0233049402130300974a150304c044c5
  | 4, 0, 14 => 0x84c1e02462808020f1503940c13249280ea010983c046650004c1e020920082a0e3606940406128043ea020a804265650304c2a9506a80404130a9d540202078a41ca130a8040cca50104c0206642808260f15869404060a80504a130a8040c195
  | 4, 0, 15 => 0x98040406282804040609a8d404060084c40a020a8386c1a5010544a012b284c2a0617835404150084d6aa060a804046350304c2a0210a81802023018d404062d164b6a060985402035000041c020ba0080c01072a542a02030058aa0203094021e5
  | 4, 1, 0 => 0x10182a5a2ca8040415020394020207a041ca00008081e11401128920607280404650783940c130091480a0209924944650101802135ba84c1e020304940215030380ea010305404715008082a0620a83c1c0101035402020a9a01ca13008548c075
  | 4, 1, 1 => 0xa81802021d28182a6900825404010a8388ca01010940c1c50a80826012c28541c0233049402020a818d6a010104c0c0f5010184a011028041e0e011a54020f010601ca020983c021a5008080c155c28182a012a8ed404062d004b6a01070080c175
  | 4, 1, 2 => 0x305402026a28042a0e0123142a060083862a0207804d80e5008541c023328002a0e01049004060980552a0209854027750084c1e0247284c2a1a011b5404130a9b034a130a8e41a6d50304c049524a804040607845426150084830a010104ce00f5
  | 4, 1, 3 => 0x304c021503a818260103981402150980944a0200818265450080820063d28082a131b06940202031a8d6a060104c02ae501054020664a8040c13012854261500864daa0207804920e500818260226a8040c020ab3542602030482ea15008080c3e5
  | 4, 1, 4 => 0x81e0e44a004040f3284542a010300860a01098080c1750084c0c292028080c1500a0d426150083436a15070080c125010181c012da81804400092d4040f008386ca010104c2a0450a8080c0163a8080c1325125402020304d72a010104cca0f5
  | 4, 1, 5 => 0x85430660a284c2a066183542a02098055aa01010540c0e50081826025028042602032f940c0e00808c0a0209810024a50104c02152328041e0220039404150700434a010104c0c52503054760131a8540202319b54020f0700910a02098040c515
  | 4, 1, 6 => 0x8081e7a072804041537839426060080864a1307804046d5008082a8e0728082a011503940401078ac1ca150304c023150304c4a0103a808260600af140406098054aa010a808520e50104c2a2b0d280802132c82940c020a80522a06098041a625
  | 4, 1, 7 => 0x101802132da8041e0209a2d40413128048ca020084cac3750300826015628042606148a1404060a814b4a13030041e2e50305402135b2804040e031a940c1500834c2a010300826d05008081e1342a818264000a654020f0119c1ca130a86804195
  | 4, 1, 8 => 0xa804265604a818260101181404010a81886a020985402245008540c341da804040f1403940c150096412a0109808fa0f5008081e0e43a8042a02033494040103170baa01030082acb50103c1c012ca8080c01258814040f008386aa130a8080c125
  | 4, 1, 9 => 0x9818020f16a8080c012487d402020305422a020303c024b50099c800607284c02023106d40202078701ca0103008ec1050080820063da8080c010aa7540c151d80566a150104c02b150085408021da84c040600b0542a0234804aca010101826155
  | 4, 1, 10 => 0x83c04130a281826010aa7140413078051ea1507004046d50083c040e19a81804690088142615068e436a060084c4009509854301a06a8182a010498d402020205420a010a83c041450a804041b05a804260f3306140c020a80526a1300808360c5
  | 4, 1, 11 => 0x303c021304a85402062e86542601010189ea02030040a105010042a062128042a0e0122d4260f0100424a1300818b8195008081c150b28081e01098d540c152c96812a1500808c21b50985424020c28040413031a94000107839108010101026105
  | 4, 1, 12 => 0x818266720284c2a02091b540c021d804b6a130a80404d8509854041236280426183305d40c0101188c2a010104c1c165008081e0e3da84c2a18008bd402021281020a0609854027850103c1c012d2804041303279404062512496a060983472625
  | 5, 0, 0 => 0x10182a5a0096580c150104c02fb60985402021c86d80213030081e2860080826060ac09800020a8181c895008080c15328458261501060021a60304c2a0200c5580c150084c04096008182a0209c4d80415030041c3660080826060aa0580406098042aef6010181e010996580202098182a656
  | 5, 0, 1 => 0x304c2a0200c59804130a8040c6c60104c2a6c0086980c130080872626008080c1307871802020304c2ae36008082a4003039800130a804046d50105402132d15980406098042b1960000826154222540406098042af06008182a02099a5802130a8080c186008540c0e0122180c130085404996
  | 5, 0, 2 => 0x10540c13008d9802150104c0c8b6008080c130a859804060a804270060104c0c1500ba1802020a84c0c856008082a670303980001098181e885000080c154322540413008182a5c60101826010a925802060985404db600854040609c3582615008080c6d60084c2a0203429804060084cb4206
  | 5, 0, 3 => 0x84c0c15011f580c13008082a6260080826060ab99802020a8181c876008182615012218000109854cc18500004040612841400020304c2a895010540206099758040607804265a6010540c0e0096580002030042a4b501018264a0092580415030041c356008182a0209bf580c150080872616
  | 5, 0, 4 => 0x304c2a3901035800010103c260e5008182a69010ed802130a9980c18600818041509bad8040600854261f6008080c0e0a87180c130a804051e603054263b0083580001010541e0e50305404130095582615008081a6d60081826020a901802020304c2af2600818261501371800010104c0c705
  | 5, 0, 5 => 0x8540c02070cd80206098082a676008082a0f03039800060a804260950081826020abb1800020304ce88950084c04060ac31802020304cd0166008080c15099e9804060084cb25b60304c2a010147d802060a9a4263b601018261500879804060985402e560104c0c15008ad8040600854941f6
  | 5, 0, 6 => 0x10182a0109965804060a84c02f66010540c13008d58020207818260e60084c2a0f011998000109855088850081826250110182615008180419603054020209985800010a8181c885008182615013858021501018261460000404130320540c150104c02af60104c02150323d802060a84004696
  | 5, 0, 7 => 0x40c1543221404130a8040d1d60084c04150325180215030081c3460305402020998d80202098540c1c6008182a0209c49804060084c2a206008080c0e0a9ed804060a804271c60084c0c15010a18041503038025a6008082a0609a1d80c130119c024a609854040600849826060780404396
  | 5, 0, 8 => 0x98540c1800835800010304c2a885010182a5a09965800010101826165008540c13010cd802150304c04a460080826060a83d800020a8040c5d5008080c0f09a19804130a83c021a6008082a6809839800130a804041b50104c0c0f00a2580002098040c5c501018261000925802130a81805056
  | 5, 0, 9 => 0x81826020ac458000609854720d5008182615011d98000103054d23b5008080c130a9ed82a06070040439600000020207839002130305404e76010182a010996980002030042a1f500854040633051804130303c024a60985402020306d800060980404625008082a06099ad8040600854924b6
  | 5, 0, 10 => 0x84c04060a85d8020207818266860304c02150101d800010304ce8885008082a130327d800060a8040461500854041303229802150304c0434601018264a0a925800010a8080c1450080826650a83d80c15010ec02596008080c1509b6580202098940c0f60080826740303d802150983804666
  | 5, 0, 11 => 0x82a0109959404150304c02a7603054041300bf980001010540c8750304c02152501d804150303802896000040415421ad400010104c1e845010182a1000965804150081826ab60104c2a0600c1d8020609840046760004c2a010306540c150084c04b3600004040f03039404060a894025a6
  | 5, 0, 12 => 0x8082a06421ad802060985404e4600808260f03211802020a818260e609854040600c25800060a8040463501054260e00869804060a804271b60304c2a4000835804060985402056008082615031e5804130a81803066008082a0609c0d800010983c04665008082a8603039802060104c2aff6
  | 5, 0, 13 => 0x10540206361758020607808263b60304c2a010145d80c130a80405186000080c152d1654041300818d85c600004040607a1940213078080c66600004041534039402060a80826fa6010042a4a0303980c130a80404396010540213031598000203004262050104c02152511980202098544a046
  | 5, 0, 14 => 0x104c2a0103235802020a9a00c0e60304c041500a5580202098400c0f6010540213032a9802150304c04f86000040415031ad4041303054028060000404130303d402060a84c04f4609854040600c2d800020983c021a5008082a2503039802020a9d00c0e60101802130a96d8261503068040d6
  | 5, 0, 15 => 0x1826154422540213030081e2960305402020698d80001010540c9f50084c04063305d80c130110002496098540206010bd800010a838046650104c1e0103069802060104c2afc60304c02020a98180001010541c845008080c1509a198000209854d81a501018261500a2580c130105402ee6
  | 5, 1, 0 => 0x40415432114261500818d81960080826060a9a980001098080c175008541c0203199800010104c2a0450084c2a0203421800020304c944950104c0c01078a9800010104cca0f5008080c150984580406098042b1a6008082a0e0321180006098042a0750104c2a6c0306980406098042a4a6
  | 5, 1, 1 => 0x104c2a010343d8040609894024a60000404130aa1140202098540c04600808260607a05802020a8400c0e60080826650303d80001010540c0e50000826010a919400020a838021a50104c02060aa418260607804040d6008082a06099a18021503038043b6008080c130a895802020304c2a746
  | 5, 1, 2 => 0x80c010996d40206098082b1060080826150321180c1301054024560305404690096980206098082ae960305402132d02580413008540c46600818266701101802060105426ed6010541c0103069802020304c2adf609854040633049802060999c2a406008181e02099a580213078080c186
  | 5, 1, 3 => 0x8082a0609bdd800060980404605008182a13013cd826150101802c36010182a0109c05802060a808263b60104c0c0f00925800010104ce88450084c2a020323180c130105402ea60104c1e01031b180001010182a8650084c2a0203199800010104d086a500004047403039400130a8080c125
  | 5, 1, 4 => 0x404063a219404060985402dd60304c2a3900835804150304c02f960084c0c0f01221802060a894043b600008260607a2540001010182a115008082a65030398020609854041d6010182a1300bd58020209819086a60104c2a010343982a0607004040d6008080c130a841800010101826155
  | 5, 1, 5 => 0x40406099d14040600854264b601018261500b89802130a99804186000040413031a9402130305404296008082615031c1804060985402de6008080c250a841802130a8080d146008082615033818021503038046960084c2a060141180215070080c1860084c0c0f01101804130a8040c1a6
  | 5, 1, 6 => 0x40c133390140c130a804040d60304c0202069818261501198026c6008082a0f09839804010a9240c0e6008080c130abc5802130303c04676008080c13079e9802020305426da6010541c01031b180202098540c6f60084c0415032398041303054022a6008080c250984180413030041e2b6
  | 6, 0, 0 => 0x404130303d40c130a80404396008082a0609839804060a804265a6000040c130aa2140202098182a0f6010182a010996580206098082a6760081826020a901802060985404886000080c130aa2540406098042a4960104c2a01031b1802060a808266960084c2a020306180202098182a656
  | 6, 0, 1 => 0x40406099d1404130a8040c1a6008080c130a841800010101826155008182a02098ed80001010182a8650084c2a020319980202098540c8460000404130aa1140001010540c0e5008082a06099a1802020304c2a256008080c130a9d180406098042a4a6008080c1509a19804060985402896
  | 6, 0, 2 => 0xc130a804040d6
  | 7, 0, 0 => 0x10101826155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xda0e03e0f1f8000003c0f000180003ff0ffc00000000c
  | 0, 1 => 0xc0d00300e000000000c00003000000c0d0031c000300e
  | 0, 2 => 0xdad180d8d198dad0031ce1e31cee0000018318e18018c
  | 0, 3 => 0x1e018cffc18c00018000000ce03e00e00000003e00003e00
  | 0, 4 => 0x1831cef980001fbdefe0000c1f818c003e0f1f800019818c
  | 0, 5 => 0xe03ff0003ff0000c0000000cffcc0d000000003ffd000c00
  | 0, 6 => 0xcfff00e000000003ffe003000000c0d003ff00031c0
  | 0, 7 => 0x31ce00300e00300e1e0c0d0031c000300efffff0003000
  | 0, 8 => 0x300ee00c0d19800018018c19b00e18300e00318e000da0
  | 0, 9 => 0xc0d000da0180dadfe00001fb1ceffcdad198000e00c00
  | 0, 10 => 0xc0de0300e1e000018018c180c0d000d8d000dad000c0d
  | 0, 11 => 0xc0f00300f1e300e198c0d1f8dadfff1ce1e0000e03000
  | 0, 12 => 0x19bffde03ffff9bfafe03e001e31ce198da01e31c0198dad
  | 0, 13 => 0xe67e5f06304ee03e0ffffe0f1ff1fe1fcdfd1e3ffefe3fcf
  | 0, 14 => 0xe03c0f1fbfffe07e1fe67252e03e5f1e33de0631c2e03202
  | 0, 15 => 0x3fa01e318ef9bfff1e71de19bdaf1e3dcff83f8f003de0
  | 1, 0 => 0xffcff1e1ce31e1fe3f1fc1f01e31ce1e000cfff3f2f98000
  | 1, 1 => 0xf9be0fe03fafe03fffe0000fe03fcf003e0e003fffffc00f
  | 1, 2 => 0x1e31ce1e0180ffcda0003e0d1fb1cee03e0d1e31ccf98dad
  | 1, 3 => 0xe00e01018c2d0631ce003ff2e03e5f1e33de19bff0e03e0f
  | 1, 4 => 0xfe0000003fc0198d8dfe3fff19cdbde03e3f198fbd018da1
  | 1, 5 => 0xfff1c01f8dade03e0e198dacfe31cefe3e0f198dad19800c
  | 1, 6 => 0x18dad003ff1e03e3f198fbd1e3ff0198dade03e0f198180
  | 1, 7 => 0x1ff1ce1fcdad1ff1ce1fcdad1e31fe198dfd1f8ded1fb1ee
  | 1, 8 => 0x1e31ce198dad1e3000198c00fffe001e31ce198dadffc000
  | 1, 9 => 0x19818de0300f1fb1cfe00c0f1e018e003ff01e31fe198dfd
  | 1, 10 => 0x1e31ce198dade03e0f1e31cf198daf1e300e198c0d1f8daf
  | 1, 11 => 0xe04210e64000fff252003250e67ff2063042fe73dee03e0f
  | 1, 12 => 0x3fa0064050180000183ffce7fe73fffdef003de0ffbfef
  | 1, 13 => 0x32520000001e3deefff25f1831ccfffffde64002ffffaf
  | 1, 14 => 0x1c030e1c000ffce31000e30e1fff1018c21f9cfbde67fff
  | 1, 15 => 0x19bded000000ffce3f180dacfffffee1c001ffffcf003fc0
  | 2, 0 => 0x1fc000ffc1f00001f01ffff01e01c01981a0e1ffff000e31
  | 2, 1 => 0x1fffff0001f01e3fce19bfad000000ffc1ffffffff1fc000
  | 2, 2 => 0xfffc000ffc00ffffe0f1e000efff1cf19800dffcdaf
  | 2, 3 => 0x3ff0003fff003e0f0031ce1e3fff000dad19bfffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x957ff4eabe8f7fa96b6abc8f957ff4957ff4ffeb7b6abc8f
  | 0, 1 => 0x289c8d4a348e956b70289c8d4a348e6abc8f957ff46abc8f
  | 0, 2 => 0x399dad389d8d399dad5e35ce5e35ceffeb7b5a358e18158c
  | 0, 3 => 0x5e35ceffffff10158408148ceabe8feaaa0b957ff4803e84
  | 0, 4 => 0x5e35ceffeb7b7fbdefeabe8f7fbdefeabe8fffeb7b399dad
  | 0, 5 => 0xffffffbdfffd957ff44a348effffff288809bdfffd001c84
  | 0, 6 => 0x289c8dffffff4a200adf7ffe003484bdfffddf7ffe5e35ce
  | 0, 7 => 0x4a348eca3e8e5e35ce7ebdcf1435c4df7ffeffffff957ff4
  | 0, 8 => 0xeabe8feabe8fbdeb795a358e7bbdaf5a358e5a358e111da4
  | 0, 9 => 0x399dad399dad399dadffeb7b7fbdefffffff398929eabe8f
  | 0, 10 => 0xeabe8feabe8fdf6b7a389d8d389d8d389d8d289c8da8be8d
  | 0, 11 => 0x6a9c8f6ab48f5e35ce399dad7fbdefffffff5e214aeabe8f
  | 0, 12 => 0xbdfffdfffffffbbfafffffffdf7ffe399dad5e35cebdfffd
  | 0, 13 => 0xeefedf4e34ceffffffffffff5f75fe3dddfddf7ffefebfcf
  | 0, 14 => 0xeabe8fffffffeafe9fc66252eefedfde77de5635c6c22202
  | 0, 15 => 0x957ff45e35ceffffff5e75de7bbdaf7ebdcffabf8f957ff4
  | 1, 0 => 0xb5cb71a1ca31ebfebf1541707ebdcf5e35ced76372fbab2b
  | 1, 1 => 0xfbbfaffbbfafeabe8f6a800bfebfcfca3e8e0014846a800b
  | 1, 2 => 0x5f3dee5e35ceffffffa8be8dffffffeabe8f5e35cefbbfaf
  | 1, 3 => 0xa08a01299cad4634c6957ff4eabe8f5e35cebdfffdfbbfaf
  | 1, 4 => 0xfeab4b957ff4399dadffffff39ddbdebfebfb9dfbd319da5
  | 1, 5 => 0xffffffffffffeabe8f399dadfebfcffebfcf7bbdaf399dad
  | 1, 6 => 0x219ca5957ff4eabe8f399daddf7ffe3dbdedfebfcf399dad
  | 1, 7 => 0x5e35ce399dad5f75fe3dddfd5f75fe3dddfd3d9ded5f35ee
  | 1, 8 => 0xde3fceb9bfad5e35ce399dadffffff5e35ce399dadffeb7b
  | 1, 9 => 0x38958d6ab48f7eb5cf6a9c8f5a158e957ff45e35ce399dad
  | 1, 10 => 0x4a148e28948deabe8f5e35ce399dad4a348e289c8d7b9daf
  | 1, 11 => 0x804210c66252ffeb7b846250d77ff6462042de77de6a948f
  | 1, 12 => 0x913fa40440501801089d7ffce7ea73ffffff153de4ffbfef
  | 1, 13 => 0x1109205f3deeeee25b1c35ccffffff420002ffffff
  | 1, 14 => 0x14030a1ca31ffeb7b814a30b5fff5218821b9dfbdc676d6
  | 1, 15 => 0x3dbded142140ebca3b191dacffffff208001ffffff943fc4
  | 2, 0 => 0x154170ffeb7b154170957ff4140140110120a1deb5000000
  | 2, 1 => 0x1555f4000000de3fceb9bfad802a007fc17bffffff000000
  | 2, 2 => 0x6a800bffeb7beabe8f4a000a7eb5cf2880097b9daf
  | 2, 3 => 0x1484957ff40014840014845e35ce001484399dad6a948f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c0 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c0 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c0 goalM u ys) : RunD dom_c0 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c0 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 64 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_64 : ∀ i, 64 ≤ i → i < 80 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_80 : ∀ i, 80 ≤ i → i < 96 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_96 : ∀ i, 96 ≤ i → i < 112 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_112 : ∀ i, 112 ≤ i → i < 128 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_128 : ∀ i, 128 ≤ i → i < 138 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 128 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 138 → Z 3 i = true := (range_split z3_0 (range_split z3_16 (range_split z3_32 (range_split z3_48 (range_split z3_64 (range_split z3_80 (range_split z3_96 (range_split z3_112 z3_128))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_448 : ∀ i, 448 ≤ i → i < 464 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 448 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 464 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 (range_split z4_48 (range_split z4_64 (range_split z4_80 (range_split z4_96 (range_split z4_112 (range_split z4_128 (range_split z4_144 (range_split z4_160 (range_split z4_176 (range_split z4_192 (range_split z4_208 (range_split z4_224 (range_split z4_240 (range_split z4_256 (range_split z4_272 (range_split z4_288 (range_split z4_304 (range_split z4_320 (range_split z4_336 (range_split z4_352 (range_split z4_368 (range_split z4_384 (range_split z4_400 (range_split z4_416 (range_split z4_432 z4_448))))))))))))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 368 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 (range_split z5_80 (range_split z5_96 (range_split z5_112 (range_split z5_128 (range_split z5_144 (range_split z5_160 (range_split z5_176 (range_split z5_192 (range_split z5_208 (range_split z5_224 (range_split z5_240 (range_split z5_256 (range_split z5_272 (range_split z5_288 (range_split z5_304 (range_split z5_320 (range_split z5_336 z5_352))))))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_c0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c0 roots_c0 goal_c0 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c0 goal_c0 := by
    have h0 : isConstB dom_c0 goal_c0 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c0

theorem low_c0 : Lower dom_c0 roots_c0 goal_c0 8 := S_c0.noCircuit

def dom_c1 : Nat := 0x88888888888888888888888888888888
def goal_c1 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c1
def pairsG : List (Nat × Nat) := [(11, 75), (15, 31), (15, 79), (19, 83), (23, 31), (23, 87), (27, 31), (27, 91), (35, 99), (39, 103), (43, 107), (47, 63), (47, 111), (51, 115), (55, 63), (55, 119), (59, 63), (59, 123), (67, 75), (67, 83), (67, 99), (71, 79), (71, 87), (71, 103)]
def r1sG : List Nat := [11, 15, 15, 19, 23, 23, 27, 27, 35, 39, 43, 47, 47, 51, 55, 55, 59, 59, 67, 67, 67, 71, 71, 71]
def r2sG : List Nat := [75, 31, 79, 83, 31, 87, 31, 91, 99, 103, 107, 63, 111, 115, 63, 119, 63, 123, 75, 83, 99, 79, 87, 103]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c1.map (· &&& dom_c1)
def goalM : Nat := goal_c1 &&& dom_c1
def NN : Nat → Nat
  | 3 => 6
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe7b3301cf3b7d28abb68b36a5af1a56799e55be6cbe7b7e
  | 4, 0 => 0xf8645b0fe19c62e2590ed75d587fca695319edf74c9d9a330d476cc2
  | 5, 0 => 0x5319edf7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800800080008000800088008800880088008800880088008800808000008080000080800000808000008888888888880000888888888888000088888888888888880000000000000000888800008888000088880000888800008000800080008000800080008000800088888888880088008888888888008800
  | 0, 1 => 0x88888888000000000000000000000000888888888888888880808080808080808888888888880000888800008888000080808080808080808080808080808080888888888800880088008800880088008888000088880000808000008080000088888888000000008888888800000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x823742b3a43210436544863946b3c4
  | 4, 0, 0 => 0x38625536b2458263d53826153826b526b3e532b605
  | 5, 0, 0 => 0x3826b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1806031cc700c03003fff8fc000003e0f800180603ffc7
  | 0, 1 => 0xfcda3603e0f8e0da36031cc700c03003ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x275cd7275cd741c872dbfffafeb7ad4be8fa215856b7ffd7
  | 0, 1 => 0x92b700ffffffdbfffae1da76b7ffd74be8fa93ff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c1 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c1 goalM u ys) : RunD dom_c1 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_c1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c1 roots_c1 goal_c1 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c1 goal_c1 := by
    have h0 : isConstB dom_c1 goal_c1 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c1

theorem low_c1 : Lower dom_c1 roots_c1 goal_c1 6 := S_c1.noCircuit

def dom_c2 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_c2 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c2 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c2
def pairsG : List (Nat × Nat) := [(11, 75), (19, 83), (25, 89), (27, 91), (33, 97), (35, 99), (41, 105), (43, 107), (49, 113), (51, 115), (57, 121), (59, 123), (65, 97), (67, 75), (67, 83), (67, 99), (73, 75), (73, 89), (73, 105), (81, 83), (81, 89), (81, 113)]
def r1sG : List Nat := [11, 19, 25, 27, 33, 35, 41, 43, 49, 51, 57, 59, 65, 67, 67, 67, 73, 73, 73, 81, 81, 81]
def r2sG : List Nat := [75, 83, 89, 91, 97, 99, 105, 107, 113, 115, 121, 123, 97, 75, 83, 99, 75, 89, 105, 83, 89, 113]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c2.map (· &&& dom_c2)
def goalM : Nat := goal_c2 &&& dom_c2
def NN : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc59571d62bafdd0e8955a7
  | 4, 0 => 0xef495a7bcc937dd9668e41b03f9e914327a70045210d1ab120a3aff10a2e6662
  | 5, 0 => 0xcc937dd9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a000000008080808080808080808080808080808a000a000a000a000a000a000a000a00a0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a0a0a0000000000000000a0a00000a0a00000a0a00000a0a0000a0a0a0a080808080a0a0a0a08080808a0a0a0a0a000a000a0a0a0a0a000a00
  | 0, 1 => 0xa0a0a0a000000000000000000000000a0a00000a0a00000000000000000000a000a000a000a0000000000000000008080808080808080000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x321043604435144
  | 4, 0, 0 => 0x3267053725657253857263953257153567452563b57563a5
  | 5, 0, 0 => 0x372565
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc00eaab1c333780ffeffc00380f0e03bfec70ffd
  | 0, 1 => 0x3800001c00000e000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x927fc09eaab5cb337edffeffffffa4f0eb7ffef7bffd
  | 0, 1 => 0x927fc3a4f0e5cb3349eaab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c2 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c2 goalM u ys) : RunD dom_c2 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_c2 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c2 roots_c2 goal_c2 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c2 goal_c2 := by
    have h0 : isConstB dom_c2 goal_c2 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c2

theorem low_c2 : Lower dom_c2 roots_c2 goal_c2 6 := S_c2.noCircuit

def dom_c3 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_c3 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c3 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c3
def pairsG : List (Nat × Nat) := [(15, 31), (15, 79), (21, 85), (23, 31), (23, 87), (29, 31), (29, 61), (29, 93), (37, 101), (39, 103), (45, 61), (45, 109), (47, 63), (47, 111), (53, 61), (53, 117), (55, 63), (55, 119), (69, 85), (69, 101), (71, 79), (71, 87), (71, 103), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [15, 15, 21, 23, 23, 29, 29, 29, 37, 39, 45, 45, 47, 47, 53, 53, 55, 55, 69, 69, 71, 71, 71, 77, 77, 77]
def r2sG : List Nat := [31, 79, 85, 31, 87, 31, 61, 93, 101, 103, 61, 109, 63, 111, 61, 117, 63, 119, 85, 101, 79, 87, 103, 79, 93, 109]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c3.map (· &&& dom_c3)
def goalM : Nat := goal_c3 &&& dom_c3
def NN : Nat → Nat
  | 2 => 3
  | 3 => 15
  | 4 => 47
  | 5 => 33
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xebe8d519ea002e2b3cc867ef
  | 3, 0 => 0xffe2458ef994ca9fd60225c9b7ce2cbcb5a45cdcab426086a374f6509ff80a6d8b9bcf028480191f81763e6f7ed6e57e7b5d416d6e1b2c0e1c7be41f
  | 4, 0 => 0xff3893d9fa3597e7df95c1bede0e36c9d7e3333dd27d56cbceb43229c72ffbb3c57a2242c26a975ab5b5a1f9b388799ab120ebd6af7306d0adeb5791abbb0f64ab8ceb80a374f6509132a47c904558d18f2233f58e24a105890936f38480191f70016eb46c00ff856b4f4b326433954f5cf9ae8453fe341e509b1e4f4d26f7bc4970d2b0417b3aed4179515c3e219def3d024c96388bd4a837ac1a823562b3ad319519862d0697e72183cf6e1674bf5b0929e77107a75a1704d6d823
  | 5, 0 => 0xec7900b0eb5bce66e0294c51d661d637cde022d9c3393704bed4d5c7b73b2684b2c19dc2b120ebd6b07f3919abbb0f649c74b200933bf5ca924fd6c68d625a678b6f3007804a3cff800ddcf76f93c47f6433954f5d17fc1f56085d194890a1cf408b6404368cf368331b4c532872e65626c00dd220a710d0093b2c8e07431df603ce2067
  | 6, 0 => 0xabbb0f64
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a000a000a00080008000a000a00080008000a0a0a0a0a0a00000a0a00000a0a00000a0a0a0a080008000a0a0a0a080008000a0a00000a0a00000a0000000a0000000a0a00000a0a00000a0a00000a0a00000a0a0a0a0a0a0a0a00000000000000000a0a0a0a080008000a000a00080008000
  | 0, 1 => 0xa0a0a0a080808080a0a0a0a080808080a0a0a0a0a000a000a000a000a000a000a0a0a0a000000000a000a0000000000080008000800080008000800080008000a000a00000000000a000a00000000000a0a0a0a0a0a0a0a0a000a000a000a000a0000000a0000000a0000000a0000000a0a0a0a000000000a0a0a0a000000000
  | 0, 2 => 0x80800000808000008080000080800000a080a080a080a080a080a080a080a08080808080808080808080808080808080a000800080008000a000800080008000a0a0a0a080808000a0a0a0a080808000a0a0a0a0a000a000a0a0a0a0a000a000a0a0a0a0a0a00000a0a0a0a0a0a00000a0a0a0a0000000000000000000000000
  | 0, 3 => 0xa0a0a000a0a0a000a0a0a000a0a0a00080a080a080a080a080a080a080a080a0a0a0a0a0a0a0a0a080808080808080808080808080808080000000000000000080808080000000008080808000000000a0a0a0a080800000a0a0a0a080800000a0008000a0008000a0008000a0008000a0a08080a0a08080a0a08080a0a08080
  | 0, 4 => 0xa0a00000a0a000000000000000000000a0a0808080808080a0a0808080808080a0a0000000000000a0a000000000000080808080808080808000800080008000a000a000a000a0000000000000000000a080a08080808080a080a080808080808080808080008000808080808000800080808000808080008080800080808000
  | 0, 5 => 0x808080800000000080808080a0a0a000a0a0a000a000a000a000a000a0a08080a0a080808080808080808080a0a0a0a0a0a00000a0a0a0a000000000a0a0a0a000000000a0a0000000000000a000a000a000a000a0000000a000000080808080808080808080000080800000a0a0a0a0a0a0a0a0a0a00000a0a00000
  | 0, 6 => 0xa0a0a0a0a0a0a0a000000000a0a0a0a000000000a0a0a0a00000a0a00000a0a00000a0a00000a0a000a000a000a000a000a000a000a000a020202020202020202020202020202020a0a0a0a0808080808080808080808080a0a0a0a0a0a0a0a0a0a0a0a000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x4043308100c11853
  | 3, 0, 0 => 0x46091420c0434081406404210b408f04e404210640421c4404809440421924042206408404a408c04d404408940421d341cf0454
  | 4, 0, 0 => 0x4220785481d5a275207042b54108722f5087048c541202559504220789475410ac520204791411c255a504755195410881c65095047354254120e5207042a54120258c5
  | 4, 0, 1 => 0x4808755485410aa500108711085411c35048087814808c04a51d5042ad4120c08950010881907541205504220f194108f1d250421c83d410873db520254a8d412021de5
  | 4, 0, 2 => 0x21d5c1050481d85d411cf091504855f254108730450421d511411c80a650425522d4108c20b5215042b9421cf050504221519412021cc50421c8114808775c5
  | 5, 0, 0 => 0x8754123060481c25576048087572600108720f50425481cb60481c255862025411e360012021f252075410a8604754809160480951f362025411ca60485421c9608754121060485421df60080875765
  | 5, 0, 1 => 0x1207574504808754c62021d507662021c155c60421d523560425481d2600108757550475480a560012021cc50421c855b60012021d5504808755660421c854f62075410a762021c155d60012025735
  | 5, 0, 2 => 0x481d50b46
  | 6, 0, 0 => 0x12021d55
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00f38c003c0300f03f003ff03000038003c0fcff00000003c03
  | 0, 1 => 0x1cffc6f803ce3000f000003003000f003fc3ce3000038003ff00
  | 0, 2 => 0xc0063f33efb1ccc86c00300300ffc6f83ffe300ffff0000000
  | 0, 3 => 0xe0ff3fc7ff31fffcc86c70000000cc80003ff18000c38c73f2ff
  | 0, 4 => 0x73f21b00f0000703003e000000733e1b00cc80c03301b
  | 0, 5 => 0x1c0006f803ce31ccc86c03ff0000f00038000e01cc0063ffc0fc
  | 0, 6 => 0x3ffffff003fffc3f031ff0c738ccde41ccc86fffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe45f3ae917c6bdbffff6dbff6b49f53f527d4fdffaae5adbff6b
  | 0, 1 => 0xbeffdefdbffeb92ffd0091302b805f103ffffff40553a64bff40
  | 0, 2 => 0x8c40e7f37efb3ccc8ec91746bbeffdefdbffebdbffff64aab00
  | 0, 3 => 0xedff3fcffb33fffeeefcf2221210cc8026bff79645d3adf7f6ff
  | 0, 4 => 0x49a0250f3f67b00f5100f3323be40a20af37e7b34cc8acb3303b
  | 0, 5 => 0x2c000efb7fcff7decaff6fffd492ffd03917ceb3ccc8efffffff
  | 0, 6 => 0x154696d002fed82b021ba0c530ccdc4beeecefffffd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c3 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c3 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c3 goalM u ys) : RunD dom_c3 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c3 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_c3 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c3 roots_c3 goal_c3 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c3 goal_c3 := by
    have h0 : isConstB dom_c3 goal_c3 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c3

theorem low_c3 : Lower dom_c3 roots_c3 goal_c3 7 := S_c3.noCircuit

def dom_c4 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal_c4 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c4 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c4
def pairsG : List (Nat × Nat) := [(11, 75), (15, 31), (15, 79), (25, 89), (27, 31), (27, 91), (29, 31), (29, 61), (29, 93), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (57, 61), (57, 121), (59, 63), (59, 123), (73, 75), (73, 89), (73, 105), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [11, 15, 15, 25, 27, 27, 29, 29, 29, 41, 43, 45, 45, 47, 47, 57, 57, 59, 59, 73, 73, 73, 77, 77, 77]
def r2sG : List Nat := [75, 31, 79, 89, 31, 91, 31, 61, 93, 105, 107, 61, 109, 63, 111, 61, 121, 63, 123, 75, 89, 105, 79, 93, 109]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c4.map (· &&& dom_c4)
def goalM : Nat := goal_c4 &&& dom_c4
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdbc9e4822859bce0
  | 3, 0 => 0xe6ad1508dedfaad2d48a7edfb6c7f5ef8ae0cbf7
  | 4, 0 => 0xdedfaad295e8da7c45d668d04166b9e937118df6194f0506
  | 5, 0 => 0x4166b9e9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a0000000a0000000a0000000a000a00080008000a000a00080008000a000a000a000a000a000a000a000a000aa00aa0088008800aa00aa0088008800aa000000aa000000a0000000a0000000aa000000aa000000aa000000aa000000aa00aa00aa00aa000000000000000000aa00aa0088008800a000a00080008000
  | 0, 1 => 0xaa00aa0000000000aa00aa000000000088008800880088008800880088008800aa00aa00aa00aa00a000a000a000a000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x21034133
  | 3, 0, 0 => 0x12464125442418414274a9134
  | 4, 0, 0 => 0x12544125a451259451a2595a291851a9275
  | 5, 0, 0 => 0x1a2595
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0001e01b80f38c07fe370000e001e07e3f00000007806
  | 0, 1 => 0x1ff8000cc86ff879c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4154e950be35b85f3ad6ffef74bd4fd25ea7ebfaae5b6ffef7
  | 0, 1 => 0x49ffa009cc8efffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c4 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c4 goalM u ys) : RunD dom_c4 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_c4 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c4 roots_c4 goal_c4 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c4 goal_c4 := by
    have h0 : isConstB dom_c4 goal_c4 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c4

theorem low_c4 : Lower dom_c4 roots_c4 goal_c4 6 := S_c4.noCircuit

def dom_c5 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_c5 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c5 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_c5
def pairsG : List (Nat × Nat) := [(19, 83), (21, 85), (23, 31), (23, 87), (25, 89), (27, 31), (27, 91), (29, 31), (29, 61), (29, 93), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (81, 83), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [19, 21, 23, 23, 25, 27, 27, 29, 29, 29, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 81, 81, 81, 81]
def r2sG : List Nat := [83, 85, 31, 87, 89, 31, 91, 31, 61, 93, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 83, 85, 89, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c5.map (· &&& dom_c5)
def goalM : Nat := goal_c5 &&& dom_c5
def NN : Nat → Nat
  | 3 => 27
  | 4 => 72
  | 5 => 34
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfeff8da4fd2650e6f74351a2f74027e8f4faf5f2f133d4c6f113828af00d4f45d8d2825dcd6d6775c8d0c79295d003c591adbddf8a9474258507b3607df1158e77576d235f46bf3953dd5fce5194ddcb499539a44554196a437a3a023b645d8c200524890bf46a2d0a95ba2d
  | 4, 0 => 0xebcd6fd1e2f1eb37dee887c0db94bf30d62306c0cf8ce0b3cc2480c7cbd4482bca95d4f6c2a4f497c11dc088c06de55bb43a6f01a5dbfa9ea5c8d6c0a1cc0f0e9b63e13997e6b3539279d2999259f28e9224a8c08c6f781188439db484a9ac5181724b787f81bb997f811510799c922672511c336d74c19d6b017f1b692533eb65d420a965412bc9617f05215feffcc85f576a1c594671e3585c473c557aee1252a6589848b69cba47bde420477da8464645e867452800cb319342a02d0b70ef2a0968db28ec3691278a987825be7b0c22e7f5e31946a95b1851a79617e7f95b119c488b11527bf40b3c06450a95ba2d049590d004926716037de0ce01bc9592
  | 4, 1 => 0xfe65c1b8fd5f8e73fcb8985ff8c9fd45f4d41a31f14ed0eef12a818fef53ec60
  | 5, 0 => 0xfe7cc0bdfca62b8eec3ac6eeebcd6fd1dcdf1fe1d7e81424ce6fffb6c18cae2fb31b15eeaf1e4e3ca8b620678ec48aa68cd3fac78cd3543e73265fd772936af76d423bf66698b111557aee1253982795446c31203a5db01d375ba80936b2a3b6363e75bf303a351125a3e6c4225d08111eee87b91ea4bb2217e7f95b10d01ffc0a95ba2d0226595f
  | 6, 0 => 0x17e7f95b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa000000aa00000088000000a0a00000a0a00000a0a0000080800000aaaa0000aaaa0000aaaa000088880000aaaa0000888800000000000000000000aaaa0000aaaa00000000000000000000aa000000aa000000aa000000aa000000a0a00000a0a00000a0a00000a0a00000aaaa000088880000aaaa000088880000
  | 0, 1 => 0xaaaa0000aaaa0000a0a00000a0a00000a0a00000a0a000000000000000000000aaa00000aaa00000aaa00000aaa00000a0000000a0000000a0000000a0000000aaaa0000a8a80000aaaa0000a8a80000a0a0000080800000a0a0000080800000aaaa0000aa880000aa000000aa000000aaaa0000a8a80000a0a00000a0a00000
  | 0, 2 => 0xaaaa0000aaaa0000aa000000aa000000aa000000aa0000000000000000000000aaaa0000aa880000aaaa0000aa880000aa00000088000000aa00000088000000aaa00000aaa00000aa000000aa000000aaaa0000a8a80000aaaa000088880000aa000000aa000000a0000000a0000000aaaa000088880000a0a0000080800000
  | 0, 3 => 0xaaaa0000aa000000aa000000aa000000aaaa0000a0a00000a0a00000a0a00000aa880000aa880000aa000000aa000000a8a80000a8a80000a0a00000a0a00000aaa00000aaa00000a0a00000a0a00000aaaa0000aa880000aaaa000088880000a0a00000a0a00000a0000000a0000000aaaa000088880000aa00000088000000
  | 0, 4 => 0x2222000022220000222200002222000022220000000000002222000000000000aaaa000000000000aaaa00000000000088880000888800008888000088880000aaaa000088880000aa88000088880000aaaa000088880000aaaa000088000000aaaa000088880000a8a8000088880000aaaa000088880000aaaa000080800000
  | 0, 5 => 0xa0a00000a0a00000a0a00000a0a000000000000222200000000000022220000aaaa000088000000aaaa000088000000aa880000aa880000aa880000aa88000088000000880000008800000088000000aaaa000080800000aaaa000080800000a8a80000a8a80000a8a80000a8a8000080800000808000008080000080800000
  | 0, 6 => 0xaaaa0000a0a00000aaaa0000a0a00000aaaa0000000000000000000000000000aaaa0000aaaa0000aaaa00000000000000000000aaaa000000000000aaaa000088880000888800000000000000000000aaaa0000aaaa000088880000888800000000000000000000aaaa0000aaaa000000aa000000aa000000aa000000aa0000
  | 0, 7 => 0xaaaa000000000000a0a000000000000088880000888800008080000080800000a8a8000088880000a8a8000088880000aaaa000088880000aaaa00000000000088880000000000008888000000000000aa00000000000000aa00000000000000aaaa0000aa000000aaaa0000aa000000a0a0000000000000a0a0000000000000
  | 0, 8 => 0x888800000000000088880000aa880000aa8800008888000088880000aaaa0000aa000000aaaa000000000000aaaa000000000000aa0000000000000088880000888800008800000088000000aa88000088880000aa88000088880000a8a80000a8a800008888000088880000aaaa0000a0a00000aaaa000000000000
  | 0, 9 => 0xaaaa0000888800008888000088880000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x604a944040c0084040019c4020019d4020c1184000c0934040c0924020c0074040c0064020c1234060068c4020c11a4040019e4020c12240200b96406080804
  | 3, 0, 1 => 0x40c0904040c0a14000c11b4020019f4060858a4020c0094000c0914000c1194040c0a0404042844040078e4
  | 4, 0, 0 => 0x6080015ea0018200bd0124060602a5040c0c15060808076a940a42e594182029c02834a080a45060800170a0c0825601410106002280060808044a9018236a052034a7d41820005ba83040402e5
  | 4, 0, 1 => 0x2001822ca0808006c5410106002a830404034504041a478a08003023d41810008aa8304052805069520d18a092034a79418104916aa5020c146506001011aa0920302fd418202963a8006040304
  | 4, 0, 2 => 0x2001822ea9410348715281060a1aa5020d21d5060523974a0c12502f540a4060a22a5480c093504040036aa0c002023141810009d283040008b506940ac56a9410302f9528202c99a820291ab65
  | 4, 0, 3 => 0x6080a400a0018202b9018202a00283020011454a0920f1ca0c08004e54101069642830491bb85040400364a0c0a50509418202a402834a094a85060412c00a0c10002294101000db28302001305
  | 4, 0, 4 => 0x4a9018122a95203046540a4060a2a8304052265040400366a0c10148a941000604728004040314
  | 5, 0, 0 => 0xc1014a0141a5480808d6000d282029d40034a052305069412402bd818202952006000d28248bd4182029523b60694101489d800304052345060922502e181a5020922b6000d2820291418248940b76000018202011282020d2336
  | 5, 0, 1 => 0x69410148a1800304052005060522504e59282020d2326069410148a581a5020922c604052034ad981a5029013064a05203045d8101480d2b56069520202318181489413a64a052030459928202901b1606080a44ad19282480c08f6
  | 5, 0, 2 => 0x4a092030239802504052315
  | 6, 0, 0 => 0x34a080a45
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf006000f00cfffc6d000000f000000f03f000f38e0ffc6d
  | 0, 1 => 0xf0f38e0000000ff3fe0003800fffef00f00c0f03f000f38e
  | 0, 2 => 0xff03f00000000ffffd0f00600f03f00ffc6d00038000f00c
  | 0, 3 => 0xf03f000f38e0f03f000f38e00f38e0ffc6d0003800f0060
  | 0, 4 => 0xf337920334000ffc000cc86d0fc86d0ffc600cf86d0ffc0c
  | 0, 5 => 0xff0c71f003920ffc600fcbfd0c00600ffc0c0cfbef00c00c
  | 0, 6 => 0xfff8e000000fffc00f003ff000000fcc86d0ffffff0fc0f
  | 0, 7 => 0xf00000c00c0cf86d0ffc000cc8000f00000ffff000f000
  | 0, 8 => 0x6d0cc86d0ffc000f00000c00600fc86d0cc86d0ffc00
  | 0, 9 => 0xcc86d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4f53f425f3aeffffff9aac49faae5b4f53f425f3ae9ffded
  | 0, 1 => 0xffffff20a20a6ff3fe0553a4bfffef05f1acdffffdbfffef
  | 0, 2 => 0xffffff4a0250dffffd0f51e46ff3febfffef4f53f49ffded
  | 0, 3 => 0xcffff4afffae5fdbfd3dfbef6ff3fedffffd25f3ae9ffded
  | 0, 4 => 0xe337128335008ffd001cc8ed9ffded9ffded9ffded9ffded
  | 0, 5 => 0xda0c516002128ffde45fdbfd0c40e48ffdac3dfbef04c0ac
  | 0, 6 => 0xafffae8aac00ffff5b7002ff188849feeeff0551a4b0ac0b
  | 0, 7 => 0x8ffd001cc8ed1df9ed9ffd490cc8000f5100cffff405f100
  | 0, 8 => 0x1000ed5ecafdcfff508ffd001cc8ed1fd9ed3ceaefafff0a
  | 0, 9 => 0x9eeced
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 73 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 73 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 73 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 73 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c5 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c5 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c5 goalM u ys) : RunD dom_c5 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c5 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 27 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 27 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 (range_split z4_48 z4_64))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_c5 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c5 roots_c5 goal_c5 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c5 goal_c5 := by
    have h0 : isConstB dom_c5 goal_c5 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c5

theorem low_c5 : Lower dom_c5 roots_c5 goal_c5 7 := S_c5.noCircuit

def dom_c6 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def goal_c6 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

namespace S_c6
def pairsG : List (Nat × Nat) := [(11, 75), (15, 31), (15, 79), (19, 83), (21, 85), (23, 31), (23, 87), (25, 89), (27, 31), (27, 91), (29, 31), (29, 93), (67, 75), (67, 83), (69, 85), (71, 79), (71, 87), (73, 75), (73, 89), (77, 79), (77, 93), (81, 83), (81, 85), (81, 89)]
def r1sG : List Nat := [11, 15, 15, 19, 21, 23, 23, 25, 27, 27, 29, 29, 67, 67, 69, 71, 71, 73, 73, 77, 77, 81, 81, 81]
def r2sG : List Nat := [75, 31, 79, 83, 85, 31, 87, 89, 31, 91, 31, 93, 75, 83, 85, 79, 87, 75, 89, 79, 93, 83, 85, 89]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c6.map (· &&& dom_c6)
def goalM : Nat := goal_c6 &&& dom_c6
def NN : Nat → Nat
  | 2 => 1
  | 3 => 62
  | 4 => 290
  | 5 => 313
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x603c5242
  | 3, 0 => 0xfcfbd776fa51ce4af6a25cf2ec2b85a7e8d937cae686018de6367d43e0f4702fd4bfe26ed3535252d0df1245c56833d3be2ec25cbc68a573b2005a91b172b09eb097df8dad00d20cab9b0443a91caf7aa4db1fa2a059d9c7917346608dbc7bde8a414af58a397ad984dc9ecc82d78c5680c6262f7f9a46e37a63269977db577b767f0407752ef49d7289da0771a7eb18701465b46f6fbf7168f999c2671cc8296402f02e60d885e35c01acc25a89123d535a813b510a1c02504a42ac4cefe2e84b1baa3144a7edda40de6d6238dd29f637648f7132dcce9720205a421a80d4bd19a19f39146710f810254c530fb84bcb0e593a1e05074f9e
  | 4, 0 => 0x3dc459793d4b51fa3c1b59d839eb58b538dd29f637b5cc1237b3439937775eea37648f713626cd883577b21b35555ac134b3bca03491909133ff17963387f570324e977030ccf5a7304984fa2e9f4f402d4170c22cb050212bf559c12b36dddc2a5ecb312890762328892944272b79c526d01ac826918475255ca927247d25c7239407f922f284192248f92a214be35e1f1cc60b1ebb2a4f1da630681cc01f211bfb07e51bce37031b92c48d1b3775fe1a26cf2e1a081b61195a4452161d21c51614355e148ec0cd145088ba124a246d11199a6d0fb84bcb0f4348810ab4360c08d0d6f50859c2e406c6a4fc0534dab8052cd01b045e1be500976e9c006f852d
  | 4, 1 => 0x706810a36efc9e0e6de4ee046ca9e80c6bc473986b2c1c0e6b297a21671cc82965128e6664eabd1464d9944a64909aef64147d0e6244521c61fb5b5461a8081a60f3fe1360c7453e5feaf1925f4babb35f28c3625ee4a9425e823cde5e2f43d05e09d8315dd3112e5d0fdb815cbe80015bbfcc175b55569b59f689be59ee4a0859c7638259104593584c234f56e42e03535a813b520bb38e51a64fa350fb062d50ca19354fd14b2c4fb861c04dd03d584d834dfd4cefe2e84a070b0949ca92a4498a6b0d496f889649479eff490803184860a4cc485b9d9247e6bc69469cd0c7454ed27f4439c26c42e34e534287c63d40480af63f1f8ab13ebdde733dcf7b47
  | 4, 2 => 0xa5fcf4a3a4bf99d6a4aaa83da4145596a35a98d3a24a2583a14373529f7676419d44879f9d1e2f639bd1df939b74be999b14bcff9aa0d91c99eaa58c983c2ce498165a2695fc5dbd9594719d9450fa3994058d219401a1159391a98691581be090702a10905567258fad86f48f83e3298f7e27cc8e376c918e2900a88d8b49e68cbed20c89d7d01989cb87648763633c8738ffda8723bd0084a48fc78296c60b827f303b81862571808b5ae57fe302cd7f8433327f30e3317e82f56a7c37468c7c164e8a7c0869ab7bf9bd3e7bb1c64279c902f878416d8c777c565077565a1c76ddada976c5eccd73eb52ed73bbe3be735e64a57252f45271bd362470dd1e49
  | 4, 3 => 0xd8b821f7d74853b0d73e4b4ad6681369d41c734ad3c1cbaad3933b5bd3559ba3d24ddee3d06d9f36d049781ccfb6641ecf5f1479cf496396cf0b5d40cea51f7acdbcd1c8cd93f5afca68517dc97a0e97c93b1643c84508b1c7f2cd61c7c6af68c761559cc7009e31c3478edfc2bca596c122ad47bfd24961bf95cb79bef8bc1bbd9792c4bc8cef41bc770ac4baa6a2eaba885795ba75a542ba2c7beeb9e45ffab96a7140b7e45cc7b7ddc05db704afd2b6102410b608b1fbb47c9eacb169a2cab06eb88fafff952cac98e668abbc9d72ab809caeab529997a9db2838a978804ba92a1d17a8b4c3d6a875619fa856861ba7628457a6e17b64a67823c1a6171958
  | 4, 4 => 0xfe918806fdcdb75afc56f101fc2d17f3f98c9635f86e41c1f55f3b7ef3f8ada8f3365bf1f2efb292f26de662f1343fb1eeadb7b6edf517a1ed3fba68ed343d6aebebc412eb1d1534e8d9d4e5e3bd254fe2263235dfc581a2dfb1720ddfb0e77ddf832b7bdf741503def5844cddc2d7c5db6d053adaa9348eda540c76d9f78571d998cc83d9326e35
  | 5, 0 => 0x3a02899a39eb58b538c7a2b338bf62fd37cf5529376a9a873657049835078c2c343e46c1328e0a0731959b67306e36142f3f58b22e721c162d5694ad2cdde32b2a5ecb312a4ec0d52a327ab82917df1b262e6d772545b5182455bf3022aac53322408d5a2188abe3211124c61fd53e321e9f94ae1e8d31e31e01057b1dc05b9b1d148f2e1cc01f211bfb07e51a6fb9f41a26cf2e18697ba6182f3652175f4e3516de06ce1660a881158ea84b1554891c150ba6cb148ec0cd1463995e1321e34a11a00ee70f1a00be0efe666f0dc0ab410d9fb9390a069fee0907875308d0d6f508a8a71705c8fb2a05806d9d03e62d240360f51301db86f700eb540600ddcd63
  | 5, 1 => 0x6eb0cf236e9f83cd6e1aaf1d6ca9e80c6b6cfadc69e9036869c703f96816fceb67e79de6676576cf6756589e674f72cc66d801a066451901654c01fd6454080264147d0e63fae4a36281a73161fb5b5461178ad760d48b1d6059da72604a498c5ee60ff05bec257f5bad377f5b62f75e5b55569b59be33715982518458cfaac057efdec0575ed28e5747bf6656c253b0569db25156380ffe55b28cd3558d7588555e64af5392b8e050cd4cee4fe0dc8c4fd14b2c4b7b01014968e7e449430e3e48487810483448fe4435a792434f5a3c432ea0de4320963542f9c0fe4224936940b4f1d13f5a7f9a3f1f8ab13dcf7b473c03ea453b8dfe723ab2cd2e3a6a036c
  | 5, 2 => 0xa04dd18da02ad9e09fc8af699cde5cc89c838b219bb30e9e9b7bc0009b74be999b14bcff989d67e9980df76c97e4a34895e7a2d79532522d94311b239420a0eb93a2f1ae93432a9892ebbe579280e6c991581be090b7fcad9065039f90023d898fda8fe78fce71fc8e8f24b58cba1a5f8c0ba7ee8b3b7fb78b34d0698a89f99b89f9694889eb704d89d11bf2893b5dc487467a94862fc95186074dbb8573720584b043ee84280fac81db001381862571816416af8160ace081452b99801624898009a4787f09465a7e89d3e67dbb70c07ca42c9d7a96649b79bd93b9797982f4777c565076d0192475c8bc307428e6107416de7572d37e3b7252f45271bd3624
  | 5, 3 => 0xd104ecf6d0dbff85d0aab238d0647cbdcf628467cf5f1479cf5be7fdcf496396cf3012c3cdd5a08ccaf7a7fcca7ba8e3c735dd29c6c0c3e6c4ea3d0ac48f7a13c404802fc31ba8a3c2678a6ac05ec077c019ff3abfa80dedbe7c7929bdd92b2abd7b1c43bbfe7eb5bbbe9314bb327a38b96ebfa9b8538be5b7e45cc7b7ddc05db774581eb7559defb6da4f96b6785ef9b5e6c657b3e15a12b2f2e639b292e49fb0f65547b06eb88faf302abaaee0cadeae6d065bae096740ad862f6cad24b8a0ad0940b4ab809caeaaf71543a8954d3ca87a2832a81b24d3a812075da64062f6a5fcf4a3a4ff82dfa488997ba469ae65a40d796aa32e2744a3199350a0f4e24b
  | 5, 4 => 0xff6b7100fe7065d3fd770636fca6e218fc1c93fffbafce66fb57373efaf546a1fa9bd8cff9e2dc16f8c37bd4f86e41c1f7b82c96f6647487f508c9e6f4008251f2efb292f1217c65f0691108f025027eefd3a771efa40707ee912960edf517a1ecbe1764ec92a28cea9c2875ea5a5ff5e9e546b2e7b3fcdfe78cf659e6dd3c19e6b25e7be5d9f380e572b342e41bba99e1a0fbf5e0c1aa58de6c603ddb6d053adb4be307d95f78fdd9326e35d832ec80d832b472d8078d5fd7d0c3d5d705dcded6e0680cd6be594ad6681369d61e7352d5838d6bd53fefc4d50afa02d4251d17d3029b8e
  | 6, 0 => 0xfa9bd8cfea9c2875e0c1aa58db4be307d832b472d7d0c3d5d6be594ac735dd29be7c7929b3e15a12ad862f6c9c838b21980df76c94311b238c0ba7ee81db0013816416af81452b998009a4787ca42c9d69c703f96816fceb676576cf569db2514b7b010148487810432096353f1f8ab1211124c61fd53e321bfb07e516de06ce
  | 7, 0 => 0x1bfb07e5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa00000000000088880000aa00aa0000000000aa00aa00a0a0a0a000000000a0a0a0a0aaaa88880000000000000000888800000000000088880000aaaaaaaa0000000000000000880088000000000088008800aaa8000000000000a0a00000
  | 0, 1 => 0xaaaa00000000000000000000888888880000000088880000aa00aa000000000000000000aaaa000000000000aa000000888888880000000088888888aaaaaa000000000000000000aa00000000000000aa000000888888880000000000000000
  | 0, 2 => 0xaaaa00000000000080800000aaaa000000000000a0a00000a8a8a8a80000000000000000aa00aa0000000000a000a000aaaa000000000000aaaa0000aaa8aaa80000000000000000aaa8000000000000aaa80000aa00aa0000000000aa000000
  | 0, 3 => 0xaa00aa000000000088000000aa00880000000000aa008800a0a0808000000000a0a08080aaaa00000000000088000000aaaa88000000000000000000aaa8aaa800000000a0a0a0a0aa88000000000000aa880000a0a0000000000000a0a00000
  | 0, 4 => 0xaaa0aaa00000000000000000888888880000000080808080a8a8888800000000a0a00000aa00880000000000aa000000a0a000000000000080800000a0a0a0a00000000080808080aa00aa000000000088008800a8a8a8a800000000a0a0a0a0
  | 0, 5 => 0x888888880000000088000000a0a0a00000000000a0a0a000a0a0a0a00000000000000000888888000000000088888800aaa0aa0000000000a0a00000aa00aa0000000000a0000000888888880000000080800000aaaa000000000000a0000000
  | 0, 6 => 0xa8a8a8a800000000a8a8a8a8808080800000000080808080a0a0a0a000000000a0a00000888888000000000088880000a0a0000000000000a0000000aaa0aaa000000000a0a0a0a0888888880000000088008800a0a0a0a000000000a000a000
  | 0, 7 => 0xaaaaaa0000000000aaaaaa00aaaaaaaa00000000a0a0a0a0aaaaa0a000000000aaaaa0a0aaa0aaa000000000aaa0aaa0a000a00000000000a000a000aaaaaaaa0000000088888888aaaa888800000000aaaa8888aa88aa8800000000aa88aa88
  | 0, 8 => 0xaaa8aaa800000000aaa8aaa8a0a0202000000000a0a02020a2a0a2a000000000a2a0a2a0a020a02000000000a020a020aa20aa2000000000aa20aa20aaaaaaaa00000000aaaa0000a0a0aaaa00000000a0a0aaaaaaaaaaaa00000000aa00aa00
  | 0, 9 => 0xaa00aa000000000080008000aaaaaaaa0000000080808080aaaa808000000000aaaa8080800080000000000080008000aaaa000000000000a8a80000aa00aa0000000000a800a800aa00a80000000000aa00a800aaaaa8a80000000000000000
  | 0, 10 => 0xaaaa880000000000aaaa8800aa88aa880000000000000000aaaa000000000000aa880000a0a0a0a000000000a080a080a0a0a08000000000a0a0a080aaaaaa880000000000000000a8a8a8a80000000088888888a8a8888800000000a8a88888
  | 0, 11 => 0xaa88888800000000aa888888aa88aa8800000000aa00aa00aa88aa0000000000aa88aa00aaaa880000000000aaaa0000a8a0a8a000000000a0a0a0a0a0a0a0a00000000080008000aaaaaaaa0000000088008800a0a0800000000000a0a08000
  | 0, 12 => 0xa0a0a0a00000000080800000aaaaaaaa0000000088880000aa00aa0000000000aa008800a0a0a0a000000000a0a08080aaaaaaaa0000000000002222aa00aa2200000000aa00aa22a0a0a2a200000000a0a0a2a2aa88aa880000000088888888
  | 0, 13 => 0x2020202000000000a0a0a0a0aaaa000000000000aaaa2222aa00aa0000000000aa22aa22a0a0a0a000000000a2a2a2a2aaaa88880000000088888888aaaa888800000000aaaa0000aa88aa0000000000aa00aa00a8a8a0a000000000a0a0a0a0
  | 0, 14 => 0x888888880000000088808880888888800000000088888880aaaaaaa000000000000000000a0a0000000000000a0a00008808880800000000880888088a008a00000000008a008a00a0a0808000000000a0a00000a8a8000000000000a0a00000
  | 0, 15 => 0xaa00aa0000000000aa00a000888888880000000088888080aaa0aaa000000000aa00aa00aaa0aa0000000000aaa0aa00888888880000000080008000aaaaaaaa00000000a000a000aaaaa00000000000aaaaa000aaaa000000000000aaa00000
  | 1, 0 => 0xaaaa000000000000aaaaaaaa808000000000000080800000a8a888880000000088888888aaa0aa0000000000aa00aa00aaaaaaaa00000000a0a00000a0a000000000000000000000a000000000000000a0000000aaaaa0a00000000000000000
  | 1, 1 => 0x88a888a80000000088a888a8a0a8a0a800000000a0a8a0a880a080a00000000080a080a0aaaa000000000000aaaa0a0aaa00aa0000000000aa0aaa0a88888888000000008a8a8a8aaaaaa0a000000000a0a0a0a0aaaaa0a000000000aaaa0000
  | 1, 2 => 0xa0a0a0a000000000a0000000aaaaaaaa00000000aa000000a0a0a0a000000000a0a0a000888888880000000088888800aaaaaaaa00000000000000aaa0a0a0aa00000000a0a0a0aa888888aa00000000888888aaa0a000a000000000a0a000a0
  | 1, 3 => 0xa000a000000000a0a0a0a0aaaa000000000000aaaa00aaa0a0a0a000000000a0aaa0aa888888880000000088aa88aaaaaaaa0000000000aa00aa00aaaaaa0000000000aaaa0000aaa0a0a000000000a0a0a0a0aa8888880000000088888888
  | 1, 4 => 0xaa00aa0000000000aa00aaaaa0a0a0a000000000a0a0aaaa88888888000000008888aaaaa0a0aaaa00000000a0a0a0a0a0a0aaa000000000a0a0aaa0a0a0a8a800000000a0a0a8a8aaa0000000000000a0a00000a0a0a00000000000a0a00000
  | 1, 5 => 0xaa00aa0000000000aa00aa0a0a0a0a000000000a0a0a0a222222220000000022222222a0a0000000000000a0a0a0a0a0a0a00000000000a000a000888888000000000088008800aa0088000000000088008800a0a080800000000080808080
  | 1, 6 => 0x222200000000000022220000aaaa222200000000aaaa2222220022000000000022002200aa22aa2200000000aa22aa22202020200000000020202020a2a2a2a200000000a2a2a2a20000000000000000aaaaaaaa0000aaaa000000000000aaaa
  | 1, 7 => 0x2a2a2a2a000000002a2a2a2aaaaaaaaa00000000a8a8a8a8a8a8000000000000a8a80000aaaaa8a800000000aaaaa8a8a800a80000000000a800a800020202020000000002020202222222220000000000000000aaaaaaaa0000000022222222
  | 1, 8 => 0xa8a0a8a000000000a8a0a8a022aa22aa0000000022aa22aaa080a08000000000a080a080aaaaaaaa00000000aa88aa88aaaaaa8800000000aaaaaa88002200220000000000220022808080800000000000000000aa80aa8000000000aa80aa80
  | 1, 9 => 0x22222222888800000000000000000000a8a8a0a000000000a8a8a0a02222aaaa000000002222aaaaaaaaaaaa00000000aaaa8888000022220000000000002222880088000000000000000000880000000000000088000000
  | 1, 10 => 0xa0a0a0a0000000000000000aaaaaaaa000000000a0a0a0aaaaa0a0a00000000aaaa0a0a0a000a00000000000a000a00aa0aaa0a00000000aa0aaa0a0808080800000000080808088a8a8a8a000000008a8a8a8a2222222200000000aaaaaaaa
  | 1, 11 => 0xa888a88800000000a888a888a000a00000000000000000000aaa0aaa000000000aaa0aaa888088800000000088808880aaaaaaaa00000000aaa0aaa0aaa0000000000000aaa00000aaaaaaa000000000aaaaaaa0000a000a00000000000a000a
  | 1, 12 => 0x88aa88aa0000000088aa88aa0a0a0a0a00000000aaaaaaaa00000000000000000a0a0a0a0a0aaaaa000000000a0aaaaaaa00a00000000000aa00a000888880800000000088888080aaaaaaaa00000000aaaaa0a000000a0a0000000000000a0a
  | 1, 13 => 0xaa00000000000000aa00aa00aa0000000000000000aaaaaaaa0000000000aa00aa00aa00000000000000aa0000aaaa00aa00000000aaaa00aa00a000a00000000000a000a0a0aaa0aa00000000a0aaa0aa008800880000000000880088
  | 1, 14 => 0x888800000000000088888888aaaa000000008888aaaa00aa00aa00000000aaaaaaaa000000000000000000aa00aaaaa0a0a000000000aaa0a0a0aa000000000000000000000000aaaaaa0000000000aaaaaaaaaaaaaa00000000aaaaaa00
  | 1, 15 => 0x8888888800000000aaaaaaaa0000aaaa00000000aaaaaaaa00000000000000000000aaaa0000aaaa0000000000000000aaaaaaaa000000000000aaaa0000aa00000000000000aa00aa00aaaa00000000aa00aaaa0000a0a0000000000000a0a0
  | 2, 0 => 0xaaaa00000000000000000000aa00aa00aa00aa0000000000aaaaaaaa0000000000000000a0a0a0a0a0a0a0a000000000aaaaaaaa000000000000000088888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x802003
  | 3, 0, 0 => 0x58b4281640282c1a0c402834620c401060122c4030141e2940282c1e1040282c14094030601e0e4058601e2a403020440740282c1a1c40106402184028181e344030141e0e402828122c4058141a284
  | 3, 0, 1 => 0x100c301e401024582e4030100618402810061e40302c361840983462304058601a0c4098184e26409814240140301410074030601e29409808021a4058601e104058601409403014080340302c04004
  | 3, 0, 2 => 0x30b44c164098204421402818101c40100c3a1e40303c1c35403010061d40982c2a1440583c0c2b40302c2a16405828122e403020300740302c1e2540301410174030200e23405834640c40101422014
  | 3, 0, 3 => 0x58141e2a4058184e16402820420740283c1c10405834600c4028181e2f4030204007405834183340583c6a1040282c360940282c1e1f4098b44c14402818360340282c1e244
  | 4, 0, 0 => 0x106026061628180a020581d404060982cc2a0b09818049550302c304207a8000c05078390260b2003464a020304c16a250282c260605284c1602138ed4040b048fc5ca020302c3218501014161324a84c0c0202a29426060293810a060981404295
  | 4, 0, 1 => 0x304c041814a8180a081d01d4260b0309c7ca06010144c16503014041352a8181602078d5426050102cdaa130302c7c2d50104c0c0505a82c040609a81416180104c20a06058085a16509814040618a8080c0b099614260605808b6a020982c0c455
  | 4, 0, 2 => 0x301416020ba8140c0b0117140c020581c46a13058085a145058080c30062818161801221416180981814a0209818168d5098180a3a0428180a0b0112d40c0501808d6a13028080c9c50302c04135328080a010997d416020303066a130280810215
  | 4, 0, 3 => 0x1018265043284c3002030c540c050584c90a060284c1604500014160f082018040b0988d40c02058600ea020982c0a43500014160a04a0180a020783940a0b0781820a050584d2c0d5098080a260a284c16020327d40a0b0501812a1302804045e5
  | 4, 0, 4 => 0x282c0c0d06282c0c05010a140413030b05ca1305818f42d50101816570c284c0c0204089404131b81898a020284c320150282c260649a80826052380540c050102cdca060982c0464509814165906a8080c0b0986142606059385aa020284c161e5
  | 4, 0, 5 => 0x9814160609284c0c02059b142606010804ca130302c04545000180a0401a018040b099c5426060580834a0205818269050282c1a4006284c1602030c9404130581888a050104c0caa5030e810130c28000a0b06831016020981956a060102c26255
  | 4, 0, 6 => 0x102c26180f28080c05099d9416130101856a05058081e1050584c0c0a17284c040b110854040b031e430a0b0c03c0c0d50281816020e281416020502540c0b0204c30a0609814048550284c16040f2808260b1e0ed404061b04ca0a13030d804515
  | 4, 0, 7 => 0x1014160608a8180a03011a940a0605808aaa02098186e365058180a023c28180413070d5426060102cdea00030141007403014260f07281416090126940c0b168f82ca0202804265d50302c04050b284c160202a2d40406058f430a0602820266b5
  | 4, 0, 8 => 0x302c6e020b282c2605011fd40a020584c48a0505834269b503014040401a84c162d1f0514260b0101428a13058348030501014260916281416064d03d4260b029e81aa0b030f0041650282c040d0628081613030b9404060982c3aa0605815060f5
  | 4, 0, 9 => 0x282c141304a818160f210d542605058089ea02028247e2c50302c04180b284c163c0105140c0b040601ea020302c265350584c0c024ca8080c051c80d40c0b0101518a0609808308550982c760219281426060125140c020982d50a060586004895
  | 4, 0, 10 => 0x584c0c024ba8180a0b3503d404130282ce4a0b0104c6a105010140c5701a81816184183d40413058743ca05058080c0c50284c16020fa84c0c021689940c13058103aa0501018620c50982c6e020a2814161307841404060593430a060280810075
  | 4, 0, 11 => 0x302c300207a8140c0b0986d404061c80c30a050102c420750101406390f2814160d0983140c05079081ca06028e4080350282c7e0a04a84c16020327540c050782c1ca020302c2641509818040b10282c2618010514260b0103460a050982c04655
  | 4, 0, 12 => 0x1014163f04a82c2602030cd404050980c3ca050104c1c10509814040b10a84c16020a0c9404050981922a13030e81020501014165704a8180a040980d42606010546ca060282ccc0f50302c268341284c0c010108140413030151ea0509818042f5
  | 4, 0, 13 => 0x981816022d282c2605010a940c050404c0ea050982c046950101816740c28180a133302140a0b032581ea1302820742150981816151f284c1602030c140c0b0104c6aa0609814047e5098080c311828180a130598d416180101818a1303014047b5
  | 4, 0, 14 => 0x282c04064f280816130328d40a0b0790820a0605860048750102c267c40a80816130324940c02058880ea0b030142675503008161338281426060126140c1305808cea050302c265250302c268316a84c0a0b0112941602028502ca05058241a0f5
  | 4, 0, 15 => 0x104c0a0639a8080c031c875426050316410a02098147001509814020230284c0c36010814040b0c0fc12a020284c1662509814045600a814041305aa540c05018201ea05010182634509818040b1128180a0209839404130593078a020584c30215
  | 4, 1, 0 => 0x98187802132818160209ab1416020304d42a0509818142c50584c0418152808260605a3940c1305808d0a0602810160350102c76133e284c0c081d08942605059001aa0b0981404845098180a023ba84c0c2d1f099426050690062a13030080a265
  | 4, 1, 1 => 0x304c300213284c0a02068c5404380084c30a05058082610501018161323281816024006140c05058200ea020284c0c2c503060041307284c0c370109940a0b0480936a060282c840f50982c76023ea814160209a9d40c0b0980948a130580404325
  | 4, 1, 2 => 0x16130c1001aa0b0980830845
  | 5, 0, 0 => 0x104c0a0b032d180c050104c166b6010140c0b09b0d80c0b09860042d6010180a390580d804130281816e860104c0c0505ae9800050584c0c0a50104c160602ba980405058fc26096098141602033d580406058d8261860282c0c090103d8260505900040d6000080c0b09b91400020302d60415
  | 5, 0, 1 => 0x98180a0205c01800130302c7c2d50000826060282d40c0b0981404e160004c0a02030c5404060584c0ae4601018260505b898040509818165f6010180a130580d804130281816e7601018161302b8180a0b0981804f26098140c0b013258000602808160750301416420103d804060282c26b76
  | 5, 0, 2 => 0x4c0c051d0214260b028ec040d6098141606013b580002098195aae50302c260501201804130302c0ab2609814040b0317980405030042603609818160202c058260b0301404de6098180a020582182605058080c406098141606013b982606058080b026098140406200c5816130c0080c0d6
  | 5, 0, 3 => 0x1018160309861800060284c160450101826050594182606010141651601014160109825804050302c261960282c040609a69804130282c0c47609818163e028b58040b03014268160981416020341180c0b09814048360282c2606010298260b010181a3260981416020340d826050300404086
  | 5, 0, 4 => 0x104c1606028ed804060282c26bc60300816080986180c0505908260f609818163e010b580413058180a3c60584c300203101804130282c0cb56000080c0556ac140002098155aaf5000080c0b09861400020284c161e5030141613013ed804060584c30e46098180a0b012f9804050982c0c1e6
  | 5, 0, 5 => 0x104c163c030ed80013030155ab150104c0a3703005826060282c04b9601018161302861804060584d604160102c26060c20580c050102c266a601014260b0317580c0b0980830836098180a3a01021804130301416bf60004c1602030c94041303014163760302c0413210d582606010147c266
  | 5, 0, 6 => 0x18160202859404050581826eb60104c0a3805805800020302c7a18509818160202b9580c050104c840e603014260b0101180413058dc0c3b60302c040509a2180406098601650601014160609bb180c050104c160e600008260b1e0ed42606028d804086010180a1305bdd80405098187e2c6
  | 5, 0, 7 => 0x282c26061f82980406058dc2618603014160209bf980002098186e3650102c0c3b0986180c050102c2607600008260605ab9404060284c1639603014260b01199804130301416ad609814040b1d0858260b010180a3260104c0c0b02b1d8040b030f0261860981804050589980a0b0981804f06
  | 5, 0, 8 => 0x8260505abd4040509818162c60282c26090103580c050580c040f60104c0a0b032bd804050302c265760282c26060125980406058f40a1860004c16020285140413058140cd360104c160602b75804130301416dc60982c04050305180413058f00a3b6000081613030b9400020304c161d5
  | 5, 0, 9 => 0x282c041321041804050982c721e60102c2606028b9804060982c0a1d6098180a0b0105580c050580826fd603014260b1c811804050302c26c86098140c0b0116580413030dc0a366010141613030fd800020301472035000080c0505ac1404050584c0cfa60104c0c0b02ab9826060581404d66
  | 5, 0, 10 => 0x3014260b0132d826060581404d760104c160602b61804130302c0ac56000141602030314040b03014267960282c0c0d0983d80c050982c04ce6030142603010218040b098180af36098180a0205b4180c050580827056098181602028f980406058e42618609818040b1d0898040605ab426186
  | 5, 0, 11 => 0x104c0a0b03301826060102c102060102c2618032bd804060581426d56010141613030258260b030f0043e6030141613013f1800020302c264150004c0c020588142606058080ae660004c0c0505ac542606058d8042d60981416010103580a0b01018800c6010181613028f5826060282c04b86
  | 5, 0, 12 => 0x1014163f030258001302808162150104c0a0605b19804130282c0cbb6098141602033d1826050102c0c2160104c0c0505b7d8260501018163160001816180103d4040b0c04c0c3f6000080c0b0c2c14040605ab826186098181637010f9800020584c30af50104c0c0505b45804060284c16cc6
  | 5, 0, 13 => 0x10141613033e580406058f4261860301416080983d82606028e816086098180a0b0130580413028181601601018161302905826060102c0a206010180a1305bd9800020282c7e0950302c2618010f9804130302c0ab360302c041302a25826060282c044e60301416020990980413058180ae96
  | 5, 0, 14 => 0x104c160503351826050302c045660102c0c0509b65804060282c264d60282c04130326d8040b0c04c0c096098180a0b012c5804060982c721d60302c0a180103d804130282c0c4c60982c0406200c1800060584c30b150302c0405098598260b03014047a60004c1602030c1400060580826355
  | 5, 0, 15 => 0x98180a0205b3d80c0b09814048260302c30020990980c050102c740760982c0406028c18001303008162250302c0413028d58000602808260e5000080c0b572c1400020982d5caf50104c0a0605b09804060584c0af860104c0a06058e18040b098140c7c609814040605981804060282c26866
  | 5, 1, 0 => 0x10180a0b09ad980013030080a2650102c26061f8b980c0505808260f6098141640030358260602808163a60101816010986180406028e426036010180a0b09ac18000209814700150104c0c0505b498040b0301426da6000080c0b099d14260b010140c7d60302c04051f05980413028e00c016
  | 5, 1, 1 => 0x10180a0b09af582606058080a2d6010181638098618040b09818307c601018261805a198260b010147c14609818040b0288980a0b01018260c60004c0c0b572c5400020282d5eb05010141613033c580c0b0986004b160104c0c05058d980413058040a3c60004c0a0b2003540002098180aad5
  | 5, 1, 2 => 0x1018161809ac180413030dc16366000141602098414040b098140ce3601018260b02b3580a0b0104c0c1060302c26020c209800020284c0c2c5010141613033bd80413058d80c3c60982c0c050109d826050302c04c46010180a1305b298260b0301404db6000180a0b2103d404060581426746
  | 5, 1, 3 => 0x260b030ec042d6000080cad09861400060282d60b15098180a0205bfd800130282d5eb1503014160209a1d80c0b0c008260f603008163a0986182605058080c0d6
  | 6, 0, 0 => 0x80c0505ac1404130302c0aae600008260505abd404130282c0caf600008260605ab9404060284c163960104c0c0505ab5804060584c0a1860104c0c05058dd80413058180a3b60104c1606028f1800020302c26185098180a020582182605058080c4060000826060282d404060284c16036
  | 6, 0, 1 => 0x981416020303582606058080a2d60104c0c05058d980002098180aad50301416020983d8260602808163a6010180a0b09ac1804130281816386098180a0b012c580413028181601603014160209909804050584c0c0960004c0c0505ac5404060584c0a3d6098181602028f9804050584c0c3f6
  | 7, 0, 0 => 0x2098180a0b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe003681e0f8719cc76e1b000000368fff000000307000c70
  | 0, 1 => 0xe0000001b3681e0000e00f8001b36ffe0000000f8001b000
  | 0, 2 => 0xe00060e00c7019f0001e0c06e00ff81ff000000ff81e0f80
  | 0, 3 => 0x1e0300000f87018c76e00300e000001ffc76000fe8000c70
  | 0, 4 => 0x1fc00001b06601bc70000f8000006019c0661e030719fc76
  | 0, 5 => 0x1b300180c7619c00000036f1e0c701e0c0001b060e00c00
  | 0, 6 => 0x19ff7f01806619cc70000368000c001fcc7601b30719cc06
  | 0, 7 => 0xfe0ffffffc76f9cffe1fcff7180c06fff36fe1bfff1fbfef
  | 0, 8 => 0x1fffff184c701fccf6184c161e4f97fffff81ffc77ffff87
  | 0, 9 => 0x1e0006fff066e18ffe000006e00f781e0f07180f87f9f000
  | 0, 10 => 0xe00fff1fb000e00fe819cc66198c76ffb00019f36f01bf7f
  | 0, 11 => 0x1bfef1fbf871e0fefe00ff819cc7619c006fff307000c76
  | 0, 12 => 0x19c060fff3681e0f8719cc76fff0001e4f871fcc761fb36f
  | 0, 13 => 0x184c76e00ff81e0f9719ccf6e1b36fe1bff81e0f8719cc76
  | 0, 14 => 0x1b36701836fffc000e0038800330f060387018c70000c70
  | 0, 15 => 0x1e0f8601b36e1fcf871e0ff701b006fffc06f80ffee00ff0
  | 1, 0 => 0xe00fff00006001b36f1e0f87fffc70000000000c00f9c000
  | 1, 1 => 0x1f37f19fc7e01c076e00ff91e0f8f01b3eff9cc76f9cff8
  | 1, 2 => 0x19cc00ffff8019cc7601b36ffff00019fc7601f36f01cc70
  | 1, 3 => 0x1cc76e00ff819cc7e01b37ffe0f87fe0ff819cc7601b36f
  | 1, 4 => 0x1e0f8719cc7701b36f1ffc761fcc7719fc77000c70180c70
  | 1, 5 => 0xe1f078e63389fe4c90000c76180c06000307000307018066
  | 1, 6 => 0xe00c90fe4ff81e0c80fe4f97184c10ffccf6000fff1ff007
  | 1, 7 => 0xfe7f99ffff7f000f78f9ffff180f07e60080fe4000fffc90
  | 1, 8 => 0x19cf77fffcf8198c66ffffefffbfffe040100180001f8fe7
  | 1, 9 => 0xc9000000019cf7efffc97ffffff1e4000000000000300
  | 1, 10 => 0xe63000fff389e63ff9060381fe3f8f003309e7b3effe4fff
  | 1, 11 => 0x19bf6f180000e7f3f9018367fffff7000ff0ffcfffe03008
  | 1, 12 => 0xe1f37fe63fff000389fff38f180f8601836efffffe063001
  | 1, 13 => 0x1f000e1f000fff078e00078e1fff801c070f9fc7e01b068
  | 1, 14 => 0x1b0071ff36fe1ffff00007819cff6000000fff07fffffff
  | 1, 15 => 0x1bfff1fffff0000071ff000fff0071e00071fff8719c006
  | 2, 0 => 0xff8000f871e0fff000c7619cfff00036f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf56ffa9e9fa759cd76fffadd21276afffadd0a9727f56ffa
  | 0, 1 => 0xf56ad82bb76f9e9a85f56ffa2bb76ffffadd940fa22bb24d
  | 0, 2 => 0xf56ffaf56ffa7bfa5d9e9fa7f56ffafffaddf56ffa9e9fa7
  | 0, 3 => 0x9e9fa79e9fa759cd76f56ffafffaddffffffb52fea514d72
  | 0, 4 => 0xdfdad52bb76f7bff7f9e9fa7514d7259cd769e9fa77bff7f
  | 0, 5 => 0x2bb76f59cd7659c8542bb76fdfdff79e9fa72bb76ff56ffa
  | 0, 6 => 0x7bff7f09856659cd762bb76f514d72dfdff72bb76f59cd76
  | 0, 7 => 0xfffffffffffffdeffedfdff7188d26ffffffffffffbfbfef
  | 0, 8 => 0xffffff514d72ddcdf658cd36dedfb7ffffff5bdd77ffffff
  | 0, 9 => 0x9e9fa7fffffffdeffe088526f56ffa9e9fa79e9fa7fffadd
  | 0, 10 => 0xffffffbfbacdf56ffa59cd7659cd76fffadd7bff7f7bff7f
  | 0, 11 => 0xbfbfefbfbfefbfbfefffffff5bdf7759cd76ffffff59cd76
  | 0, 12 => 0x59cd76ffffff9e9fa759cd76fffadd9e9fa759cd76bfbfef
  | 0, 13 => 0x504d32f56ffa9e9fa759cd76ffffffffffffbfbfef79ef7e
  | 0, 14 => 0x2bb76f2bb76ffffadda422882ab72f8e97a759cd76716f7a
  | 0, 15 => 0x9e9fa72bb76fdfdff7dfdff72bb76ffffffffdeffef56ffa
  | 1, 0 => 0xf56ffa0105627bff7fdfdff7ffffff514850100d22fdeadc
  | 1, 1 => 0x6bf77f79ed7e49c576f56ffa9e9fa72bb76ffdeffefdeffe
  | 1, 2 => 0x59cd76ffffff59cd762bb76ffffadd59cd762bb76f514d72
  | 1, 3 => 0x414572f56ffa59cd762bb76fffffffffffffddcff6bfbfef
  | 1, 4 => 0x9e9fa759cd762bb76f5bdd775bdd775bdd77d54ff259cd76
  | 1, 5 => 0x616058a63289d44890514d7259cd762bb76f9e9fa759cd76
  | 1, 6 => 0xd44890f56ffa940880dedfb7504810ddcdf60005220a9005
  | 1, 7 => 0xf67a99ffffff716f7affffff1a9f27840080d44890fffadd
  | 1, 8 => 0x5bdf77f568d8198d66ffffffffffff4040100980449f9fe7
  | 1, 9 => 0x21224879ef7eded895ffffff0000000a9205000722
  | 1, 10 => 0xa63289fffaddf77ffb861281bebfaf223209afb7efd44db2
  | 1, 11 => 0x3bbf6f188804e772d90b9767ffffffd54ff2ffffff202008
  | 1, 12 => 0x6bf77fa637ab000000aeb28d9c8fa629a76effffff021001
  | 1, 13 => 0x616058fffadd616058f56ffa41405079ed7e212048
  | 1, 14 => 0xa90052bb76f61657a000000ddcff6940a806bf05dffffff
  | 1, 15 => 0x2bb76f0a95270000000a9005fffadd0a90059e9fa7088004
  | 2, 0 => 0x5220005229e9fa700052259cd76000522
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 262 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 262 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 262 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 262 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c6 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c6 goalM u ys) : RunD dom_c6 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 62 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 62 → Z 3 i = true := (range_split z3_0 (range_split z3_16 (range_split z3_32 z3_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 290 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 288 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 290 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 (range_split z4_48 (range_split z4_64 (range_split z4_80 (range_split z4_96 (range_split z4_112 (range_split z4_128 (range_split z4_144 (range_split z4_160 (range_split z4_176 (range_split z4_192 (range_split z4_208 (range_split z4_224 (range_split z4_240 (range_split z4_256 (range_split z4_272 z4_288))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 313 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 313 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 (range_split z5_80 (range_split z5_96 (range_split z5_112 (range_split z5_128 (range_split z5_144 (range_split z5_160 (range_split z5_176 (range_split z5_192 (range_split z5_208 (range_split z5_224 (range_split z5_240 (range_split z5_256 (range_split z5_272 (range_split z5_288 z5_304)))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_c6 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c6 roots_c6 goal_c6 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c6 goal_c6 := by
    have h0 : isConstB dom_c6 goal_c6 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c6

theorem low_c6 : Lower dom_c6 roots_c6 goal_c6 8 := S_c6.noCircuit

def dom_c7 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_c7 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_c7 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c7
def pairsG : List (Nat × Nat) := [(65, 97), (67, 75), (67, 83), (67, 99), (69, 85), (69, 101), (71, 79), (71, 87), (71, 103), (73, 75), (73, 89), (73, 105), (77, 79), (77, 93), (77, 109), (81, 83), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [65, 67, 67, 67, 69, 69, 71, 71, 71, 73, 73, 73, 77, 77, 77, 81, 81, 81, 81]
def r2sG : List Nat := [97, 75, 83, 99, 85, 101, 79, 87, 103, 75, 89, 105, 79, 93, 109, 83, 85, 89, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c7.map (· &&& dom_c7)
def goalM : Nat := goal_c7 &&& dom_c7
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd75b63a4bdf4765fa63966b86218475a296457be0c52702a0383e9ca
  | 4, 0 => 0xfe3224dde6771536cd1027f18c78bb1643c198482a4ef9071cb3ddb908b2cc27
  | 5, 0 => 0x8b2cc27
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888888880000000000000000aaa0aa00aaa0aa000000000000000000aa00aa00aa00aa000000000000000000aaaaaaaaaaaa00000000000000000000aaaa0000aaaa00000000000000000000a0a0a0a0a0a0a0a00000000000000000aaaaaaaa888888880000000000000000aaaaaaaaaa00aa000000000000000000
  | 0, 1 => 0xa0a00000a0a000000000000000000000aaa0aaa0aaa0aaa00000000000000000a8a8a8a8a8a8a8a80000000000000000aaaaaaaaa0a0a0a00000000000000000a8a88888a8a888880000000000000000aaaaaaaaa0a000000000000000000000aaaaaaaa000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3210427044521448736457394853a457b44
  | 4, 0, 0 => 0x3278053528155278458357c53578b58375d58573e5835275
  | 5, 0, 0 => 0x835275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39c1f8003f0078000f00001c7c000e707e00
  | 0, 1 => 0x3ff8071fe0e3e000738000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1279cdfb493f217edbdf49285c7c26df7e7f6b
  | 0, 1 => 0x48241bff91f3feaf3f26cf7ab4dcc4929
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_c7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_c7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_c7 goalM u ys) : RunD dom_c7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_c7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_c7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_c7 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c7 roots_c7 goal_c7 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_c7 goal_c7 := by
    have h0 : isConstB dom_c7 goal_c7 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_c7

theorem low_c7 : Lower dom_c7 roots_c7 goal_c7 6 := S_c7.noCircuit

def dom_s : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_s : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_s : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_s
def pairsG : List (Nat × Nat) := [(11, 75), (15, 31), (15, 79), (19, 83), (21, 85), (23, 31), (23, 87), (25, 89), (27, 31), (27, 91), (29, 31), (29, 61), (29, 93), (33, 97), (35, 99), (37, 101), (39, 103), (41, 105), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (49, 113), (51, 115), (53, 61), (53, 117), (55, 63), (55, 119), (57, 61), (57, 121), (59, 63), (59, 123), (65, 97), (67, 75), (67, 83), (67, 99), (69, 85), (69, 101), (71, 79), (71, 87), (71, 103), (73, 75), (73, 89), (73, 105), (77, 79), (77, 93), (77, 109), (81, 83), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [11, 15, 15, 19, 21, 23, 23, 25, 27, 27, 29, 29, 29, 33, 35, 37, 39, 41, 43, 45, 45, 47, 47, 49, 51, 53, 53, 55, 55, 57, 57, 59, 59, 65, 67, 67, 67, 69, 69, 71, 71, 71, 73, 73, 73, 77, 77, 77, 81, 81, 81, 81]
def r2sG : List Nat := [75, 31, 79, 83, 85, 31, 87, 89, 31, 91, 31, 61, 93, 97, 99, 101, 103, 105, 107, 61, 109, 63, 111, 113, 115, 61, 117, 63, 119, 61, 121, 63, 123, 97, 75, 83, 99, 85, 101, 79, 87, 103, 75, 89, 105, 79, 93, 109, 83, 85, 89, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_s.map (· &&& dom_s)
def goalM : Nat := goal_s &&& dom_s
def NN : Nat → Nat
  | 3 => 5
  | 4 => 17
  | 5 => 95
  | 6 => 136
  | 7 => 85
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb099048efcdf31f756b19b025bb82e40e1526af
  | 4, 0 => 0xfdeee30ef4e85a17cad5b654b3d0b9f9a6e3d403a554020ca0c523929f57c05998da9d597e523271383abfc4376c6034277c4d8b24c6f6a814534f2a088701280147b8c3
  | 5, 0 => 0x9764ce14961e317693db07ab9293784691f0ff218bfc2af2898b90bd8572af7a84d1399a8310b5117abce8f47a84040278e9699c7728e51376cfe66c7661862d74e5bb48747324726fa1cea46e6939b56dc73b966b0c38f167afb922658c592c5c9de9ab5b8eb79f56cd9ee8562991bf5548cb2654ddcf46549a15a44ffa59db4bfe07734a54419648ba6cbf479dff88451353a33e9630a33acfce6639220de239130ba134c35b22309fa9c82f43dd592cd07f2629f552d8280c2cbc25cfe443240dc5bb2337b0ae1efd31f51de643611ddda7171c1786d01a2cc17f1814b0c71576a80914002ffb1392f5e70f47ac120ec1a0190a6dd8c90779ebd605395779
  | 5, 1 => 0xfe34762ffdef7688fd223a6df8d82426f50ae398f3d87004efd288fae8b041feddb68f3add4282b4da4d0595d8ddfb15d20593d1d05139f0cf2adf55cd343e03cc338dafca8289f2c7416f2ec66edaa1c4671a9bbf95c4cdba0ee274b4f68a7bb1d77edcb1ab22c7a7034c0da6f0e944a5fd2f3ba20601749eec07b9
  | 6, 0 => 0x6901b758689779ce6854618d6854534366eb42f9648c6fea6485260e63c6240062fabc3262f4d04662cd76e9629180ca5fb3d0405a3ae9a75a1f505e590af1fc58c0f6a758b9c2725665fd7056363f15554c16495548cb2650fc79d74eddc3dd4ed21ba04b0e4a2c48c20b54486aa58946424b0e43994fbb4387a56842a09c6840ed39fb4056378e3fb27ebf3ebdb9e0389247cf3129ed9c2baca99a2b0bc82d2a67bcd4270a097c242b795a1f3722621ce949411a491a0b188863e21572e8b7149f13261382cee0125be95b115aa3ac10ba360710a192e90ef147a80bb108a30b47ec760a5fc41f0a23c61709e9b8ef06f6b18005f98ab905362cf70302873f
  | 6, 1 => 0xec064237e74a3d13e5611c1de329530ce2e52b3edc5c7552d94e8445d3ac036cd244f80fce6b1717cd73a241cbfb42c5cbce5680c87b68fac690bbb6c3dd3da7c2d0a306c1cf855dbec05099bad7db1eba7ddef4b94e8931b83c419ab7a2ef92b66824a5b4e32632b47d3363ab03ddd8aaf4eac3a688c05e9a98688098b6a91997e3fd63935dd4aa928111ab8e0ab9ba8c3bd22789f28d7a887cf674887640f088065e7087499fa68747e315838ad7f38319afe78111fd0a7f90172b7ef6a52e7eec5e5c7e4b460f7c40a73c7963e5db7841bead772875dc7497481972a0c0a66df48b8c6dc768036c64c6a26adcc75e6a9026996a1cab516980f48d695dc5b8
  | 6, 2 => 0xfc893232fbd9dc50f9586832f4871264f393b524f279469ef102182aefb201d4
  | 7, 0 => 0xc699a3c7c626fbbdc0837cddbddceddabd5b33f7bc2e92adb960acaab08cea91ade65b8eade5188daaf0a539a8f195d1a5a91586a561a5d9a2ac5b0a9cf8a3a096c676f49599d5aa9547e2f9933d8b3f924d83869109e3379096fc3c9095b93b8ccbb44c875fc42a85a3435e828e6e5c7e4c71f47db95dcc7d1fd0aa746767d972f0b9e87278355b6d9c0ed1626b745f5bc62e9c4c5bfce54b6301764a36602c48e5230248bc727348bb2f72488b26d8478fd1293f5a02043429679233e1f7e5327cf25f327baf5e21f669d51fb143581f781c461f160b471a491a0b1a01aa5e11ffd7890a6482c90a39da2f06f722a005ca81560535bdc002a48ffd00f88767
  | 7, 1 => 0xfe51f864fe50b563fbf0600ff3b45d08f3a69d35f36ced5bf102182ae71839e0e471aadde44386f9e3bdcabce13f7aa6deff7ac6dea100bddc2275fcd73b817ed60ee034d3eb2253d30053bcceaa6e71c70f19b1
  | 8, 0 => 0xf39345edd575c20dd2cf330ad2cdf009abb8bc24aa8c1ada614e4215476df48e36e8af0520d9378b10e2a53f0947507f08a6a238085f328b
  | 9, 0 => 0x35cb7cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0a00000aa00aa00aa00aa00a0000000a0000000aaaaaaaaaaaa00000000000000000000aaaaaaaa88888888aaaaaaaa88888888aa00aa00aa00aa00aa00aa00aa00aa00aaaa0000aaaa00000000000000000000aaaaaaaaa0a00000aaaaaaaaa0a00000aaaaaaaa88888888a0a0000080800000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaa0000000000000000aaa00000aaa00000a0a00000a0a00000aaaaaaaa88888800aaaaaaaa88880000aaa0aa00aaa0aa00a0a00000a0a00000aa00aa00aa00aa000000000000000000aaaaaaaaaaaa0000aa00aa00aa000000
  | 0, 2 => 0xaaaaaaaaaaaa0000aaaaaaaaaa000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aa888888aa8888888888888888888888aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaaaaaa000000aaaaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa000088888888888888888888888888888888aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 3 => 0xaaa0aa00aaa0aa00aaa0aa00aaa0aa00aaa0aa00aaa0aa000000000000000000aaaaa000aaaaa000a000a000a000a000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a088888800888888008888000088880000a0a00000a0a00000a0000000a0000000aaaa0000aaaa0000aa000000aa000000
  | 0, 4 => 0xaaa0a0a0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaa888888aaaaaaaa88888888a0a0a0a0a0a0a0a0a0000000a0000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa000000aa000000aa000000aa000000aa000000aa0000000000000000000000a8a88888a8a88888a8a88888a8a88888
  | 0, 5 => 0xaaaaaaaa88880000aaaaaaaa88880000aa008800aa008800aa008800aa008800a0a0a0a0a0a0a0a0a000a000a000a000aaaa8888aaaa8888aaaa8888aaaa88888888000088880000888800008888000000a000a000a000a0a0a0a0a0a0a0a0a000aa00aa00aa00aaaa00aa00aa00aa00aaaaaa00aaaaaa00aaaa0000aaaa0000
  | 0, 6 => 0xaaaa000000000000aa00000000000000a0a0aaaaa0a0aaaaa0aaaaaaa0aaaaaa0000000088888888000000008888888800000000aa00aa0000000000aa00aa00aaaa888888888888aaaa888888888888aaaa000000000000aaaa000000000000a0a0aaaaa0a0aaaaa000aaaaa000aaaa88888888000000008888888800000000
  | 0, 7 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a880808080808080808080808080808080aaaaaaaa88880000aaaaaaaa88000000a0a08080a0a08080a0808080a0808080aaaa8888aaaa8888aa888888aa88888888880000888800008800000088000000aaaa888888888888aa88888888888888a0a0a0a0a0a00000a0a0a0a0a0000000
  | 0, 8 => 0xaaaaaaaa88008800aaaaaaaa00000000aaaa8800aaaa8800aaaa0000aaaa0000aa88aa88888888888888888888888888aaaaaa00aaaa0000aaaa0000aaaa0000a8a8a8a888888888a8a8a8a888888888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a000000000a0a0a0a000000000aaaaa0a0aaaaa0a0aaa0a0a0aaa0a0a0
  | 0, 9 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000aaaa0000aaaa0000aaaa0000aaaaa0a0a000a0a0a000a000a000a000a000a8a88888a8a888888888888888888888aaaaaaaaa0a00000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaa0aa00aaa0aa00aa00aa00aa00aa00aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xaaaa0000aaaa0000a0a00000a0a000000000aaaa0000aaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa222222222222222222222222222222220a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaa000a000a000a000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 0, 11 => 0xaaaaaa00aaaaaa0000000000000000aaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaaaa00aaaaaa00aa00aa00aa00aa00aaaaa0a0a0aaa0a0a0aa000000aa000000a0aaa0aaa0aaa0aa00aa00aa00aa00aaa0a00000a0a00000aaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaaaaaaaaaaa0aa00aaa0aa00aaa0aa00aaa0aa00aa
  | 0, 12 => 0xaaaaaaaa00aa00aaaaaaaaaaaaaaaaaa00aa000000aa0000aaaa0000aaaa00000000aaaa0000aaaa00aaaaaa00aaaaaaa000a000a000a0000000000000000000aa000000aa000000aaaaaaaaaaaaaaaa00aaaaaa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000aa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa
  | 0, 13 => 0xa0000000a0000000a0000000a0000000aaaaaaaaaaaaaaaa00aa00aa00aa00aaa0a0a0a0a0a0a0a00000000000000000a000a000a000a000a000a000a000a000aaaaaaaa0000aaaaaaaaaaaaaaaaaaaa0000aa000000aa00aa00aa00aa00aa0088008800880088000000000000000000aa00aa00000000000000000000000000
  | 0, 14 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaa0a00000a0a000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6282844060808040e2420841a0c60b40e182844
  | 4, 0, 0 => 0x1e4450d30a3c683186948870c3c2a8d066c80b5061c10f00a4418a1e15418e040422871a0cb8451a0cb8432a1cb09084947911a50628f0e34a155203430108a34386241148871a509a8d06289045
  | 4, 0, 1 => 0xf22085165
  | 5, 0, 0 => 0x223418f2e658791040e6ca6003c82622a5478d06608bc61e4468320c587871a081956224018d269d87911a2882261a0cc0f4d0d878d0640a9b64c3419808c193111a0cbb7620341ad08c1878d0661fbe622341ad24c9930d0640b846
  | 5, 0, 1 => 0x1e3419b206987a61a0ddba64c446a2268d87911a424c8606447021e0588871a0c79760644126972987900634aa761e4468330d9879022584aa61e4131112a587911a892236205849b1e11930d063cc396203419b231d81911a425c86
  | 5, 0, 2 => 0x4c44690284d930d06608af61a0d69022bd8791067c70261a0d684204987911a0e01961e986a22a8d9310063498461e4412693299311040c9ca64c341982e11880d066c7c561e448031a2981871c0878461e406862281888d06621416
  | 5, 0, 3 => 0x4c341981ecd87a62c4049561e98690285586835a3c83361e0c69099218791043418a61e4510d36a1888d066c7c461e4468318a193111a0c9a861e3419b231987a6040caca61e44b09203193112c4049361e4480a1a59930d06608bd6
  | 5, 0, 4 => 0x20446ad1ed1838d0660784622406861e05880d06287846220c693201d930d06607b5620341ad1ed5888d0e1879261e4480d0c29931006349a561a0c7843065888d062879261e0c126992987910e34a2161e986832aa193111a0cbb26
  | 5, 0, 5 => 0x8072c2478461e341ad58ad88871a0819361e3569022b9888d064099b61e4481f1a1987911a40e9c61e448033c3987911a40a276223418f30e1880d0e1878461e44816122993111a607b464c4018d265587831c088a06
  | 6, 0, 0 => 0x1e9889620250b911a0d68f2049c7a6223481442e00783221c6d661e9889006371b801e406835b51800d064298f08c3c890443449b74c448031a3c9b8f220d30d2075c00f4c467cea2c3d311200f0a171e446831240638f223419b20a1d3111a0c80926e988031a847847
  | 6, 0, 1 => 0x1e988a2123413801e446835b39800f223419832c3c81106986d274c34190303c238f22348020735c8111a0cd8fd0e0068f06429d46003c8871a0a7b001e4680d066187a61a0c8092ae00791201e7d161a98803c03c238f22406870619c7a62234190cae007a61a0cc546
  | 6, 0, 2 => 0x1e9888d0643338f1a0cc2622fdc791203418714e3c8112c2536471e44683309a83801e4480d062987910e0868312e3c890063512474c448031a849b8f4c4469007a9c1911a4012696e98683303c88471e448030e34f3901a0d68f2211c7911a0cc2680e9888d063cc377
  | 6, 0, 3 => 0x1e4088d4c0edb8f4c3419822adc00f22406870cc98890063511371e4480d0624538020446835b5587a61a0cc11a8e3c6835a408ab72098683b23c23801e413112d6581a6223480fd6e3d311443411471e406835a46a3801e4438d066187a6220d16104e007902340b096
  | 6, 0, 4 => 0x1e446832060cb801a3c8d09f3988111a0d68faae3c19120343da71e988900636fb801e98896133987904c44b09b2e3c8871a0819471e446833098cb8f4c4018d4255c79022341d954e00783221c15161e44690049a4b8f4c446833195d3111a4010326e013111a0cc556
  | 6, 0, 5 => 0x1e988831a42eb911a0cc0f4d05c7911a0c82136e3c1911a083d77003c8900e584b111a0cc0f4d09c7914c1c68330e3d30d200819570034791214e7b0f4c4018d4455c783221c682ace3c8904c3418a71e9889045844ba622341981f55c7911a0d6909ce0068322429d56
  | 6, 0, 6 => 0x1e4088d0625538f203419b23a5c00f064684ea2c00790225849b61e448260e584ba61a0cc0f22c1c68f2240187b0e3c89006350a771e341984c45f38f06348024d31c80d06b479160e3c6835a408ac74c44683203cbb8f06448261b69c7910e3410342e3c88d4c401dc7
  | 6, 0, 7 => 0x3c811a13e8b0f224019f1a39c68f2241303b0e3d30d06608ba7003c1910e38130f221c682073dc00f4c44683cac00783234c68264c44683303d938f4c3419822edc88d06b479064e3c8830e7c68271e98890063713801e0c890a7458826223418fcee3c8900e341d97
  | 6, 0, 8 => 0x4c446831e60bb8d4c448031f79c0261a0cc0f08c0080d06b47846009889006349b0f2044683b26dc7904c4418db2e0d30d21587847
  | 7, 0, 0 => 0x3c8114db06897003c826233c6897003479120983cf71a3d311200d16081a3c890068936f800007834c467516003c8900e3418971e408a6da3418981e0c8904c1c6d181e448260e341968003d311208868971e9888d20081a181e9889006351218003d3111a0c4ce71e413111a0c4d98000079006468516
  | 7, 0, 1 => 0x3c826220c4d17003479023401cf7003c1914c1c6827003c19120983d17003c191203438e700007904c467d16003c191a03480270034791a0401a27003c8111a0c49b71e441a6d83480281e988839e3480281e448260e3418981a3c8a6d8401a280000783221c6826000078322403d16003c803229b6d17
  | 7, 0, 2 => 0x3d3119e34802700347a6233c82270034791200c39f7000068f064684e61e0c88d20093708003d311200c6a170034791069b64e700347a6220e7ce7003c82622367ee700007a6223419861e9889006886d18000079022341ad61e0c8a6da348028003c1a6223485671e446a6da401a28003c826220e8f17
  | 7, 0, 3 => 0x3d3111a0c8187003c1911a9b6ce7000068f204684f60034790229b64f71e98883123480281e988904434189800007904c44b096003c80323406d171e408834db06d181e41311073c6d1800347a622401e07003c811a03419670034791201c1cf71e4088d4db41cf81e9888d06404a18000068f06448536
  | 7, 0, 4 => 0x3c8111a9b6cf7003c82622341d97003c811a03418971e408a6d83418981e4088d06253648003c191201c6d17003d311068868271e9888d20081948000068f4c467ce6003c8900e341967003c1a622401517003d311200d15171a3c8904c1c1cf81e9889006351618003c1a623386d17003d3111a0cb4e7
  | 7, 0, 5 => 0x3c811069b6517003c826220e7d17003c826233c6d17000068f22403cf61e0d3111a401568
  | 8, 0, 0 => 0xd1e0d3119cc0068f200c8d061a3c811069b638d1e41311073dc7834c4469004e347a622401a27003c8034c468b0f209888d0625c68f06448260ee0068f20988cf61e401a622368b8f209888d0659c00d1e0c8900ec3c803223536d7
  | 9, 0, 0 => 0x68f200d3116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e001c700fc0000001c00f0000000000000039dffffe36f0fc01e07e1f87f00000000000000001fffffc700039c1e000060
  | 0, 1 => 0x1ffffe000ffffe1e001c70ffffe00000000000001e001c7000001ffffe3680fc001e001c700fc0000000000f0001e07e1f80
  | 0, 2 => 0xf0001ffffff80fffffe07e1f870039d9965436fffc01e07e1f8700001ffffe000f0001fffffff80039d9965436ff0001ff801ff8
  | 0, 3 => 0xfc01fe7e1ff70fc0000000000fe00000781c060ffe1fe7f9ff70ffe01e799c7600001990003680000000001c00f0001e0001f80
  | 0, 4 => 0xe3e01e799c760e3e01e799c760039dffffe36f0e3e000001c00ffc01fffe1fff00001e0001f8000000000000000039d9f655f7f
  | 0, 5 => 0x1ffffe36800001e0641f870e3e000781c06f039dffe55fff0000199000368003e01e799c76f03ffe07e1f87ffc01ff801ff8
  | 0, 6 => 0x1e00000000fffe1ffffc7f0039c0000036f0fc0000001f870039dffe5436f00001ff8000000fffe007ffc070000199654000
  | 0, 7 => 0xe3fd9f7ddf7f003801861006600001ffffe3000038018611c66f039df9655fef00001800003000039df965436f000001e799c00
  | 0, 8 => 0x1ffffe000f0001ff801ff80039d9965436ff0001ff801ff80039d9f7dc36f0e3e1fffffc76000001e798000fe3e1fe799ff6
  | 0, 9 => 0xf03fe1f81e0780fffe007fe0070e00000781c060039d9965436f00001ffffe000fffffff801ff80fc01e07e1f87fe3e01e799c76
  | 0, 10 => 0xf00001e001c700ffffffffffffffffe00001fffffc62669abc90fffffe1ffe38f0e001ffffffff00001fffffffff1c1fe1866389
  | 0, 11 => 0xffffe00000000fffffffffe07ff03fe1f81e0780e3e1e0001f80fe3fe1f81e07800001fffffffff03fffffffffff03fe1f81fc78
  | 0, 12 => 0xf03fffffffffff0001ff801ff80fffe1fffe07f0e0000000000000001ffffffffffffffffffffffffffe0001f80ffffe1fffe07f
  | 0, 13 => 0x1c00ffffe1f81e0780e3e0000000000e00000781c060ffffffffffff0fc01e07e1f8700000000000000000000000000
  | 0, 14 => 0xfc01ffffffff0000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24120be281d724fc85ea7e1fa7fdb7b55d7f2d89b7dfffffef6f4fc85ea7e1fa7f4929558012d8ad373fffffd729b7dfffffef6f
  | 0, 1 => 0x89253ffffe800ffffffffffffffffff55d7f2dd64921fe281ff29b7dfffffef6f6fda5fe7e1ff74fc8540561285fdb7bfffffffa
  | 0, 2 => 0xfdb7bfffffffafffffffffffff56f9dd96557efffdadfffe1fffcda53fffffa80fdb7bfffffffa1279d9965476ff4929ffa81ffa
  | 0, 3 => 0x6fda5fe7e1ff76fda5545612d5fe9a9fff81ffe6ffe5fe7f9ff76ffe5fe7f9ff71258d9964076f24120be281d72f4929ffa81ffa
  | 0, 4 => 0x6ebe1fe799ff62e3e0be799d76dffdfffffffef2e3e0be799d76ffdadfffe1fff44801ea281fa24480140001280367bdbf6d5f7f
  | 0, 5 => 0x9935bffffef6a46c85ea6c1fa72e3e0be799d76f6fbdffed5fff101099920076a20360be298d72b037abfa9ed7affdadfffe1fff
  | 0, 6 => 0x80001ffa808002f7f6be7ffd771258c0000076f46c84000017a79279dffed4f6f80001ffa808002f7f6be7ffd770021199654000
  | 0, 7 => 0x3e7fdbf7ddf7f02380986105669935bffffef6a263a0be691d76f6fbdffed5fff101099920076a9279dffed4f6f2c360be799d72
  | 0, 8 => 0x8b6d7ffffea05f6dadffec1fff1b79dd977476ffd929fffe1ffa1a7ddbf7dcf6faf3f3fffffd7608240be798800febe9fff99ffe
  | 0, 9 => 0xb037a1581e0580b6d60057e0052e1a0be781d76367bd9d65577fad373fffff850fffffffffffff6fda5fe7e1ff7febe9fff99ffe
  | 0, 10 => 0xf4929ffa81ffa0b6d6aa7fed2776dac000017ffed862669ab890dbedf41d7e28d0e080aa781d2600000aa280d22d1c1f41866289
  | 0, 11 => 0xbb7fe15d7e05dbb7ffffffe85df4b7b5581f2d86ebe1fe799ff6be3fa15d1f05c24120be281d72b037abfa9ed7ab437abfa9fd7a
  | 0, 12 => 0xb937bffffed7ab0128bfa80d7a0b6d60057e0050e0800050100444801ea281fa2bb7febfffed7ffffffffffffffbb7fe15d7e05d
  | 0, 13 => 0x4000aa281d22fffff55d7f2dd2e3e0145190540e080aa781d268b6d7ffffed270b484aa7e0d2702485004402050900140560000
  | 0, 14 => 0x4fc85ea7e1fa72412014001050
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 114 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 114 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 114 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 114 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 121
  | 6 => 508
  | 7 => 662
  | 8 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5d7b27cb40997379a1d24ed933060468fba962875322b405e7879b559a723e7202ab215
  | 5, 0 => 0x8d08466a8bae3b45875fc42a8594a3d9832f6167828e6e5c7e48d2c67a9f46407298916471b3673f6ed429296c7edc876a02d35b6854618d642b275c63ad6a83620c4c6d6016db585ee3bcd2590627875434d1b94dcbf6a548f7913d48846c1246372e9f460af5b6450c719444c21a914292ea934057c8f73fd8b8373fb27ebf3f5a02043742ab2f35cb7cbb35ac5856357629723511618c34e771ea30b1bdf73095725b2dd7f7e02d4f02812c0799792a2fa4cc2906a21227db31ea24d1971c2326cf3b2309dc1c1daa5cdc1aedbe8a184014141626119a0fd0403c0c6c228d0bf1ae02081c61b20720583406d6ad7f05fd7d9404d6f1bf0469ac6d04340cff
  | 5, 1 => 0xff62b731fe89e934fe316c79fe000ee3fda979f4fd950f69fc195048f55439adf40f4673ea4fd26be889297ee77ec432e70d837fe63f3b28e2e52b3ee16de55ae01a20a8dff9b905ddf6530eddd01996dc635134da1d25bed9b1d2fcd493a7fdcfc26858cfc2522fce5d2d1ecaf16677c85cc056c7a36122c77e0cadc2ef31f3c114219dbcdf70abbb3cae33baa70ea3b9e8a8fcb960acaab86b92bfb835032ab80e1addb12e2b33aec1d4feabd3b4d1a7cbb3d4a73645eaa4fd6c38a3a188c8a2403ee29f603e149f07c1599e0109ff95793c1092799b408efb6ce58e5812a28dd55969
  | 6, 0 => 0x2086e324201bad501f9224ab1f90e1aa1f6d20081c7f63e81c60441d1bbfc7fc1a712a88185424ae181d7a5117a1b98e16854e991627692014c34ff2148fbc731487f1d3142a6df413c199e413accf971395000a137aae1212d5d5c812c17f2b12c099fb12890187121e42ac120ad96c11edb7d41127380b10e2a53f10b4004c100a05c10fbe66a50f443eb50e5911c80d4654230bb088200af4f4190a653d7c0a03423709d660ff0947507f0916b21b08a6a238085f328b0740870106f9c23106cdaee206bc0e0906239e4b05db97a2055817dc05362f4705038c2a0445e08f03bf6e48032b43950288901e01fea24b01140cd500cdebe40064e36300175cd4
  | 6, 1 => 0x3e308aa53d70c4883bd035513b3e73203b35bc113aca35853ac8f2843a091ac739979e06390c3ae4385fdd79383f8b5437337ca936e8af05368281fa35d8fbb835cb7cbb35784ba33465ab18341e9cb433f420d333f3a05033aceb71334d690b327c20e5321af71a315418fd2f4dec132e59fe732e2f374e2e214ac92ddcf6e32db6bd6b2d0296042cd014ad2cbce8652c82c32f2bbef48e2b5950b22b4cd7162a9c79a82a40777a29fb5f6b299ef4e02998620828b7638328304b782827c66c27f5eaa526fd1e9c26f0d9a32647631c25eec96624637a792462377823e60db5229d57d22251a900225065ff221f0adb22190745215803922150afcc20d9378b
  | 6, 2 => 0x59ffae9959f379fa59b476aa5975472758fb240658f475c158e81f2a587bdbf35871b199583f2be75813c89a5770f526575759ee5728241a5721f99d566462f9560a422055b66ec45522242c54edd4f9547d684854231ff3534b514d53381eae527fe3f651bd0a9c5099a4c5509483495093b5cd508abce8507363a84fb9493f4f3de1c84f0928344f09272a4e96a16a4e1b1a044db92d734d3c23cb4d094e504b5812844b36f7664b05cd5e4aa9e7c04a550d2e4a2ed3b648e4a27f480be2b34773d137476df48e46609062465f871e456eddef454254d44456d07243f50c4c43ed86d843732be0434aec1d425da2db41eccb54413dc3b44114fdcc3e68f3d4
  | 6, 3 => 0x7c327e377a6b8e0979ea736178ebf48d784bbefc77b45e2276e037cd76ae47b57609c117753b8ccd74991ef972f12b6f726d7efa7148c70b70dc0689705a3506701767366fc720de6f5b5c756e62627f6e0700e96d9c292c6ccc939c6cb4254a6c039af26b3d06b56a6c3e48692335be69123b5d68df8cea683bca0366db944b666652e6660cb56f66095cda65ad011063e508b4636a7435635213d462c5708962aed625629b03f56276ecae62363c0f619b3ede614e421560e05e5f5ff68c565fca83c35f6001805ef3cac45e3fb59d5dc9ae275da596e05d85ea265d1115435cd8bed75c6489165bf45b165b7f5c6f5b5a4ae35adb97ee5ac06cd25a8fd820
  | 6, 4 => 0x9c94ac299c68d5529b5eae389b20abbe9a98624e99b6da1c9974c94499023bfd96860e8e968332029641802695bf31d3955765dd94f315699430e62f935aaac69359206993337c66930d980b92c692d49290e1ab92798e68925d297491a9608a91950b9d910eaf4f9109e3379076ee578f0babf48e44bcc88c41be138bface728bf4627a8bcc32bd8b56beb58b21ed9f8abaaaf28aa695e388d43a0688a436f288178c3488146249875fc42a874cfec9872978a486eadd5585e3e879855e792a84f8056184616cf9845b46988444a86283aba0a683869c0383243c8a81c7819581b832f37ede80f27e4b51727dcbcab67d92a3a47d7d85607d3272b17cd6cfa8
  | 6, 5 => 0xbbf375fabb73edf1bb2f943dbaddc70abab6f781baa682ccb7b3cca3b75db5c7b6cefe3fb674f9b0b6625579b4460370b38904e8b3666d38b312e58ab2e28984b1c70641b17c319db17c263ab16ce568b152a60cb12e2b33afd533a6afd3fd0caf68f709aeeba11dae1133b6ae06fad6adcaab15ad80af83ad2fea98ad292fd4ad036c57ac03494eabd3b4d1abb8bc24ab0652e6aab77e27aa928509aa8c1adaaa44571da7fc4e7ca7d045e9a650c002a63dda9ca6220b9aa5a91586a57c34a3a4759667a32af8aea2fef01ba2a55cb3a2817e6ba20f439ca1d4e392a1bdf97ca107c1bb9fdcf7199f1e13569ee07bff9e98f9df9e15d5ea9d6d3c229d4dc961
  | 6, 6 => 0xe1d61c26e1a31f02e18bb705e16addf3e0b1a15ddfbe3e6adf94b2d9df703800dd4ec420dd4062f9dd14ffacdc5db853da8d1e97da6f2172da3b53cfda15c19ed75d81c2d7567a2bd6ce9b62d5b25e96d594e3dad575c20dd527f2aed4c935b6d446617ed4183d9ad2cf330ad2cdf009d2a10f26d251c87fd1252735d10d3dd8cdbed2a4cd6d2691cd01d19ccc89fa4dc9e46fb8c93068efc8bffab2c87a0717c74e41e6c72a4e23c6b80870c55ebd2ac51806a9c47ba456c457b31cc434b884c23d24fac23c8c1fc19a0b14c138f733c0d2ee78c09f024bc0972729c04dca46bfcab6bdbf9e68ebbf74e4cdbe54a0edbdf45701bded74f2bd8cb0f9bc7aba71
  | 6, 7 => 0xffde35c2ff4dac69fe8be948fd4d0393fd10a0a3fc206249fab6ccc2f9cbff20f98a4cabf9462ed3f904e5b2f87badc5f7b257a9f763966df74f0c7bf678d112f66331aef5787d4ff50a7461f39345edf2d087c3f1f35df9f1f130c4f10c54f9ef3b699aeeb32487ee568228ee1e3750ed47578deca44161ebcb4a69eb4f71b1eb3b1535eb0d946eeab24b9bea1505c2e9852c5ae982a811e94e56d7e926ab84e919e7ebe8f995c6e8690d25e7ed871be70d837fe70263e0e6c945f2e6309ad2e5c92790e5b46047e55eb23fe4e5010be437f8dfe3f3d8c2e3c4bd3fe3bdcabce3a1abb1e2f688f5e23c2db1e2298574
  | 7, 0 => 0x157daf87155a46ad154560ff14a4b2b8145d430b142fd03f141b5c59140e10e91403c7ac13756e8f12ee021312af7a221182d8d810e2a53f10c686340fad30960f0ff6e40ec7f9850e6dfdbc0de44e0e0de25ac70d41ac800d415c720d177eb40cfa3cd30bda19cf0b4296e80b3b7c980b396b880b03ecfd0af1fbdb0a94de1f0a1e4a4e0a1b5233097c64d5087d609c0878d5ed0842ad4d079a707807648714073d6ff70711d05f06827d6e0648f94e05a84b070560db5a0555dc2404d5012404bdf81104bcb51004825c4503b7ceda02f9895f02d7391902a5e16e026e00320258db1802116b6b0210ed2f01d7938501d6508401b53d6401adaa16009b99a7
  | 7, 1 => 0x30d4a207309ae7e52f3a94342d98f4542d97b1532cf5e1492cd7480b2a8446002a550a4c2a357b2629e3dad129b7d23e296bf61c29432c8a291723f728fbbcdd28cfb44a28a5aa322849fa672747ae8a26fd1e9c26f7cc3b26af272e25a6aa4025820af4257441d324935672244b9566243683e52426fc6a23fbcb0323dbc47b2380195e236c00db232e631c229ba66822851d12225923742192f11b20795a43205af5f22009dcbf1f7775bd1ddae05a1db466ef1db323ee1db1602c1d7d76671d729f1e1ce0b5bf1c84bee21c60441d1ae9c8521a8b706b1a6c32101902a62518f024ec18e6b09318c7f2d6185771bf18326ef1182064a917c4b4de1624d418
  | 7, 2 => 0x45eef76a44c7d71244c694114472ea46446f9d5d43b5344b434c43a3430d098342e6bf8542d16a464285f7b9422a47ee4175c1dd4149b94a41202d6e40e67467409f88953feb05ba3ec06cca3e73a3f93def3d633ce6ecd43cd267563cd20b193cad1ca83c883e823c6c800b3c494b8e3bd7f2f93b896c123b83b94d3b807b5e3b3615863a95673f3a4df79239cbe0b139c5f10839c4ae07397b7855395814bb38e8b46d389f3f67384fb0fa3819ebb737d42af037bc132337af02b3376793063742ab2f35cb7cbb358474a2358331a134ca15d934513739341e9cb433fbcf0a33ea57d432e2f3ac32cd258a32a8405d31bcbffb317f2f91315326fe311c11b4
  | 7, 3 => 0x65e94c5d65df4fb5658be9f56584b7fc656465d764a9f3c76458572c641111c963e10b6563c3938e63c2508d6388e69a637063826328f3d562c1ebce62a5ba5661954a8460e2579760e114966072438e5fff2b535ffde8525f8e205a5f5e1e815e4feae45e3fb59d5bc7d9245b007af55adb97ee5a8a03eb5a61231f58ae888357f0903057853957575930c456488785560a422055f3808e55ad10f754806fad542c8464538bd61d536c050e534466705328001252c7fc925288ec3a527890b24fe198064f85c6fb4f3de1c84d5ae2604d105b7d4c08fed64be3ba334a00bdde494ea70748e4a27f480de92947bb3476478e8e28476e661546fc379f46ebd8b7
  | 7, 4 => 0x7ba2f8d57b3ff4877ac0a7227a9f46407a57d69379a50e43795cb99578786cf977d9633d77272fcf7720dc0d7706ddaa76cd61667676550975fa944875e72485757a33597426d26374258f62740116aa73b1f1c27397e6d77279785c723243ec71e70bfd71cb04077162464a711b8ff17065286d703e0e7d7035a5006fe3640a6fd1a6586fa4c5756f9d60366f55f0896d4c52956d179be46cc39d836bfc92176bf1fce76bbe6b706bac66896b96fc396b8e16db6b7de6a06b5be3d06b5565286b184dc06b1474236a823a136a39b9a86a36b0636a0444ea6980855669123b5d68f50fd468d7740c6853e40c680a7ee067de764d679489f3666a229165f10f80
  | 7, 5 => 0x95f71c2895d69a81958f2ad494eae54693da146993d8d168934b99e5933d071c93318ff292d1db939253287391b2704f9076ee579056a2908f7db8a08db6bdb28d3e042c8cf071c88c94c1fd8c8a1c688c7ef1b78bf508e88bc3d07e8bc29f0a8b6820b38af234568a43f83b8a083b6989d862b489d71fb389c3b19188eb091f88de1e0888a436f288a32fec87cff58987b17cbe8724891c86d9512d86cfe4a8861ad2b385c75aa5844c4eed842c1fc5838e792382db494781eacc6781cde2ea81bec3d481a66a7a80c33e3680702bd07f6a16e07f348fe87e93e1a17e07ee9e7d92a3a47d6740577d4d6dbb7d12ba6c7cc387dd7cc244dc7c20cc717be61922
  | 7, 6 => 0xac3375faabd4b071aba94d24aab77e27aab6d79eaa9eefd8aa9c7597aa233626a9fe4191a9b6d1e4a902de67a8e1530da8ba64f3a80977dda78dc3a9a71fef8da70a73a4a64b06cea649c3cda5aa5887a56af504a562e8daa534c4f6a49d923ca463e4a1a462a1a0a43e53baa4293152a427ee51a41586aea3fec810a3436d38a237b5d8a1d705c3a1bdf97ca16d60daa0bb8529a0ba4228a00d10d49ef5c9cc9e15d5ea9e129d889ddf6d039dc67f369d910e7d9d879ac09be8dc8f9a3bb1039a3409b49a15778b999df09d999b02bc9953930f9916d76a9878bd3098777a2f9840b77d975a750c96f818bb96b9c6c59680a36c967748c8967257189604676d
  | 7, 7 => 0xc6571dadc4fbd392c4ed4435c418a74ec40383adc389efc6c3594d98c26cbd7cc230d6e4c1872cc7c17f980cc05856e9c0508029bfb5bc2ebfafd1e2bf686235be706fefbce97708bc18035fbbf9b3b1bb9de651bb8010f9bad6fa12b9669896b93cd013b8f10d40b841f7e5b80f8c6cb7b6cca4b773c39bb708a1e0b6ad77b1b68a2b5ab651c7e6b59fd175b4cd3498b4cbf197b49e274cb406e8aeb405a5adb3ab38e3b3a9f5e2b33ba552b29b23f1b29af70bb28353adb253875eb23a4498b21cdfe4b1cd980fb148dca1b0d07b29b0ab7686b053c66caff494eeaff351edaf272522aeec5c18ae64b28cae4b8574ae0a72d5ae092fd4ad1ee42aacd5ee6e
  | 7, 8 => 0xdb3a5808dadc0216dac11c9fdaa14ec7da3b53cfda10cc55da00a080d9f3e422d9b930d3d9947b55d8625512d8404e5ed7e26735d76a3d52d768fa51d733a29ed692f457d68c2f65d64b84aad591477bd581191bd561fc5ad560b959d49decd7d42e2ba0d3ec6554d362b51fd346e61dd3018a56d2cdf009d2a10f26d2776adcd208b7a5d1facebcd1ed869ed0fe994ed0b8a7d1cfd0dbd9cfcf98d8cf27faedcef0daa5ce502c5ece08bcb1cd01d19ccc816beacc8028e9cc57e2b7cc554676cc293de3cb3ab06dcb28a52ccafc9c99cacd8c5eca9216a5ca5231deca2c13f3c9d11736c9b18397c96a13eac8b06ab1c8450013c7ebd4e9c7dd0f89c66e6b6a
  | 7, 9 => 0xf4b07837f4550b4ff4074d70f36bbd5cf36a7a5bf3499775f33fb4c9f33e71c8f2e0a6cdf26de922f242a299f23335d3f21a5ae3f1beab18f1624961ef6166a2ef3b699aeef3f9edeec589aaee7e3a5eee080723edf1deafed457ecdebddaeb8eb45520deaa4a3c6ea7f0623ea5d3419ea235658e9de57dce996e82fe982a811e93b3864e90a3081e8c593e7e7286976e68404b2e682c1b1e66cb263e669d5d7e5cc041ce584946fe482904ae47067dce45e7903e3765b0fe27756d6e243cd49e23ca387e1e418eae0dd03d8e0cc849cdf42d832decef75edecd438adecc0089dea10c20dda7812bdd3ac0a9dd005ed3dcf96fcbdc7adfe1dc2e3be0dbdb064f
  | 7, 10 => 0xff91566dff300ed1fe772438fdfe996ffdeb3189fc92392bfc469bc1fb44a286fb435f85fa2afaf2f82e5035f7f39064f69df009f6554372f6260f3df61cb4e1f6124c5ff6098899f5e643ccf5835a94f5714ebff4e970bb
  | 8, 0 => 0xfb7506e1f6d65e1aecd4ac65dfbfd18ed7231c14c6bfdd3fc3dea148c2fb7504a7c420c39cc23ab99880be5390953e0580b0b0a067ba41c264d3dd365e40ec375668070d563bfe7a41c98d3b3a668703385e460b35cb7cbb32cd258a2f7db59b17c97e491703325f16a7829412f0de9f07602e5207257b0303b7ceda
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10810200210204c13248080082081304842046090840800304410006088200108102
  | 5, 0 => 0x402104000000000c0000000000000000010820800210410004208200000002000000080000001000000020010810300000004000000100000002001081020018220400000010000000100084104002082040021041000428838010510400182208004104080060882000000030018820e0000001a128410280000004
  | 5, 1 => 0xc000000080000002000000030010a20e0000000908841000008010060a1240a00210410006088200108102001822080041040800000008010510400000008003044080000002001011070020220e00410409820310280108102000000090541080c0000003801051040018820e00410408006488100084104
  | 5, 2 => 0x1822080030440c008288200108102000000040000000800620838000000200182208000000080000001000c410782a08400000000140042082000c110400000004000000180000002c15042030000000a000000100042881800000020018820e0031041c00840810010410284a1040a00000011008410000108102
  | 5, 3 => 0x40010820800420408000000100109105002102040030441000000018000000184a1040a000000180000001800000040020220e004204080080883800c410782a0840709420814004208200108102000000040000000c006088200000001
  | 6, 0 => 0xe000000100003081800000070021020400000010000000200104102001082060000000c0082880000000020010020000400402926210300084104002082060000001000000020008010000208204060388180084081c2508206000000040042040c0000002000841030702440c0000001d00841000000a105
  | 6, 1 => 0x21020a0000000800000010000000400000006804208000000001000841040018820e004244140000001828c42060000000612310818000000380000004000000070541080d0082100201082000000000a804148000062083b210c20600000004000000040042080000061030021020400420408000908020108200
  | 6, 2 => 0x1082080021040c0000002a01082000000000e0031041a1284103000000020000c20a0001840c000000180104103402104000000001d908410300104103000000080000000c0000001000000070021020400000010000000200000007000000080000000c0003081801051050018820ec4430818040510000006100
  | 6, 3 => 0x108208000184140062083800000020000000a0021041400050828000000500000008c44308180000001b11082060010820800200400000000180104103000000000004841400000020000000400208206000000100000002800000020301440c0000000c0000003800000070502440c0042040c000000200109105
  | 6, 4 => 0xe000000040000001008062006221240c00000014000000280000004002102040000000c00050818000000384a1040a0000001000000025448020082a08400004104000084081001081020001420a0000000c0000001b110c20682a084000031041a0a82100505042000021020600000008000000000000004
  | 6, 5 => 0x1082080000001c0000002800c4106a89004000000001000000028000000100000004000000080042882800000020000000600000008000000100000004a020a400123108180000001000801000000000c0000001000400803210c20600024206000000001407103000121050020820480420801088410300012103
  | 6, 6 => 0xa804148000009082828c42060021020a0000001c000908280012103000000060000001000000038000000400000002000484000042082201082006221840c00008400000000100109105000000080000001c0082082800000040001420a0000000c00840828008410400000007484148000003082d44c4206
  | 6, 7 => 0x6421040d054108000000002001081020000c2060000000c000000180000002000142060603881800620838181220600000008804208018886103001041050000000e000484140084081a0108200002082060000001000828820180a2000021020a0031041c00428838000000200000008122008000084882d1508206
  | 6, 8 => 0xe0a31081800050828000000282a084000000000c00050828000000484a1040a000000140000002415042030000000e0004841400090828000000200108208004244140082082d1480200000000040000000c0042080018802000000000b5131081800030830000a1050000000400028400000000100000001
  | 6, 9 => 0x80003841a12841030000000282a084000042041400848828000000482a08400000000110884100544802000000000e0000001c0000002001081050002420600200400000000200000002001002000031041e0a8210000000002000000000e0488180084082800121050900440000000019888410300000007
  | 6, 10 => 0x80021040c0000002801081000018820e0000000800000030008410082a08406000000100000003a010820000000006123108180c40100000000024221040c000000100000003c30c42060301440c0042040c000000200000004000000060021041188861030010410300000008162008000c4010000012105
  | 6, 11 => 0x82a084060031041c0084081d150820600108208000000100000002000841040010820800048416128410280108102002082040042441612841030000000700208204003104180005082800000026221840c000000080084882800000070021020a0000001c00000038000000584a1040c0041441400840818480a200
  | 6, 12 => 0xa898840c8042080000000023110c20600208206003104180000002000000030000000a0000001c0000003c250820600000005054108000000003c15042000000000412200800004208200006103001002000a0388180084081800000070000000a0000001c004008002812206a898840c0000001c0000002b210c206
  | 6, 13 => 0x82a0840000200400006408300108102402104000031041988861030000000200000002004104080084082801081026221840c120188010042900000000050000000a000484140082081028c42062020840000008400000000200108102000000060041040c002008000006100000000040042040c004208180109105
  | 6, 14 => 0x18820c000000102462103415042000000000a00000014000000200000007000000088042480100841000000000282a084070942081a0a82100000000040000000e00214415888610300108105001082080004841400000038000000000000008000000100009081848802000010020006048818000000380109105
  | 6, 15 => 0x10820a0004840c0000000000000070018820c0000001000840800000000200000006000000080084082800000070020a206000284140000002000000056221840c0021041000050818000a1000000000c0000000c0009082800000060000000400018414000000200000002
  | 7, 0 => 0x8000000100000005002082000020040000000020000210000080200000000080084081801091050000000a0041041400420818000000200080200000184000000002800021000021220c000284180009080000021000018820c004104180003080000401000000c20000028414000000100000005
  | 7, 1 => 0x2420c0041040c00848830000000200000004000284000082880000801000001c20c0004840c00000020010810000108200000484000000000000000020000000a000000000084081800121050021220c003104180042081801041030020820c0041440c0009080000801000000000600000014000000100012106
  | 7, 2 => 0x19020c0001840c00400800000a1000000000e000484000000001800000050000c20c0000000000640830000a1050010820c000284180086083000000020000c2000004841800640830000000200000008000284180000003000000040002420c003104180082080000121060000000a00200400000000280108105
  | 7, 3 => 0x200200003104180009081800000020000c2060042040c0005083001001000000000e000000180082880001091060021020c002004000062083001001000020820c00410400008408280000002000000060004840c00000018000000400014200000284180082080000801000000000600000010000000380000004
  | 7, 4 => 0x20a2000020040000800800010810000080200000184000000001000121000021820c00210400008288000084103000000080000001000400800010010000000006000000000000001000061030000000e000000140000002000401000000000a000484140005080000121000020a20000048400000908300080100
  | 7, 5 => 0x2420c002104180005083000121060021020a0004841400090830000000300000004000484000009080000121050000c200000284180084083001041000020a2000004840000000020001210000000004000000100000001800000020000000a000000000001080000121000021020c0000001c006208300000005
  | 7, 6 => 0x20040000620830000a10300000008000000100084080000841000021220c000000140084083001041060021820c000184000082080000000020000c2000000001000000038000000500210200004204180042080001041030000c20000000010000000100000002000000080001841800840800010c106
  | 7, 7 => 0x2420c000000080007083000000030021020c0000001c000000200105103000242060021041400050828000210000000006000000080086083000061060019020c0010040000030800000000200000008000000100042080000801000002420a0000001c0009083000121060000000800028400000000280100100
  | 7, 8 => 0x8000000080040080001001000002420c002104180084080001051030018820c000284180009081800841000000000e00018400000000180000004000000040000000800420800000000000000006000000100000002800000040000000e002004000000002801041000021020c00018400000308280080100
  | 7, 9 => 0xc206004244180000003800c41060020820c0042040c008208000084103000242000041040c00000010010810600004200004104000000002800401000000000800100400000308000000002000000080004840c0000001000000040001420a000000140084081800121000000c20600414400004208180104100
  | 7, 10 => 0x21020000000010000000280006100001082000000001000000028000000700200200003204180000002000000020000c206000484180009080000000050002420c00028400000708300000000000042000000001c00000028000000400000004000000140000002801081000008020000018400000000200084100
  | 7, 11 => 0x2102000031041800820830000a10000080200000184000000001000121000020a200000284180084083000000020000000e0004840000000010010c10600000006004204000000002800c81060000c20c0000001c0042080000121030000000a000000140000002800000020010820c00000010000908000000007
  | 7, 12 => 0x20820600048414000000380000002000000040001840c0005081800121000000000400048418004008000000005000000080002840000000018010910500000004000000100000001000000050020820a003104180000001000061030019020c004144000020080000801000000420000000010008008000012100
  | 7, 13 => 0x2420c000000080000002800000020000000c0041440000070830010410300100200004004000000002800c41060000000a000000080000002800000030000c20a000000100000002000000020021820c0000000800000010000000200000008000000100064083000401000000c2000000000800050830000a100
  | 7, 14 => 0x19020c000184140003080000841060001420c000284000020080000061000010820a000284140082880000021000010020000000008008008000012100000000080002841400420800000000200000006004304180020080000061000019020c000184000082080001081030010820c00000010004208180000005
  | 7, 15 => 0x4002004000005080000c410600024206000000080000001800000040000c2000004840000050818000000000000008000000000062083001041060000c20600420400000908180000007000000040000000800090800010810600014206000284180000001800000040021820c00018418000000180002100
  | 7, 16 => 0xa0041040000090800000000600014200002104140005082800061060020a2060000000c0000001000000040010820c000284180000001001081000021820c000000080042080000c81060000c2000001840000828800000000500000008002004000080080000000020002420000048418000000280000005
  | 7, 17 => 0x4000000100084080001051000000000a0001841800400800010410500200200002104000084082800801000001420c00210418000508300105103000000040004840c00000010000e106002082000000000800030818000000400210200000000080000001800121060010820000018400000000100006105
  | 7, 18 => 0x20820a00410418008208000000002000000040001840c00828800000000400100200004004000000002000000040000000e0000001c0009082801051000002420000018400004008000002100001082000004840c00000010000a1060000000c004204000086083000000050010020000210400000908180000007
  | 7, 19 => 0xa000000100009083000401000000c2000004841400420830000a1060002420c000000100009082800061000002420000048414008208000012100000000040000000800030818001210600024200003104180007083000121000021220c003104180082880001041060021220a00200400008008000000005
  | 7, 20 => 0x70830000a1000021020c000184000001080000000020000000a001004000003080001051030001c20c0020040000000028000000600014206000000140001080000801000000c20c00048418000000280000003
  | 8, 0 => 0xc00000000000000600000000000000000000002800000000000000c00000018000000000000003000000060000001800000000000000000000000000000000000003000000060000000c0000000c0000000000000050000000c000000180000000000000050000000000000014000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_c0 roots_c0 8 s ws hint
  | 1 => checkCutEntry dom_c1 roots_c1 6 s ws hint
  | 2 => checkCutEntry dom_c2 roots_c2 6 s ws hint
  | 3 => checkCutEntry dom_c3 roots_c3 7 s ws hint
  | 4 => checkCutEntry dom_c4 roots_c4 6 s ws hint
  | 5 => checkCutEntry dom_c5 roots_c5 7 s ws hint
  | 6 => checkCutEntry dom_c6 roots_c6 8 s ws hint
  | 7 => checkCutEntry dom_c7 roots_c7 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_s goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_c7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_s goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_s goalM u ys) : RunD dom_s goalM u (ori ys) := h
def Z (s : Nat) := bar dom_s goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 95 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 95 → Z 5 i = true := (range_split z5_0 (range_split z5_16 (range_split z5_32 (range_split z5_48 (range_split z5_64 z5_80)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 136 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 (range_split z6_112 z6_128))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 85 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 80 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 85 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 z7_80)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 14 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_s goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_s goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_s roots_s goal_s 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_s goal_s := by
    have h0 : isConstB dom_s goal_s = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_s

theorem low_s : Lower dom_s roots_s goal_s 10 := S_s.noCircuit

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffefccc00f0000000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 88, 89)] (by decide +kernel) (by decide +kernel) low_s

def target (x : Fin 7 → Bool) : Bool := (340282366920625106130331131826292129792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_114353__k11_aux

theorem PEqualNP.Outside.V_meta_114353__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625106130331131826292129792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920625106130331131826292129792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_114353__k11_aux.upper, PEqualNP.Outside.V_meta_114353__k11_aux.lower⟩
