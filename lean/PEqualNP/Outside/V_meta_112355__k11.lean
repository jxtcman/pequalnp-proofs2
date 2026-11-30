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

namespace PEqualNP.Outside.V_meta_112355__k11_aux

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

def dom_c0 : Nat := 0x5555555555555555
def goal_c0 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c0
def pairsG : List (Nat × Nat) := [(2, 18), (2, 34), (4, 12), (4, 20), (4, 36), (6, 14), (6, 22), (6, 38), (8, 12), (8, 40), (10, 14), (10, 26), (10, 42), (16, 18), (16, 20), (16, 48), (24, 26), (24, 28), (24, 56), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [2, 2, 4, 4, 4, 6, 6, 6, 8, 8, 10, 10, 10, 16, 16, 16, 24, 24, 24, 32, 32, 32, 32]
def r2sG : List Nat := [18, 34, 12, 20, 36, 14, 22, 38, 12, 40, 14, 26, 42, 18, 20, 48, 26, 28, 56, 34, 36, 40, 48]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c0.map (· &&& dom_c0)
def goalM : Nat := goal_c0 &&& dom_c0
def NN : Nat → Nat
  | 2 => 2
  | 3 => 18
  | 4 => 45
  | 5 => 33
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x756931fa5a52a04b
  | 3, 0 => 0xfff7b6bbf93562c4f6d9be88f0c790daed6e5f39e87042fae5adbc88dafb88b2b2235348aa4e4cca593d68e155cb14434e7873523f2a8d06302397802a521058245045341d0a9999
  | 4, 0 => 0xf501f312f18e07f4f149d6b3ebaefa78e276f2b0e0599904de404546ce85b9caca011d10c492eaf1c00b1552be85b9d8bcda4e93b4e09519b26930b2a9f7b89e9ec973069d6e5155985b4880964b65f195bc810192d509b3915cd8778faa53538f4240e989f5610b881e9dc4875305737b56159b7798c7e7703c4149686eb79e5e8aba994f8d5a5a4c93db9b4a2fc11a49310f4342953a533e3348252be3d90d289078e8103153b40d4f12330c99170a0ba50fe5
  | 5, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfead1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994092d509b389f5610b85d3f3cd8159b5297d2307bf616ad6cd5f32b75e4a8681084a759e843ee011902957f7c720b8053b1a3d9d911a38d81412ad22850c99170a02274ca801faf53b
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaa000a0015401540154015402aaaa8002aaaa8005555550055555500a8a8a8a8a8a8a0a15151515151515152aaaaaaa800000005555550055555000
  | 0, 1 => 0x888888888888888951514141515141428282828282828285555444455554444aaaaaaaa888800015401540140014002aaaa8282aaaa8285555000055550000
  | 0, 2 => 0x88888888888800015555414155540002aaaaaaaa82828285550555055005500aaaaaaaaa0a000015541554155415542aaaaaaaa22222225555444455550000
  | 0, 3 => 0x880088008800880101010101010101028002800280028005555505050505050aaaaaaaaaaaa00015555111111111112aaaaaaaaa802a805550555050505050
  | 0, 4 => 0xa888a888a888a8881010101010101012aa22aa22a802a805454545450505050888888880000000155115401551154022220000222200005544554455445544
  | 0, 5 => 0xaaaaaa00aaaa00015401540000000002a8000002a8000005454545444444444a0a0a0a0000000015151111151511112aa82a802aa82a805050000050500000
  | 0, 6 => 0xaaaa0000aaaa01540154015401542828282828282829111111111111111aaaaaa00aa00aa0155540000000000000002a8000002a805544554444444444
  | 0, 7 => 0x55555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8100c40433
  | 3, 0, 0 => 0x3440574042244420f554434f2c44042185420f487418f6dc404f384418d6da4202187418d30b420f658418f253420204a418f556418d4504
  | 3, 0, 1 => 0x3c134041812034
  | 4, 0, 0 => 0x20608155413c6345504d3c8c54134f844518f20d4d4818d463518f04871411883ce504818d994d3c11af518f04d5941206367504d088114120f49d504818d3d413483e25
  | 4, 0, 1 => 0x20f04d294634f6f2534f048cd4120609e504620da9483413e5504f20da546341217504818d094834f66e504608825483411b0504d3c8114120219d518d20f2d413cd2445
  | 4, 0, 2 => 0x83c135452063d5ad4634121a520604f914134f12d520f18d1d4d3c405b520f046614118f268504634c85463413d0520604db14120d81f5
  | 5, 0, 0 => 0x118d3f7504d3c81ad618d3c121b604834f1b660483c6352604818d3f4618d3c1232604818d3c2604818d3de620d3c11ae600120d3f650463c834960483c635d600120634f52063c135562063413d16
  | 5, 0, 1 => 0x2063c136b60483463df62063413e360463c8368604d3c818460483463e0604818f375600818d3f8520d3c119960012063f5520634f078604634f237600120637450463483cc6001206342500134f2045
  | 5, 0, 2 => 0x463483e16
  | 6, 0, 0 => 0x120634f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000001c7c003f00007ff000001f80073ffc000007e000
  | 0, 1 => 0x39c60003f00007e07fce3f000000000003f07e07e000
  | 0, 2 => 0x1f8003c007e071f00f000001c7ff3c0e7187e000
  | 0, 3 => 0x3800000380000000000fcffc00000738ff8f800000fc
  | 0, 4 => 0x39c600700c38f800000fc0000001c7c0000000071fe3
  | 0, 5 => 0xfc00000000038000001ce300000000738c38f80000000
  | 0, 6 => 0xf03fffe383fffff81ffe31c0e3e0000000000f80001ce3
  | 0, 7 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd2f6c9c7c923f6b6e7ff6d36fbfe6df7ffe494967ff6d
  | 0, 1 => 0x1279c64db7f4922fe4ffcebfb75a6985c92bf6fec7e849
  | 0, 2 => 0x1271875fa367f6bff371fb4fda5b4dd7ff3edf79cff8cb
  | 0, 3 => 0x238400013801029256c5fcfff5b736f38ffcfdb3657fc
  | 0, 4 => 0x167bce24e00d78fd31a55fe1021049cfd9409420af3fe7
  | 0, 5 => 0xcff49290480038400193cf32001202df3ad3afb6024048
  | 0, 6 => 0x702f6d63836f6dd01f6c31ccf3e4912000100b922d3ee3
  | 0, 7 => 0x36d6d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_c0 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_c0 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c0 roots_c0 goal_c0 7 := by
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

theorem low_c0 : Lower dom_c0 roots_c0 goal_c0 7 := S_c0.noCircuit

def dom_c1 : Nat := 0x3333333333333333
def goal_c1 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c1 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c1
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (8, 12), (8, 40), (9, 13), (9, 25), (9, 41), (16, 17), (16, 20), (16, 48), (24, 25), (24, 28), (24, 56), (32, 33), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 4, 4, 4, 5, 5, 5, 8, 8, 9, 9, 9, 16, 16, 16, 24, 24, 24, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 12, 20, 36, 13, 21, 37, 12, 40, 13, 25, 41, 17, 20, 48, 25, 28, 56, 33, 36, 40, 48]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c1.map (· &&& dom_c1)
def goalM : Nat := goal_c1 &&& dom_c1
def NN : Nat → Nat
  | 2 => 2
  | 3 => 18
  | 4 => 45
  | 5 => 33
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc377210f2f64896a
  | 3, 0 => 0xfc005fdff4d2698eda3ca81ad272b81cd0c05b27cdf7f9eac2fe5139bca2ca068904f56380e9c2356854bbda63bde2c4482bb0da41e7a42c3340cd652b8b7f7923fca2d20192e1b2
  | 4, 0 => 0xefce870ce822043fde67d8a8d81e6830d8066a07d0691a44ced4c182cb975cf1c70ad184b0ed7073acf1070aac5c9811a5b82e9ea4dc2004a4086f5d98e0db988fddbf32887adca8848fb5f972d594b56ca9bcb96a48090d6a00ee9666fc82f5653667d859e07bb94d75d28345a0ae9d4202696241b0659938c30011367fbd9431adf2562de2902e270d52a325a9ce3520f2b41e202398e11bde044014df0752120450360ff49f00021786550182928b006bdb7e
  | 5, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2dda09adcd3b21256cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db479dde1b0ed7073a323d1d6938a29818cff9f0a788d0285782e51cd6921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0130ead9672f8f293226460bbe20f2b41e1acbddc71944d73e
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccc000c003300330033003300ccccc000ccccc003333330033333300c8c8c8c8c8c8c0c3232323232323232cccccccc00000003333330033333000
  | 0, 1 => 0x888888888888888b232303032323030c0c0c0c0c0c0c0c3333222233332222cccccccc88880003300330030003000ccccc0c0ccccc0c3333000033330000
  | 0, 2 => 0x8888888888880003333303033330000ccccccccc0c0c0c3330333033003300ccccccccc0c00003330333033303330cccccccc8888888b333222233330000
  | 0, 3 => 0x8800880088008802020202020202020c000c000c000c003333303030303030cccccccccccc0003333222222222222cccccccccc00cc03330333030303030
  | 0, 4 => 0xc888c888c888c888202020202020202cc88cc88cc00cc0323232323030303088888888000000033223300332233008888000088880003322332233223322
  | 0, 5 => 0xcccccc00cccc0003300330000000000cc000000cc000003232323222222222c0c0c0c000000003232222232322222ccc0cc00ccc0cc03030000030300000
  | 0, 6 => 0xcccc0000cccc0330033003300330c0c0c0c0c0c0c0d111111111111111cccccc00cc00cc033330000000000000000cc000000cc03322332222222222
  | 0, 7 => 0x33333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1010cc20403
  | 3, 0, 0 => 0x421854202187418f556404f384418f6dc420f4874344057418d6da4181203418f253420f554420204a434f2c4404224443c1340420f6584
  | 3, 0, 1 => 0x18d30b418d4504
  | 4, 0, 0 => 0x48182794134f844520f04d294120219d518d0485d4120d81f50463c9a141206342504f349114120f49d534f1016d4834f66e520d04f9541206367504634c85413c83695
  | 4, 0, 1 => 0x18f20d4d483c1198504620da94d3c1233520d046c14818f56b504620f3941342204518d048694818d463518f04d594120634f518d3dbc9463413d0504d20f89481813e45
  | 4, 0, 2 => 0xd3c11af504d3c4b5483c1354518d20f2d48182055504608825413c6345504818d99483c6347504d3c8114134f231518f048714818136c5
  | 5, 0, 0 => 0x4d3c81ad600118d3f7500818d3f8504634f237604d3c818460463c8368600120634f518d3c123260463483cc604818d3de600120d3f650483463e060483c635d600120634252063c136b62063413d16
  | 5, 0, 1 => 0x120637450012063f5504818d3c260463483e160483463df62063c1355620d3c1199620634f07860463c834960483c635262063413e3618d3c121b620d3c11ae600134f204504818d3f4604818f3756
  | 5, 0, 2 => 0x4834f1b66
  | 6, 0, 0 => 0x120634f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000001c7c003f00007ff000001f80073ffc000007e000
  | 0, 1 => 0x39c60003f00007e07fce3f000000000003f07e07e000
  | 0, 2 => 0x1f8003c007e071f00f000001c7ff3c0e7187e000
  | 0, 3 => 0x3800000380000000000fcffc00000738ff8f800000fc
  | 0, 4 => 0x39c600700c38f800000fc0000001c7c0000000071fe3
  | 0, 5 => 0xfc00000000038000001ce300000000738c38f80000000
  | 0, 6 => 0xf03fffe383fffff81ffe31c0e3e0000000000f80001ce3
  | 0, 7 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd2f6c9c7c923f6b6e7ff6d36fbfe6df7ffe494967ff6d
  | 0, 1 => 0x1279c64db7f4922fe4ffcebfb75a6985c92bf6fec7e849
  | 0, 2 => 0x1271875fa367f6bff371fb4fda5b4dd7ff3edf79cff8cb
  | 0, 3 => 0x238400013801029256c5fcfff5b736f38ffcfdb3657fc
  | 0, 4 => 0x167bce24e00d78fd31a55fe1021049cfd9409420af3fe7
  | 0, 5 => 0xcff49290480038400193cf32001202df3ad3afb6024048
  | 0, 6 => 0x702f6d63836f6dd01f6c31ccf3e4912000100b922d3ee3
  | 0, 7 => 0x36d6d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 57 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 57 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 57 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 57 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_c1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_c1 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c1 roots_c1 goal_c1 7 := by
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

theorem low_c1 : Lower dom_c1 roots_c1 goal_c1 7 := S_c1.noCircuit

def dom_c2 : Nat := 0xf0f0f0f0f0f0f0f
def goal_c2 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c2 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c2
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (16, 17), (16, 18), (16, 48), (24, 25), (24, 26), (24, 56), (32, 33), (32, 34), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 8, 9, 9, 9, 10, 10, 10, 16, 16, 16, 24, 24, 24, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 18, 34, 11, 19, 35, 40, 11, 25, 41, 11, 26, 42, 17, 18, 48, 25, 26, 56, 33, 34, 40, 48]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c2.map (· &&& dom_c2)
def goalM : Nat := goal_c2 &&& dom_c2
def NN : Nat → Nat
  | 2 => 1
  | 3 => 62
  | 4 => 290
  | 5 => 313
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3de68788
  | 3, 0 => 0xfccb3898fbf8a8eff64aeebff3631e99f3576d93e3bc5f3adb95bf43d7f8b546d3ba1774d23a5975d22da544d0b28494ce909b47c7251ab6be98aaf3baf6d2abb9aab9f1b6c58d24b0429ff2aef22afeaaa021d5aa28d410a1aa1a0a991167df97d9e86a950eb4e0912e1b89909998cd8ac94ae989caa312783be35d6f614dcc6842228d665092a062d3125760f74b655ff2e94b5ce878a14b45d9f54747ee484412e093408df7453dad885a3c7b89e63a27021b3725dd46368c27da32cdf028321545332d240ddb28ad2b3427205db125e70874191ff11c18b3cc1415ef182012a98a620e019102096ee6bf09337e7b06d7a2f0023de73c
  | 4, 0 => 0x3558980c34daf1d933bbfe373215453331477bcc308abf863040ad57300df2c52f8224ba2f6ecb622f61d1172db0ca2f2d6ee7752cda52b62cb5aec72b42ac8929ef8c0729dcd0c52967aa1028a5e3132832f57c27df61cd264be71623b63a3b2399835122279aac21982d67216a8f8620c8f27d1fb5a91319da4062186170d217fb050516e1e88815e317cc159037ec13bbbb0a1227804510ea060d107226630fa49cb20f350b180f0260ba0e56b3b30d8c48d30cef0a220c963a040c3f02ed0c21f1cf0b3692f909fb379f098252f308f8d77207cb62760758491e0754796806f19c5b059a46bb038767820264ab2500c9f22f008aa52d007a360f00277a3e
  | 4, 1 => 0x6c1340da6b9a0ca06b62ecc66ae914396a0efffc68a239f867c8939066ba01f8663a919f64398000641c84cb63fb6cde62d3267e6161ea5b5ff288a35fe5e2565fa284fe5f8f2f605cd6dbfb5cd277a05afaa1bf5ae584b95ab46acc5a92f4a05953990a58fba71457d0a33c571d3c715619237955a5bc8754abd7a95482578e542e7b9c53e6cee0536ec1fc52a437a84e7c2b124c3da2884b5071db4b43bdaa49ce25c8490434eb4842de0b45410b5b45351f064436a8524431e2ba430ffc75428a609841edbaaa408df74540660bc93ea2f9b83cf5235b3b2e60d938c9eb1638c268bd388abd7d3718e42e36b68c02369e1a453626a4b735b180ac35a97c4e
  | 4, 2 => 0xae33a359abe4088ea9d7c812a9c5fbbaa90ca648a8857ed2a85ebfeda828d88ca81dd885a68baa21a60fc5c1a4826902a2aec84fa1366c639ec0be8d9bbc05d39a6e4a0c9989c97c963cf5079117c7b19021af7d8e0ed0448e02c09d8ceb9c208c91d0648bdf46858bc1a5578bbf24398a730b7f889fc2ef883a036686e0969e869e6657863b2249854ada73842a729e818eda9b810af18080e94d2e8069ad3d7f17b7687eba25cb7e9735917e83cfa67daeae6a7d893e527d7e3a6a7c088d377bd4ff28795292f678d05f0e7701933e760770bd752f1b92737de4b3730a8292728a884f725ef341718251107130ad8f712df15b710827686fea78f76ed4775b
  | 4, 3 => 0xe6b4508fe5f13f96e5d29d2ee4e9c2f7e4e1d480e48ab60ae3c4be77e345ac09e300b188e2e0e954de71ae6fde6f7080de3a3936ddfa170fdc5c9147db95bf43db80dfcbdb5f52d2d9b3c1c6d88f1b14d7f8b546d63628d7d5957919d4ea6ad8d4384658d3c0077ed30638cad2d7c7e7d2c30b95d2991edad0fd7416cfbe7504ce47e3cacddfdb8bcd938a26ccdc8773cc7e0956cc6bb0d2cc394b64cc13b269ca57ed7fca22c02bc99564e5c98aea9ac8d8d394c876af73c42b7027c372770dc323e1fcbe541c7bbc99e83cbb54b5b0bb35724bb9aab9f1b99f2b1db9443d25b937cce5b7a9af40b5a6d0e1b595fbe7b44b2385b302cd03b11b0103af65c306
  | 4, 4 => 0xffe3dd8cffc1f434fdec5f69fd9b46f2fccb3898fb741b5cf9fbf3b0f87e4e36f7f98705f7e8af3ff76ba22cf74194d2f668865bf630f00ff5a25667f35dc4f7f337c901f322de21f14d9666ee00c1f1ecc8aa08ecb655a5ec95fbc8ec490353ec0241b9e9f5aaf8e98a1389e97c1da2e8e5de1fe7e57c67e7e3c378e7d78a7fe7d61d06e7c4e2cd
  | 5, 0 => 0x3a63e2f438c9eb163782538636b68c0236af15f834c550773497d375346ace163416765833ee0864330ef52231a80ded31477bcc30d9886e3060454f305ed37a2f4793972da41d8f2cc19fda2c72e1272c18e5692adb6a2a2ab47629293946c127a96b3424bd8a78249d61082476f5f62432575c2313ceb7230ac72822e0944b22dc14202173502b214ab403213b33881f67255c1d626ae71c69f4651c2b91e01bc5544f1a7060ed19da4062170178b31550288014fef9e012edf1a3128d66fb125ffa721227ae88104786801036f8d60fd568ce0f0260ba0e5af45c0d6ebd470c3f02ed06df6c8106a72c5f0657c9850620e99a059a46bb0406a34803876782
  | 5, 1 => 0x68b6b4d46872c81b68420393670c46a4663a919f65639444641c84cb640fd9c6638b81de634ac249629c355a5fa284fe5ebcee5f5e63dae35e119dbf5d6d0d235d06a59a5cd6dbfb5bafac8c5b7c3a935b25c0045af908cd5a2367df59092ccc58f63c6558550ce05777458f56132c015557695054abd7a954a8fd25545ec2f5541ee3ac5247928d523241d6519c681a518fca9750fd74fb4fe008f64efe11f44db527d74c2c264e4c0bcfb049ce25c8494e4b3548d48d6a47e1077646fc9e734638bc034588060d44c40fa44446364143e5a6ea43cbfcf342ab7d4b41a37f503f6af7753ea163cb3dffed743d5622633ce606333cd0a2043aeb8cb53aa69dd8
  | 5, 2 => 0x961dd611944c7ddc942a331093ec338a9374a8b293621e3d9113e543903d756d8feb42498f97c61e8ef90e758eece7708da572488bdf46858b8e71108a730b7f8a0c8eb38a001e7389a9dbc0895ee1208850daf3883e11d28747e9818715e09a84125e4a8069ad3d8041c1c17f95e64c7ebb14a77eb9f2877e9735917d6da2187c4cd73c7b0a16d17aac864c7a230fa47990861f795292f678f12a1a7753fbaf7738fc967713062575b96b537552faa87493c4e07407ca1a7405881973f2fc8a7361c2ea730a82927216ab4671f4eae17130ad8f70baf5a56f89101b6ecbae436dbcc28b6daaec266d558b646cb2dc486b7825c16b2baae16b26dd0e696607d3
  | 5, 3 => 0xcf7e460ece10085dcdf7ec3ecdef792acd938a26cc7e0956cb4886e5c97e0056c75c9e4cc72c658fc62d9bbfc6162c0fc60bfdbac5700b44c4261685c2e35fefc03d848abe541c7bbd59f062bd4cc0b8bc6de6cbbc640ccdbc5f363ebbe5f767bb78fa15bb341e12bb2aee5ababdfc86ba1a343fb99e7f7ab8ac1506b5f0be62b5238496b2fbf2ceb2f71c3fb2a3e9edb1cc0413b15ffd1fb15e0708b00c713baf39fffdaea3e454ac88a463abeef6d2a967b509a828d88ca62f7472a60b8ae6a576a76fa5240f61a500150fa4a5e337a3ff4a9ca30732c0a2c94220a1d413bf9fff9b0a9f150c9a9d544d899c1bdd469aae45cd9989c97c96e8f65a96a54a32
  | 5, 4 => 0xff8168a2ff13f26afe8d4fd5fd3f1260fc9147a8fc4496c0fbc71df5fb112843fac9d792fab971d8fa4cc9e4f7ceb243f73a450af6194ea3f5abd86bf5a25667f461d4dff18240daf14d9666f1474e22f1098be0f0dd32ccefa8af33ee82f3c0ee6432c6ec490353ebb17d13e7ec2142e7d78a7fe5f13f96e4fac21be414ccf6e3c4be77e3a77b58e2496314e17805f1e06867a9df9b2bafde2e8696ddc13115dd329d31dc3b20a1db92a81cdaf47542da90f8f0d9518d6cd929f383d88f1b14d7735298d6e04b7ad63311b0d57ca830d4ec02b3d3ca8332d32056b5d2502e8fd0fd7416
  | 6, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899374a8b29113e54389a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc0343cbfcf33d562263104786800f0260ba0d6ebd47059a46bb
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0a0a0f0f0000f000f000f000f00c0c0c0c0c0c0c0cf0f0a0a0f0f0a0af0f0f0f0a0a0000e0e0e0e0e0e0e0ef0f0f0f00000000f0f0f000f0f0800
  | 0, 1 => 0xf0f0f0f0f0f0000f0f0a0a0a0a0a0af0f0f0f0c0c0c0cf0f0c0c0f0f0000a0a0a0a0a0a0a0af0f0c0c0f0f0c0cf0f0f0f0c0c0000f0f0f0f0a0a0a0a
  | 0, 2 => 0xf0f08080f0f0808f0f00000f0f0000f0f0f0f08000800f0f08000f0f0800f0f0e0e0f0f0000f0f0f000f0f0f00f0f0f0f0e0e0000f0f0c0c0c0c0c0c
  | 0, 3 => 0xe0e0c0c0e0e0c0cf0a0f000f0a0f00f0f0e0e0c0c0c0cf0c0f0c0c0c0c0cf0f0f0f0a000a00f0f0f000f0f0000f0f0f0a0f0f0000f000f0008000800
  | 0, 4 => 0xf0f0f0f0c000c00f0f0f0c0f0f0000f0f0c0c0e0e0c0cf0f0f000a0a0a00f000f000a000a00f0f0f0a0f0f0f00e0e0e0e0c0c0c0cf0a0f0a0f000f00
  | 0, 5 => 0xf000f000c000c00f0f0f0c0f0f0f00e0e0e0e0a0a0a0af0c0f0c0f000f00e0e0a0a0e0e0a0af0c0f000f0c0f00f0f0e0e0a0a0a0af0a0f0a0a0a0a0a
  | 0, 6 => 0xa000a000a000a00808080808080808f0f0f000f000f00f0f0f0f0f000f00f0f0f0c0c0c0c0cf0f0f0a0a0a0a0af0f0a0a0e0e0a0af0f0f000c0c0c00
  | 0, 7 => 0xf0000000f000000c0c0c0c00000000c0c00000c0c0000f0c0f0c0f0c0f0cc000c000c000c00a0a0a0a00000000a0a00000a0a0000f0a0f0a0f0a0f0a
  | 0, 8 => 0xf0e0f0e0f0e0f0ef050f000f050f00c040c040c040c04f040f040f040f04d000d000d000d00f0f0000000000000000f0000000f00f000f0000000000
  | 0, 9 => 0xf0f0f0f08080808800080008000800e0e0e0e00000000f0e0f0e0f000f00f0f00000e0e0000f000f000e000e00e0e00000e0e0000f0e0f000f0e0f00
  | 0, 10 => 0xf0f08080f0f0000f080f080f000f00f0f0f0f08080000f080f000f080f00a0a0a0a08080808a0a08080a0a0808c0c0c0c08080808c0c08080c0c0808
  | 0, 11 => 0xe0c0e0c0c0c0c0cf0f0f0f0a000000e0c0c0c0e0c0c0ca0a0a0a0a000a00a0a0a000a0a0a00f0e0f0e0c0c0c0cf0a0f0a00000000f0a00000f0a0000
  | 0, 12 => 0x4040c0c04040c0ca0a0a0a0a0a0000f0f00000a0a0000f0f0f0a0f000f00f0f0a0a00000000f000f000f000a00c0c0c0c0c0c0808f0f0a000f0f0000
  | 0, 13 => 0x40404040c0c0c0cf0f0f000f0a0f00f0f0f000f0f0a00f000f000f050f05f0a0f000f000f00e0e0c0c0c0c0c0c5050f0f000000005000f0005000f00
  | 0, 14 => 0xf0c0f0c00000000f0c00000f0c0000f030f000f030f00a020a020a020a02f020f020f020f02b000b000b000b0050500000f0f000050005000f000f00
  | 0, 15 => 0xa0a0a0a0a0a0808e0a0e0a0a0a0a0af0f0c000f0f0000e0a0a0a0e0a0a0af0f0f0f0c000000c0c0c0c0c000c00c0c0c000c0c0c00f0e0f0e0a0a0a0a
  | 1, 0 => 0x3030f0f000000003000f0003000f002020a0a02020a0ac0c0c0c0c0c0000f0f00000c0c0000f0f0f0c0f000f00f0f0c0c00000000f000f000f000c00
  | 1, 1 => 0x30300000f0f000030003000f000f0020202020a0a0a0af0f0f000f0c0f00f0f0f000f0f0c00f000f000f030f03e0e0a0a0a0a0a0af0c0f000f000f00
  | 1, 2 => 0xf0f0f0a0f0f0f0ac0c0c0c0c0c0c00a0a0a0a0a0a0a00f0f0f0f0f0f0f00f0f0f0000000000f0f000f0f0f000fa0e0a0e0a0e0a0ec0e0c0e0c0e0c0e
  | 1, 3 => 0xa000a0a0a0a0af0c0c0c0c0c0c0cf0a0a0a0a0a0a0af000f000f000000f0f00000f000000f0f0f0f0f00000000000000f0f0000f0f0f0c0f0f0f0c
  | 1, 4 => 0xf0c0f0c0f0c0f00f0a0f0a0f0a0f00e0e0e0e0e0e0c0cf000f0000000f00c000f000c000f00a000f000a000f0000f00000f0f000000c000c0c0c0c0c
  | 1, 5 => 0xf000f000f000f303030303030303505050505050505f000f000f0f0f000000f000f000f000000c0c0c0c0c0c0000a0a0a0a0a0ae0e0e0e0e0e0a0a
  | 1, 6 => 0x505000005050000f0f05050f0f0505500050005000500f050f050f050f05404040404040404d0d0d0d0d0d0d0d00000000f0f0f0f0000f0f00000f0f
  | 1, 7 => 0xf080f080f080f08707070707070707f0f0f0f0e0e0e0ef0f0e0e0f0f0e0ee000e000e000e00101010101010101505050500000000f0f0f0f05050505
  | 1, 8 => 0xf0f0a000f0f0a00e0c0e0c0e0c0e0c50f050f050f050fc080c080c080c08f0f0f0f0f0a0f0a005000500050005808080800000000808000008080000
  | 1, 9 => 0x5050505a0a0000000000005050f0f05050f0ff000a000f000a00f0f0f0f0f0f0a0a000050500000505a000a0000000000a0000000a000000
  | 1, 10 => 0xf0f0f0f03030303303000003030000f0f03030f0f0303300030003000300f030f030f030f03202020202020202b0b0b0b0b0b0b0b50505050f0f0f0f
  | 1, 11 => 0xc000c0000000000c0000000c000000f0f0c000f0f0c0030f030f030f030fa080a080a080a08f0f0f0f0f0c0f0c003000300030003303030300000000
  | 1, 12 => 0x30303030f0f0f0f000000003030303c0c0000000000003030f0f03030f0ff000c000f000c00f0f0f0f0f0f0c0c000030300000303e0a0e0a0e0a0e0a
  | 1, 13 => 0xf0000000f00f000f00000000f0f0f0f000f000f00f0000000f000000c000c000c000cc0f0c0f0c0f0c0f00a000a000a000aa0f0a0f0a0f0a0f
  | 1, 14 => 0xa0a00000a0aa0a0f0f0a0a0f0f00f000f0f0f0f0f0000000000f000ff0c0c0c0f0c0c0cf0a0a0a0f0a0a0af0000000000000000f0f0f000f0f0f
  | 1, 15 => 0xa0a0a0a0f0f0f0f0000f0f0f0f0f0f000000000000f0f0000f0f00000000f0f0f0f00000f0ff000f0f0f000f0f0000c0c00000c0cc0c0f0f0c0c0f0f
  | 2, 0 => 0xf0f00000f0f0f0f00000000f000f00f000f000f0f0f0f00000000c0c0c0cc0c0c0c0f0f0f0f00000000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x802003
  | 3, 0, 0 => 0x28181e324030103e0340302c1a0c4028481e32405834181240302c1e1d400828561240b02042204030141e29400828542b4028d0342840282c020040302c220a4058d0341c4058301a2f4030141e314
  | 3, 0, 1 => 0x303c1c104058144e1a40282040074058181e33403020420740b0d0501c4008082e124058481e33405834182e40282c22124058184c0d40301410074028200e2240282c361a403028122b4028200e124
  | 3, 0, 2 => 0x58285409405814600f4030141e0e40b0080c154028481e0e405834580c4008103e1e40302c260d403034182d4028103c0340302c1e25403014260840281c102340283c1c3540b02c361c40282c480f4
  | 3, 0, 3 => 0x302c1e104008080c1440281832084058481e1040b00802184008103e12403014080340302c140940583c20354030142204402810061240b034582d405828121240b0144e284
  | 4, 0, 0 => 0x280416161128180a010b2a540c010b01550a0605834020c503014101633281416340086940216010189ca050b01802325058180a013ea8040a0b0b04942c05058d080a0605828028350081816490528581602008bd41616028a812a0b008142c8b5
  | 4, 0, 1 => 0x3014100103a818160d0b21140c050b02cd2a050b018029d50302c1a050628142c0b0f00d40c0502004caa0b028242c1250b014161b2028182c05009fd402160301416a050302c026050b02c7c0d17a8040a1605a8942c0605804b4a0505848020f5
  | 4, 0, 2 => 0x818141615a814021605a99402160591c76a160282c024a5058040a1617280416210b0494020b0b260f2a010b02c3e1e5030141e4207281416010328540205020e43ca1605818ee0d50280416163728040c0b0b17540c0b0b01412a0505848029b5
  | 4, 0, 3 => 0x302c0a8107a8040c160599d42c0505804aca000302c1a0c40b018020b10a8042c05031d142c050082ce0a010282c2e1250b01816012fa8042c05059cd4160d1f05824a0b0b0042433503014100b03a814020b0b1b540c0b0685818a1603034022d5
  | 4, 0, 4 => 0xb02c0a272028580a01118a140006028200e805040e82c1250081416490928042c0b0311540c05040580ea160302c1a3e50b01470012e2858160d008b1416160300466a1602804162050082c0a760928140c0b0086542c0b008151ca06058040a8f5
  | 4, 0, 5 => 0xb01416591a28042c0602a45416010283024a06058042caa5008182c0542a82c2c010925940c050585822a050580c2c1250b0180a081d2818021607041402050b25cb6a060085816a550b018040128a8180a040403d40c050082ce2a010282c2c465
  | 4, 0, 6 => 0xb014020b11a8580a34008a140c0b0081418a010587c2c1250282c2c931a28042c0b0291140205020e424a050082c2c245008580c0b482858020b1088140216028a856a010282cb01250b02c68010e282c2c0600a5940c050b02c06a160300802535
  | 4, 0, 7 => 0xb018103a10a8042c05059c94020505858a8a160282c024c50082c0a163aa818020b0b095402051585824a060583c84105008182c0b0fa814161200a71402060281072a01030082c1750b014700111a8140216070d54020b050f454a05058dc021a5
  | 4, 0, 8 => 0x28040c1a1428040c0b050f540c050b18c10a050082c0e125058040a0c1728040a2d0b04940c0b02a0c1ea010282c243f50b02c020545282c02060d07142c05040e840a01030580a2b50b014040111a8040a16059a14020b050f424a0b0301402265
  | 4, 0, 9 => 0x302c1a3e0628182c0500a2540c0b050341ea06058287a0950b02c780113a81424010b039402160581486a0602804160750282c1e421aa8142c0b0099142c06008145aa16058f0027a503058160130a814020b0388942c050316410a060b014122b5
  | 4, 0, 10 => 0xb014740811a814160103069416051d80434a060283c020e50282c02120d281416342006942c0602804fca01030082c5250b01470010da8581601028b1416160280500a0b008142c3050301402160728580a01059b14020601058a0a160282c0c155
  | 4, 0, 11 => 0xb02c6e010e28182c0b0f80d40a1605804d6a0602810720350b02c780117a8182c0b009a942c06068f85aa060282c1e42502804162003a8180a0f05839402050585890a0b008582035503004162103a8180a0b0092d40a0b0903c84a050585928935
  | 4, 0, 12 => 0x58141a1207a8040a0b0b10542c0b008bc38a0103010721f503014103a03a8000c050783900c0b0501412a0505820240f503014166507a8580a37008a142c0b068f858a0505848029a5030141e160728180a040080d40a0b0900532a060582802095
  | 4, 0, 13 => 0xb01410011028140c0b0b17940c0b0085820a01030142c7c5008142c0b0f28180205060b5416010b0154ea010282c0c1450285802124aa858020614071402060292408a0b0b018029e50b018100110a8180a040580d416120085820a160282c02185
  | 4, 0, 14 => 0x818143d15a81816164083541601028b018a010b0147037500018160a04a0180a040b00d4020b1e058f2a060282c021350302c1e010828142c0600a5540c010285862a010282d241250081470162da818160a0b02540216058f076a060281002665
  | 4, 0, 15 => 0xb01402064fa81416010b0d542c051a10050a1603014027850b0180a4d042858163b0087142c0b008145ea0b0b014028250b02c0a771a280404360b04940c0b0781420a0b0b048021c50301416012ba8180a0b0b15542c0b1a10038a000301408034
  | 4, 1, 0 => 0xb01402061428580a3b008a140a0b0085956a1603004166f50282c1e011aa8042c06010d940a0b0b00548a0505849260f50b018020546a8182c05008a54160602858f6a050b0480228503014166307a858160103071402160291c6ea01030102c1f5
  | 4, 1, 1 => 0x28580212192858160103281400060583c2081600814582d50b018164d06a82c02050b23140a0b0085958a060b02c021d50302c1e160828580c020093d416160280510a050b02c026250082c2c0515281416064983d40c0b0b0150ea01058580a865
  | 4, 1, 2 => 0x20b0b01546a060582802845
  | 5, 0, 0 => 0x8180a0b0b2d9802160302c0ac460301416010b03d82c0605834023e60b018160102b99800010b0180a0b5008580a0b0311d8021603014160260001416120083d40a0b090042c0f60082c0c050b26180206058580af960302c2c0500a05800010282c2c1250081416020b049800160282c68405
  | 5, 0, 1 => 0x30142c0b1c80d802050585824ef60b01416010341182c0602820023a60302c2c0500b89802060b0147a2b60282c02060b26d800010b0195aae50b0140c0b00b0d82c06058340a3e60001816160282540a0b0b01802f160b018020b0294580c050b010020860b018020b0288580205058182cec6
  | 5, 0, 2 => 0x580c0556ac540c05058042cfe60081416160310580a0b0b01802946030142c0b0080d80205058580cef60b02c0c050089d80c05058042d0560b02c0206029e982c060282c024d60b01802050594d802160282c0cbf60b02c0a3c008d18020b030142cdd60282c2c010925180206058580ae46
  | 5, 0, 3 => 0x81416370b049800160302c1a3e50302c0216210418001602804162050b0180a08058e9802160301416d26008142c120596d802060b02c721f6008180a0b0b05d8020b02ab82c1260b014163700901800010302d5cb05000580c010588542c050302c02c96008580a0b032d180c050b02c02ce6
  | 5, 0, 4 => 0xb0180a0b00ac582c0b00818801c6000180a0b582c540c0b008142c8360b02c0c0500b69802160281816376008180a0b0b12580c0b008580a84600858163c030ed8020b0b0180af36008142c060596d802160302c0aae6008580a0b032d580a0b0b04802b16008142c0b030798020b030142c766
  | 5, 0, 5 => 0xb0180a0105c018000105ab82c1250b02c0205030bd80c05058042cfd6000042c0556abd4020602810163960282c0216210d582c050081880286008180a0b0b2dd82c0b03014027760b014160600bb98001603014103a5008140c0b0b32180c050085816666008182c0b0287d80216028e00c376
  | 5, 0, 6 => 0x8182c050594980006058040a0c5000042c0605ab9402060285816cd6008140c0b0b16180206058280a3d6058040a3e0b049802160281816c5600858160503351802060b02c0a5060302c02050b03180c0b0b028020d6008580a02030dd8000602858160350b018160500b5d80a0b008580c356
  | 5, 0, 7 => 0x858160602ba9800010282c2c9250282c021603271800010282d5eb05000040c160587d400050585824b15000040c05020e54020b0b0140c2a60b0181601028f980a0b0b048024060b02c0c3c00835800160280416235008180a040b0e5802050b02c0ccc6008182c05058ad82c060581402d86
  | 5, 0, 8 => 0x8180a1605bdd800010282c243f50b02c0205068bd82c05058d00c406000040c16028ad4020b028ec2c1260282c24010b109800160301416b15008142c0605bc980205058482c3f60b0141638008d182c05058040c4060b0180205058b5802050b04816976008180a0b0b2f182c0b028ec02406
  | 5, 0, 9 => 0x8581637028f180c050082c2c0760282c0c120083d80216058180a3b600858160602bad800010302c143d50301416010b10980c0500858160e60b018160102b9d80205058580c3f6008180a0b0b3018020b0b0480a796008140c0b0b25d80205058580c1260081416040b04980206058282c3d6
  | 5, 0, 10 => 0x280416080b04980c050082c2c6560b0180a01058e980205058580cfa60b014160600bb5802060285816ca6008580a0605b09802060285816f660301416040083d80006028041607502804163a0b04980c050583c024260082c2c06029e582c060282c02c16000580c01028b5402060285816046
  | 5, 0, 11 => 0x30142c0b00b2d800010282d604150282c02060b06981601028342c1260b0180a010582182c060282c02b96000042c0505abd402160301416d160302c2c0500b9582c06058040b016008180a020b011802050585960416008580a0605ba580016058040a2c500818161602b8580006028042c0e5
  | 5, 0, 12 => 0x40c0556ac142c050082c0c2060b0180a02008218020b030142cde60b01402060597182c060282c02bd603014160f0b1098020b0b0147a2a60082c0a0a0b04982c060282c02b860b01816010283580206058142cd66008142c0b1c87980005058040c1a5008581602030ed82c05030e002086
  | 5, 0, 13 => 0x301416010b26580205058d82c1260081416ad0b04980216058f00a3b60082c0a3d0b04980c0b008147c0c60b014020b1d08180c0b02828020f60302c02160284182c06058040b0260082c0a3c0b04982c060082c7421600818161602829800060282c1e425008580c0505af9802160301416ba6
  | 5, 0, 14 => 0x858160602b71800010282c2c4150b0140c0b0096580c05058202c0f6000040a0b0b3bd402160301416366008580c0505ab580205058580cf06000580c0b572c540206058580a3d60b02c0c0500b7d80a0b0b004249360b01816020083580a0b0b018029a6030142c0b0098d80216058180a3c6
  | 5, 0, 15 => 0x42c0602ab542c050082c0c23603014161600bf180216030080a3660001816010b0414000102858161e50b0180a0105bfd82c0b008180a1c60b0180a0b0093d80c0b028342c0f60081816020b0298000102ab42c1250302c2c051e82580216028e0163760282c2c0600a4d82c05058040cf56
  | 5, 1, 0 => 0xb0180a0105b3d800010282c24b050b01416340090180c050585802fb60b0180a0105b41802160300816366000042c051c0dd402160282c0c4e60081416060b24980205058482cb060082c2c050338d802160281816e860081416390b04982c06008147c2d6008580c0b02ac9800010b02c783b5
  | 5, 1, 1 => 0x42c06010d942c05058040c3460085816050334d80016058040c1c50001416010b0d5400010301416b050b014020b0408d80016058040a2f50b01416010340d80a0b0b04802346008141612030fd82c0b008147c2c6008180a0b0b2c182c050081816286000042c0b572bd402060285816396
  | 5, 1, 2 => 0x818161602be182c0b008140c2c60b0140c0b0086d80a0b00818801a60081416af0b04980205058e02c126000041616028a940c0500858840e6008140c0b0b31d80016028040c2850302c2c0500825802160302c0ab36000580a0b57ac540206058142cd560b0141601033d180216058180ad96
  | 5, 1, 3 => 0x2160282c0caf6008580a06058e1802160301416e060082c2c1202a61802160282c0cbb6008580c0505b6d80216058e00a3b603014020b1d01d802160302c0ac66
  | 6, 0, 0 => 0x8180a160581180216058180a3b60301416010b10980205058580c3f600814161603049800160301416b150b01416010310182c06058040a3e6000042c0605ab942c060282c02b16008580a06058dd802160302c0aae60301416010b03d800010b0180a0b5008580c0505809800010282c2c125
  | 6, 0, 1 => 0x8580a0b032bd8021602818163860b0141601030d1800010301416b05008180a0b0b2c1802060285816396000042c0602ab5402160301416366008580c0505ab580206058580a3d6008581606028f180206058580a0a60b01816010283582c060280416086000042c0505abd42c0602804163a6
  | 7, 0, 0 => 0x10b0180a0b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0000e3f8000387c0fc773f00000003f7ff000000fc000
  | 0, 1 => 0xffc000000773f0387c0fc0000007730ff87cf00000f00773
  | 0, 2 => 0xfc0700fc000f000000fc0000fc0000fff80f0000000387c
  | 0, 3 => 0x387c0e3f8000387c00387cf007000fc0000fc000000000
  | 0, 4 => 0xf038000fc00000387c0007000007000fff8000387c0e3f80
  | 0, 5 => 0x38000fff800007730e3f800007730e3f80000773000773
  | 0, 6 => 0x7000000700e3f80fe3f8000387c000773000773003800
  | 0, 7 => 0xe00000000000000000e3ffc0038000000000000000e3ff3
  | 0, 8 => 0xe3fff0fff8000380c0e3f8c0e3880000000003f80000000
  | 0, 9 => 0xf000700000000000000e3f80000000003f000000000e3f80
  | 0, 10 => 0xfc0000e3f80f000000e3f80000070000070000070000070
  | 0, 11 => 0x387cf0000000387c00070000070000387c0000000e0000
  | 0, 12 => 0x387c0000000000000e3f800000000e07000000700fc000
  | 0, 13 => 0x387c0e3f800fc7000fff8c0e3f8000387cf000000e3f80
  | 0, 14 => 0xe00000fff800007030e3f830e07800fc0000e3f80
  | 0, 15 => 0x700007730fc000000773f00000003800003800000773
  | 1, 0 => 0xf000000e3f800007730000000000000e3f800000000e3800
  | 1, 1 => 0xfc0000e3f800007730e3f800ff8000fff830007730e3f80
  | 1, 2 => 0xffff3003800000700ffff80000000ffc07f00077f00387f
  | 1, 3 => 0x77300387c0007730e00000e0000fe00000fc0000ffffc
  | 1, 4 => 0xe3f800e3f8000387c003f80003f80003f800fc00000387c
  | 1, 5 => 0xf1c07fffc783fff88c0fff800e3f8000387c000773000773
  | 1, 6 => 0xfc000fff88c0e3880ffff8c00380cfff8fc0ffffff03fff
  | 1, 7 => 0xe3ff0ffff8ff03f7f0fff7f003f00ffc080f00000fff88c
  | 1, 8 => 0xfc700003f7cfff8ff003870fe3ff3f1c00c000000000000
  | 1, 9 => 0xff88c000000ffffff0e0700ffc773f0388c000000000000
  | 1, 10 => 0xffc7830fc000ffc7830e0780ffff83000703ffc7f3ffffff
  | 1, 11 => 0xff800ffc7ff000770fe3ffcf1c003f00000
  | 1, 12 => 0xffffff0fc783000000ffffff0e3800fff87cf00783003f73
  | 1, 13 => 0xf0007ff00000f1c07f01c00000007cf1f87f000073f1c77f
  | 1, 14 => 0x773f03fffffffff01c07f0e387c0e0773000000f1ffff
  | 1, 15 => 0xfffffffffff003ffff00000f03ffffe3fff00387cf03fff
  | 2, 0 => 0xfffff0e3f800fffff00387c0fffff000773
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9fd6674e3f9024b97c9fdf77fb66eb36ff7ff924cacfffb5
  | 0, 1 => 0xfff6ef9b4f73fdbdfeaff26d124f73affb7dfdb4eefb6ffb
  | 0, 2 => 0x8fdb758fd225f92dda8fdb35bff66fcfffb5fff6efadb97c
  | 0, 3 => 0x26fb7d4e7fb1bdbd7e6cbdfcfb2fdacff6a5dff6e7482d90
  | 0, 4 => 0xfd3ddaeff6edaffb7dcb6fb14a2f90dffff734bd7e5e3fd2
  | 0, 5 => 0x4c3d90effffd326f7b6e3fd816df774ebfb4bb6f7b5a6ff3
  | 0, 6 => 0x20f10000970cf3f90ff3fdaedbdfcdb6ff39fdf77cdbdb4
  | 0, 7 => 0xe12002020480490246ebffc0439101004420242215e7ff3
  | 0, 8 => 0x7effffcfbf9424b91c6ebf9c4c3990890000402d90482480
  | 0, 9 => 0xf92dfa00091030244a7e3fda8fd2254e3f9006d2254effb5
  | 0, 10 => 0x8fd2654e3fd0f924ea4e3fb0100d72024b71202978049974
  | 0, 11 => 0x24bd7cfb26ca26bb7c120f52024f317cbdfe5824c20e5221
  | 0, 12 => 0x24b95c1246638b4221df3fd29904424e3f9024b97c8fd625
  | 0, 13 => 0x24b93ccf7fb1cfffb54ebf944e3f9024b97cf924ca4c3d90
  | 0, 14 => 0x6824c80e9224cf7f91124f135e7f934a0f908fd2254e3b90
  | 0, 15 => 0x124f73126f738ff225165f73fd34ca24395804b9347a6ffb
  | 1, 0 => 0xf924ca4a2f90124f5324b06c8d9024ef3fd8a920484e3f90
  | 1, 1 => 0x8fd2254e1f90124f33cfbfb4cfffb54e7f91124f734e3f90
  | 1, 2 => 0xdffff724b97c124f73ffffffc92480bfd26f32cf7f34f97f
  | 1, 3 => 0x124b732cb97c1a4f734e36808f1200ff36ca06d225effffd
  | 1, 4 => 0x6ebffc5e7ff336ff7f482d90443d90422f9087d22524997c
  | 1, 5 => 0xb1c06fdb4683edb08c4effb5463f9024b97c124f7336ff7f
  | 1, 6 => 0x8d9004eff2ad4c3080efbf9c24b00cedb9fc06db35702dda
  | 1, 7 => 0x4e3ff0fff68fffffffbfff7f063f10c90080e92088fdb4ce
  | 1, 8 => 0x8fdf3526bf7cfdf0ef043970ff7ffba1800c000040000020
  | 1, 9 => 0x49004000000fdbdde0e1f10ffffff602088000400020200
  | 1, 10 => 0xfb66cb8b4201dfd6a74a0680df7f93124603db4ff3effbbd
  | 1, 11 => 0x20000410008ffb35fbc6ef020f70ffbffe914003d90482
  | 1, 12 => 0xdfdfb7024201000000fb6fdb0e3b10ffffff500482167f73
  | 1, 13 => 0x30004ab1004af9e4ef81c02520806cb5f97f104063b3cf7f
  | 1, 14 => 0x100d52726ffbb7db7f00c0252ebb7c1e5f73080000f1edff
  | 1, 15 => 0x16df7776ffff0009107024caf92dda7e3fda20295874bdfe
  | 2, 0 => 0x8fdb35061b104effb504993426fb7d024b31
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
  scr dom_c2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_c2 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c2 roots_c2 goal_c2 8 := by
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

theorem low_c2 : Lower dom_c2 roots_c2 goal_c2 8 := S_c2.noCircuit

def dom_c3 : Nat := 0xff00ff00ff00ff
def goal_c3 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c3 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c3
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 18), (2, 34), (3, 19), (3, 35), (4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (16, 17), (16, 18), (16, 20), (16, 48), (32, 33), (32, 34), (32, 36), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 16, 16, 16, 16, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 18, 34, 19, 35, 20, 36, 21, 37, 22, 38, 23, 39, 17, 18, 20, 48, 33, 34, 36, 48]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c3.map (· &&& dom_c3)
def goalM : Nat := goal_c3 &&& dom_c3
def NN : Nat → Nat
  | 2 => 1
  | 3 => 13
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf8363868
  | 3, 0 => 0xf8363868f6895861f64bc863e889b24e8e04f26b6b2afbc047380f1746fa7f193938690424ee7d802420886e0fd69cea0b63a8f9
  | 4, 0 => 0xba2cd26fa5e2e6eba5a556ed97e340d88e04f26b8c5812645ed8739947380f1724ee7d8023419d79
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fc00fc00fccc00cc00cc00ccfa00fa00fa00faf000f000f000f0ee00ee00ee00eeff00ff00000000ff000000ff0000fe00fe00fe00fe
  | 0, 1 => 0xaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2103
  | 3, 0, 0 => 0x2103218042130421504214342140421874213742157421654217042160421354
  | 4, 0, 0 => 0x218475214685214635216455021434214835218675021874021654216855
  | 5, 0, 0 => 0x214685
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff003c3c00ffcc03fc000fcffc00000f000003fff
  | 0, 1 => 0x3333
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x66fff08bc3c55ffcd13fc033fcffe2aaa8f5555dffff
  | 0, 1 => 0x47333
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_c3 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_c3 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c3 roots_c3 goal_c3 6 := by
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

theorem low_c3 : Lower dom_c3 roots_c3 goal_c3 6 := S_c3.noCircuit

def dom_c4 : Nat := 0xff00ff00ff00ff00
def goal_c4 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c4 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_c4
def pairsG : List (Nat × Nat) := [(8, 12), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (24, 25), (24, 26), (24, 28), (24, 56)]
def r1sG : List Nat := [8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 24, 24, 24, 24]
def r2sG : List Nat := [12, 40, 11, 13, 25, 41, 11, 14, 26, 42, 25, 26, 28, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := []
def xsM : List Nat := roots_c4.map (· &&& dom_c4)
def goalM : Nat := goal_c4 &&& dom_c4
def NN : Nat → Nat
  | 2 => 3
  | 3 => 16
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd7f52ffd2eeb96562052eb1c
  | 3, 0 => 0xfff63c91e004eb29de38e51dddeb7421d6406d62cd412391b1e403a99e418e569696879795db29fe947d108f87427ec46ad92908382410081d373bdb1ae310be
  | 4, 0 => 0xf46fb659d9129671c570211eb1e403a95f52a2d04211a3860f5c8a860ede84b007337df1051a06e9
  | 5, 0 => 0xd9129671
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000ff00f000ff00ff00f000f000aa00aa00aa00aa00cc00cc00cc00cc00ff00ff00ff00f000ff000000ff000000ff00ff00fa00fa00ff00ff00fc00fc00
  | 0, 1 => 0xff00ff00ff000000f000f000f000f000ff00ff00aa00aa00ff00ff00cc00cc00fc00fc00fc00fc00ff00ff0000000000fa00fa00fa00fa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x210350334133
  | 3, 0, 0 => 0x2dcb425a644563424864928a425b64245644576495a74256049487424614d4ce4456e4d5be424c64
  | 4, 0, 0 => 0x2d59b592d455945d75024564d459e52d49c5245965245d65925da5924d85
  | 5, 0, 0 => 0x92d455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00000000f03c0f003c0000f03c0
  | 0, 1 => 0x3c00000003c0f003c0000003c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf6672ab11f0bc4feefd10dbffbef
  | 0, 1 => 0x3f32422667eaf99bcd88894fd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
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
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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

def dom_c5 : Nat := 0xffff0000ffff
def goal_c5 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c5 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

namespace S_c5
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 11), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (8, 12), (8, 40), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (10, 42), (32, 33), (32, 34), (32, 36), (32, 40)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 11, 35, 12, 36, 13, 37, 14, 38, 15, 39, 12, 40, 11, 13, 41, 11, 14, 42, 33, 34, 36, 40]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c5.map (· &&& dom_c5)
def goalM : Nat := goal_c5 &&& dom_c5
def NN : Nat → Nat
  | 2 => 6
  | 3 => 138
  | 4 => 464
  | 5 => 368
  | 6 => 33
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xeba017e2926418bf789b1775461a790841f0d76c060ef9b0
  | 3, 0 => 0x76477d466f6be0696f2ffbc56cbbacff6ae43ea06ac0ec556a4616926943ab66676ae35764e8ed0364c3203c6315820a5d75adcf5cd62e125c621f0a5a3c6a7d5928dbb85904caa055d1ef5c549242e7544f72d853f7bda0533658a4509961c24f80294b4c2b82694c1dd8484b11249e491db88846f3eee44691304c4511b0c941d49dd541c6f5f1408be40e3ab3a9563965305d38c1a06036e18e4534065b0a33ef11f032d2b0b42df5199a2d93b9072c60d7fe26d229ab254ea44521d846d621166f351e36671d1838716815607d13150fcf2c11f8881d1022ebdc093ff2d708cbe3cf0606a4da04bd87c9038bd03d025241540226822101f2ecda00c1f6b2
  | 3, 1 => 0xf2581dd5eff3879aefe7c498ef12333bec77f758eb5cf1a1eb24481cea137a52e8d719b5e6244049e39db837e34b530ae232a315db1e1c88da38d5aad9235bded83d83edd76eafe9d60cf92bd40b0bacd3c8fb2cd337f483d15364bfcd5d6e65ccdb18f9cbd81d58cb4a70a5cae2c9cac833f786c7b035d4c22b1e53c102398fbd4f7349bd071cc2bcdd5d86baac2d29b6b8ff1cb6990f03b5a21cb6b3f30cfeb3693a49b0d8c427afa2fbe4ae5311eca7ea4c53a7b9943ba543fdcea3a8916aa1e5ee0b93786a499374dc789156363d903ab65f8fd363a88bd63b108aff2de38a1db13c8406974e8171a49d816509c27f900ab67d9e2eed7cfa821877df3d7d
  | 3, 2 => 0xfeaef8f2fdcbbc20fc66cfacfbfad535fbefc95bf90873cef83ba5cef5ff2850f4cdb442f31b442c
  | 4, 0 => 0x215843ac214113ac1fc62de41eda4da71e8bceed1d67f77f1d09f6e11b81e4711b64ce531a59639319ec0d2519a8f8c5199250a1187d2c39184c742117c5b2fb16f7d93916cf8eec165297ef15d6ddb414c9fd85145aa1f0145a3f3c137fdc2e12f3181e1278cdf1122d06a3121a8d4711fb318c11f8881d11bc8b8f11b89b941189b0ee1008bfb00f6bdd990e7533780e02e0420db4b6550d2d8c750d245d2d0c2abad20ac5de4d0a520ede09fee604090674f108cbe3cf0866b74907f2e62c078c9afb06d7d66a06178eeb05b9a97b05a48910051d966a048909320443f3b4040b4a2f0407bc5e03c0b365033ffba2029bd3ac0193958700e658e100230a09
  | 4, 1 => 0x492b551948eea8d348d063d348a411eb4895639c476aa62846f6d18e45fa3b6845c3c589459891d3458bc425451d23e143641c8a42c4c112426201234210a4f2415af8723f3c34dc3f162f393ef7d1ef3d8f5af23bf1b7433b576e7938b0729d38821eb7380a922f37b58dac3767023236044aad35fd5f7d35e91d95358789e33476efe534024d1d327ee420312bceee30b2c7b4305f90ca2fc08d5b2faaa5522f9f757d2de2532f2dbe131f2d3a4dda2d2f73e82cfae9ff2ca4a0512c77e3812aea9b5e28fe8838283ba05b282fbf5827a3925b277648292692f85d266c1dae2634fc9c24a926eb2485ece4245cb2db230353b72278a65f222f341021a27de6
  | 4, 2 => 0x6c6994b26c29dfd56b6f1a7c6b6a5fa76b4e5b2d6b1a38366acb8a7f6a4616926a11d46469d0350668a80ca867a91ca3676ae35766dfd91c66a59be0665f90e96229d62561fdecb16184f0ce60df8e6f607aa47e60738075604d5d1d5faeb4635e4f23ab5d8d95d95d7851345d1380b45d0ad73e5cb4e1d55c77a6c15c698b495c621f0a5ba028a85a6b8fb259fba1f659f780aa59d0a5fb58ac8a7656b827cb552096315507063354a88dc6512579644f480a9f4f26dfb64f16d3af4ee66cbe4edb14c14e5de01c4e337eaa4db1e4d74dad56fd4d76b52d4d718ed24cf6d8ee4c87982a4c36cc234bd140604b11249e4b06a6ec4ad75bbe4ad17e0749b63bc4
  | 4, 3 => 0x8d62f55a8cfe226a8cd4df818bb7b1d68bb319d68a14baeb89c79c6788d81f6288ab3e39883f7c37882c4d0187f28c7e85f35cf985a2af128556499684df74018406974e83bec33482bcaec5829b06fd828b6803823f9d0e81c2686981920a2d8107a05580ee7a3080e0c5a680db3d7a80a63ce0804f86e57fec20777f900ab67c33ec367b86ccb67b0f546c79284dd678fd1a2078becc5a78959ab6786be01b77bae78977ab1e3276ef9e7f76db37c7767390ec76397b387637acc075d782a174bf80bf73dc82a673d457bc732bbfa472e5213a72dc6d1572b374e87285ccc0721a0ef371b7e401713e2e7470233bc16f74d7216f48c86a6e57cb076d9fa10f
  | 4, 4 => 0xb1872c7bb077de1eaf424680ade30876aac7b438aaa492c5aa3fc014a9d2c0eaa94f847aa93ff9d9a93b3f04a9213dcca89c69dca87dadcfa85258b1a839c7cca80f16f9a7f796cea7ea4c53a7746e2ba7346267a6c57291a543fdcea51d6ca5a507abdea4df081fa4993af0a34d7bb8a25ca54fa170fb56a11eebd4a110d50ba103b5d7a04307339ef331639e87f9809cfbd3ed9c2082a89b820baa9b67e9f39ae336829ade7bad999076a3994d0ae798ed7b7897ac2fcd972f58b396a97ecb95e1842b959eb08d94f567e694ce8d3793df0783931cd630907b8a6f903ab65f8f4b3d878f3c2c328f2e7f598f20c8b48edc1a2c8e0da50a8dda91888dc36a37
  | 4, 5 => 0xd4659065d4625189d40d5720d3316bb9d2fcbd22d262f0cdd20f4642d1f7baa8d0a97251cfe76057ceeeaa82cd7e1958cd690df8cd531d73ccf4fef0ccb19334cca73657cc33711ecc2ff2a9cc2d8c50cbd81d58cb17515eca5551c0c9c72e3fc9bbbb9ec9b7f5e3c94e0c79c8c8ff07c7c36c0fc7201a01c6a69a68c664cf42c59fdd94c54f354fc43e874ec3e5e635c3e012bcc3c9388ac39af751c2fb9e81c2fa7688c2c07ae9c1a99e03c134eee7c104ced7c0ddf428c0a0964ec062aab7c00c174dbd7dd406bcefc264bcbe624fbc0fc686bbb3b2febb663c00ba9c18afb6da7126b6089c1ab5d501fab4a0e42eb45caaf1b41080b2b2fc9bdbb1c68c13
  | 4, 6 => 0xfa805e15f8f15ceff74a5b14f72be8f9f6f39cd5f6a1ebc0f599ffebf4ae7faaf4859606f42a1bd8f4051e9bf2e6fb38f1dc0847f17ac392f0a277ebf068063aee9864acee82b5e5ee62691fecaffd3feb8ec6e2eae9f2c4ea965bbfe9932b91e6f05935e6447078e60c8aa0e5d9e740e518a3ece49a1c49e448df6ee3503fede2d9c27ee2725567e20c0fa5e20987ede1e2ad3ee1c19849e1974ddfe186cacce14790c3e01b53e1dfc2dbabdf7fd912de946965de36a013ddb53ae5dd39fb6edc296170dbd590bddb53cc3bdb1e1c88db124b86d9d68b4cd9cc1649d9248029d8ee2f60d87e5f8ed81b3b5fd59dd022d55c96f7d5560022d4755d58d4683e24
  | 4, 7 => 0xffc0b616ffbce903ff5b7c5dff2cc5b5ff081370fdc7704cfd07f01efc691af6fc4addcffc3aed30fbfc08b1fbbe4b71fb961419fb920dc9fb90a47bfa9782e8
  | 5, 0 => 0x2f3d66202ece6e812d532f8b2c66de412c4a52472b63d9e72ac37c4c2ac1145c2a8e380128fe883828b930c127ff330127a3925b26e19bf92538f3fb2512194c2511bce5242661d823941d5b233f2556210abe04204879842037d4601fc62de41facb8561e8492181b5a941e19fcdcbd19e066be187d2c3917fa5bd41720d1bf15d6ddb414f99a1c14de6d0414abc546137fdc2e12ef8535114bc4d2112d08c510d5e7190ffda3820f49110e0d8eb3d30d8a78630d7c2e290bf0396e0bde243f09dfeacd0909185608a447d607f2e62c0628cfec058fe465058847cc05616d1d0514ee4f03a449d3039291780352024a0301517902ef017b02b33bc60248eeed
  | 5, 1 => 0x59f780aa59d0a5fb5929e4ca5916ad99585976c058329c11578aea25573077e955d9e0475507063353e31fd3532edde4522bbfd450d3c35450ae33c74ff25d8b4f45f8dd4f36a8fa4e481acb4ded6c714dccdb544d81105f4cf6d8ee4cbc41564bd3ce554b50a0ad4a9c291149ad0c0e4986315f4630b0084617139e461675fb443e8d7142c4c11242be05b73fe1935f3f84ea353f42ac8c3eeadb903d6e2c573c6da0a33c699caa3c08d0233b576e793b388eb53afda5203aad9414395bdeed388ee98c3865a6a3374878f837397a4e36b08dcd35ad773a348c76163478c61b3468e68434024d1d33bd142332acd74430e710b830d6ffe2302f8ce22f9f757d
  | 5, 2 => 0x82168d29819f81f98151f4be80db3d7a7ffebd7f7fec20777f3856a27e8d84447df175d97dd7502b7db73d137c3a39737c1ba1ea7bde9db27b86ccb67b0c15be7ae4eec47ad601e67a2ae74279baf37379284dd678fd1a207855a13877c0b9cb756727aa752a9aed7459c6297436c2fc73d2db88735d5bff733781897167d63b6f9af3566f76ad576f48c86a6e5a50326ce020e06ccdcd166c512b576bf371d96bca2ef06b6f1a7c6b6a5fa76b133dfb6acb8a7f67dfd0b467cd6ed167243b1367219c70662cdfd165a59d67651875ec64d1e9f4626ee82d6199633c605f724c604338f95f8491825cf4857d5cee5e055cb65ad25c621f0a5ba028a85a7d691d
  | 5, 3 => 0xab087c5aaa98da92a91e7c5ba835d8cba7cbb452a7be4e76a6972a93a67bfd7ba63891bfa6112537a58c2fe5a50e284da426fadaa3e855aea3ae2370a2db35a4a145a79aa0d98e91a0165d289fb6d0a99fa9b1759dfb7ec59d8dc9e59d6ccf699c2082a89bc5e5059b5d5988999076a398fa57c1983672419774e46f9725d84396fefd9496ac9161967ab9e695b1f22994f567e694ef92c194d83cf594ce8d37934b6f3190824f63907824a99001bed48f977ff88f6d2d8d8f21860d8f1eaed38eb098a68e8afcb88e7b60388d9cd6c78bf6bb2a8b68b7b68aafbc5e8a25308789bd03a789460207870a39e1855cdd6b84ed1f22847ef682828b6803823f9d0e
  | 5, 4 => 0xddfd62dfdde198c0dcbcbfbbdbed0874db97fcc7db51547ddb303c9fda216190d975ad84d88bb121d70574bbd6b34f7ad4755d58d4683e24d3ae3228d37ae575d22b5c18d223bf7fd1fce4d0d0e03d03d0d157b6d08351f3cfed79fdcfe76057cec1e1d5ce0b311acda6609accf4fef0ccb19334cc52e996cc33711ecb56f506cb17515ec93f6a5cc70e3ce8c3e012bcc13068fdc066cd23bfeb6912bf04180ebe046eb8bdc60a32bd1a7810bcaa8a54bc0fc686bb9986d2ba05fa9ab98a0a69b9695ffbb942854cb8b5244fb7e37ecfb656a56fb5e2d600b56b9880b4931f91b45caaf1b1c68c13b0b497b9b0ae5d8cb0165ac6aed0c2c4ae223ad8ab6c1705
  | 5, 5 => 0xfe6d716efd811e5cfd67bf67fcfb5a7dfb6b3818fae6c8c2fae0e8cefaa79ad1fa629f43fa4cf9fdf9eea73ef93e1e1ff90255f4f8bf2ce7f7665bf7f71d06d6f6a1ebc0f47f6ff5f4051e9bf365579cf34f8eabf0960363efb05c7bee03d179ec224d2aec19ac9ceba23452eb7fc965eb07a135ea4fba2ae99dd526e951ac40e9475e4de9287a9ce7827e65e68341e4e645f105e5148e63e4de95fbe412e5d9e3be9f8ae34654cee2354b11e19511cfe179e4b7e14790c3e007b707de5a4849
  | 6, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd975ad84d37ae575d0d157b6cec1e1d5ccf4fef0cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e07f2e62c058fe465058847cc05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfc0000f8f8f8f80000f8f8f0f00000f0f0ffee0000ff00ffff00008888ff000000ff00ffff00000000fefe0000f8f8
  | 0, 1 => 0xfafa0000fafafcfc0000fcfcffff0000ff00fffa0000fafafffc0000fcfcffcc0000ff00fafa0000f8f8ffaa0000ff00
  | 0, 2 => 0xeaea0000eaeafaaa0000faaaaaaa0000aaaaecec0000ececfccc0000fccccccc0000ccccffff0000f000eeee0000eeee
  | 0, 3 => 0xfefe0000f0f0888800008888ffee0000ffeefefe0000fefefff00000f0f0ffff0000f0f0fff00000ff00fff00000fff0
  | 0, 4 => 0xfffa0000fffafa000000fa00eeee0000aaaaeeee0000ccccffff00008800f8f00000f8f0eeee00000000eeee00008888
  | 0, 5 => 0xffcc0000fcccff000000f000ff000000fc00fefe0000fcfcfffa0000ff00ff000000fa00ffff0000fafafafa00000000
  | 0, 6 => 0xff0000000000fefe0000fafafffc0000ff00ffff0000fcfcfcfc00000000fffc0000fffcfc000000fc00fafa0000fa00
  | 0, 7 => 0xeccc0000ecccffaa0000ffaacccc0000fcfcfcfc0000fcf0fcfc0000fcccfafa0000c8c8ffcc0000ffccfcfc0000fc00
  | 0, 8 => 0xfafa0000f0f0ffff0000aa00fffa0000f0f0eeee0000ececfcfc0000a8a8fcfc0000ececfcec0000fcecffff0000a000
  | 0, 9 => 0xaaaa0000fafafafa0000faf0fafa0000faaaffaa0000faaacccc00008888aaaa00000000ffff0000aaaafcfc0000f8f0
  | 0, 10 => 0xffff0000cc00fcfc0000f0f0fffc0000f0f0eeee0000eaeafafa0000eaeafaea0000faeaeaaa0000eaaaffff0000c000
  | 0, 11 => 0xf8fa0000f8faf8fc0000f8fcfcfc0000ccccfafa0000aaaaaaaa00008888cccc00000000ffff0000ccccfafa0000f8f0
  | 0, 12 => 0xaa000000aa00a0a00000a0a0f0000000f000fff00000f000cccc0000cc00aaaa0000aa00ffaa0000aaaaffcc0000cccc
  | 0, 13 => 0xdcdc0000dcdcf5f50000f5f5f0f00000f000f0f0000000000c0c00000c0c0a0a00000a0acc000000cc00c0c00000c0c0
  | 0, 14 => 0xc8c80000c8c8880000008800e0e00000e0e0555500005555ddcc0000ddccf0500000f050cc440000cc44505000005050
  | 0, 15 => 0xf0f00000f0ffefe0000cccccccc0000c8c8050500000505ff880000ff00f8f80000f0f0707000007070a8a80000a8a8
  | 1, 0 => 0xf0ff0000f0fffcf00000fcf0f0c00000f0c000000000ffff00ff000000ff030300000303333300003333303000003030
  | 1, 1 => 0xecec0000cccc4c4c00004c4caaaa0000a0a0f0f00000a0a0f0a00000f0a0ffff0000a0a0a0000000a00000000000f0f0
  | 1, 2 => 0xcccc00008800faf00000faf0ff000000aa00ffee0000ccccffaa00000000f0f00000f0a0cccc0000cc88ffa00000ff00
  | 1, 3 => 0xbaba0000babaf3f30000f3f355000000ff0050500000f0f044440000cccccccc0000ddddfaf00000f0f0eecc0000cccc
  | 1, 4 => 0xf0f00000c0c0ffff0000c0c0c0000000c000fefe0000aaaaaaaa0000a8a8bbaa0000bbaaf0300000f030aa220000aa22
  | 1, 5 => 0xffee0000aaaaffcc00000000f0f00000f0c0aaaa0000aa88eaea0000aaaaffc00000ff002a2a00002a2acccc0000c0c0
  | 1, 6 => 0x33000000ff0030300000f0f022220000aaaaaaaa0000bbbbeeaa0000aaaafcf00000f0f0aaaa00008800ff000000cc00
  | 1, 7 => 0xcccc0000ccc0aaaa0000aaa0cccc00000c0caaaa00000a0acc0c0000cc0caa0a0000aa0a8a8a00008a8a8c8c00008c8c
  | 1, 8 => 0xfccc0000ccccfaaa0000aaaa0fff000000000ccc00000ccc0aaa00000aaafffc0000ccccfffa0000aaaafff000000000
  | 1, 9 => 0xaaee0000aaee88aa000088aaf0fa0000f0faccee0000ccee88cc000088cc0f000000ff000c0c0000cccc0a0a0000aaaa
  | 1, 10 => 0xcc0000cccc00aa0000aaaaf0f00000f0ffcccc0000ccffaaaa0000aaffccfc0000ccfcaafa0000aafaf0fc0000f0fc
  | 1, 11 => 0x111100001111555500000000ffff00005555550000005500ff550000ff55444400004444dddd0000dddd00f00000f0f0
  | 1, 12 => 0xffa00000ffa05f5f00005f5f888800000000ff880000ff88808000008080777700007777ffff0000eeeeee000000ee00
  | 1, 13 => 0x5555aa0000000000eecc0000eecc55ff000055ffcc880000cc88ffff0000ffaa005500000055a0a000000000
  | 1, 14 => 0x3f3f00003f3f333300000000ffff00003333330000003300ff330000ff33222200002222bbbb0000bbbb55550000ffff
  | 1, 15 => 0xeeaa0000eeaacc000000000033ff000033ffaa880000aa88ffff0000ffcc003300000033c0c000000000ffc00000ffc0
  | 2, 0 => 0xf0f00000000ffff00000f0f0f0000000f00ff0f0000ff0fcfcf0000cfcfafaf0000afaf33330000ffff000000003333
  | 2, 1 => 0xf0f0000ffff000000000f0ff000000000000fff00000fffccc00000ccc0aaa00000aaa0ffff0000fff0000f0000000f
  | 2, 2 => 0xff00ff00000000ffff000000ff00f0000000f000cc000000ccccff0000ccff00aa000000aaaaff0000aaff
  | 2, 3 => 0xff00ff000000fffff0f00000ffff00000000cccccccc0000ffff00000000aaaaaaaa0000ffff00ff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x20a049834180b302810066010401cc020403180802003
  | 3, 0, 0 => 0x103c024440103c024240903c5c0d407004044c407804320e4008380416407804043b40a860221340083c041340080838064008082a5e40284004234078381a374010400209400838045240a8486a1a4
  | 3, 0, 1 => 0x28088c24402808ae2540a964ac0a4078041c35401018022540a818020a407808220e40a8381a1b40083c62394029641425400838045140083c64314010f8020740103c024340083c560e40903c30114
  | 3, 0, 2 => 0x10041c3640a808223b407004044e407804043c401004b409400808180b40a8385c0d409034360c40a808ae564010041c094090088c474008081e1440083c04414090180208401040020740103c68334
  | 3, 0, 3 => 0xa8680438402854060a401038025440903c341940a8481a5540083c1c2a40903c041140a83804504090541a1b4011289207401038023a402834c2604010041e0740a83830114008081e0e4010040e364
  | 3, 0, 4 => 0x7804100e4070040430401038024f409054221940905430114008400422407838020a4010380253402804081e4008082006400808245f40105402484010042409402848060840903c561a40101802244
  | 3, 0, 5 => 0x10a4500e402804104b4010e40209401004122c402924480840083c043f4008987c0e407004040c401004420640903c0440401168b209409034c41b4008081c1740a838341940a83804114008089a3b4
  | 3, 0, 6 => 0x89c4c0e4090602216401004ac5b40a834360b40a868325d4008083a0640a808225d40a8386a1a407804042f4010042a074078041c2d4010041e2c40a834c01b402804145b4090541a454091248e084
  | 3, 0, 7 => 0x9008225c409034c21b407004044d40101402204070082216409054561a409068043040101442034090541a6440104802584078040438407808221340103c023d4090543419401004940740a8041c2a4
  | 3, 0, 8 => 0x7804242d409008224d407804040b40a834c61b4010040e2540903c1a1b4010048e4b4010044809409068325c4010043e1e4
  | 4, 0, 0 => 0x100424561b28142a390098d404150081592a05010540297509054021936a804040f071e1424150c004daa1202854022b509014020218280824010293d40a02090055ea0107808ce0e50284802154ea8480215238214020207814d6a15008080a3c5
  | 4, 0, 1 => 0x8481e1832a8481e0200845404150700550a010103c24145008482a0239284802050c971424150680436a010103c1c68501054346c2ea8081e010915941e0e008081aa010a81804395010042a0503a800020f0104d00202029a8d6a01010540a0e5
  | 4, 0, 2 => 0x1014920112281402023118d402020785428a120a8080a1150a8380202172808240f00a3540202079dc1ca0209054346c50280824015628480a0f00821424010106c18a0509055260d5028082a0148a800020e01059004050900c94a02028041ca45
  | 4, 0, 3 => 0x80824054fa80824490091d40202078481ca010a8084c0e5010041e2807280404050e1e1402020a9d41ca020a838661a500814041d0f28142a125703540a122492810a1502848023550a838020236a80404050905d424150d01432a01028082acc5
  | 4, 0, 4 => 0x8081c0f0328482a010106d4040507004b6a05090dc1a625008082a0f0728482a02089b54020f011941ca0207804340e5008480a261f2814020230981424050080818a010103c380e5010142a013ea8042a020934142415010158aa02070040a5c5
  | 4, 0, 5 => 0x903c046508a8082a0102975404010a8908ea120a834041b5008082a9e0728080a012d16d402020784900a01028400476500808240f3328082405148a140a0f00808c0a0109018043e501048346c2e2804040f3f8394020202870eea150104802555
  | 4, 0, 6 => 0x1014020e51a814241500811402120101586a01010540a6f5008541c0252a804240f0121d40202028482aa0509054027b5008081e123c28080a0e00895402120780916a1502838020a50103c024a0728482a1800845402020f03c1ca120a83c04115
  | 4, 0, 7 => 0x8142402512800020207a09002120289c4ca020285442595010482a013d2804041009019402050a808e6a01078080a13501054020e2b28047c6702839402120280974a020284802a45010141e011228080a010a92d402050105596a050a8346e605
  | 4, 0, 8 => 0x283802023128081e01070d140202028703ca0200814b85d501048020f23a8042a08028394040f009b01ca120a804046d5008541c1832a81424150108d404050085536a00008081e1440a838040108a8080a4925091404010905412a1202854022a5
  | 4, 0, 9 => 0x4040f0720080a010916d424150c19422a120a86004115008481e0232a808240f0086940202071a02ea01078081c32501048924a23a80824010297140a020900566a0202804944b50080820150328041c0202859404120780510a020a848661a5
  | 4, 0, 10 => 0x8142a021fa8481e1a0103540a0f00808c6a150104802ad509004040526a8080a100080d4020207a041ca050a8e402b0500808240607a80404100f0194040f07004b2a010783804395090080a110b28040a0f1c9a540a123380410a120285404405
  | 4, 0, 11 => 0x83c04124328082a011483940405008484aa0202854b25a5008081c120ba80802122d82540a150084814a000903c04114090082a01492814240d1b98542a120700822a020280424b55000482a0d0da00424020ab3540a1500809aea150101402bf5
  | 4, 0, 12 => 0x1014240151a8142a0257165404120085538a01010382a175090141e0d1ba8080a0125895402020a83916a01010480a52509004046d26a854040500b1d424150d008daa0202848424950a838046508a8040415029ad4020209054f2a120101402c65
  | 4, 0, 13 => 0x1014020f3f28040415071a1402020aa581ca020a8042456500814243e33a80002023e0390020f07008d2a1500814042f500814240250281424010135940215070090ea15028041c2d5010042a051628080a01092d140412078a034a050a8dc1a635
  | 4, 0, 14 => 0x40410032048041500915402020a9dc1ca150101402c250084804050b28142401011894040f0084868a02028780225509054ca010ca8142a1e00829424150d00432a05090042a08501004245904a8142a0d00981402120a860caa000100424094
  | 4, 0, 15 => 0x2808ce011228041e02070c54040f009241ca020903c028a501014b4592da8082a0e00a2142a010118036a02078041c335010042a47072804040f028514020f010f81ca120a860340d5090040a022628481e010286540202091b81ea010285404715
  | 4, 1, 0 => 0x9014020f15a85402020d82d4021507008caa020a838021a509004046236a81424024992540a0e00808c2a000905430114010543c012b280802150901d42a050080870a0509078020850a8080a1109a804240202b45402020a9c01ca020a8040a3d5
  | 4, 1, 1 => 0x112494050728081e0e00a114241500809b0a0102848045150a838340206a8142a0101181404052c9684aa01010400a78502804240a12a8142a592d02940202078141ca01010540c0e50280872012da84804670091d424150130034a020085496075
  | 4, 1, 2 => 0x28481a0130a8540a010102d40001010382e812078080a115028082a014a2814243e00a554001507008228020903c346c50284804462528482a1a01065424150681436a05010f8024b500808200f0728082a0600969402020284972a01010380a6a5
  | 4, 1, 3 => 0x900404610da804040f1303942a050900554a15028381a375008081e270728040410029dd42a05090045aa050a808ae5a500814041267a80802122b095404152c968aca0202964022550a80424560528142a59008294020f010490aa0209054021f5
  | 4, 1, 4 => 0x10143c011228080a100092d40412028a092a02008480a09501048021523a8540202028ed404120280578a1207804041b501054b2012b2808240f00a31404120081590a02028041e7d500854040509a80404050aae140a15008496ea02028042a245
  | 4, 1, 5 => 0x103c02052ea854041200ac940a02348044aa0f070040437502848020230a8482a051703540a153480414a020a80424b6502848020269a8142a0101351424050a80520a01010400a0650a808ca012ea8082a1a0097542a0e0081432a010784804315
  | 4, 1, 6 => 0x10040a152228040405080794020f0104826a120a868d819500008021503a0040a151c9a5404120f0048ea02008540a4250101402121b28482a02089b1402150101588a01078380483502848020831280424183285940415070054ea12008080a4e5
  | 4, 1, 7 => 0x85404056928080a0f0092d402150780826a05090f8024650083c046509a80802150290d4040500890b6a15011a402565008481e0244a8142a010118d42415068dc36a120101402c1509054300508a8540202368ed40202090141ea01010482a065
  | 4, 1, 8 => 0x83804650b28080a4a2492d424050083c54a000905434194010480c012528540a12011414240f008085ca010a81464315008081e0e412804241501089404050a80cb4a010103cf80e5008481c020b28080a01090e94020209014d4a0202848924a5
  | 4, 1, 9 => 0x905402056528541c020284540202091d41ea1201194025c50104834012e28082a0500af540205010499ca1500808c66d5028482a0d1ba8082a0e0d1b14040102848a8a010a814623950903c020236a8080a100096d4020f010601ca01070082a165
  | 4, 1, 10 => 0x1014240155a8482a056003540a151c804aea1500814325d502808240158a804040f33051404050a804fca02028042a9a5028082a014c28540a01070d540a122480410a010101424a95008081c050ba80824151406940a121f004c4a010a83804855
  | 4, 1, 11 => 0x81e0e4220042a183284d40a010a89010a02008548e2c50905402026aa80404050a85142a0e0080836a01010540a4150103c1c012d2848041500a65424150081432a120a8dc1a6d500808e80f072848040500af940415028d066a01010142a8e5
  | 4, 1, 12 => 0x905430011728082a051996540a1500828c6a010a84804a15000041e0e41a008020f148394040507964b4a0507804240a5010042a4903a804040f33039404050a8051ea020a83802a650101402210f280802120294d402020285826a010a81404bb5
  | 5, 0, 0 => 0x808241502819804150283802596008540a0e010e580001010540a0e50101402150912d800010101424745008482a0202995804120a8040a1a601014241500b8580a15008086e6060101402122d09580202090540a1c60084804050ac2980a1500848b40a60000404153f9ad40215028081c326
  | 5, 0, 1 => 0x482a020284540405090042a4a6008080a120a87980205090082b1060000824150d1b140202090400a0f60105402122d159804050a964025a6010480a0f00a1180a120085404956000040415409fd4241502868040d60081424150136d80001010141e815008082415029fd802020aa040a0e6
  | 5, 0, 2 => 0x10540205361758021502838046960101424010abbd8040509078024a6008480a020789980412008142a5c602854243900835800010103c240e50101424010ac65800010285502835008480a020789d800020285502845010142a010940180001010142417500854041202a19802120a8080b146
  | 5, 0, 3 => 0x2848041500bb9804050a964245a6010540a12008d1804120a8040a6c60285404690096980a12008086e616010142a1200bd980205090082b116008142a02093e9800120a804041b50081404120abfd80a120a808031660000404150783940405008482a5b6008482a0f01195804120a83c021a6
  | 5, 0, 4 => 0x8540a02070c5804010a9240a0e6010480a1500a2980415008480aa760101402120a89580215028480432602854021201029824050780404376010540a01070cd800020a8040a5d5008082a3e02839802020a814246b6008082415029b980a120a804051f60284802020698980001010481e665
  | 5, 0, 5 => 0x814243e0a99d80002028042a4b500814243e0119d802020a814fe6b6008080a1509369802020285424816008082a0e091a180202028482af26010142a010916580a120105402466008142a02090e5800010101424155008082a05093dd80202090142ae66008142a12013d1802120283c04836
  | 5, 0, 6 => 0x28482a0200c5580205090082ae96008481e0202861802020a8400a0e60084804050a85980a12008082a626000482a01011b54021201014ca166010540a0e00a1180a120a8f8020d602848021501021802120a860046560905404180086980202090141e7c60000404053a2054041200814d85c6
  | 5, 0, 7 => 0x4240f01195400020903c021a501014241500b95802120a8140505600854240e011958041509038021a6008142a02091a5802120a8080b08600808241502b8d80002090040a5c500854041202a1580202028482adf6008142a1e010e580202028482af16010482a1a029b1804120a81403066
  | 5, 0, 8 => 0x81424020a8f982415008080a1b6000040412029b94040507804245a6008082a0f0283980202091d00a0f601048021502a3180001010481e7f5008082a050940d80a150080824606008081e05090398020509040046760101402122c96d80000008081e0e4000080a010916d40a120085494086
  | 5, 0, 9 => 0x4240507a0d42a050700404376000040415029ad40412028041e2960000824153fa11402020903c0a666010540a1200a998021502848043160101424010a925800020280424255000080a152c96940002090141e845000142a01090294000101048fe6a5010540a12008cd804050a804251b6
  | 5, 0, 10 => 0x90141e010103580a1501048025760101424490092980a15010e402596000082a010915940001028487c675008142415011d980215010142413600814241e010f9804050085424246008540a0e0120d804050a804251c6008480a0f0119d80a120a804051e60101402152492d8000109054fe835
  | 5, 0, 11 => 0x8540a12013e1802050105424ed6008080a120a84180005090042a085010540205092a180001090543065501014241500a118021501014ca136010482a0102c3980a15008081a636008081e05091a180212028540489600014241541a1140001010142a815000040415071a1402050a80825126
  | 5, 0, 12 => 0x814241501381802120a8080b0c6008142a39091a580202090540a756010540a1200be5804050085494246010480a1500ba182415008080a6d6008480a150109d80215070080a186028482a0d008dd8241500814042e6008080a0f091dd802020a8141c82600004240202859400050900404625
  | 5, 0, 13 => 0x10481e0102869804050905402de6008080a1533051804120085494476000042a0e01195402020283c241c6008142a39011a5800020a838021a50285402020918d82415008086e1b6008142a02093f5802120285404e76008080a10090798021202854042660284802020a98580412028041e286
  | 5, 0, 14 => 0x8082a1202a798241502860020d6010540a0e0096980202090142a6a60101424490a929802050105424eb600808240f029fd802020a9d00a0e6000142a010118140a150104802fe6000040415071fd400010103c0a0e50000404123a1fd40202090142a0f6008080a100a87980212078080a656
  | 5, 0, 15 => 0x28482a0d010dd800010a8141c8350101424150080d8000102848e8835008082a6602839802050905404836010480a0f0092980202090780a0f60080824150f019800020a8141c8450101424010ac698020209014fe6a6010142a010940580202090142b026000080a123a21140a120a80404376
  | 5, 1, 0 => 0x90540465009b1804120a868026c6008082a0e029a1802020a814248260105402120295982a0507004040d601014241500b7580202090142a7c6000042a020284d40002028042a2450101424150088580202028382a78609054040500b01802020a99c0a0e6008540a1201295804120a8040b0f6
  | 5, 1, 1 => 0x40a151c9a54020202848d01760101424010abc18000509004046150085404050942d804120a8040b1d60104802050aa35804050a84002596010481e01029b1824150081404196008482a1802995802120a8080a1860000824010a91d424150101402116008080a150905180a120105402ea6
  | 5, 1, 2 => 0x404740283940215070080a656010541c0102869802020283c24816008080a120a9d18020509054041d6008080a0e0a871800050a804046350000404120a9fd404050780424596008141e02090e580001010480a0f50000404120a81940a12010f80249600004040508079402020a814240e6
  | 5, 1, 3 => 0x40a120aa0d40001010540a9e5010480a15008a580a150104802ae600814241501391802020a8480a8060080824050a999802050a84004696000080a120aa11402020a8380a7f6008482a050141180205090082aec6000040412029a94000202848924a502848041500a4d804050a804245a6
  | 5, 1, 4 => 0x28482a0101035802050780824696008482a0202a1d804050904002496008142a12013cd8241500814d819609054040500c2580202028482a786008080a120a85d80212010540a8b60081424020a99d804010a9280a0e6008082a1e0283980005090541a37509054040532845802050905404dc6
  | 5, 1, 5 => 0x404050a85140001010540a825000482a0102865404050a84802f56008080a15091dd80a120119c024a6028482a010145d802020285424d96028540212012c1802020a8142468600848041502a598241501014030d6008082a0f0903980a120a80405186010142a1e0096980001010480a7c5
  | 5, 1, 6 => 0x8082415029c1804120285402286010480a0f0092580202028482ae260081404120abf182415008081a6d600808240f0a999804120a8040a886008142a020944d804120a81403076010540a01070d180412008540a476010541c01029b1802120283c043e60105402050917580a150104802fb6
  | 6, 0, 0 => 0x404050aa0540405090042a4960081424020a8f9802050a80824696008080a1509205804050a80424596008142a02090e5800010101424155010482a01029b180405090042a4a6008080a120a87980202090540a7f600004041502839400010101424745008482a0202995804120a8040a1a6
  | 6, 0, 1 => 0x28482a010103580205090082a676000040a120aa0d40202090142a666000080a120aa11404050a804245a6008080a120a9d180001010482a7f50000404120283d402020a814240e6008482a0202861802050905404836028482a01010dd80202090142a0f6008080a120a841804050905402846
  | 6, 0, 2 => 0x2020a81424686
  | 7, 0, 0 => 0x10101424155
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 58
  | 7 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000ffc000ff00ff000f00c0c0ff000f00000000ffc
  | 0, 1 => 0x1cffd0e0ffefff00001cffd0e0ffe0ff000000ffc0ff000
  | 0, 2 => 0x1cfcd01cccd01cccd0e0fce0e0f0e0e0f0ef000000fcfcf
  | 0, 3 => 0xff0000c0c0fffcf0fcfff000ff0f00ff00ff0000ffff0
  | 0, 4 => 0xffffd01c00001cccd0e0f0ef00000000ff0000000000c0c
  | 0, 5 => 0xe0f0e0000000e00000e0ffe0ff00001c000f1cffd000000
  | 0, 6 => 0x1cffd0ff000fe0ffe0000000ffffe0e000001c000
  | 0, 7 => 0xe0f0e0ffccd0e0ffe0e0ff00e0f0e000f0c0fff0e0e0000
  | 0, 8 => 0xff0f1c000000ff00e0fce000ccc0e0fce0e0fcef00000
  | 0, 9 => 0x1cffd01cff001cccd01cccd000c0c000000f1cccd000ff0
  | 0, 10 => 0xfe0000000ff0000ff001cfcd01cfcd01cfcd01cccdf00000
  | 0, 11 => 0xffd000ffe0e0f0e01cccd000c0c000000fe0f0e000ff0
  | 0, 12 => 0x1c000000cc00000000000000e000001c00001cccd0e0f0e
  | 0, 13 => 0xe0f3efe3ff20000000000000e000e01c00d0e0000000f00
  | 0, 14 => 0xf0c000000000fc0fe33320e3f0e0003300e0302000330
  | 0, 15 => 0xfff00f0e0f0e000f0cfe30020ff000000ff00003f0000ccc
  | 1, 0 => 0xf00fff0e0ff0000f000ffffff00ffff1f001f1f0f10000f0
  | 1, 1 => 0xe0f0e0e030e000cc0000cc0000cc0f00cc0000000000ff0
  | 1, 2 => 0x1cff001c0000e0f0e000000000cc00e0c0c0ff000
  | 1, 3 => 0x1ccfdf1fff10ff000000ff00e0f0e0e3f3e000ff00e0f0e
  | 1, 4 => 0xf00f00f0000000001cccd000ccc01fccd0000f001c0c1
  | 1, 5 => 0x1cccd000000000f0001cc0c01cccd0ff00001c0cd000f00
  | 1, 6 => 0xff000000ff001cccd01fcfd01cccd000ff00000000e0000
  | 1, 7 => 0xe0f0001ccc00e000e01c00d0e000e01c00d01cc0d0e0c0e
  | 1, 8 => 0xe0f0e01cccdf000000e0f0e01cccd0e0f0e01cccd000000
  | 1, 9 => 0x1cfcf000ccd000ffd0e0fcf000f0e0ff0000e0f0e01cccd
  | 1, 10 => 0xe0f0e01cccd000fff0e0fff01cfff0e0ffe01cffd000ffe
  | 1, 11 => 0xf03030f00000fe33320e3000fff3320e0302fe3f3e000ff0
  | 1, 12 => 0xffcc0fff33f0000000ffc0c000c00fff3f3ffcfcf0fc000
  | 1, 13 => 0xe33320000000fcf0efe3fff0e0c0cfffccdf00332000000
  | 1, 14 => 0xfff0fff00000f1f0f101f000fff0f101c0c1f1fcfdffffff
  | 1, 15 => 0xfcccd000000f1ffff01cc0cffff0ef000f10000000fff00
  | 2, 0 => 0xf00000fff00f0ff000fff00fffff0ffffccfffffff01f0f1
  | 2, 1 => 0xffffff0ff00f000000ffffff0e0f0001ccc0fffff0f0000f
  | 2, 2 => 0xffff00000f00fff000ff0000f0efe0fff000ccdf1cfff
  | 2, 3 => 0xff0000fffff0fffff0e0f0e0fffff01cccd0fffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6edffe46dffc449ff0bfffdffb6eaf8ff554f92aab7fdfff
  | 0, 1 => 0x57dffd6edffeffffffdffffdeffffeafff5e57dffd9ffddd
  | 0, 2 => 0x17cfcd17dddd13cccd2ecfce2edf5e2e4f0efdbffb3fcfcf
  | 0, 3 => 0x7d9ffb024c0cbfffdf7fdfffcdbff0fdbffbcffff4cffff4
  | 0, 4 => 0xdffffd07d5543bcecf3f4f8ffb6eaf46dff4390a8b3b4e8f
  | 0, 5 => 0xafff5e8db5508ff5547fdfffdffffd8ff554ffffff510aa9
  | 0, 6 => 0x8920007fdfffeffffeffffff680aaaeffffe0ed55457dffd
  | 0, 7 => 0x2ecf4e9ffddd2edf5e6edffe6edffe574fadafff5e6edffe
  | 0, 8 => 0x559ff9fbeeefddbff93fcfcf6aceee6ecfee2edfdef9aeeb
  | 0, 9 => 0x17dddd57dffd57dffd9ffddd2a4e0e110889fbeeef6edffe
  | 0, 10 => 0xff6faf6c9ffaedbffa3fcfcf57cfed17dfdd17cdcdfd2fab
  | 0, 11 => 0x56dffd66dffe6e4fae53ceed134c8d280a0aff6faf57dffd
  | 0, 12 => 0x3c444008cc0049550cdbff02e4f0e13cccd9beccdaf6f0e
  | 0, 13 => 0x6e5f3eecbff2449ff0400aa02a400e13400d0e4504040f00
  | 0, 14 => 0x64f0c024404048fc0ec3332ae7f1e4497702e4706441330
  | 0, 15 => 0xbb600f7f4faf2e4f0ea820028ffd5c449ff84493f002cccc
  | 1, 0 => 0x749ffb4edff4049f5006d554700aab912001d1b0f14090f0
  | 1, 1 => 0x2e4f8e2e430e118cc9408ee0049dd0f9aeeb008440049550
  | 1, 2 => 0x2a4e0e47dff48be444bf6f8f992889449ff02e4f0e8ffdd4
  | 1, 3 => 0x53dcfdd5bff18ef5544497702e47062e5f1e459ff02f4f0e
  | 1, 4 => 0x440fa0fd2fab0405007bceef13cccd93fcdd4495f013c4c5
  | 1, 5 => 0xbbeecfa92a0a449ff013cccd13cecd8fff5413c0cd2c0f0a
  | 1, 6 => 0x87f5544495f013c4c513dcdd1bcccd4c9ff0134c8d8f6504
  | 1, 7 => 0x2e4f0e13cccd2a4a0e13488d2e450e13c44d134c0d2a4c0e
  | 1, 8 => 0x2e4f0e13cccdf92aab2a4a0e13488def6faedbeeedc92aa0
  | 1, 9 => 0x33cecf124c8d549ff93e4f8f224e0e8ff5542e450e13c44d
  | 1, 10 => 0x264f0e12cccd449ff02e4f0e13cccd6e4fae53ceed649ffa
  | 1, 11 => 0xc03030e82222fd3bbb8c3110eff7762c0302ee7f3e449ff0
  | 1, 12 => 0x8ffdd4ff733f0008088ffd5c000c00fdb3f3ffefef0fc544
  | 1, 13 => 0x411100100002fcf4efc3bbb0e4d0cffffff600222000880
  | 1, 14 => 0xfbf0ffd120a1f9bafb81b050dff5f51180c1d3fcfdeef776
  | 1, 15 => 0x1fcdcd080000f1bafb03cc4cffffff5000a1000a008fff54
  | 2, 0 => 0xb9200bfb6aaf8b6004bff55fbf6f0fbbeccfd7f5f5009050
  | 2, 1 => 0xbff55f024004000000fb6aaf0e4f0403ccc4ffffff30000b
  | 2, 2 => 0x700aabf92aab400aa0200a0a7e4faf10088973ceef
  | 2, 3 => 0x6d5548ff55446dff40645042edf5e02c44417dddd76dfff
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
  scr dom_c5 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_c5 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c5 roots_c5 goal_c5 8 := by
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

theorem low_c5 : Lower dom_c5 roots_c5 goal_c5 8 := S_c5.noCircuit

def dom_c6 : Nat := 0xffffffff
def goal_c6 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_c6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_c6
def pairsG : List (Nat × Nat) := [(1, 17), (2, 18), (3, 11), (3, 19), (4, 12), (4, 20), (5, 13), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (8, 12), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (10, 26), (16, 17), (16, 18), (16, 20), (24, 25), (24, 26), (24, 28)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 9, 10, 10, 10, 16, 16, 16, 24, 24, 24]
def r2sG : List Nat := [17, 18, 11, 19, 12, 20, 13, 21, 14, 22, 15, 23, 12, 11, 13, 25, 11, 14, 26, 17, 18, 20, 25, 26, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_c6.map (· &&& dom_c6)
def goalM : Nat := goal_c6 &&& dom_c6
def NN : Nat → Nat
  | 2 => 4
  | 3 => 21
  | 4 => 55
  | 5 => 34
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa23b51dc970ef91a54271caa280f21e6
  | 3, 0 => 0xfdd70ef5dbe701fbca7e7866c54e6c0cbfe303aaba22134aa58cb8a89baf919598c504859672123b94450c54600f6bd84fd3318c36a1253b3568f5fa3111d9552ee2dade188ca0eb147d53f80df738dc08bbb212
  | 4, 0 => 0xe5753c2ee1e622f0d8f0e129d33acc35d20dd439ce52c4fac66c9accc4899a2cc2e94eaec1b149bbbf55ea1abb0e122fba9d01ceafbcfe3daa9f924fa7ae2369a690455ca5ec9609a23928b7a09b4a5ba00a2a409acea376989ce8d78f9570a789b3f04d84c7e0ed7f482aa174064f5d6efe5e576df9f35f6a3fb16d678271715f84236f58ee850b52b9fb6451f5f50e47f1ad1a472e25f744b930823759a6f03667b8b2310a530c3036d4522e29f9062657fdb81f16380d188ca0eb157c16b0153d4a8f0df3a9c50cd6e0f709ec53e708669b7e07b7eebd05368859
  | 5, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316c66c9accc3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0aa9f924fa78f08149dcd98c6974979bd92b4184b8fd54a8789b3f04d7f5dffb962f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaafcfcfcfcfafafafaffff0000fcfcfc00ccccccccfffff0f0fafafa00
  | 0, 1 => 0xfc00fc00ffffff00fcccfcccfffff000fa00fa00eeeeeeeef8f8f8f8ff00ff00
  | 0, 2 => 0xaaaaaa00f0f0f000fafaf8f8eaeaeaeafaaafaaafcfcf8f8ececececf0f0f0f0
  | 0, 3 => 0xffffaaaaaaaa0000ffaaffaaaa00aa00a0a0a0a0f000f00088888888cccccc00
  | 0, 4 => 0xcccc0000ffccffcccc00cc00c0c0c0c0ffaaff00fafaf0f0eeeecccccccc8888
  | 0, 5 => 0xfff0fff00c0c0c0c0a0a0a0aeeeeaaaaffccff00fcfcf0f0aaaa8888ffffcccc
  | 0, 6 => 0x33333333555555550000ff00ff000000fcfcccccfafaaaaafff0ff00f0f00000
  | 0, 7 => 0xffff00ff00ff0f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x8100c7043318400c51033
  | 3, 0, 0 => 0x1d010341c461641052c641062134108289410518f40845d64108151420409541c620c41072c641c604e4108146408520c408504e410508f4
  | 3, 0, 1 => 0x108194410520d42041d24090100414610e4
  | 4, 0, 0 => 0x10808725481c6101509014439500871355407102ad441d018f51084021d40108146420214405442054065210107814409014b51022104d501c42185087110c5442050865
  | 4, 0, 1 => 0x1080856d442024055207102a94421029954021078d44210094510721035500843975210102a544087bda5202110c9442071a451d018439421c439652101e89d484040ac5
  | 4, 0, 2 => 0x10214869500842175108090b54808707051081c519480841e2540710e61442074065207110cd421c840c521010785440901cb508710859421d004e51074023d4440275c5
  | 4, 0, 3 => 0x41c621a510840745484027de51101e6954420742e54021ced15008710e5
  | 5, 0, 0 => 0x1084070b7621008713a60042021f851021c841a610808743861100881dc61080901c561101c80a661080901db61084021d9600421008752101c40a760042100b651084021ca61100881dd61021c842f6
  | 5, 0, 1 => 0x2021c443064021c42346110087239601008710e51081d00a462100841df61084021f660084021fa54021c420e600420740652021c440161101c80a561081d008660042101f752100841de60042024055
  | 5, 0, 2 => 0x44021f952101c40a86
  | 6, 0, 0 => 0x42100875
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x766681c3ff801dffbf8000003800001c3c3bf01fe000e000
  | 0, 1 => 0x380007ffc0000e1e1df8000000700001fbf3c001ff9c7f000
  | 0, 2 => 0x70000000000001ff800efcd0076668003ff00e1f9c000ff0
  | 0, 3 => 0xfc766680000038ff99a00e0000006600000000001818070000
  | 0, 4 => 0x71ffc380e0000000f00e3f8000003fc00e1e1c000c0c
  | 0, 5 => 0xe3fff801c003801c01a00eccde3f8000003fc0001819ff0f0e
  | 0, 6 => 0xfc7878ffc4cc80fe001c00000038787003b3378fe000000000
  | 0, 7 => 0x1ffffc701ffffff00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24f666eddfffad7fffbfc8aabdbbfff25cbc3bfdbff76bfffd
  | 0, 1 => 0xc3baaa7ffffff2efebdfedffba1faaa37fbf3e46fff9c7f554
  | 0, 2 => 0x24f666c897fc2d7fffa4befcda5feeeeddfff92edf9d225ff0
  | 0, 3 => 0xfef77792222279ffbba41e4440026604095540025818972f0e
  | 0, 4 => 0x4a050575ffd790e4a08020f00e7feeedab7fe5bf5f1e952e0e
  | 0, 5 => 0xf3fffa254803893401addeecfebffaf6d97fe893591bffafaf
  | 0, 6 => 0xb46878ed84cc806eaa9c48000db97d75a7bbb7cfffe9200aa0
  | 0, 7 => 0xdd550701556dda00f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 59 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 59 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 59 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 59 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 21 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 21 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 55 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 55 → Z 4 i = true := (range_split z4_0 (range_split z4_16 (range_split z4_32 z4_48)))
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
  scr dom_c6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_c6 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_c6 roots_c6 goal_c6 7 := by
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

theorem low_c6 : Lower dom_c6 roots_c6 goal_c6 7 := S_c6.noCircuit

def dom_s : Nat := 0xffffffffffffffff
def goal_s : Nat := 0xfffffffffffffffffffffffefefef800
def roots_s : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_s
def pairsG : List (Nat × Nat) := [(1, 17), (1, 33), (2, 18), (2, 34), (3, 11), (3, 19), (3, 35), (4, 12), (4, 20), (4, 36), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (16, 17), (16, 18), (16, 20), (16, 48), (24, 25), (24, 26), (24, 28), (24, 56), (32, 33), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 16, 16, 16, 16, 24, 24, 24, 24, 32, 32, 32, 32, 32]
def r2sG : List Nat := [17, 33, 18, 34, 11, 19, 35, 12, 20, 36, 13, 21, 37, 14, 22, 38, 15, 23, 39, 12, 40, 11, 13, 25, 41, 11, 14, 26, 42, 17, 18, 20, 48, 25, 26, 28, 56, 33, 34, 36, 40, 48]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_s.map (· &&& dom_s)
def goalM : Nat := goal_s &&& dom_s
def NN : Nat → Nat
  | 5 => 12
  | 6 => 39
  | 7 => 47
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe6535bd2e5cc1e1bd6ea1166d38ff143c831e767902cf671735d87e96dd298c33d8f47e437f871ec26df40271e10a32a
  | 6, 0 => 0xfb50f6a5f4d2a7daf3bb6f76f261a728e9fa5532e6d3c175e61bbf4edfdaf464ccbf29a0c85246a6bc878051ae16ce58ab6e4e8c8e29d7d78c120b358bbc70aa8a8e0fa589fb74e6812d9ba479f15f8f753745406f987e2f5b791fcb5a50936e58bd7e384f5a6fd74f09552f4cc0f5cc4928aaae44c9180e4173da3e400d5dbe26ce4d0018917f9414bc04d6108dfb000ae4e73e07493bb1043d33b9
  | 7, 0 => 0xff123350f8350b36e9877a69cf7791e2cddc3d11cad7f953c9d81675c638f60bc2d474bfc2157f87c026c9e4bf75efa6bd4946fdb800f691b6b375dab141b29aab2fae5aa77db8c7a4c9dd97a156df128c0b847c895dd9a188c8f860861a5c8183490ab07d57e2b57a98c0657a076bf26f36b6b8608a602b53fb90b346cd9c5043cfd0223eca17bc3bcc4b8e35db239332c6a5cf31c32ec32f1583e82c8c60822c8995d12c33b37404be9b5d025a06d3020fff7e01dd076b01c0cf2f
  | 8, 0 => 0xf61649e1ee12c54deab44034ba47a138b749d50ab40748eeb158ad0f5d017f513e51fe3b3ba45360358f846f
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcffffffff00000000ffff0000ffff0000ff00ff00ff00ff00ccccccccccccccccf1f1f1f1f1f1f1f1fafafafafafafafa
  | 0, 1 => 0xffffccccffffccccffffaaaaffffaaaaffffffffffff0000ffffffffeeeeeeee1111111111111111f0f0f0f0f0f0f0f0ffff1111ffff1111ffffff00ffffff00
  | 0, 2 => 0xffffffff5555555555555555333333333333333300ff00ff00ff00ff0000000033333333f0f0f0f0f3f3f3f30000000055555555f0f0f0f0f5f5f5f5
  | 0, 3 => 0xff00ff00aa00aa00eeeeeeeeee00ee00ffffffffffffeeeefffffffffefefefe0000000011111111ffeeffeeffeeffeeee00ee00ee00ee00ffffffff11111111
  | 0, 4 => 0xff00ff00cc00cc00ffffffffffaaffaaffccffccaa88aa88ffff0000ffff5555ccccccccddddddddffaaffaacc88cc88ffaaffaaffaaffaaffffffffaaaaaaaa
  | 0, 5 => 0xeeeeeeeeeeeeeeeeffffffffff00ff00ffffffffffccffccffff0000ffff3333aaaaaaaabbbbbbbbffccffccffccffccffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x103085400614a08724861440c704660ca08c38d6103151006610315318062821cc20d61440cb00661440c204061031c5486610314c00660ca1cc3cd6
  | 6, 0, 0 => 0xca08730435c42851c30a570042825945d840ca1470a3710308544a01ca1c509310871031c530a19c42821c50de70ca08530439c52821cb108700510a59551840c509328070040ca5955d8328714212b71442821da65c40c21472907
  | 6, 0, 1 => 0x2821c530421c50ca08710970042875545d840c714229271031c54ca19c40c214c2807103285087a9c42831c50a271440c72ca19c328714c10f710a1c50ac9dca0851d110871032821c561c428214799f71032821c56dc51030872817
  | 6, 0, 2 => 0x32821c511d70ca0851c491c428284581f71440c22ca01c4287a45a27710308714a71c40c51d12867
  | 7, 0, 0 => 0x510a087b94700014428755460040ca087b97700010328755760042821c351770042870e916870040ca5850a8710a0c78450a880042820e116071032851e008c81442821c3b99810a087b850ed80040ca1ee16871442821ee0d480040ca0851d170042875450ed7
  | 7, 0, 1 => 0x1032821c5b8c80040ca0ae16070051032821cb710a1c50a80d481442821c3b9a80001440ca595600510a0c785570042825850ed700510a0960d470040ca147815710a0851e00d4800010a087517610a0851e00e680042870c2a5770040ca08714c71032850a81cc8
  | 7, 0, 2 => 0x510a1d50d471440ca087b8b8004287142a14710a1c50a80e78103282147811800014428259460040ca1c5093710a1c50a80ec8000103282597600428214781470042820c7857700510a5830a97103287142a13810a0851e00df810a1478030a98
  | 8, 0, 0 => 0x1442821d460040ca0875d8510a1c30a971440ca087b9c01440ca1d5610a087143b5c510a0870d47103287142a1c01440ca09661442820c785c40ca0851e07
  | 9, 0, 0 => 0x1440ca0876
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 52
  | 8 => 46
  | 9 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x79c71cc001e07fffcf80000000001fe00000000787fe00000001e07e07cfff807ffe000001e7fff3
  | 0, 1 => 0x7ff81f81f01fe1e71c73fff80000003e01fe7fc7ffff80600e00000007ff80fff80600e001ffff80000
  | 0, 2 => 0x7ffffffffffffe18e38cfff87e07e0fe1e007ffff07f87e07e0c1fe1ffff8307ff8638e301ffe1fff8c
  | 0, 3 => 0x7800000001fe00000fffff9ff1ffe01fe7ffff07f80600e001e1ffffc7f0007f800003ffe0180380
  | 0, 4 => 0x78000003fe1fff1c73000079c01c01ffe18e38c07ff87f8ff0001e0700700787ffc71cfe001e71c73
  | 0, 5 => 0x1fe7fc7fff87fe00003fe1fffe07c07f87e07e0c1fe1ff1ff30787fff81f3e01e07e07c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x888f9c71ccccde6ffffcfc44452492a1fe88249254787fe49240445e27e07ce66117ffe00aaa7effff3
  | 0, 1 => 0x97ffa9fa5f63febe75d77fffe65b6dbff77ff7fe7fe6600600e0088844fff80e7fa2692e971ffffb6db5
  | 0, 2 => 0x3bbbadb6d7dddc18e38ceee87607e0ee1e006db6f02a832036048aa4cfff81033302186108ccc4fff84
  | 0, 3 => 0x4484fc41040661fe5b45afffffdffdffffffffffff022002006017e7ffffcff0187f849043f9911c93ca
  | 0, 4 => 0x4507cc48043ff3fffbefb5484fde11e21fec8a69a513378bf87f1341f3730724f8fffcf3cff333f79e7b
  | 0, 5 => 0x667fe7fc7fffc7ff6db6bff5ffff6fe87fa32936942aa3ef1df35797fff93f3f55f37f27e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 4 => 7
  | 5 => 22
  | 6 => 198
  | 7 => 555
  | 8 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb1984eff8501eceea27811fc0e7a870aa7b363c9fa6cf383f7465de
  | 5, 0 => 0xe64a5563ded18057d14abcf3c734758dc2113f09bd2750a1b7078743842c90017cdf2d3369904ec96796f16a5bce51b95b6c088b56d51de92667716325fa3fed16f8a2b710fdcf460d705e4c0aa1a23b0188392a0090f864
  | 6, 0 => 0x56e9d6165695158651cea8ce4fc4320d4f22f2e64e2e2ce84d3df5344d20604a4cba213e4bff6d424b3060ba48ae4b26439a42364357527d433fa33f422508f841ff453e418799c540b5435c400b15323e51fe3b3dc8296e3ba45360380acf45358f846f35823129345d49fb340c055d2fcef3112e1add622d7eac952c8cd9122c8637172c32b39c2aca669f2a8042932959a0af27bc39d026716826265293c525d07e9b25b02021242f2f081e9a33da1dac9b8d1cc80f721cb3562417e17fa41182c6e910cb186510ae9f6f0e7e84800d52fdb80c76b2fc0c1f09b30b5c18b50b2284d0097f42550740f97805c6c8a205079cff02a36d9d028c367e0146f41c
  | 6, 1 => 0xae7a07f8abdcf4bbaa6baa8ba950f310a72b3a68a7132ca2a6768364a4f5e19da21667e89f2debc79ca75a479ba41e079b52b25898b1f23e967edfc893539955934f2dc48f6e663d8eb3be838d3e72748a7a9db888c3bb4f87276c6e86b039ef82f711c78277192481aa9b0c81684513815ee8dc80b8c97c7fea41f47e9f37be7daa943076d0c1e374d9759b740bdf8c72d87a3472b32e9c728802cd6debd47b6cd1684b6ad963c869904ec968c3f13e68832f4967a5dec4679b211f677670876601c8f464ef0a7e62415fa361a1ead660b7ee8160078b9c5fae7b465ed778485e6b51f15d017f515cd1d3785c31f5785a7232805943b16558cb7be457f84be7
  | 6, 2 => 0xf6b5bc52f68924aaf61649e1f5dbf51af517e2e5f46ab02bf34213f5f147f2cff100029ef09af7c6f07522b8ee12c54ded663ec5eab44034ea90c059e542f83be4b92357e37b7f5ae2fe9cfee1dd0466e16bb0c1e09b68eddffb16f0dfd4239ade2d6931dd4c907edae3d806dad3c4a1d7f5b952d71e836ad5335dd4d2b65212d23889ebd19e99b9c94318e6c87c4895c75463afc57caec6c4c331fbc3101f35c1fb3cc6c1438dfbbca4c4f0bbc0f779bb1cdfc7bb067030bb047345ba47a138b96455b7b94491b5b93a9098b7542c07b749d50ab731e415b40748eeb2a00218b275c1e6b22e5d43b2173a08b1cb87d8b158ad0fafedb434af22a460af16b136
  | 6, 3 => 0xfd03f230fc203a16fc02cecff9902bfef964d1c6f8a2ddc1
  | 7, 0 => 0x155b07071512820214f312d414c25be7147be17a144456111439cce4141f8fdd140ddc3213ec0a3313b478a212d88d1711f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10af5719108a8de8106602d20f88aeee0f1c517e0ed133ec0eccb7400eb2ba8a0e532e160de1f81f0db6ae630cda57470cd4669f0cc838990c9500f20c041eab0b203b970b15b6280af1fed60a9f6c030a5133e10a4a180909efeca509d69a71097037230907828d08719fb80801277907f0d02407a3890607852a5a075d3abb0700687906940e55052b8f990499b2c10451cc9a0426a54103e572760327c545022dc36b00f26ece002f4827
  | 7, 1 => 0x36fa74a836aa1577369a694335982e95352b3a5934bd92e334bca48e33ac49493357dd27327c9e7a3263f9b8315f0dca30a9414830797d6f3069bd2d2f55b7b22ea7d59d2dbb214e2d7c3bfb2d6782ad2d2b64b72aa9504829ac83962900b4f728a5bcb427d93e002547379b24f1d90e24ce7c8c24c639ab24c4815c248349f2244d7067241a19e722b3913a2290b61e2205790021f40ce0214b274120bd10b4204508b51fe30b431eb180c41d3ebfa81c7f660e1c1160c61c02e4e51b9b06e31a3039c419ce3c5219b15e6819728323196939d2196926bf18ed5c0818b98c2017c2485d17c02815179ba5681742223f172371541703b38d169f5cd9161ad833
  | 7, 2 => 0x532569085310cae852b23514526f455b51bfab7251a2f1b551529dc450c1bb7d509f8ca34f85907a4f4e6d214f1c75a54f01e97c4d2f3c8a4cfebf194cae6cf64c8d80f44c50a0f34b0d46544a0c99e049e5240849dfd619490e14d748be36e948a30f48482cc71147e5621747aec13b479295b946d95771465f78f8455fb1d0452bb7f644aae8624433319843cc419643cb072843a4cbbe41cd32dd41a234a6417604ab414c634941403734411da5b740fa384240f62fdf408d44063f1911403e22f7d83d41059b3cc117773c5cd0913b8c25f93b6b92a33a9cdd1a3a4a87f93998357138f6b3ae3889bf72386dc6753860df7e37fc88ca376a4f69375c328c
  | 7, 3 => 0x70227bd66f1f7e7a6ee55b736ea16f056e04382c6d6ed5cb6d6359866ce0bd3b6c96dad26c8cdfa26bf2d3266bd02c766b3d020a6afb3f026a20792e6a0e5a806a04d46d69904ec9690b0d39685bd80f67e36ec2679e3ab867360e8c6722ad006716b47367108e52664b1a33664a2e4d6608c4136601c8f4655e0be164d6e24c64bb1a686438425e63e033f763e020e463ce023662a89ff7621b7fc5620d6f8d619f6a4561318505611f665760f5b64260c081b76091d25860364b425f6ce3e65e4e7aea5e471a635bf8a09c5b8a9b545b1760205a910ab558bcfd2358871ddb56c7b294563d6c9d5619d07f555e780a5516b86d54bb116253ebb6ee538ed0be
  | 7, 4 => 0x903af60b902d5b0c8faa1b9f8f66a91b8f0950aa8f0252678ea1b5b78e3118c78dbf9f568cb80d3c8ca877188c5ba5cf8c53b6888c27a7848b1d15ca8ac1d3288969c3558899f1fd881c49d687a84624877f470c8726336287052ecb86bb2776868acfaf868841c18646d6de861b4d8585db428985b3ccb185a3bc0f857f37778513d73f84fccbd184d0ab2d836cb1a6836a9b7e82fc9636824f20f68130b34b8077f719807372d0801c3ae380067e947fbb0c1d7f2d59fd7dd7bdf57db0481d7c3a52057a7938dc7a51c30479ff8fe979e8d72b78e4f5a2773a3b4c76abcfae7673e45e76374ac775a3370774e1c74f73e927a172f58c2c7278be2071e3fb21
  | 7, 5 => 0xa8fc3611a8aceb64a888922ba7e56db2a7de7870a7787976a64e8b36a5ef21d7a5dd0329a57263d1a54e664ba42a80b8a3ac4ce7a304b735a04f7c21a039bc459facb8849ee8568d9e86591b9deb9d439cee05e09c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a8d182a9a7af97c99d4553f99ca9ecb992a2509991cda3d98e639c898c8770b98a7fe43989ed467984600d197de4ccf97a2ad88979476b897941ecf9790a9e0966e67f0964fc4fc95f9626495a70165959764f2956af0e495546bd09542aab194ea21509492ddb29452b81d93080b4c92bd4609928a057692427637923c76759150519690dec3a29094369190761323
  | 7, 6 => 0xcb41d630cad8ea57cacb121cca965058c98e47ffc972257ac9123a57c90dcec6c8f91191c88323f1c82a4e78c7fd48dcc7abb727c66c1ee5c613a061c5ca4838c5af49adc58557c3c5547d17c52d073fc4cca2acc3827a75c3753fb4c242cba7c18ac36bc169a7a0c088584ac016ba9bbfd6d0e9bf942fc8bebd2cbbbe620e8cbe2c3e52bda29274bcc844cbbb5f66ffbaf4e799bab4727aba7a062eba2b822dba11faf3b9fc0058b8b93da7b806c79fb7acf0edb7794bf6b4e018a8b41a71fab399a266b35ff266b1f1f8aeb158ad0fb14a7c74b0b06ff8afabcd08af8e44b8ae08364cadb8d1c0ad1f9a1cac584a90ab7128a0aaea7c7eaabb0592aa70fe3d
  | 7, 7 => 0xe892c0b4e76e1fb8e72b167be68136c5e6527f1ce5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e44b50b2e4386609e3cc9162e3a3bb46e27df1c3e1f09bdde183f5d5e0b0bd65e042b81de010dfbadfcb65f5df5c7d15deae0fc1de2570bcddb2f137dd44ebefdc851221dc52138adc06615adbff73e2db7c6105db2c04c2dabcacbbdab6ff36da70651bda5501c4da067d68da025fd3d982c8fbd963f390d7cf11d9d7c1c93cd7a32b09d753c3f4d6494dafd3ba0645d35f5289d358ca24d2c7c583d271ba71d2517d30d1c37e0ed175aa0ed111535ad0bc3a17d0ab1f49cf54f589cef2f817ce16f6e3cdef810bcd79adfbcb78c448cb694c08
  | 7, 8 => 0xfeeb374ffdf4a2a0fd76da79fd1304b1fc4e4806fc3c9b70fbcfa734fbadfa39fab21684f8efc2edf8a2ddc1f87f3071f8037aa5f63e7977f4da989ff46969daf2084b3af1dccc71f198da04f071128bf029aa86ef2e9b0fee9a4055ee18b783ece046c1ecc677f9ec9f0221ec663512ec4ae460ec01c0ebebeba476eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feac36ef1eaac3b0bea5d0618e9e3dfc4e9b88a37e8f3ed30e8a9e5db
  | 8, 0 => 0xfe971ab2f9554771f92dd199e8e0e302e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b4743d2ab03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff74e31041e4dcf06ac46d9577144efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x140000001000000050000000400000014000000280000005
  | 5, 0 => 0x1000000020000000a004144100000001425082010000000a000000080000001000000000000000a812008000000001000000050000000b094208000000002801011040000000800000014000000280000003
  | 6, 0 => 0x600028400008488010501205000000060000000c0000003404c120520a0a40a0002840400090800000000000024202004144100005080800000040700440a814048080000000105052050008220c000084000000000808062050000000c1200881400000030010110020a02404004204040000001a0501202
  | 6, 1 => 0x2022020002840000000018000000000082206001044188282901000000010000420101204808000308300101101002022080000001800090800480220500000000004044100080880001011010000000000000014000000000000004000000000a00880800828820000210000202200000284002401101414c5205
  | 6, 2 => 0x42a0a4040000001400000030000000100014200000000041c03102800021010000000a0000000800000000010810000000008000000100000000000811000010020000008404004088080041103000822060000001800090808480a2020000000c004044008282901105052020000000600424400000000000041106
  | 6, 3 => 0x500c4040040441000000000381220500202202120088082403101105012050000000400000008000000200000006000142000041441000010800010110100024200414048081403101215052020700c40a0000000400808808480620200000006120188148282902800000030008220600200400828090100012100
  | 6, 4 => 0x420c0040440000000008001210000000002120288080000000800121010020a208120388140080882001011040900c40a000000180000002000000000000000c00000000000000190501205000042000000001800848800001210000000002004044000082882000000030001420000008404002088302802202
  | 6, 5 => 0x100c4040000000c00050800008110000000006000000180020883000000000000000905214808000908080012100000042000020440000000030480a202002022000000000400000019050520500000006414048140000001000000040000000000404400000000280000000000142020000000c828090280806205
  | 6, 6 => 0x908090505205000042000e008814008488080000000
  | 7, 0 => 0x2022000010441400828828000a102000142000042440400828828010110500212204000000000080881001051050000c20a0000001000808810000a10100000002000284080000000000121000020220000424408008688280041102000000020002840800408800000e1050000000600018408002088280000001
  | 7, 1 => 0x102200004044140000000000061060002420400018408002088280041102000242040000000000010828000000600004200000084080000001800000010010a2040030441400848810010110100082204002144080000000000000000001420000204408000000180000000002122000002840800030810000a101
  | 7, 2 => 0x1420400000010000000200002102000000020001840800000018000a100000000000020440800848810000000400014204000284080005081000021060000000000404408000108080000001000000080000000000608830001210000000004001044180082882800411020008220a00204404000000000000005
  | 7, 3 => 0x20220a001044080003082800851020000000800048414004088080006102000000080000000c0000000800c51050000000800414408008488100101105002022020002840800000020000a10100102204000000000042881000000060002420a0000000c0000002000411020001c20a00000010000000180000004
  | 7, 4 => 0x24202000484080009082801091010020220400424408000000080101100000000000021440800828810000a1010001420400028408000000200000000000000020031441400070828000000000000002000000040000002000000060008220a000484080000003000000010000000200404400000108080000005
  | 7, 5 => 0x202204000284080000002000000060020a20a0040441400050810000a1000000000800000000002088100000000000000000002840400000030000a102000042040001840800090810000000100000002002044080084881000121000001c20a0000000c0000001800851020000000c00048408000508100081100
  | 7, 6 => 0x4204000184140000002001091000021a20a00000004000000180081102000000000002840000070828010d10500014204000000100000000000000030000000a0003841400808810000000000102204000000000009081000000040020a20a000000180000000800851020000000000000008000000200000003
  | 7, 7 => 0x20220a0000001800000008010d1050000000800000010000908280101101000000060000000c0007082800000040020a20400404414000000000041105000000080000000000050810004110500000000000000040020882800021000010a204000184140000000000000000000000600000004000308280041102
  | 7, 8 => 0x8000084140005081000000030020a204004144080060882800000010020a20a004044080000002000000060010a204000000000009080800121020020220a00000004000000080000000000000080000841400000020000210000202200000000100001080800000000020a20a00204404000508100006105
  | 7, 9 => 0x400000008010910100000000004244000007083000c1105000822040002840400808808000000000014200004044080005081000061020021a20a00424404008088280101100002122040000000800828828000e10500000002002044080000000000000040001420200028408000000280000000
  | 7, 10 => 0x20000000c00428810000000300212200002044080084881000811020018a20a0041441400000020004110600000002000000000005080000000010001420400008404008488100000000000042040001841800000008000000600102202004044080000000800811020000000c00008414000908000000004
  | 7, 11 => 0x420400048414004288100105102000000020000001800408810000a1000001c20a001044080062882800000030020a20a0003841400000018010110200000000000000000020881000121000002420a000484140000001000021000000420c000084080000000000121050010220000314414000000000041105
  | 7, 12 => 0x10a2040000841400000020000000300000008000084080000003000000000000000c0041440800000018008110200202200004144080080882800000010020a2040000000400808810000a10200000006000384140005080001051050000000800000004008488080000006000000020041440800000008000a101
  | 7, 13 => 0x10220400000010000508000101102000142040004840400808808001210000014202001044080000002000c51060020a204001044140000000800000020010220000018408008088080101102000142040000001400090828010910200024204000000000000003000000010008220c00028408000000000000004
  | 7, 14 => 0x20004840400050800010910200014204000000000084881000000030020a20400414408000508100109102000142040040440800000000000e1060000420400000010000000300012102000000080002840400050800000210000102204002044000042881000021010000420400424400000708280081101
  | 7, 15 => 0x18220a002044000009080801091020000000000424400000000000101105000000080000000000000010004110500000002000000040080882801011050000420000000018002088100000000000000060042440800000018010910000000002000184080003081000000020020a20a0000000c000508000000003
  | 7, 16 => 0x800038414000000000041105000142000041440800030828000000100024204000000000005080800000040000420a000000100000000800000010000420a0000001000000018000000300102202000000000060882801091010000420a00048408000000280000000000000000000000c00000008000a101
  | 7, 17 => 0x42440800030828000000600000002000484080005081000000030000000200434414004288100000000
  | 8, 0 => 0xa0000000800000010000000600000004000000000000000800000020000000a0000000800000028000000500000002000000000000001000000020000000000000008000000100000001000000000000000800000030000000100000000000000140000001000000050000000000000014000000280000005
  | 8, 1 => 0x8000000080000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_c0 roots_c0 7 s ws hint
  | 1 => checkCutEntry dom_c1 roots_c1 7 s ws hint
  | 2 => checkCutEntry dom_c2 roots_c2 8 s ws hint
  | 3 => checkCutEntry dom_c3 roots_c3 6 s ws hint
  | 4 => checkCutEntry dom_c4 roots_c4 6 s ws hint
  | 5 => checkCutEntry dom_c5 roots_c5 8 s ws hint
  | 6 => checkCutEntry dom_c6 roots_c6 7 s ws hint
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
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_s goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_s goalM u ys) : RunD dom_s goalM u (ori ys) := h
def Z (s : Nat) := bar dom_s goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 39 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 39 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 47 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 0 = true)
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
def goal_127 : Nat := 0xfffffffffffffffffffffffefefef800
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 0, 64)] (by decide +kernel) (by decide +kernel) low_s

def target (x : Fin 7 → Bool) : Bool := (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [16, 6]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112355__k11_aux

theorem PEqualNP.Outside.V_meta_112355__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374607427456399360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112355__k11_aux.upper, PEqualNP.Outside.V_meta_112355__k11_aux.lower⟩
