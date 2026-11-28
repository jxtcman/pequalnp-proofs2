import Mathlib
import PEqualNP.Defs

-- Bregman entropy lemmas (sum_mul_log_div_le .. bregman_avg_tau) are pasted from the accepted proof
-- L_lib_983 (namespace L_lib_983_aux), with bregman_avg_tau restated for a single row.
-- Thin each unmarked cell with probability 1/s (functions g into Fin s), apply Bregman row by row,
-- bound (k!)^(1/k) by (k + 2 + log(n)/2)/e via Stirling, AM-GM over the 2n row factors.

namespace PEqualNP.Outside.L_pcx_494

open Finset Matrix Equiv

lemma sum_mul_log_div_le {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hT : T.Nonempty) (hf : ∀ x ∈ T, 0 < f x) :
    ∑ x ∈ T, f x * Real.log ((∑ y ∈ T, f y) / f x) ≤
      (∑ y ∈ T, f y) * Real.log (T.card : ℝ) := by
  set A := ∑ y ∈ T, f y
  have hA : 0 < A := sum_pos hf hT
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hpt : ∀ x ∈ T, f x * Real.log (A / f x) - f x * Real.log (T.card : ℝ) ≤
      A / (T.card : ℝ) - f x := by
    intro x hx
    have hfx := hf x hx
    have hpos : 0 < A / ((T.card : ℝ) * f x) := div_pos hA (mul_pos hTpos hfx)
    have hlog_eq : Real.log (A / ((T.card : ℝ) * f x)) =
        Real.log (A / f x) - Real.log (T.card : ℝ) := by
      rw [show A / ((T.card : ℝ) * f x) = (A / f x) / (T.card : ℝ) by ring]
      exact Real.log_div (div_pos hA hfx).ne' hTpos.ne'
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [hlog_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hfx.le
    have hr : f x * (A / ((T.card : ℝ) * f x) - 1) = A / (T.card : ℝ) - f x := by
      field_simp [hfx.ne', hTpos.ne']
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcancel : (T.card : ℝ) * (A / (T.card : ℝ)) = A := mul_div_cancel₀ A hTpos.ne'
  rw [hcancel, sub_self] at hsum
  linarith

lemma sum_log_rank_eq_log_factorial {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (U : Finset α) (g : α → ℕ),
      U.card = k → Set.InjOn g (U : Set α) →
      ∑ v ∈ U, Real.log ((U.filter (fun u => g v ≤ g u)).card : ℝ) = Real.log (k.factorial : ℝ)
  | 0, U, _, hcard, _ => by
    rw [card_eq_zero.1 hcard]
    simp
  | k + 1, U, g, hcard, hinj => by
    have hUne : U.Nonempty := card_pos.1 (by omega)
    obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image U g hUne
    rw [← add_sum_erase U _ hv0]
    have hflt0 : U.filter (fun u => g v0 ≤ g u) = U := by
      ext u
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hu => hmin u hu
    rw [hflt0, hcard]
    have herase_card : (U.erase v0).card = k := by
      rw [card_erase_of_mem hv0, hcard]; simp
    have herase_inj : Set.InjOn g ((U.erase v0 : Finset α) : Set α) :=
      hinj.mono (by simp [erase_subset])
    have hcongr : ∑ v ∈ U.erase v0, Real.log ((U.filter (fun u => g v ≤ g u)).card : ℝ) =
        ∑ v ∈ U.erase v0, Real.log (((U.erase v0).filter (fun u => g v ≤ g u)).card : ℝ) := by
      refine sum_congr rfl fun v hv => ?_
      have hvU : v ∈ U := mem_of_mem_erase hv
      have hvne : v ≠ v0 := ne_of_mem_erase hv
      have hgne : g v ≠ g v0 := fun heq => hvne (hinj hvU hv0 heq)
      have hglt : g v0 < g v := lt_of_le_of_ne (hmin v hvU) (Ne.symm hgne)
      congr 3
      ext u
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨huU, hle⟩
        refine ⟨⟨fun hu0 => ?_, huU⟩, hle⟩
        subst hu0
        omega
      · rintro ⟨⟨_, huU⟩, hle⟩
        exact ⟨huU, hle⟩
    rw [hcongr, sum_log_rank_eq_log_factorial k (U.erase v0) g herase_card herase_inj]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

noncomputable def bregAvail {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (τ σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).filter
    (fun j => A i j = 1 ∧ (τ.symm i).val ≤ (τ.symm (σ.symm j)).val)).card

lemma bregman_step_tau {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (S : Finset (Equiv.Perm (Fin m)))
    (hS : ∀ σ ∈ S, ∀ i : Fin m, A i (σ i) = 1)
    (τ : Equiv.Perm (Fin m)) :
    (S.card : ℝ) * Real.log (S.card : ℝ) ≤
      ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) := by
  classical
  let pref : ℕ → Equiv.Perm (Fin m) → Finset (Equiv.Perm (Fin m)) :=
    fun k σ => S.filter (fun σ' => ∀ l : Fin m, l.val < k → σ' (τ l) = σ (τ l))
  have htele : ∀ σ ∈ S,
      Real.log (S.card : ℝ) =
        ∑ k : Fin m, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) := by
    intro σ hσ
    have hpos_k : ∀ k : ℕ, (0 : ℝ) < ((pref k σ).card : ℝ) := fun k =>
      Nat.cast_pos.2 (card_pos.2 ⟨σ, mem_filter.2 ⟨hσ, fun _ _ => rfl⟩⟩)
    have hdiv : ∀ k : Fin m,
        Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) =
          Real.log ((pref k.val σ).card : ℝ) - Real.log ((pref (k.val + 1) σ).card : ℝ) :=
      fun k => Real.log_div (hpos_k k.val).ne' (hpos_k (k.val + 1)).ne'
    simp_rw [hdiv]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log ((pref k σ).card : ℝ) -
      Real.log ((pref (k + 1) σ).card : ℝ)) m]
    have hsum_tele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (Real.log ((pref k σ).card : ℝ) -
          Real.log ((pref (k + 1) σ).card : ℝ)) =
        Real.log ((pref 0 σ).card : ℝ) - Real.log ((pref n σ).card : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum_tele m]
    have h0 : pref 0 σ = S := by ext σ'; simp [pref]
    have hm : pref m σ = {σ} := by
      ext σ'
      simp only [pref, mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, heq⟩
        apply Equiv.ext
        intro i
        have := heq (τ.symm i) (τ.symm i).isLt
        simpa using this
      · rintro rfl; exact ⟨hσ, fun _ _ => rfl⟩
    rw [h0, hm, card_singleton, Nat.cast_one, Real.log_one, sub_zero]
  have hlhs : (S.card : ℝ) * Real.log (S.card : ℝ) =
      ∑ k : Fin m, ∑ σ ∈ S,
        Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) := by
    rw [sum_comm]
    calc (S.card : ℝ) * Real.log (S.card : ℝ)
        = ∑ _σ ∈ S, Real.log (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ σ ∈ S, ∑ k : Fin m,
            Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) :=
          sum_congr rfl fun σ hσ => htele σ hσ
  have hrhs : ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) =
      ∑ k : Fin m, ∑ σ ∈ S, Real.log (bregAvail A τ σ (τ k) : ℝ) := by
    have h1 : ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) =
        ∑ σ ∈ S, ∑ k : Fin m, Real.log (bregAvail A τ σ (τ k) : ℝ) :=
      sum_congr rfl fun σ _ => (Equiv.sum_comp τ (fun i => Real.log (bregAvail A τ σ i : ℝ))).symm
    rw [h1, sum_comm]
  rw [hlhs, hrhs]
  refine sum_le_sum fun k _ => ?_
  let key : Equiv.Perm (Fin m) → (Fin m → Option (Fin m)) :=
    fun σ l => if l.val < k.val then some (σ (τ l)) else none
  have hkey_eq : ∀ σ1 σ2, key σ1 = key σ2 ↔ ∀ l : Fin m, l.val < k.val → σ1 (τ l) = σ2 (τ l) := by
    intro σ1 σ2
    constructor
    · intro h l hl
      have := congrFun h l
      simp only [key, if_pos hl, Option.some.injEq] at this
      exact this
    · intro h
      funext l
      dsimp only [key]
      split_ifs with hl
      · exact congrArg some (h l hl)
      · rfl
  rw [← sum_fiberwise_of_maps_to (g := key) (t := S.image key) (fun σ hσ => mem_image_of_mem key hσ),
    ← sum_fiberwise_of_maps_to (g := key) (t := S.image key) (fun σ hσ => mem_image_of_mem key hσ)]
  refine sum_le_sum fun c hc => ?_
  set E := S.filter (fun σ => key σ = c)
  obtain ⟨σ0, hσ0S, rfl⟩ := mem_image.1 hc
  have hE_eq : ∀ σ ∈ E, pref k.val σ = E := by
    intro σ hσ
    have hσkey : key σ = key σ0 := (mem_filter.1 hσ).2
    ext σ'
    simp only [pref, E, mem_filter]
    constructor
    · rintro ⟨hσ'S, h⟩
      exact ⟨hσ'S, ((hkey_eq σ' σ).2 h).trans hσkey⟩
    · rintro ⟨hσ'S, h⟩
      exact ⟨hσ'S, (hkey_eq σ' σ).1 (h.trans hσkey.symm)⟩
  have havail_const : ∀ σ ∈ E, bregAvail A τ σ (τ k) = bregAvail A τ σ0 (τ k) := by
    intro σ hσ
    have hσkey : ∀ l : Fin m, l.val < k.val → σ (τ l) = σ0 (τ l) :=
      (hkey_eq σ σ0).1 (mem_filter.1 hσ).2
    unfold bregAvail
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    have hiff : ∀ (π : Equiv.Perm (Fin m)),
        k.val ≤ (τ.symm (π.symm j)).val ↔ ∀ l : Fin m, l.val < k.val → π (τ l) ≠ j := by
      intro π
      constructor
      · intro hle l hl heq
        have : π.symm j = τ l := by rw [← heq, Equiv.symm_apply_apply]
        rw [this, Equiv.symm_apply_apply] at hle
        omega
      · intro h
        by_contra hlt
        push_neg at hlt
        exact h (τ.symm (π.symm j)) hlt (by simp)
    rw [hiff σ, hiff σ0]
    refine and_congr_right fun _ => ⟨fun h l hl => ?_, fun h l hl => ?_⟩
    · rw [← hσkey l hl]; exact h l hl
    · rw [hσkey l hl]; exact h l hl
  set Y := E.image (fun σ => σ (τ k))
  have hY_sub : Y ⊆ Finset.univ.filter (fun j =>
      A (τ k) j = 1 ∧ (τ.symm (τ k)).val ≤ (τ.symm (σ0.symm j)).val) := by
    intro j hj
    obtain ⟨σ, hσE, rfl⟩ := mem_image.1 hj
    have hσS : σ ∈ S := (mem_filter.1 hσE).1
    have hσkey : ∀ l : Fin m, l.val < k.val → σ (τ l) = σ0 (τ l) :=
      (hkey_eq σ σ0).1 (mem_filter.1 hσE).2
    refine mem_filter.2 ⟨mem_univ _, hS σ hσS (τ k), ?_⟩
    rw [Equiv.symm_apply_apply]
    by_contra hlt
    push_neg at hlt
    set l := τ.symm (σ0.symm (σ (τ k)))
    have hl_eq : σ0 (τ l) = σ (τ k) := by simp [l]
    have hkl : σ (τ l) = σ (τ k) := (hσkey l hlt).trans hl_eq
    have hlt_eq : l = k := τ.injective (σ.injective hkl)
    rw [hlt_eq] at hlt
    exact lt_irrefl _ hlt
  have hY_le : Y.card ≤ bregAvail A τ σ0 (τ k) := by
    unfold bregAvail; exact card_le_card hY_sub
  have hY_ne : Y.Nonempty := ⟨σ0 (τ k), mem_image_of_mem _ (mem_filter.2 ⟨hσ0S, rfl⟩)⟩
  have hpart : ∑ σ ∈ E, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) =
      ∑ y ∈ Y, ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) *
        Real.log ((E.card : ℝ) / ((E.filter (fun σ => σ (τ k) = y)).card : ℝ)) := by
    rw [← sum_fiberwise_of_maps_to (g := fun σ => σ (τ k)) (t := Y) (fun σ hσ => mem_image_of_mem _ hσ)]
    refine sum_congr rfl fun y hy => ?_
    have hinner : ∀ σ ∈ E.filter (fun σ => σ (τ k) = y),
        pref (k.val + 1) σ = E.filter (fun σ' => σ' (τ k) = y) := by
      intro σ hσ
      have ⟨hσE, hσy⟩ := mem_filter.1 hσ
      ext σ'
      simp only [pref, E, mem_filter]
      constructor
      · rintro ⟨hσ'S, hall⟩
        have hk_lt : k.val < k.val + 1 := Nat.lt_succ_self _
        have h1 : key σ' = key σ0 :=
          ((hkey_eq σ' σ).2 fun l hl => hall l (by omega)).trans (mem_filter.1 hσE).2
        exact ⟨⟨hσ'S, h1⟩, (hall k hk_lt).trans hσy⟩
      · rintro ⟨⟨hσ'S, h1⟩, h2⟩
        refine ⟨hσ'S, fun l hl => ?_⟩
        by_cases hlk : l.val < k.val
        · exact (hkey_eq σ' σ).1 (h1.trans (mem_filter.1 hσE).2.symm) l hlk
        · have hle : l = k := Fin.ext (by omega)
          subst hle
          exact h2.trans hσy.symm
    calc ∑ σ ∈ E.filter (fun σ => σ (τ k) = y),
          Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ))
        = ∑ _σ ∈ E.filter (fun σ => σ (τ k) = y),
            Real.log ((E.card : ℝ) / ((E.filter (fun σ' => σ' (τ k) = y)).card : ℝ)) :=
          sum_congr rfl fun σ hσ => by rw [hE_eq σ (mem_filter.1 hσ).1, hinner σ hσ]
      _ = ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) *
            Real.log ((E.card : ℝ) / ((E.filter (fun σ' => σ' (τ k) = y)).card : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
  have hsum_E : ∑ y ∈ Y, ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) = (E.card : ℝ) := by
    have hnat : ∑ y ∈ Y, (E.filter (fun σ => σ (τ k) = y)).card = E.card := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := E) (t := Y) (g := fun σ => σ (τ k))
        (f := fun _ => (1 : ℕ)) (fun σ hσ => mem_image_of_mem _ hσ)
      simpa only [sum_const, smul_eq_mul, mul_one] using hf
    exact_mod_cast hnat
  have hf_pos : ∀ y ∈ Y, (0 : ℝ) < ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) := by
    intro y hy
    obtain ⟨σ, hσE, rfl⟩ := mem_image.1 hy
    exact Nat.cast_pos.2 (card_pos.2 ⟨σ, mem_filter.2 ⟨hσE, rfl⟩⟩)
  let fY : Fin m → ℝ := fun y => ((E.filter (fun σ => σ (τ k) = y)).card : ℝ)
  have hjensen := sum_mul_log_div_le Y fY hY_ne hf_pos
  change ∑ y ∈ Y, fY y * Real.log ((∑ y' ∈ Y, fY y') / fY y) ≤ (∑ y' ∈ Y, fY y') * Real.log (Y.card : ℝ) at hjensen
  have hsum_fY : ∑ y' ∈ Y, fY y' = (E.card : ℝ) := hsum_E
  rw [hsum_fY] at hjensen
  have hlog_le : Real.log (Y.card : ℝ) ≤ Real.log (bregAvail A τ σ0 (τ k) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.2 hY_ne.card_pos) (Nat.cast_le.2 hY_le)
  calc ∑ σ ∈ E, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ))
      ≤ (E.card : ℝ) * Real.log (Y.card : ℝ) := by rw [hpart]; exact hjensen
    _ ≤ (E.card : ℝ) * Real.log (bregAvail A τ σ0 (τ k) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    _ = ∑ _σ ∈ E, Real.log (bregAvail A τ σ0 (τ k) : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ σ ∈ E, Real.log (bregAvail A τ σ (τ k) : ℝ) :=
        sum_congr rfl fun σ hσ => by rw [havail_const σ hσ]

lemma bregman_avg_tau {m d : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (hrow : ((Finset.univ : Finset (Fin m)).filter (fun j => A i j = 1)).card = d) (hAi : A i (σ i) = 1) :
    (d : ℝ) * ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Real.log (d.factorial : ℝ) := by
  classical
  let U : Finset (Fin m) := Finset.univ.filter (fun u => A i (σ u) = 1)
  have hU_card : U.card = d := by
    have hbij : U.card = ((Finset.univ : Finset (Fin m)).filter (fun j => A i j = 1)).card := by
      refine card_bij (fun u _ => σ u) ?_ ?_ ?_
      · intro u hu; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
      · intro u1 _ u2 _ h; exact σ.injective h
      · intro j hj
        refine ⟨σ.symm j, mem_filter.2 ⟨mem_univ _, ?_⟩, Equiv.apply_symm_apply σ j⟩
        simpa using (mem_filter.1 hj).2
    exact hbij.trans hrow
  have hiU : i ∈ U := mem_filter.2 ⟨mem_univ _, hAi⟩
  let rnk : Equiv.Perm (Fin m) → Fin m → ℕ :=
    fun τ v => (U.filter (fun u => (τ.symm v).val ≤ (τ.symm u).val)).card
  have havail_eq : ∀ τ : Equiv.Perm (Fin m), bregAvail A τ σ i = rnk τ i := by
    intro τ
    unfold bregAvail
    refine card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
    · intro j hj
      have ⟨_, hA, hle⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by simpa using hA⟩, hle⟩
    · intro j1 _ j2 _ h; exact σ.symm.injective h
    · intro u hu
      have ⟨huU, hle⟩ := mem_filter.1 hu
      refine ⟨σ u, mem_filter.2 ⟨mem_univ _, (mem_filter.1 huU).2, ?_⟩, Equiv.symm_apply_apply σ u⟩
      simpa using hle
  have hswap_rnk : ∀ (v : Fin m) (hv : v ∈ U) (τ : Equiv.Perm (Fin m)),
      rnk (Equiv.swap i v * τ) i = rnk τ v := by
    intro v hv τ
    have hsymm_mul : ∀ x : Fin m, (Equiv.swap i v * τ).symm x = τ.symm (Equiv.swap i v x) := fun x => by
      apply (Equiv.swap i v * τ).injective
      simp [Equiv.Perm.mul_apply]
    refine card_bij (fun u _ => Equiv.swap i v u) ?_ ?_ ?_
    · intro u hu
      have ⟨huU, hle⟩ := mem_filter.1 hu
      have hmemU : Equiv.swap i v u ∈ U := by
        by_cases hui : u = i
        · subst hui; simp [hv]
        · by_cases huv : u = v
          · subst huv; simp [hiU]
          · rw [Equiv.swap_apply_of_ne_of_ne hui huv]; exact huU
      refine mem_filter.2 ⟨hmemU, ?_⟩
      rwa [hsymm_mul i, hsymm_mul u, Equiv.swap_apply_left] at hle
    · intro u1 _ u2 _ h; exact (Equiv.swap i v).injective h
    · intro w hw
      have ⟨hwU, hle⟩ := mem_filter.1 hw
      have hmemU : Equiv.swap i v w ∈ U := by
        by_cases hwi : w = i
        · subst hwi; simp [hv]
        · by_cases hwv : w = v
          · subst hwv; simp [hiU]
          · rw [Equiv.swap_apply_of_ne_of_ne hwi hwv]; exact hwU
      refine ⟨Equiv.swap i v w, mem_filter.2 ⟨hmemU, ?_⟩, Equiv.swap_apply_self i v w⟩
      rw [hsymm_mul i, hsymm_mul (Equiv.swap i v w), Equiv.swap_apply_left, Equiv.swap_apply_self]
      exact hle
  calc (d : ℝ) * ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ)
      = ∑ _v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk τ i : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hU_card]
        congr 1
        exact sum_congr rfl fun τ _ => by rw [havail_eq τ]
    _ = ∑ v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk (Equiv.swap i v * τ) i : ℝ) := by
        refine sum_congr rfl fun v _ => ?_
        exact (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i v)) (fun τ => Real.log (rnk τ i : ℝ))).symm
    _ = ∑ v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk τ v : ℝ) := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun τ _ => by rw [hswap_rnk v hv τ]
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ v ∈ U, Real.log (rnk τ v : ℝ) := sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin m), Real.log (d.factorial : ℝ) := by
        refine sum_congr rfl fun τ _ => ?_
        exact sum_log_rank_eq_log_factorial d U (fun u => (τ.symm u).val) hU_card
          (fun u1 _ u2 _ h => τ.symm.injective (Fin.ext h))
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Real.log (d.factorial : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

lemma breg_card (m : ℕ) (K : Fin m → Fin m → Prop) [∀ i j, Decidable (K i j)] (c : ℝ) (hc : 0 ≤ c)
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (((k : ℝ) + c) / Real.exp 1)) :
    (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => ∀ i, K i (σ i))).card : ℝ) ≤
      ∏ i : Fin m, ((((Finset.univ : Finset (Fin m)).filter (fun j => K i j)).card : ℝ) + c) /
        Real.exp 1 := by
  classical
  set S := (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => ∀ i, K i (σ i)) with hSdef
  have hposfac : ∀ i : Fin m, 0 ≤ ((((Finset.univ : Finset (Fin m)).filter
      (fun j => K i j)).card : ℝ) + c) / Real.exp 1 :=
    fun i => div_nonneg (add_nonneg (Nat.cast_nonneg _) hc) (Real.exp_pos 1).le
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]; exact prod_nonneg fun i _ => hposfac i
  obtain ⟨σ0, hσ0⟩ := card_pos.1 (Nat.pos_of_ne_zero hS0)
  let A : Matrix (Fin m) (Fin m) ℝ := fun i j => if K i j then 1 else 0
  have hA1 : ∀ i j, A i j = 1 ↔ K i j := by
    intro i j; by_cases h : K i j <;> simp [A, h]
  have hS_ok : ∀ σ ∈ S, ∀ i : Fin m, A i (σ i) = 1 :=
    fun σ hσ i => (hA1 i (σ i)).2 ((mem_filter.1 hσ).2 i)
  let d : Fin m → ℕ := fun i => ((Finset.univ : Finset (Fin m)).filter (fun j => K i j)).card
  have hdA : ∀ i, ((Finset.univ : Finset (Fin m)).filter (fun j => A i j = 1)).card = d i := by
    intro i; exact congrArg card (filter_congr fun j _ => hA1 i j)
  have hd1 : ∀ i, 1 ≤ d i :=
    fun i => card_pos.2 ⟨σ0 i, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ0).2 i⟩⟩
  have hdm : ∀ i, d i ≤ m := fun i => by
    have := card_le_univ ((Finset.univ : Finset (Fin m)).filter (fun j => K i j))
    simpa using this
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hS0)
  have hP : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsum_all := sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m)))) =>
    bregman_step_tau A S hS_ok τ
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum_all
  have hinner : ∀ σ ∈ S, ∀ i : Fin m,
      ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (Real.log ((d i).factorial : ℝ) / (d i : ℝ)) := by
    intro σ hσ i
    have h := bregman_avg_tau A σ i (hdA i) (hS_ok σ hσ i)
    have hdpos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.2 (hd1 i)
    rw [← mul_div_assoc, eq_div_iff hdpos.ne', mul_comm]
    exact h
  have hrhs : ∑ τ : Equiv.Perm (Fin m), ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) =
      (S.card : ℝ) * ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ∑ i : Fin m, (Real.log ((d i).factorial : ℝ) / (d i : ℝ))) := by
    rw [sum_comm]
    calc ∑ σ ∈ S, ∑ τ : Equiv.Perm (Fin m), ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ)
        = ∑ σ ∈ S, ∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ) :=
          sum_congr rfl fun σ _ => sum_comm
      _ = ∑ σ ∈ S, ∑ i : Fin m, (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            (Real.log ((d i).factorial : ℝ) / (d i : ℝ)) :=
          sum_congr rfl fun σ hσ => sum_congr rfl fun i _ => hinner σ hσ i
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [hrhs] at hsum_all
  have hlog : Real.log (S.card : ℝ) ≤ ∑ i : Fin m, (Real.log ((d i).factorial : ℝ) / (d i : ℝ)) := by
    have h2 : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (S.card : ℝ) * Real.log (S.card : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (S.card : ℝ) *
          ∑ i : Fin m, (Real.log ((d i).factorial : ℝ) / (d i : ℝ)) := by
      calc _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((S.card : ℝ) * Real.log (S.card : ℝ)) := by
            ring
        _ ≤ _ := hsum_all
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (mul_pos hP hSpos)
  have hfac : ∀ i : Fin m, Real.log ((d i).factorial : ℝ) / (d i : ℝ) ≤
      Real.log (((d i : ℝ) + c) / Real.exp 1) := by
    intro i
    have hdpos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.2 (hd1 i)
    rw [div_le_iff₀ hdpos, mul_comm]
    exact hF (d i) (hd1 i) (hdm i)
  have hpos' : ∀ i : Fin m, 0 < ((d i : ℝ) + c) / Real.exp 1 := fun i =>
    div_pos (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (hd1 i)) hc) (Real.exp_pos 1)
  have hlog2 : Real.log (S.card : ℝ) ≤ Real.log (∏ i : Fin m, ((d i : ℝ) + c) / Real.exp 1) := by
    rw [Real.log_prod]
    · exact hlog.trans (sum_le_sum fun i _ => hfac i)
    · intro i _; exact (hpos' i).ne'
  exact (Real.log_le_log_iff hSpos (prod_pos fun i _ => hpos' i)).1 hlog2

lemma fact_upper (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 2 + Real.log k / 2 ≤ c) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (((k : ℝ) + c) / Real.exp 1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hanti : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  have hspos : 0 < Stirling.stirlingSeq k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  have hlogle := Real.log_le_log hspos hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at hlogle
  have hL0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hkc : 0 < (k : ℝ) + c := by linarith
  have h2 : Real.log (Real.exp 1 / √2) = 1 - Real.log 2 / 2 := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num)]
  have h3 : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k :=
    Real.log_mul (by norm_num) hk0.ne'
  have h4 : Real.log ((k : ℝ) / Real.exp 1) = Real.log k - 1 := by
    rw [Real.log_div hk0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h5 : Real.log (((k : ℝ) + c) / Real.exp 1) = Real.log ((k : ℝ) + c) - 1 := by
    rw [Real.log_div hkc.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h2, h3, h4] at hlogle
  rw [h5]
  have hsq : Real.log (k : ℝ) / 2 ≤ √(k : ℝ) - 1 := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
    rw [Real.log_sqrt hk0.le] at this
    exact this
  have htt : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk0.le
  have ht1 : 1 ≤ √(k : ℝ) := by linarith
  have hcpos : 0 < c := by linarith
  have hx : 0 ≤ c / k := by positivity
  have hlb := Real.le_log_one_add_of_nonneg hx
  have h6 : Real.log (1 + c / k) = Real.log ((k : ℝ) + c) - Real.log k := by
    rw [show (1 : ℝ) + c / k = ((k : ℝ) + c) / k by field_simp,
      Real.log_div hkc.ne' hk0.ne']
  have h7 : 2 * (c / k) / (c / k + 2) = 2 * c / (c + 2 * k) := by field_simp
  rw [h6, h7] at hlb
  have h8 : (1 + Real.log (k : ℝ) / 2) ≤ k * (2 * c / (c + 2 * k)) := by
    rw [show (k : ℝ) * (2 * c / (c + 2 * k)) = (2 * k * c) / (c + 2 * k) by ring,
      le_div_iff₀ (by positivity)]
    have ha1 : 1 ≤ 1 + Real.log (k : ℝ) / 2 := by linarith
    have hat : 1 + Real.log (k : ℝ) / 2 ≤ √(k : ℝ) := by linarith
    have e2 : (1 + Real.log (k : ℝ) / 2) * (1 + Real.log (k : ℝ) / 2) ≤ k := by
      calc _ ≤ √(k : ℝ) * √(k : ℝ) := mul_le_mul hat hat (by linarith) (by linarith)
        _ = k := htt
    have e3 : (1 + Real.log (k : ℝ) / 2) ≤ (1 + Real.log (k : ℝ) / 2) * (1 + Real.log (k : ℝ) / 2) := by
      nlinarith
    have e1 : 0 ≤ (c - (1 + Real.log (k : ℝ) / 2) - 1) * (2 * k - (1 + Real.log (k : ℝ) / 2)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h9 := mul_le_mul_of_nonneg_left hlb hk0.le
  nlinarith

lemma fact_lower (n : ℕ) :
    (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ (2 * n) ≤ ((n.factorial : ℝ)) ^ 2 := by
  have h := Stirling.le_factorial_stirling n
  have h0 : 0 ≤ √(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have h2 := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2] at h2
  refine le_trans ?_ h2
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 ≤ ((n : ℝ) / Real.exp 1) ^ (2 * n) := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hn) hp
  linarith

lemma rowcount (n s : ℕ) (hs : 1 ≤ s) (j : Fin n) :
    s * ((Finset.univ : Finset (Fin n → Fin s)).filter (fun h => h j = ⟨0, hs⟩)).card = s ^ n := by
  classical
  have hE : (Finset.univ : Finset (Fin n → Fin s)).filter (fun h => h j = ⟨0, hs⟩) =
      Fintype.piFinset (fun k : Fin n =>
        if k = j then ({⟨0, hs⟩} : Finset (Fin s)) else Finset.univ) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hj k
      by_cases hk : k = j
      · rw [if_pos hk, mem_singleton, hk]; exact hj
      · rw [if_neg hk]; exact mem_univ _
    · intro H
      have := H j
      rw [if_pos rfl, mem_singleton] at this
      exact this
  have hc : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase j,
      (if k = j then ({⟨0, hs⟩} : Finset (Fin s)) else Finset.univ).card = s := fun k hk => by
    rw [if_neg (ne_of_mem_erase hk), card_univ, Fintype.card_fin]
  rw [hE, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (mem_univ j), if_pos rfl,
    card_singleton, one_mul, Finset.prod_congr rfl hc, prod_const,
    card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, ← pow_succ']
  congr 1
  have := j.pos
  omega

lemma thin_identity (n s : ℕ) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) :
    s ^ n * ∑ g : Fin n → Fin n → Fin s,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card =
      (s ^ n) ^ n * ∑ σ : Equiv.Perm (Fin n),
        s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card := by
  classical
  have hR : ∀ i j : Fin n, s * ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun h => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card = s ^ n * (if (i, j) ∈ P then s else 1) := by
    intro i j
    by_cases h : (i, j) ∈ P
    · simp [h, mul_comm]
    · simp only [h, false_or, if_false, mul_one]
      exact rowcount n s hs j
  have hG : ∀ σ : Equiv.Perm (Fin n), ((Finset.univ : Finset (Fin n → Fin n → Fin s)).filter
      (fun g => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card =
      ∏ i : Fin n, ((Finset.univ : Finset (Fin n → Fin s)).filter
        (fun h => (i, σ i) ∈ P ∨ h (σ i) = ⟨0, hs⟩)).card := by
    intro σ
    rw [← Fintype.card_piFinset]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have h1 : ∑ g : Fin n → Fin n → Fin s,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ((Finset.univ : Finset (Fin n → Fin s)).filter
        (fun h => (i, σ i) ∈ P ∨ h (σ i) = ⟨0, hs⟩)).card := by
    calc _ = ∑ g : Fin n → Fin n → Fin s, ∑ σ : Equiv.Perm (Fin n),
          (if ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩ then 1 else 0) :=
          sum_congr rfl fun g _ => card_filter _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin n → Fin s,
          (if ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩ then 1 else 0) := sum_comm
      _ = _ := sum_congr rfl fun σ _ => by rw [← card_filter]; exact hG σ
  rw [h1, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  calc s ^ n * ∏ i : Fin n, ((Finset.univ : Finset (Fin n → Fin s)).filter
        (fun h => (i, σ i) ∈ P ∨ h (σ i) = ⟨0, hs⟩)).card
      = ∏ i : Fin n, (s * ((Finset.univ : Finset (Fin n → Fin s)).filter
        (fun h => (i, σ i) ∈ P ∨ h (σ i) = ⟨0, hs⟩)).card) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = ∏ i : Fin n, (s ^ n * (if (i, σ i) ∈ P then s else 1)) :=
        prod_congr rfl fun i _ => hR i (σ i)
    _ = (s ^ n) ^ n * ∏ i : Fin n, (if (i, σ i) ∈ P then s else 1) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = _ := by rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma row_identity (n s : ℕ) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (i : Fin n) :
    s * ∑ h : Fin n → Fin s, ((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card =
      s ^ n * ∑ j : Fin n, (if (i, j) ∈ P then s else 1) := by
  classical
  have hR : ∀ j : Fin n, s * ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun h => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card = s ^ n * (if (i, j) ∈ P then s else 1) := by
    intro j
    by_cases h : (i, j) ∈ P
    · simp [h, mul_comm]
    · simp only [h, false_or, if_false, mul_one]
      exact rowcount n s hs j
  calc s * ∑ h : Fin n → Fin s, ((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card
      = s * ∑ h : Fin n → Fin s, ∑ j : Fin n, (if (i, j) ∈ P ∨ h j = ⟨0, hs⟩ then 1 else 0) := by
        congr 1; exact sum_congr rfl fun h _ => card_filter _ _
    _ = s * ∑ j : Fin n, ∑ h : Fin n → Fin s, (if (i, j) ∈ P ∨ h j = ⟨0, hs⟩ then 1 else 0) := by
        rw [sum_comm]
    _ = ∑ j : Fin n, s * ((Finset.univ : Finset (Fin n → Fin s)).filter
          (fun h => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← card_filter]
    _ = ∑ j : Fin n, s ^ n * (if (i, j) ∈ P then s else 1) := sum_congr rfl fun j _ => hR j
    _ = _ := by rw [mul_sum]

lemma zbound (n s : ℕ) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (c : ℝ) (hc : 0 ≤ c)
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (((k : ℝ) + c) / Real.exp 1)) :
    ((∑ σ : Equiv.Perm (Fin n),
        s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card : ℕ) : ℝ) ≤
      ∏ i : Fin n, (((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) + s * c) /
        Real.exp 1 := by
  classical
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hsn : (0 : ℝ) < (s : ℝ) ^ n := pow_pos hs0 n
  have hT := thin_identity n s hs P
  have hTr : (s : ℝ) ^ n * ∑ g : Fin n → Fin n → Fin s,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card : ℝ) =
      ((s : ℝ) ^ n) ^ n * ((∑ σ : Equiv.Perm (Fin n),
        s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card : ℕ) : ℝ) := by
    exact_mod_cast hT
  have hB : ∀ g : Fin n → Fin n → Fin s,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card : ℝ) ≤
      ∏ i : Fin n, ((((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ g i j = ⟨0, hs⟩)).card : ℝ) + c) / Real.exp 1 :=
    fun g => breg_card n (fun i j => (i, j) ∈ P ∨ g i j = ⟨0, hs⟩) c hc hF
  have hrow : ∀ i : Fin n, ∑ h : Fin n → Fin s, ((((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card : ℝ) + c) / Real.exp 1 =
      (s : ℝ) ^ n / s * ((((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) + s * c) /
        Real.exp 1) := by
    intro i
    have hN : (s : ℝ) * ∑ h : Fin n → Fin s, (((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card : ℝ) =
        (s : ℝ) ^ n * ((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) := by
      exact_mod_cast row_identity n s hs P i
    have hcard : ((Finset.univ : Finset (Fin n → Fin s)).card : ℝ) = (s : ℝ) ^ n := by
      simp
    rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
    have hX : ∑ h : Fin n → Fin s, (((Finset.univ : Finset (Fin n)).filter
        (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card : ℝ) =
        (s : ℝ) ^ n * ((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) / s := by
      rw [eq_div_iff hs0.ne', mul_comm]; exact hN
    rw [hX]
    field_simp
  have hsum : ∑ g : Fin n → Fin n → Fin s,
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i, (i, σ i) ∈ P ∨ g i (σ i) = ⟨0, hs⟩)).card : ℝ) ≤
      ((s : ℝ) ^ n / s) ^ n * ∏ i : Fin n,
        (((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) + s * c) / Real.exp 1 := by
    calc _ ≤ ∑ g : Fin n → Fin n → Fin s, ∏ i : Fin n,
          ((((Finset.univ : Finset (Fin n)).filter
            (fun j => (i, j) ∈ P ∨ g i j = ⟨0, hs⟩)).card : ℝ) + c) / Real.exp 1 :=
          sum_le_sum fun g _ => hB g
      _ = ∏ i : Fin n, ∑ h : Fin n → Fin s, ((((Finset.univ : Finset (Fin n)).filter
            (fun j => (i, j) ∈ P ∨ h j = ⟨0, hs⟩)).card : ℝ) + c) / Real.exp 1 := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = ∏ i : Fin n, ((s : ℝ) ^ n / s *
            ((((∑ j : Fin n, (if (i, j) ∈ P then s else 1) : ℕ) : ℝ) + s * c) / Real.exp 1)) :=
          prod_congr rfl fun i _ => hrow i
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have e1 : (s : ℝ) ^ n * ((s : ℝ) ^ n / s) ^ n = ((s : ℝ) ^ n) ^ n := by
    rw [div_pow]; field_simp
  have h3 := mul_le_mul_of_nonneg_left hsum hsn.le
  rw [hTr, ← mul_assoc, e1] at h3
  exact le_of_mul_le_mul_left h3 (pow_pos hsn n)

def Zs (n s : ℕ) (P : Finset (Fin n × Fin n)) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card

lemma tail_bound (n : ℕ) (hn : 1 ≤ n) :
    ((((n : ℝ) + 2 * (2 + Real.log n / 2)) / Real.exp 1)) ^ (2 * n) ≤
      6561 * n * ((n.factorial : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  set c : ℝ := 2 + Real.log n / 2 with hc
  have hc0 : 0 ≤ c := by linarith
  have h1 : ((n : ℝ) + 2 * c) / Real.exp 1 = ((n : ℝ) / Real.exp 1) * (1 + 2 * c / n) := by
    field_simp
    try ring
  have h2 : 1 + 2 * c / n ≤ Real.exp (2 * c / n) := by
    linarith [Real.add_one_le_exp (2 * c / n)]
  have h2' : 0 ≤ 1 + 2 * c / n :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hc0) hn0.le)
  have h3 : (1 + 2 * c / n) ^ (2 * n) ≤ Real.exp (4 * c) := by
    calc (1 + 2 * c / n) ^ (2 * n) ≤ (Real.exp (2 * c / n)) ^ (2 * n) :=
          pow_le_pow_left₀ h2' h2 _
      _ = Real.exp (((2 * n : ℕ) : ℝ) * (2 * c / n)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (4 * c) := by
          congr 1
          push_cast
          field_simp
          try ring
  have h4 : Real.exp (4 * c) = Real.exp 8 * (n : ℝ) ^ 2 := by
    have e : 4 * c = 8 + ((2 : ℕ) : ℝ) * Real.log n := by rw [hc]; push_cast; ring
    rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hn0]
  have h5 : Real.exp 8 ≤ 6561 := by
    have e : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 8
      _ = 6561 := by norm_num
  have hW : (1 + 2 * c / n) ^ (2 * n) ≤ 6561 * (n : ℝ) ^ 2 := by
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
  have hY : 0 ≤ ((n : ℝ) / Real.exp 1) ^ (2 * n) := by positivity
  calc (((n : ℝ) + 2 * c) / Real.exp 1) ^ (2 * n)
      = ((n : ℝ) / Real.exp 1) ^ (2 * n) * (1 + 2 * c / n) ^ (2 * n) := by rw [h1, mul_pow]
    _ ≤ ((n : ℝ) / Real.exp 1) ^ (2 * n) * (6561 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hW hY
    _ = 6561 * n * ((n : ℝ) * ((n : ℝ) / Real.exp 1) ^ (2 * n)) := by ring
    _ ≤ 6561 * n * ((n.factorial : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (fact_lower n) (by positivity)

lemma upper_real (n s : ℕ) (hn : 1 ≤ n) (ZP ZQ : ℕ) (r r' : Fin n → ℕ)
    (hsum : ∀ i, r i + r' i = n * (s + 1))
    (zP : (ZP : ℝ) ≤ ∏ i : Fin n, ((r i : ℝ) + s * (2 + Real.log n / 2)) / Real.exp 1)
    (zQ : (ZQ : ℝ) ≤ ∏ i : Fin n, ((r' i : ℝ) + s * (2 + Real.log n / 2)) / Real.exp 1) :
    4 ^ n * ZP * ZQ ≤ 6561 * n * (n.factorial ^ 2 * (s + 1) ^ (2 * n)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hE := tail_bound n hn
  set c : ℝ := 2 + Real.log n / 2 with hc
  have hc0 : 0 ≤ c := by linarith
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  set T : ℝ := (n : ℝ) * ((s : ℝ) + 1) + 2 * (s * c) with hT
  have hsc : 0 ≤ (s : ℝ) * c := mul_nonneg hs0 hc0
  have hT0 : 0 ≤ T := by
    rw [hT]
    have : 0 ≤ (n : ℝ) * ((s : ℝ) + 1) := by positivity
    linarith
  have hq : ∀ k : ℕ, 0 ≤ ((k : ℝ) + s * c) / Real.exp 1 := fun k =>
    div_nonneg (add_nonneg (Nat.cast_nonneg _) hsc) he.le
  have hfac : ∀ i : Fin n, (((r i : ℝ) + s * c) / Real.exp 1) * (((r' i : ℝ) + s * c) / Real.exp 1) ≤
      (T / (2 * Real.exp 1)) ^ 2 := by
    intro i
    have hsr : (r i : ℝ) + (r' i : ℝ) = (n : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hsum i
    have hTi : ((r i : ℝ) + s * c) + ((r' i : ℝ) + s * c) = T := by rw [hT]; linarith
    rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((r i : ℝ) + s * c) * ((r' i : ℝ) + s * c) * 4 ≤ T ^ 2 := by
      rw [← hTi]
      nlinarith [sq_nonneg (((r i : ℝ) + s * c) - ((r' i : ℝ) + s * c))]
    have he2 : 0 ≤ Real.exp 1 * Real.exp 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsq he2]
  have hprod : (ZP : ℝ) * (ZQ : ℝ) ≤ (T / (2 * Real.exp 1)) ^ (2 * n) := by
    calc (ZP : ℝ) * (ZQ : ℝ)
        ≤ (∏ i : Fin n, ((r i : ℝ) + s * c) / Real.exp 1) *
          (∏ i : Fin n, ((r' i : ℝ) + s * c) / Real.exp 1) :=
          mul_le_mul zP zQ (Nat.cast_nonneg _)
            (prod_nonneg fun i _ => hq (r i))
      _ = ∏ i : Fin n, ((((r i : ℝ) + s * c) / Real.exp 1) * (((r' i : ℝ) + s * c) / Real.exp 1)) :=
          prod_mul_distrib.symm
      _ ≤ ∏ _i : Fin n, (T / (2 * Real.exp 1)) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hq (r i)) (hq (r' i))) (fun i _ => hfac i)
      _ = (T / (2 * Real.exp 1)) ^ (2 * n) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have hTe : T / Real.exp 1 ≤ ((s : ℝ) + 1) * (((n : ℝ) + 2 * c) / Real.exp 1) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ he.le
    rw [hT]
    nlinarith [hc0, hsc]
  have h4 : (4 : ℝ) ^ n * (T / (2 * Real.exp 1)) ^ (2 * n) = (T / Real.exp 1) ^ (2 * n) := by
    have : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [this, ← mul_pow]
    congr 1
    field_simp
    try ring
  have hreal : (4 : ℝ) ^ n * (ZP : ℝ) * (ZQ : ℝ) ≤
      6561 * n * (((n.factorial : ℝ)) ^ 2 * ((s : ℝ) + 1) ^ (2 * n)) := by
    calc (4 : ℝ) ^ n * (ZP : ℝ) * (ZQ : ℝ) = (4 : ℝ) ^ n * ((ZP : ℝ) * (ZQ : ℝ)) := by ring
      _ ≤ (4 : ℝ) ^ n * (T / (2 * Real.exp 1)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (T / Real.exp 1) ^ (2 * n) := h4
      _ ≤ (((s : ℝ) + 1) * (((n : ℝ) + 2 * c) / Real.exp 1)) ^ (2 * n) :=
          pow_le_pow_left₀ (div_nonneg hT0 he.le) hTe _
      _ = ((s : ℝ) + 1) ^ (2 * n) * (((n : ℝ) + 2 * c) / Real.exp 1) ^ (2 * n) := mul_pow _ _ _
      _ ≤ ((s : ℝ) + 1) ^ (2 * n) * (6561 * n * ((n.factorial : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  exact_mod_cast hreal

lemma upper (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) :
    4 ^ n * Zs n s P * Zs n s (Finset.univ \ P) ≤
      6561 * n * (n.factorial ^ 2 * (s + 1) ^ (2 * n)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hF : ∀ k : ℕ, 1 ≤ k → k ≤ n → Real.log (k.factorial : ℝ) ≤
      (k : ℝ) * Real.log (((k : ℝ) + (2 + Real.log n / 2)) / Real.exp 1) := by
    intro k hk hkn
    apply fact_upper k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk0 (by exact_mod_cast hkn)
    linarith
  have hsum : ∀ i : Fin n, (∑ j : Fin n, (if (i, j) ∈ P then s else 1)) +
      (∑ j : Fin n, (if (i, j) ∈ Finset.univ \ P then s else 1)) = n * (s + 1) := by
    intro i
    rw [← sum_add_distrib]
    have : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if (i, j) ∈ P then s else 1) +
        (if (i, j) ∈ Finset.univ \ P then s else 1) = s + 1 := by
      intro j _
      by_cases h : (i, j) ∈ P
      · simp [h]
      · simp [h, add_comm]
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact upper_real n s (by omega) _ _ _ _ hsum
    (zbound n s hs P _ (by linarith) hF) (zbound n s hs (Finset.univ \ P) _ (by linarith) hF)

lemma nd_bound (n : ℕ) : (n + 2).factorial ≤ 3 * numDerangements (n + 2) ∧
    (n + 2 + 1).factorial ≤ 3 * numDerangements (n + 2 + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have f0 : (n + 2 + 1).factorial = (n + 2 + 1) * (n + 2).factorial := Nat.factorial_succ _
    have f1 : (n + 1 + 2 + 1).factorial =
        (n + 2 + 1 + 1) * ((n + 2 + 1) * (n + 2).factorial) := by
      rw [show n + 1 + 2 + 1 = (n + 2 + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    have d : numDerangements (n + 1 + 2 + 1) =
        (n + 2 + 1) * (numDerangements (n + 2) + numDerangements (n + 2 + 1)) :=
      numDerangements_add_two (n + 2)
    rw [f0] at h2
    rw [f1, d]
    nlinarith [Nat.mul_le_mul_left (n + 2 + 1) h1, Nat.mul_le_mul_left (n + 2 + 1) h2]

lemma hits_prod (n s : ℕ) (ρ : Equiv.Perm (Fin n)) (Q : Finset (Fin n × Fin n)) :
    ∏ c ∈ Q, (if c.2 = ρ c.1 then s else 1) =
      s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, ρ i) ∈ Q)).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  symm
  refine card_bij (fun i _ => (i, ρ i)) ?_ ?_ ?_
  · intro i hi; exact mem_filter.2 ⟨(mem_filter.1 hi).2, rfl⟩
  · intro i _ j _ h; exact (Prod.mk.inj h).1
  · rintro ⟨a, b⟩ hc
    obtain ⟨hQ, hb⟩ := mem_filter.1 hc
    have hb' : b = ρ a := hb
    subst hb'
    exact ⟨a, mem_filter.2 ⟨mem_univ _, hQ⟩, rfl⟩

lemma row_prod (n s : ℕ) (a b : Fin n) (hab : a ≠ b) :
    4 * ∏ j : Fin n, ((if j = a then s else 1) + (if j = b then s else 1)) =
      2 ^ n * (s + 1) ^ 2 := by
  have hn : 2 ≤ n := by
    have := Finset.card_le_univ ({a, b} : Finset (Fin n))
    rw [card_pair hab, Fintype.card_fin] at this
    exact this
  let F : Fin n → ℕ := fun j => (if j = a then s else 1) + (if j = b then s else 1)
  show 4 * ∏ j : Fin n, F j = 2 ^ n * (s + 1) ^ 2
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  have hrest : ∀ j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, F j = 2 := by
    intro j hj
    have h1 : j ≠ b := ne_of_mem_erase hj
    have h2 : j ≠ a := ne_of_mem_erase (mem_of_mem_erase hj)
    show (if j = a then s else 1) + (if j = b then s else 1) = 2
    rw [if_neg h2, if_neg h1]
  have e1 : ∏ j : Fin n, F j =
      F a * (F b * ∏ j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, F j) := by
    rw [mul_prod_erase _ F hb, mul_prod_erase _ F (mem_univ a)]
  have e2 : ∏ j ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, F j = 2 ^ (n - 1 - 1) := by
    rw [prod_congr rfl hrest, prod_const, card_erase_of_mem hb, card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
  have ea : F a = s + 1 := by
    show (if a = a then s else 1) + (if a = b then s else 1) = s + 1
    rw [if_pos rfl, if_neg hab]
  have eb : F b = 1 + s := by
    show (if b = a then s else 1) + (if b = b then s else 1) = 1 + s
    rw [if_neg hab.symm, if_pos rfl]
  rw [e1, e2, ea, eb]
  have e3 : (2 : ℕ) ^ n = 2 ^ (n - 1 - 1) * 4 := by
    have : n = (n - 1 - 1) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]
    norm_num
  rw [e3]
  ring

lemma pair_sum (n s : ℕ) (σ τ : Equiv.Perm (Fin n)) (hne : ∀ i, σ i ≠ τ i) :
    4 ^ n * ∑ P : Finset (Fin n × Fin n),
      s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
      s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, τ i) ∈ Finset.univ \ P)).card =
    2 ^ (n * n) * (s + 1) ^ (2 * n) := by
  have h1 := Finset.prod_add (fun c : Fin n × Fin n => if c.2 = σ c.1 then s else 1)
    (fun c : Fin n × Fin n => if c.2 = τ c.1 then s else 1) Finset.univ
  rw [Finset.powerset_univ] at h1
  have h2 : ∑ P : Finset (Fin n × Fin n),
      s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
      s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, τ i) ∈ Finset.univ \ P)).card =
      ∏ c : Fin n × Fin n, ((if c.2 = σ c.1 then s else 1) + (if c.2 = τ c.1 then s else 1)) := by
    rw [h1]
    exact sum_congr rfl fun P _ => by rw [hits_prod, hits_prod]
  have h3 : ∀ i : Fin n, 4 * ∏ j : Fin n,
      ((if j = σ i then s else 1) + (if j = τ i then s else 1)) = 2 ^ n * (s + 1) ^ 2 :=
    fun i => row_prod n s (σ i) (τ i) (hne i)
  have h4 : ∏ c : Fin n × Fin n,
      ((if c.2 = σ c.1 then s else 1) + (if c.2 = τ c.1 then s else 1)) =
      ∏ i : Fin n, ∏ j : Fin n, ((if j = σ i then s else 1) + (if j = τ i then s else 1)) := by
    rw [← Finset.univ_product_univ, Finset.prod_product]
  rw [h2, h4]
  calc 4 ^ n * ∏ i : Fin n, ∏ j : Fin n,
        ((if j = σ i then s else 1) + (if j = τ i then s else 1))
      = ∏ i : Fin n, (4 * ∏ j : Fin n,
          ((if j = σ i then s else 1) + (if j = τ i then s else 1))) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ = ∏ _i : Fin n, 2 ^ n * (s + 1) ^ 2 := prod_congr rfl fun i _ => h3 i
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul]

lemma count_pairs (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i, σ i ≠ τ i)).card =
      numDerangements n := by
  have h := card_derangements_eq_numDerangements (Fin n)
  rw [Fintype.card_fin] at h
  have h2 : Fintype.card (derangements (Fin n)) =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun ρ => ∀ i, ρ i ≠ i)).card :=
    Fintype.card_of_subtype _ (fun ρ => by simp [derangements])
  rw [← h, h2]
  refine card_bij (fun τ _ => σ⁻¹ * τ) ?_ ?_ ?_
  · intro τ hτ
    refine mem_filter.2 ⟨mem_univ _, fun i h => ?_⟩
    have h' : σ.symm (τ i) = i := h
    have h3 : τ i = σ i := (Equiv.symm_apply_eq σ).1 h'
    exact (mem_filter.1 hτ).2 i h3.symm
  · intro a _ b _ h; exact mul_left_cancel h
  · intro ρ hρ
    refine ⟨σ * ρ, mem_filter.2 ⟨mem_univ _, fun i h => ?_⟩, inv_mul_cancel_left σ ρ⟩
    have h3 : σ i = σ (ρ i) := h
    exact (mem_filter.1 hρ).2 i (σ.injective h3).symm

lemma avg (n s : ℕ) (hn : 2 ≤ n) :
    ∃ P : Finset (Fin n × Fin n),
      n.factorial ^ 2 * (s + 1) ^ (2 * n) ≤
        3 * 4 ^ n * Zs n s P * Zs n s (Finset.univ \ P) := by
  by_contra hcon
  push_neg at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty (α := Finset (Fin n × Fin n))) (fun P _ => hcon P)
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hlt
  have hsumeq : ∑ P : Finset (Fin n × Fin n), Zs n s P * Zs n s (Finset.univ \ P) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∑ P : Finset (Fin n × Fin n),
        s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
        s ^ ((Finset.univ : Finset (Fin n)).filter
          (fun i => (i, τ i) ∈ Finset.univ \ P)).card := by
    simp only [Zs, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_comm
  have hD := (nd_bound (n - 2)).1
  rw [show n - 2 + 2 = n by omega] at hD
  have hper : ∀ σ : Equiv.Perm (Fin n),
      numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n)) ≤
      4 ^ n * ∑ τ : Equiv.Perm (Fin n), ∑ P : Finset (Fin n × Fin n),
        s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
        s ^ ((Finset.univ : Finset (Fin n)).filter
          (fun i => (i, τ i) ∈ Finset.univ \ P)).card := by
    intro σ
    calc numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n))
        = ∑ _τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i, σ i ≠ τ i),
            2 ^ (n * n) * (s + 1) ^ (2 * n) := by
          rw [sum_const, count_pairs, smul_eq_mul]
      _ = ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i, σ i ≠ τ i),
            4 ^ n * ∑ P : Finset (Fin n × Fin n),
              s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
              s ^ ((Finset.univ : Finset (Fin n)).filter
                (fun i => (i, τ i) ∈ Finset.univ \ P)).card :=
          sum_congr rfl fun τ hτ => (pair_sum n s σ τ (mem_filter.1 hτ).2).symm
      _ ≤ ∑ τ : Equiv.Perm (Fin n),
            4 ^ n * ∑ P : Finset (Fin n × Fin n),
              s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ P)).card *
              s ^ ((Finset.univ : Finset (Fin n)).filter
                (fun i => (i, τ i) ∈ Finset.univ \ P)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [mul_sum]
  have hlow : n.factorial * (numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n))) ≤
      4 ^ n * ∑ P : Finset (Fin n × Fin n), Zs n s P * Zs n s (Finset.univ \ P) := by
    rw [hsumeq, mul_sum]
    calc n.factorial * (numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n)))
        = ∑ _σ : Equiv.Perm (Fin n), numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n)) := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun σ _ => hper σ
  have h3 : ∑ P : Finset (Fin n × Fin n), 3 * 4 ^ n * Zs n s P * Zs n s (Finset.univ \ P) =
      3 * (4 ^ n * ∑ P : Finset (Fin n × Fin n), Zs n s P * Zs n s (Finset.univ \ P)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun P _ => by ring
  rw [h3] at hlt
  have h5 : n.factorial * (n.factorial * (2 ^ (n * n) * (s + 1) ^ (2 * n))) ≤
      n.factorial * (3 * numDerangements n * (2 ^ (n * n) * (s + 1) ^ (2 * n))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
  nlinarith [h5, hlow, hlt]

lemma cb (m : ℕ) : 2 * (m + 2) * (Nat.centralBinom (m + 1)) ^ 2 ≤ 16 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ (m + 1)
    have hpoly : (m + 3) * (2 * (m + 1) + 1) ^ 2 ≤ 4 * (m + 2) ^ 3 := by
      nlinarith [Nat.zero_le m]
    have h1 : (m + 2) ^ 2 * (2 * (m + 1 + 2) * (Nat.centralBinom (m + 1 + 1)) ^ 2) =
        2 * (m + 3) * ((m + 1 + 1) * Nat.centralBinom (m + 1 + 1)) ^ 2 := by ring
    have h2 : (m + 2) ^ 2 * (2 * (m + 1 + 2) * (Nat.centralBinom (m + 1 + 1)) ^ 2) ≤
        (m + 2) ^ 2 * 16 ^ (m + 1 + 1) := by
      rw [h1, hrec]
      calc 2 * (m + 3) * (2 * (2 * (m + 1) + 1) * Nat.centralBinom (m + 1)) ^ 2
          = 8 * ((m + 3) * (2 * (m + 1) + 1) ^ 2) * (Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ ≤ 8 * (4 * (m + 2) ^ 3) * (Nat.centralBinom (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = 16 * (m + 2) ^ 2 * (2 * (m + 2) * (Nat.centralBinom (m + 1)) ^ 2) := by ring
        _ ≤ 16 * (m + 2) ^ 2 * 16 ^ (m + 1) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

lemma pw (s : ℕ) : ∀ k : ℕ, k ≤ s → (s + 1) ^ k * (s - k) ≤ s ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, s = d + k + 1 := ⟨s - k - 1, by omega⟩
    have e1 : d + k + 1 - (k + 1) = d := by omega
    have e2 : d + k + 1 - k = d + 1 := by omega
    rw [e1]
    rw [e2] at ih'
    calc (d + k + 1 + 1) ^ (k + 1) * d = (d + k + 1 + 1) ^ k * ((d + k + 1 + 1) * d) := by ring
      _ ≤ (d + k + 1 + 1) ^ k * ((d + k + 1) * (d + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = (d + k + 1) * ((d + k + 1 + 1) ^ k * (d + 1)) := by ring
      _ ≤ (d + k + 1) * (d + k + 1) ^ (k + 1) := Nat.mul_le_mul_left _ ih'
      _ = _ := by ring

lemma block_lower (n s : ℕ) (Q : Finset (Fin n × Fin n)) (T : Finset (Equiv.Perm (Fin n)))
    (hT : ∀ σ ∈ T, ∀ i, (i, σ i) ∈ Q) : T.card * s ^ n ≤ Zs n s Q := by
  unfold Zs
  calc T.card * s ^ n
      = ∑ σ ∈ T, s ^ ((Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ Q)).card := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun σ hσ => ?_
        rw [filter_true_of_mem (fun i _ => hT σ hσ i), card_univ, Fintype.card_fin]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ T)

lemma block_perms (n m : ℕ) (hnm : n = 2 * m) (ρ : Equiv.Perm (Fin n)) :
    ∃ T : Finset (Equiv.Perm (Fin n)), T.card = m.factorial * m.factorial ∧
      ∀ σ ∈ T, ∃ π : Equiv.Perm (Fin n), σ = ρ * π ∧
        ∀ i : Fin n, ((π i).val < m ↔ i.val < m) := by
  have hc1 : Fintype.card {i : Fin n // i.val < m} = m := by
    rw [Fintype.card_subtype]
    have : ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.val < m)).card =
        (Finset.range m).card := by
      refine card_bij (fun i _ => i.val) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
        (fun i _ j _ h => Fin.ext h)
        (fun a ha => ⟨⟨a, by have := mem_range.1 ha; omega⟩,
          mem_filter.2 ⟨mem_univ _, mem_range.1 ha⟩, rfl⟩)
    rw [this, card_range]
  have hc2 : Fintype.card {i : Fin n // ¬ i.val < m} = m := by
    rw [Fintype.card_subtype_compl, hc1, Fintype.card_fin]; omega
  refine ⟨Finset.univ.image (fun x : Equiv.Perm {i : Fin n // i.val < m} ×
      Equiv.Perm {i : Fin n // ¬ i.val < m} =>
      ρ * Equiv.Perm.subtypeCongrHom (fun i : Fin n => i.val < m) x), ?_, ?_⟩
  · rw [card_image_of_injective _ (fun a b h =>
      Equiv.Perm.subtypeCongrHom_injective _ (mul_left_cancel h)), card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, hc1, hc2]
  · intro σ hσ
    obtain ⟨⟨π1, π2⟩, _, rfl⟩ := mem_image.1 hσ
    refine ⟨_, rfl, fun i => ?_⟩
    show ((Equiv.Perm.subtypeCongr π1 π2) i).val < m ↔ i.val < m
    by_cases hi : i.val < m
    · rw [Equiv.Perm.subtypeCongr.left_apply π1 π2 hi]
      exact ⟨fun _ => hi, fun _ => (π1 ⟨i, hi⟩).2⟩
    · rw [Equiv.Perm.subtypeCongr.right_apply π1 π2 hi]
      exact ⟨fun h => absurd h (π2 ⟨i, hi⟩).2, fun h => absurd h hi⟩

lemma block_arith (n m s Z1 Z2 : ℕ) (hm : n = 2 * m) (hm1 : 1 ≤ m) (h4 : 4 * n ≤ s)
    (hZ1 : m.factorial * m.factorial * s ^ n ≤ Z1)
    (hZ2 : m.factorial * m.factorial * s ^ n ≤ Z2) :
    (n / 2 + 1) * (n.factorial ^ 2 * (s + 1) ^ (2 * n)) ≤ 2 * 4 ^ n * Z1 * Z2 := by
  have hdiv : n / 2 = m := by omega
  have hA : n.factorial = Nat.centralBinom m * (m.factorial * m.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    rw [hm, Nat.centralBinom, ← h]
    ring
  have hB := cb (m - 1)
  rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hB
  have hC : (s + 1) ^ (2 * n) ≤ 2 * s ^ (2 * n) := by
    have h := pw s (2 * n) (by omega)
    have hs0 : 0 < s := by omega
    have h2 : s ≤ 2 * (s - 2 * n) := by omega
    have h3 : (s + 1) ^ (2 * n) * s ≤ (2 * s ^ (2 * n)) * s :=
      calc (s + 1) ^ (2 * n) * s ≤ (s + 1) ^ (2 * n) * (2 * (s - 2 * n)) :=
            Nat.mul_le_mul_left _ h2
        _ = 2 * ((s + 1) ^ (2 * n) * (s - 2 * n)) := by ring
        _ ≤ 2 * s ^ (2 * n + 1) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h3 hs0
  have h16 : (4 : ℕ) ^ n = 16 ^ m := by
    rw [hm, pow_mul]; norm_num
  rw [hdiv, hA]
  calc (m + 1) * ((Nat.centralBinom m * (m.factorial * m.factorial)) ^ 2 * (s + 1) ^ (2 * n))
      ≤ (m + 1) * ((Nat.centralBinom m * (m.factorial * m.factorial)) ^ 2 * (2 * s ^ (2 * n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC)
    _ = (2 * (m + 1) * (Nat.centralBinom m) ^ 2) *
          ((m.factorial * m.factorial) ^ 2 * s ^ (2 * n)) := by ring
    _ ≤ 16 ^ m * ((m.factorial * m.factorial) ^ 2 * s ^ (2 * n)) := Nat.mul_le_mul_right _ hB
    _ = 4 ^ n * ((m.factorial * m.factorial * s ^ n) * (m.factorial * m.factorial * s ^ n)) := by
        rw [h16]; ring
    _ ≤ 4 ^ n * (Z1 * Z2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hZ1 hZ2)
    _ ≤ 2 * 4 ^ n * Z1 * Z2 := by nlinarith [Nat.zero_le (4 ^ n * (Z1 * Z2))]

lemma lower_blocks (n s : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (h4 : 4 * n ≤ s) :
    ∃ P : Finset (Fin n × Fin n),
      (n / 2 + 1) * (n.factorial ^ 2 * (s + 1) ^ (2 * n)) ≤
        2 * 4 ^ n * Zs n s P * Zs n s (Finset.univ \ P) := by
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨Finset.univ.filter (fun e : Fin n × Fin n => (e.1.val < m ↔ e.2.val < m)), ?_⟩
  obtain ⟨T1, hT1c, hT1⟩ := block_perms n m hm 1
  obtain ⟨T2, hT2c, hT2⟩ := block_perms n m hm Fin.revPerm
  have hZ1 : (m.factorial * m.factorial) * s ^ n ≤ Zs n s
      (Finset.univ.filter (fun e : Fin n × Fin n => (e.1.val < m ↔ e.2.val < m))) := by
    rw [← hT1c]
    refine block_lower n s _ T1 (fun σ hσ i => ?_)
    obtain ⟨π, rfl, hπ⟩ := hT1 σ hσ
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [one_mul]
    exact (hπ i).symm
  have hZ2 : (m.factorial * m.factorial) * s ^ n ≤ Zs n s (Finset.univ \
      Finset.univ.filter (fun e : Fin n × Fin n => (e.1.val < m ↔ e.2.val < m))) := by
    rw [← hT2c]
    refine block_lower n s _ T2 (fun σ hσ i => ?_)
    obtain ⟨π, rfl, hπ⟩ := hT2 σ hσ
    refine mem_sdiff.2 ⟨mem_univ _, fun hmem => ?_⟩
    have h : i.val < m ↔ (((Fin.revPerm : Equiv.Perm (Fin n)) * π) i).val < m :=
      (mem_filter.1 hmem).2
    have hv : (((Fin.revPerm : Equiv.Perm (Fin n)) * π) i).val = n - 1 - (π i).val := by
      show (Fin.rev (π i)).val = _
      rw [Fin.val_rev]; omega
    have hπi := hπ i
    have hlt := (π i).isLt
    rw [hv] at h
    omega
  exact block_arith n m s _ _ hm hm1 h4 hZ1 hZ2

end PEqualNP.Outside.L_pcx_494

theorem PEqualNP.Outside.L_pcx_494 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n s : Nat, 2 ≤ n → 1 ≤ s →
  let V := Fin n
  let Z := fun (P : Finset (V × V)) =>
    (Finset.univ : Finset (Equiv.Perm V)).sum (fun σ =>
      s ^ (Finset.univ.filter (fun i : V => (i, σ i) ∈ P)).card)
  let base := n.factorial ^ 2 * (s+1)^(2*n)
  (∀ P : Finset (V × V),
    4^n * Z P * Z (Finset.univ \ P) ≤ 6561*n * base) ∧
  (∃ P : Finset (V × V),
    base ≤ 3 * 4^n * Z P * Z (Finset.univ \ P)) ∧
  (n % 2 = 0 → 4*n ≤ s → ∃ P : Finset (V × V),
    (n/2+1)*base ≤ 2 * 4^n * Z P * Z (Finset.univ \ P)) := by
  intro n s hn hs
  dsimp only
  refine ⟨fun P => ?_, ?_, fun he h4 => ?_⟩
  · have h := PEqualNP.Outside.L_pcx_494.upper n s hn hs P
    unfold PEqualNP.Outside.L_pcx_494.Zs at h
    convert h
  · obtain ⟨P, h⟩ := PEqualNP.Outside.L_pcx_494.avg n s hn
    unfold PEqualNP.Outside.L_pcx_494.Zs at h
    refine ⟨P, ?_⟩
    convert h
  · obtain ⟨P, h⟩ := PEqualNP.Outside.L_pcx_494.lower_blocks n s hn he h4
    unfold PEqualNP.Outside.L_pcx_494.Zs at h
    refine ⟨P, ?_⟩
    convert h
