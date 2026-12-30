import ProximityPrize.SubmissionBinaryLower.NarrowShift62
import ProximityPrize.SubmissionBinaryLower.Narrow62Eight

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace ProximityPrize.SubmissionBinaryLower.ucG.g32
open Polynomial ucw uoI ujy umz
open scoped BigOperators Classical
noncomputable section

variable {F : Type} [Field F] [CharP F 2]

private theorem udn128_add {a b : F[X]} (u : udn128 a) (v : udn128 b) : udn128 (a + b) := by
  obtain ⟨x, rfl⟩ := u; obtain ⟨y, rfl⟩ := v
  exact ⟨x + y, by rw [show (128 : ℕ) = 2 ^ 7 by decide, add_pow_char_pow _ _ 2]⟩

private theorem udn128_mul {a b : F[X]} (u : udn128 a) (v : udn128 b) : udn128 (a * b) := by
  obtain ⟨x, rfl⟩ := u; obtain ⟨y, rfl⟩ := v
  exact ⟨x * y, by rw [mul_pow]⟩

private theorem udn128_C [IsAlgClosed F] (α : F) : udn128 (C α) := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 128) (by decide)
  exact ⟨C β, by rw [<- map_pow, hβ]⟩

private theorem natDegree_C_eq (a : F) : (C a : F[X]).natDegree = 0 := natDegree_C a

private theorem nd_add_zero {a b : F[X]} (ha : a.natDegree = 0) (hb : b.natDegree = 0) :
    (a + b).natDegree = 0 :=
  Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by omega))

private theorem nd_mul_zero {a b : F[X]} (ha : a.natDegree = 0) (hb : b.natDegree = 0) :
    (a * b).natDegree = 0 :=
  Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))

private theorem pow2_ne_mul2 {k : ℕ} (hk : 0 < k) (h : ∀ j : ℕ, k ≠ 2 ^ j) :
    ∀ j : ℕ, 2 * k ≠ 2 ^ j := by
  intro j eq
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ'] at eq
    exact h j (by omega)

private theorem linear_coeff_nonpow2 (η : BF64 →+* F) (xs : List BF64) (n : ℕ)
    (hn : ∀ j : ℕ, n ≠ 2 ^ j) : (linear η xs).coeff n = 0 := by
  induction xs generalizing n with
  | nil => simp [linear, ucw.leval]
  | cons u xs ih =>
    rw [uAA7, coeff_add, coeff_C_mul, coeff_X]
    have h1 : n ≠ 1 := by simpa using hn 0
    rw [ite_eq_right (Ne.symm h1), mul_zero, zero_add]
    rw [coeff_expand (by decide : 0 < (2 : ℕ))]
    split_ifs with h2
    · obtain ⟨m, rfl⟩ := h2
      have hmn : ∀ j : ℕ, m ≠ 2 ^ j := by
        intro j eq; apply hn (j + 1); rw [pow_succ', eq]
      simpa using ih m hmn
    · rfl

private theorem sparse_of_sq_add_linear {P Q : F[X]} (c : F)
    (hP : ∀ n : ℕ, (∀ j : ℕ, n ≠ 2 ^ j) -> P.coeff n = 0)
    (hdeg : (P + Q ^ 2 + C c * Q).natDegree <= 0) :
    ∀ n : ℕ, n ≠ 0 -> (∀ j : ℕ, n ≠ 2 ^ j) -> Q.coeff n = 0 := by
  by_contra h
  push Not at h
  let S := (Finset.range (Q.natDegree + 1)).filter
    (fun n => n ≠ 0 ∧ (∀ j : ℕ, n ≠ 2 ^ j) ∧ Q.coeff n ≠ 0)
  have hne : S.Nonempty := by
    obtain ⟨n, hn0, hnp, hqc⟩ := h
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn0, hnp, hqc⟩⟩
    exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero hqc)
  let k := S.max' hne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  obtain ⟨_, hk0, hknp, hk_nz⟩ := hk_mem
  have h2k_np : ∀ j : ℕ, 2 * k ≠ 2 ^ j := pow2_ne_mul2 (by omega) hknp
  have h2k_q : Q.coeff (2 * k) = 0 := by
    by_contra hnz
    have hmem : 2 * k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hnz)), by omega, h2k_np, hnz⟩
    have hle := Finset.le_max' S (2 * k) hmem
    omega
  have hzero : (P + Q ^ 2 + C c * Q).coeff (2 * k) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add, coeff_add, hP (2 * k) h2k_np, zero_add, uAry, if_pos (dvd_mul_right 2 k),
    Nat.mul_div_cancel_left k (by decide : 0 < 2), coeff_C_mul, h2k_q, mul_zero, add_zero] at hzero
  exact hk_nz (eq_zero_of_pow_eq_zero hzero)

private theorem coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι -> F[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  change (lcoeff F n) (∑ i ∈ s, f i) = _
  rw [map_sum]
  rfl

private theorem eq_const_add_sparse {Q : F[X]} (d : ℕ) (hQ : Q.natDegree < 2 ^ d)
    (hsp : ∀ n : ℕ, n ≠ 0 -> (∀ j : ℕ, n ≠ 2 ^ j) -> Q.coeff n = 0) :
    Q = C (Q.coeff 0) + ∑ i : Fin d, C (Q.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val) := by
  ext n
  rw [coeff_add, coeff_C, coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos rfl]
    have hs0 : (∑ i : Fin d, Q.coeff (2 ^ i.val) * if (0 : ℕ) = 2 ^ i.val then (1 : F) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : (0 : ℕ) ≠ 2 ^ i.val := ne_of_lt (by positivity)
      rw [if_neg this, mul_zero]
    rw [hs0, add_zero]
  · rw [if_neg hn0, zero_add]
    by_cases hp : ∃ j : ℕ, n = 2 ^ j
    · obtain ⟨j, rfl⟩ := hp
      by_cases hjd : j < d
      · rw [Finset.sum_eq_single ⟨j, hjd⟩]
        · simp
        · intro i _ hne
          have hv : (2 : ℕ) ^ j ≠ 2 ^ i.val := by
            intro eq
            have : j = i.val := Nat.pow_right_injective (by decide : 1 < 2) eq
            exact hne (Fin.ext this.symm)
          rw [if_neg hv, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hle : 2 ^ d <= 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        symm; apply Finset.sum_eq_zero
        intro i _
        have : (2 : ℕ) ^ j ≠ 2 ^ i.val := ne_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))
        rw [if_neg this, mul_zero]
    · push Not at hp
      rw [hsp n hn0 hp]
      symm; apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (hp i.val), mul_zero]

theorem addPoly_sparse (d : ℕ) (cs : Fin d -> F) :
    AddPoly (∑ i : Fin d, C (cs i) * Polynomial.X ^ (2 ^ i.val)) := by
  intro R _ _ σ x y
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_pow_char_pow _ _ 2, mul_add]

theorem natDegree_sparse_lt (d : ℕ) (cs : Fin d -> F) :
    (∑ i : Fin d, C (cs i) * Polynomial.X ^ (2 ^ i.val)).natDegree < 2 ^ d := by
  cases d with
  | zero => simp
  | succ d =>
    have hle : (∑ i : Fin (d + 1), C (cs i) * Polynomial.X ^ (2 ^ i.val)).natDegree <= 2 ^ d := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans
        (by rw [natDegree_X_pow]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hlt : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

theorem addPoly_add_loc {a b : F[X]} (ha : AddPoly a) (hb : AddPoly b) : AddPoly (a + b) := by
  intro R _ _ σ x y
  rw [eval₂_add, eval₂_add, eval₂_add, ha R σ x y, hb R σ x y]; ring

theorem addPoly_scale_loc (a : F) {b : F[X]} (hb : AddPoly b) : AddPoly (C a * b) := by
  intro R _ _ σ x y
  rw [eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_C, hb R σ x y, mul_add]

theorem split64_reduce [IsAlgClosed F] (η : BF64 →+* F) (A : Source F) (pL : F[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset F) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (hp64 : pL.natDegree = A.e.natDegree + 64) (hU64 : A.U.natDegree = 128 * A.e.natDegree + 8192)
    (α : F) (p1 : F[X]) (hp : pL = C α * linear η low5 * A.e + p1)
    (hp1_lo : p1.natDegree <= A.e.natDegree + 32) :
    64 * R.card <= 262144 + 17 * A.U.natDegree ∨
    ∃ (u v : F) (ps : Fin 5 -> F) (B : F[X]),
      u ≠ 0 ∧ B.natDegree <= A.e.natDegree ∧
      let P := ∑ i : Fin 5, C (ps i) * Polynomial.X ^ (2 ^ i.val)
      let Q := C u * linear η low5 + C v * linear η coT32 + P
      AddPoly Q ∧ Q.natDegree = 64 ∧ pL = Q * A.e + B ∧
      ((linear η coV32 + P).natDegree <= 0 ∨
        ∃ (μ lam : F),
          (linear η coW32 + C (v ^ 2) * linear η coN32 + C μ * linear η coT32 +
            C lam * linear η coV32 + P ^ 2 + C (η coh32 + lam) * P).natDegree <= 0) := by
  have hepos : 0 < A.e.natDegree := by omega
  have hα : α ≠ 0 := by
    intro hz; rw [hz, map_zero, zero_mul, zero_mul, zero_add] at hp
    rw [hp] at hp64; omega
  obtain ⟨T, V₀, W₀, N, a, b, j, k, m, n, c0, d, g, h, u0, t, dt, dv0, dw0, dn, Hq⟩ := uASq_128 η
  obtain ⟨an, bn, Dn, da, db, dd, dg, dh, pa, pb, pj, pk, pm, pn, pc0, pd, pg, ph, pu, pt, Hq⟩ := Hq
  obtain ⟨ll, tt, rr, ss, hTdef, hV0def, hW0def, hNdef, _, _, hjdef, _, hmdef, hndef, _, _, _, hhdef, _, _⟩ := Hq
  let L := linear η low5
  have dl : L.natDegree = 64 := hdl
  have tn : T ≠ 0 := by intro z; rw [z, natDegree_zero] at dt; omega
  let β : F := if p1.natDegree = A.e.natDegree + 32
    then p1.leadingCoeff / (T.leadingCoeff * A.e.leadingCoeff) else 0
  let p2 : F[X] := p1 - C β * T * A.e
  have hp1_eq : p1 = C β * T * A.e + p2 := by unfold p2; ring
  have hp2_lt : p2.natDegree < A.e.natDegree + 32 := by
    by_cases h32 : p1.natDegree = A.e.natDegree + 32
    · have dmul : (C β * T * A.e).natDegree <= A.e.natDegree + 32 :=
        natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
      have dle : p2.natDegree <= A.e.natDegree + 32 :=
        (natDegree_sub_le _ _).trans (max_le (by omega) dmul)
      apply lt_of_le_of_ne dle
      intro heq
      have hβdef : β = p1.leadingCoeff / (T.leadingCoeff * A.e.leadingCoeff) := if_pos h32
      have hc0 : p2.coeff (A.e.natDegree + 32) = 0 := by
        have hte : (T * A.e).natDegree = A.e.natDegree + 32 := by rw [natDegree_mul tn raw.en, dt]; omega
        unfold p2
        rw [coeff_sub, mul_assoc, coeff_C_mul, <- h32, coeff_natDegree, h32, <- hte, coeff_natDegree,
          leadingCoeff_mul, hβdef,
          div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr tn) (leadingCoeff_ne_zero.mpr raw.en)), sub_self]
      rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
      rw [hc0, natDegree_zero] at heq; omega
    · have hβ0 : β = 0 := if_neg h32
      have hp2e : p2 = p1 := by unfold p2; rw [hβ0, map_zero, zero_mul, zero_mul, sub_zero]
      rw [hp2e]; omega
  have hpL_eq : pL = (C α * L + C β * T) * A.e + p2 := by rw [hp, hp1_eq]; ring
  have mk_sparse : ∀ (Q0 r : F[X]), r.natDegree < A.e.natDegree -> Q0.natDegree < 32 ->
      p2 = Q0 * A.e + r ->
      (∀ n0 : ℕ, n0 ≠ 0 -> (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> Q0.coeff n0 = 0) ->
      let ps : Fin 5 -> F := fun i => Q0.coeff (2 ^ i.val)
      let P := ∑ i : Fin 5, C (ps i) * Polynomial.X ^ (2 ^ i.val)
      let Q := C α * linear η low5 + C β * linear η coT32 + P
      let B := C (Q0.coeff 0) * A.e + r
      Q0 = C (Q0.coeff 0) + P ∧ B.natDegree <= A.e.natDegree ∧
      AddPoly Q ∧ Q.natDegree = 64 ∧ pL = Q * A.e + B := by
    intro Q0 r hrl hQd hp2Q hsp
    have hQ0eq : Q0 = C (Q0.coeff 0) + ∑ i : Fin 5, C (Q0.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val) :=
      eq_const_add_sparse 5 (by omega : Q0.natDegree < 2 ^ 5) hsp
    let ps : Fin 5 -> F := fun i => Q0.coeff (2 ^ i.val)
    let P := ∑ i : Fin 5, C (ps i) * Polynomial.X ^ (2 ^ i.val)
    let Q := C α * linear η low5 + C β * linear η coT32 + P
    let B := C (Q0.coeff 0) * A.e + r
    have hPd : P.natDegree < 32 := natDegree_sparse_lt 5 ps
    have hQad : AddPoly Q :=
      addPoly_add_loc (addPoly_add_loc (addPoly_scale_loc α (add_linear η low5))
        (addPoly_scale_loc β (add_linear η coT32))) (addPoly_sparse 5 ps)
    have hQdeg : Q.natDegree = 64 := by
      have dL : (C α * linear η low5).natDegree = 64 := by rw [natDegree_C_mul hα, hdl]
      have dT : (C β * linear η coT32).natDegree <= 32 := (natDegree_C_mul_le _ _).trans (hTdef ▸ dt).le
      have dTP : (C β * linear η coT32 + P).natDegree <= 32 := (natDegree_add_le _ _).trans (max_le dT (by omega))
      have heqQ : Q = C α * linear η low5 + (C β * linear η coT32 + P) := by unfold Q; ring
      rw [heqQ, natDegree_add_eq_left_of_natDegree_lt (by omega), dL]
    refine ⟨hQ0eq, (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) hrl.le),
      hQad, hQdeg, ?_⟩
    dsimp only [Q, B, P, ps]
    rw [hpL_eq, hp2Q, hTdef]
    linear_combination hQ0eq * A.e
  let a' := a + C α
  let b' := b + C β
  let d' := d + (C α) ^ 2 * j + (C β) ^ 2 * n
  let g' := g + (C α) ^ 2 + (C β) ^ 2 * m
  let u' := u0 + (C α) ^ 2 * k + (C β) ^ 2 * t
  let V := A.e * V₀ + p2
  let W := A.e ^ 2 * (W₀ + (C β) ^ 2 * N) + p2 ^ 2 - h * p2 * A.e
  have hT_sp : ∀ n0 : ℕ, (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> T.coeff n0 = 0 := by rw [hTdef]; exact linear_coeff_nonpow2 η coT32
  have hV0_sp : ∀ n0 : ℕ, (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> V₀.coeff n0 = 0 := by rw [hV0def]; exact linear_coeff_nonpow2 η coV32
  have hW0_sp : ∀ n0 : ℕ, (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> W₀.coeff n0 = 0 := by rw [hW0def]; exact linear_coeff_nonpow2 η coW32
  have hN_sp : ∀ n0 : ℕ, (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> N.coeff n0 = 0 := by rw [hNdef]; exact linear_coeff_nonpow2 η coN32
  by_cases hVlo : V.natDegree <= A.e.natDegree
  · right
    obtain ⟨Q0, r, hrl, heq⟩ := uASy A.e p2 hepos
    have hQd : Q0.natDegree <= 31 := uBCZ Q0 r A.e p2 31 raw.en (by omega) hrl.le heq
    have hVeq : V = A.e * (V₀ + Q0) + r := by unfold V; linear_combination -heq
    have hVQ : (V₀ + Q0).natDegree <= 0 := by
      by_contra hgt; push Not at hgt
      have hnz : V₀ + Q0 ≠ 0 := by intro z; rw [z, natDegree_zero] at hgt; omega
      have dm : (A.e * (V₀ + Q0)).natDegree = A.e.natDegree + (V₀ + Q0).natDegree := natDegree_mul raw.en hnz
      have dv' : V.natDegree = A.e.natDegree + (V₀ + Q0).natDegree := by
        rw [hVeq, natDegree_add_eq_left_of_natDegree_lt (by omega), dm]
      omega
    have hsp : ∀ n0 : ℕ, n0 ≠ 0 -> (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> Q0.coeff n0 = 0 := by
      intro n0 hn0 hnp
      have hz : (V₀ + Q0).coeff n0 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_add, hV0_sp n0 hnp, zero_add] at hz; exact hz
    obtain ⟨hQ0eq, hBd, hQad, hQdeg, hpLeq⟩ := mk_sparse Q0 r hrl (by omega) (by linear_combination -heq) hsp
    refine ⟨α, β, fun i => Q0.coeff (2 ^ i.val), C (Q0.coeff 0) * A.e + r,
      hα, hBd, hQad, hQdeg, hpLeq, Or.inl ?_⟩
    have hsub : linear η coV32 + ∑ i : Fin 5, C (Q0.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val) =
        (V₀ + Q0) - C (Q0.coeff 0) := by
      rw [<- hV0def]
      linear_combination -hQ0eq
    rw [hsub]
    exact (natDegree_sub_le _ _).trans (max_le hVQ (natDegree_C _).le)
  have hVhi : V.natDegree <= A.e.natDegree + 31 := by
    have d1 : (A.e * V₀).natDegree <= A.e.natDegree + 16 := natDegree_mul_le.trans (by omega)
    exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  set v := V.natDegree - A.e.natDegree
  have hv : 1 <= v ∧ v < 32 ∧ V.natDegree = A.e.natDegree + v := by omega
  have vn : V ≠ 0 := by intro z; rw [z, natDegree_zero] at hv; omega
  let μ : F := if W.natDegree = 2 * A.e.natDegree + 32
    then W.leadingCoeff / (T.leadingCoeff * A.e.leadingCoeff ^ 2) else 0
  let W₁ : F[X] := W + C μ * T * A.e ^ 2
  let g'' := g' + C μ
  have hW_cap : W.natDegree <= 2 * A.e.natDegree + 62 := by
    have d1 : (A.e ^ 2 * (W₀ + (C β) ^ 2 * N)).natDegree <= 2 * A.e.natDegree + 16 := by
      have dwn : (W₀ + (C β) ^ 2 * N).natDegree <= 16 :=
        (natDegree_add_le _ _).trans (max_le (by omega)
          (natDegree_mul_le.trans (by rw [<- map_pow, natDegree_C]; omega)))
      exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    have d2 : (p2 ^ 2).natDegree <= 2 * A.e.natDegree + 62 := by rw [natDegree_pow]; omega
    have d3 : (h * p2 * A.e).natDegree <= 2 * A.e.natDegree + 31 :=
      natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
  have hW1_ne32 : W₁.natDegree ≠ 2 * A.e.natDegree + 32 := by
    by_cases h32 : W.natDegree = 2 * A.e.natDegree + 32
    · intro heq
      have hμdef : μ = W.leadingCoeff / (T.leadingCoeff * A.e.leadingCoeff ^ 2) := if_pos h32
      have hte : (T * A.e ^ 2).natDegree = 2 * A.e.natDegree + 32 := by
        rw [natDegree_mul tn (pow_ne_zero 2 raw.en), natDegree_pow, dt]; omega
      have hc0 : W₁.coeff (2 * A.e.natDegree + 32) = 0 := by
        unfold W₁
        rw [coeff_add, mul_assoc, coeff_C_mul, <- h32, coeff_natDegree, h32, <- hte, coeff_natDegree,
          leadingCoeff_mul, leadingCoeff_pow, hμdef,
          div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr tn) (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr raw.en))),
          CharTwo.add_self_eq_zero]
      rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
      rw [hc0, natDegree_zero] at heq; omega
    · have hμ0 : μ = 0 := if_neg h32
      have : W₁ = W := by unfold W₁; rw [hμ0, map_zero, zero_mul, zero_mul, add_zero]
      rw [this]; exact h32
  have hW1_lt : W₁.natDegree < 2 * A.e.natDegree + v + 32 := by
    have dmul : (C μ * T * A.e ^ 2).natDegree <= 2 * A.e.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) (by rw [natDegree_pow])).trans (by omega))
    have d1 : (A.e ^ 2 * (W₀ + (C β) ^ 2 * N)).natDegree <= 2 * A.e.natDegree + 16 := by
      have dwn : (W₀ + (C β) ^ 2 * N).natDegree <= 16 :=
        (natDegree_add_le _ _).trans (max_le (by omega)
          (natDegree_mul_le.trans (by rw [<- map_pow, natDegree_C]; omega)))
      exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    by_cases hp16 : p2.natDegree < A.e.natDegree + 16
    · have d2 : (p2 ^ 2).natDegree <= 2 * A.e.natDegree + 30 := by rw [natDegree_pow]; omega
      have d3 : (h * p2 * A.e).natDegree <= 2 * A.e.natDegree + 15 :=
        natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
      have dW : W.natDegree <= 2 * A.e.natDegree + 30 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
      have hμ0 : μ = 0 := if_neg (by omega)
      have : W₁ = W := by unfold W₁; rw [hμ0, map_zero, zero_mul, zero_mul, add_zero]
      rw [this]; omega
    · by_cases he16 : p2.natDegree = A.e.natDegree + 16
      · have d2 : (p2 ^ 2).natDegree = 2 * A.e.natDegree + 32 := by rw [natDegree_pow]; omega
        have d3 : (h * p2 * A.e).natDegree <= 2 * A.e.natDegree + 16 :=
          natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
        have dW : W.natDegree <= 2 * A.e.natDegree + 32 :=
          (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
        have dW1 : W₁.natDegree <= 2 * A.e.natDegree + 32 := (natDegree_add_le _ _).trans (max_le dW dmul)
        omega
      · have dVe : (A.e * V₀).natDegree = A.e.natDegree + 16 := by
          rw [natDegree_mul raw.en (by intro z; rw [z, natDegree_zero] at dv0; omega), dv0]
        have dv_eq : V.natDegree = p2.natDegree := by
          unfold V; rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
        have d2 : (p2 ^ 2).natDegree = 2 * A.e.natDegree + 2 * v := by rw [natDegree_pow]; omega
        have d3 : (h * p2 * A.e).natDegree <= 2 * A.e.natDegree + v :=
          natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
        have dW : W.natDegree = 2 * A.e.natDegree + 2 * v := by
          have x1 : (A.e ^ 2 * (W₀ + (C β) ^ 2 * N) + p2 ^ 2).natDegree = 2 * A.e.natDegree + 2 * v := by
            rw [natDegree_add_eq_right_of_natDegree_lt (by omega), d2]
          unfold W; rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), x1]
        have hμ0 : μ = 0 := if_neg (by omega)
        have : W₁ = W := by unfold W₁; rw [hμ0, map_zero, zero_mul, zero_mul, add_zero]
        rw [this]; omega
  let lam : F := if W₁.natDegree = 2 * A.e.natDegree + v
    then W₁.leadingCoeff / (V.leadingCoeff * A.e.leadingCoeff) else 0
  let W₂ : F[X] := W₁ + C lam * (V * A.e)
  let h'' := h + C lam
  have hW2_lt_v : W₂.natDegree < 2 * A.e.natDegree + v + 32 := by
    have dmv : (C lam * (V * A.e)).natDegree <= 2 * A.e.natDegree + v :=
      (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    exact (natDegree_add_le W₁ (C lam * (V * A.e))).trans_lt (max_lt hW1_lt (by omega))
  have hW2_ne_v : W₂.natDegree ≠ 2 * A.e.natDegree + v := by
    by_cases hveq : W₁.natDegree = 2 * A.e.natDegree + v
    · intro heq
      have hldef : lam = W₁.leadingCoeff / (V.leadingCoeff * A.e.leadingCoeff) := if_pos hveq
      have hve : (V * A.e).natDegree = 2 * A.e.natDegree + v := by rw [natDegree_mul vn raw.en]; omega
      have hc0 : W₂.coeff (2 * A.e.natDegree + v) = 0 := by
        unfold W₂
        rw [coeff_add, coeff_C_mul, <- hveq, coeff_natDegree, hveq, <- hve, coeff_natDegree,
          leadingCoeff_mul, hldef,
          div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr vn) (leadingCoeff_ne_zero.mpr raw.en)),
          CharTwo.add_self_eq_zero]
      rw [<- heq, coeff_natDegree, leadingCoeff_eq_zero] at hc0
      rw [hc0, natDegree_zero] at heq; omega
    · have hl0 : lam = 0 := if_neg hveq
      have : W₂ = W₁ := by unfold W₂; rw [hl0, map_zero, zero_mul, add_zero]
      rw [this]; exact hveq
  have hW2_ne32 : W₂.natDegree ≠ 2 * A.e.natDegree + 32 := by
    by_cases hveq : W₁.natDegree = 2 * A.e.natDegree + v
    · have dmv : (C lam * (V * A.e)).natDegree <= 2 * A.e.natDegree + v :=
        (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
      have : W₂.natDegree <= 2 * A.e.natDegree + v := (natDegree_add_le _ _).trans (max_le (by omega) dmv)
      omega
    · have hl0 : lam = 0 := if_neg hveq
      have : W₂ = W₁ := by unfold W₂; rw [hl0, map_zero, zero_mul, add_zero]
      rw [this]; exact hW1_ne32
  have hW2_cap : W₂.natDegree <= 2 * A.e.natDegree + 62 := by
    have dmul : (C μ * T * A.e ^ 2).natDegree <= 2 * A.e.natDegree + 32 :=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) (by rw [natDegree_pow])).trans (by omega))
    have dmv : (C lam * (V * A.e)).natDegree <= 2 * A.e.natDegree + v :=
      (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hW_cap (by omega))) (by omega))
  by_cases hW2_hi : 2 * A.e.natDegree < W₂.natDegree
  · left
    have wn2 : W₂ ≠ 0 := by intro z; rw [z, natDegree_zero] at hW2_hi; omega
    have hR : A.e * linear η high5 + pL = V + (a' * L + b' * T + c0) * A.e := by
      unfold V a' b' L; rw [hpL_eq, rr]; ring
    have hR2 : (A.e * linear η high5 + pL) ^ 2 = W₂ + h'' * (V * A.e) + (d' * L + g'' * T + u') * A.e ^ 2 := by
      have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
      unfold W₂ W₁ W V h'' d' g'' g' u' L
      rw [hpL_eq, add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow, mul_pow,
        add_pow_char _ _ 2, mul_pow, mul_pow, ss, ll, tt]
      linear_combination -(C lam * (A.e * V₀ + p2) * A.e + C μ * T * A.e ^ 2) * h2
    have hca2 : udn128 ((C α) ^ 2) := by rw [pow_two]; exact udn128_mul (udn128_C α) (udn128_C α)
    have hcb2 : udn128 ((C β) ^ 2) := by rw [pow_two]; exact udn128_mul (udn128_C β) (udn128_C β)
    have dj0 : j.natDegree = 0 := by rw [hjdef]; exact natDegree_C _
    have dm0 : m.natDegree = 0 := by rw [hmdef]; exact natDegree_C _
    have dn0 : n.natDegree = 0 := by rw [hndef]; exact natDegree_C _
    have ind : uvA.Independent34_128 A.e (A.e * linear η high5 + pL) (linear η low5) := by
      intro x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 rel
      exact uBAw34_128 raw.en dl dt (v := 2 * A.e.natDegree + v) (w := W₂.natDegree)
        (by omega) rfl dn vn wn2 (by omega) (by omega) (by omega) (by omega)
        hW2_ne32 hW2_ne_v (by omega) (by omega) (by omega) (by omega)
        (nd_add_zero da (natDegree_C_eq α))
        (nd_add_zero db (natDegree_C_eq β))
        (nd_add_zero (nd_add_zero dd (nd_mul_zero (by rw [<- map_pow]; exact natDegree_C_eq _) dj0))
          (nd_mul_zero (by rw [<- map_pow]; exact natDegree_C_eq _) dn0))
        (nd_add_zero (nd_add_zero (nd_add_zero dg (by rw [<- map_pow]; exact natDegree_C_eq _))
          (nd_mul_zero (by rw [<- map_pow]; exact natDegree_C_eq _) dm0)) (natDegree_C_eq μ))
        (nd_add_zero dh (natDegree_C_eq lam))
        (udn128_add pa (udn128_C α))
        (udn128_add pb (udn128_C β))
        pj pk pm pn pc0
        (udn128_add (udn128_add pd (udn128_mul hca2 pj)) (udn128_mul hcb2 pn))
        (udn128_add (udn128_add (udn128_add pg hca2) (udn128_mul hcb2 pm)) (udn128_C μ))
        (udn128_add ph (udn128_C lam))
        (udn128_add (udn128_add pu (udn128_mul hca2 pk)) (udn128_mul hcb2 pt))
        pt ll tt hR hR2 x0 y0 z0 x1 y1 z1 x2 y2 z2 x3 y3 z3 rel
    have h704 := uvA.uBCD76_34_128 raw rt hd ind
    omega
  · right
    obtain ⟨Q0, r, hrl, heq⟩ := uASy A.e p2 hepos
    have hQd : Q0.natDegree <= 31 := uBCZ Q0 r A.e p2 31 raw.en (by omega) hrl.le heq
    let P0 : F[X] := W₀ + (C β) ^ 2 * N + C μ * T + C lam * V₀
    have hP0_sp : ∀ n0 : ℕ, (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> P0.coeff n0 = 0 := by
      intro n0 hnp
      unfold P0
      rw [coeff_add, coeff_add, coeff_add, <- map_pow, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        hW0_sp n0 hnp, hN_sp n0 hnp, hT_sp n0 hnp, hV0_sp n0 hnp]
      ring
    have hW2_eq : W₂ = A.e ^ 2 * (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0) +
        (r ^ 2 + C (η coh32 + lam) * r * A.e) := by
      have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
      have hce : C (η coh32 + lam) = h + C lam := by rw [hhdef, map_add]
      unfold W₂ W₁ W V P0
      rw [<- heq, add_pow_char _ _ 2, mul_pow, hce]
      linear_combination -(h * (r + A.e * Q0) * A.e) * h2
    have hrem : (r ^ 2 + C (η coh32 + lam) * r * A.e).natDegree < 2 * A.e.natDegree := by
      have d1 : (r ^ 2).natDegree < 2 * A.e.natDegree := by rw [natDegree_pow]; omega
      have d2 : (C (η coh32 + lam) * r * A.e).natDegree < 2 * A.e.natDegree :=
        natDegree_mul_le.trans_lt (by have := natDegree_C_mul_le (η coh32 + lam) r; omega)
      exact (natDegree_add_le _ _).trans_lt (max_lt d1 d2)
    have hPQ : (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0).natDegree <= 0 := by
      by_contra hgt; push Not at hgt
      have hnz : P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0 ≠ 0 := by
        intro z; rw [z, natDegree_zero] at hgt; omega
      have dm : (A.e ^ 2 * (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0)).natDegree =
          2 * A.e.natDegree + (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0).natDegree := by
        rw [natDegree_mul (pow_ne_zero 2 raw.en) hnz, natDegree_pow]
      have dw2 : W₂.natDegree = 2 * A.e.natDegree + (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0).natDegree := by
        rw [hW2_eq, natDegree_add_eq_left_of_natDegree_lt (by omega), dm]
      omega
    have hsp := sparse_of_sq_add_linear (η coh32 + lam) hP0_sp hPQ
    obtain ⟨hQ0eq, hBd, hQad, hQdeg, hpLeq⟩ := mk_sparse Q0 r hrl (by omega) (by linear_combination -heq) hsp
    refine ⟨α, β, fun i => Q0.coeff (2 ^ i.val), C (Q0.coeff 0) * A.e + r,
      hα, hBd, hQad, hQdeg, hpLeq, Or.inr ⟨μ, lam, ?_⟩⟩
    have hsub : linear η coW32 + C (β ^ 2) * linear η coN32 + C μ * linear η coT32 +
        C lam * linear η coV32 + (∑ i : Fin 5, C (Q0.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val)) ^ 2 +
        C (η coh32 + lam) * (∑ i : Fin 5, C (Q0.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val)) =
        (P0 + Q0 ^ 2 + C (η coh32 + lam) * Q0) -
        C (Q0.coeff 0 ^ 2 + (η coh32 + lam) * Q0.coeff 0) := by
      have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
      have hsq : Q0 ^ 2 = C (Q0.coeff 0) ^ 2 + (∑ i : Fin 5, C (Q0.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val)) ^ 2 := by
        conv_lhs => rw [hQ0eq]
        rw [add_pow_char _ _ 2]
      unfold P0
      rw [hW0def, hNdef, hTdef, hV0def]
      simp only [map_add, map_mul, map_pow]
      linear_combination -hsq - (C (η coh32) + C lam) * hQ0eq
    rw [hsub]
    exact (natDegree_sub_le _ _).trans (max_le hPQ (natDegree_C _).le)


private theorem linear_eq_sparse (η : BF64 →+* F) (xs : List BF64) (d : ℕ) (hl : xs.length <= d) :
    linear η xs = ∑ i : Fin d, C (η (atIndex xs i.val)) * Polynomial.X ^ (2 ^ i.val) := by
  have hd : (linear η xs).natDegree < 2 ^ d := by
    cases d with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [linear, ucw.leval]
    | succ d =>
      have h1 := ujC η xs d (by omega)
      have h2 : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  have h0 : (linear η xs).coeff 0 = 0 := linear_coeff_nonpow2 η xs 0 (fun j => ne_of_lt (by positivity))
  have eq := eq_const_add_sparse d hd (fun n _ hnp => linear_coeff_nonpow2 η xs n hnp)
  rw [h0, map_zero, zero_add] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [uek]

private theorem sparse_sum_add (d : ℕ) (f g : Fin d -> F) :
    (∑ i : Fin d, C (f i) * Polynomial.X ^ (2 ^ i.val)) +
    (∑ i : Fin d, C (g i) * Polynomial.X ^ (2 ^ i.val)) =
    ∑ i : Fin d, C (f i + g i) * Polynomial.X ^ (2 ^ i.val) := by
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; rw [map_add]; ring

private theorem sparse_C_mul (d : ℕ) (a : F) (f : Fin d -> F) :
    C a * (∑ i : Fin d, C (f i) * Polynomial.X ^ (2 ^ i.val)) =
    ∑ i : Fin d, C (a * f i) * Polynomial.X ^ (2 ^ i.val) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; rw [map_mul]; ring

private theorem linear_eq_sparse7 (η : BF64 →+* F) (xs : List BF64) (hl : xs.length <= 7) :
    linear η xs = ∑ i : Fin 7, C (η (atIndex xs i.val)) * Polynomial.X ^ (2 ^ i.val) :=
  linear_eq_sparse η xs 7 hl

theorem split64_to_sig [IsAlgClosed F] (η : BF64 →+* F) (A : Source F) (pL : F[X])
    (raw : Frame A 128 16384 (linear η high5) (linear η low5) pL)
    (R : Finset F) (rt : ujy.Joint A R)
    (hd : (linear η high5).natDegree = 16384) (hdl : (linear η low5).natDegree = 64)
    (hlo : 16384 < A.U.natDegree) (hhi : A.U.natDegree < 28672)
    (hp64 : pL.natDegree = A.e.natDegree + 64) (hU64 : A.U.natDegree = 128 * A.e.natDegree + 8192)
    (α0 : F) (p1 : F[X]) (hp : pL = C α0 * linear η low5 * A.e + p1)
    (hp1_lo : p1.natDegree <= A.e.natDegree + 32) :
    64 * R.card <= 262144 + 17 * A.U.natDegree ∨
    ∃ (α β : F) (P B : F[X]) (cs : Fin 7 -> F),
      P.natDegree < 32 ∧ B.natDegree <= A.e.natDegree ∧
      ((linear η coV32 + P).natDegree <= 0 ∨
        ∃ μ lam : F,
          (linear η coW32 + (C β) ^ 2 * linear η coN32 + C μ * linear η coT32 +
            C lam * linear η coV32 + P ^ 2 + C (η coh32 + lam) * P).natDegree <= 0) ∧
      (∀ i : Fin 7, cs i = α * η (atIndex low5 i.val) + β * η (atIndex coT32 i.val) + P.coeff (2 ^ i.val)) ∧
      cs 6 ≠ 0 ∧
      let Q := ∑ i : Fin 7, C (cs i) * Polynomial.X ^ (2 ^ i.val)
      AddPoly Q ∧ Q.natDegree = 64 ∧ pL = Q * A.e + B := by
  rcases split64_reduce η A pL raw R rt hd hdl hlo hhi hp64 hU64 α0 p1 hp hp1_lo with h | h
  · exact Or.inl h
  · right
    obtain ⟨u, v, ps, B, hu, hBd, hQad, hQdeg, hpLeq, hlow⟩ := h
    let P : F[X] := ∑ i : Fin 5, C (ps i) * Polynomial.X ^ (2 ^ i.val)
    let cs : Fin 7 -> F := fun i => u * η (atIndex low5 i.val) + v * η (atIndex coT32 i.val) + P.coeff (2 ^ i.val)
    have hPdeg : P.natDegree < 32 := natDegree_sparse_lt 5 ps
    have hPsp : ∀ n0 : ℕ, n0 ≠ 0 -> (∀ j0 : ℕ, n0 ≠ 2 ^ j0) -> P.coeff n0 = 0 := by
      intro n0 _ hnp
      dsimp only [P]
      rw [coeff_finset_sum_poly]
      apply Finset.sum_eq_zero; intro i _
      rw [coeff_C_mul, coeff_X_pow, if_neg (hnp i.val), mul_zero]
    have hP0 : P.coeff 0 = 0 := by
      dsimp only [P]
      rw [coeff_finset_sum_poly]
      apply Finset.sum_eq_zero; intro i _
      rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_lt (by positivity)), mul_zero]
    have hPeq7 : P = ∑ i : Fin 7, C (P.coeff (2 ^ i.val)) * Polynomial.X ^ (2 ^ i.val) := by
      have eq := eq_const_add_sparse 7 (by omega : P.natDegree < 2 ^ 7) hPsp
      rwa [hP0, map_zero, zero_add] at eq
    have hQeq : (∑ i : Fin 7, C (cs i) * Polynomial.X ^ (2 ^ i.val)) =
        C u * linear η low5 + C v * linear η coT32 + P := by
      rw [linear_eq_sparse7 η low5 (by decide), linear_eq_sparse7 η coT32 (by decide),
        sparse_C_mul, sparse_C_mul, sparse_sum_add]
      conv_rhs => rw [hPeq7]
      rw [sparse_sum_add]
    have hcs6 : cs 6 ≠ 0 := by
      dsimp only [cs]
      have hv6 : (6 : Fin 7).val = 6 := rfl
      have hT6 : atIndex coT32 6 = 0 := by decide +kernel
      have hP6 : P.coeff 64 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hv6, show (2 : ℕ) ^ 6 = 64 by decide, hT6, map_zero, mul_zero, add_zero, hP6, add_zero]
      exact mul_ne_zero hu ((map_ne_zero η).mpr unQ.2)
    have hlow' : (linear η coV32 + P).natDegree <= 0 ∨
        ∃ μ lam : F, (linear η coW32 + (C v) ^ 2 * linear η coN32 + C μ * linear η coT32 +
          C lam * linear η coV32 + P ^ 2 + C (η coh32 + lam) * P).natDegree <= 0 := by
      rcases hlow with h1 | ⟨μ, lam, h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨μ, lam, ?_⟩; rwa [<- map_pow]
    refine ⟨u, v, P, B, cs, hPdeg, hBd, hlow', fun _ => rfl, hcs6, ?_, ?_, ?_⟩
    · rw [hQeq]; exact hQad
    · rw [hQeq]; exact hQdeg
    · rw [hQeq]; exact hpLeq

end
end ProximityPrize.SubmissionBinaryLower.ucG.g32
