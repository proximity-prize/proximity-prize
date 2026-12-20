import ProximityPrize.SubmissionLower.Anchor25QLocal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 grade2 jetOrder2 hasse2 coeffAt2)
open Koala7000.Plucker (forward2Gen singleLift jetMon3)
open scoped Polynomial BigOperators

def leadingCoefficients : Polynomial SeedPoly →+* Polynomial SeedField :=
  Polynomial.mapRingHom (algebraMap SeedPoly SeedField)

def poleLeadScore (P : Source2) (e : Fin 3 →₀ ℕ) : ℕ :=
  let M := P.support.sup grade2 + 1
  grade2 e * (M * M) + e 2 * M + e 1

/-- The leading coefficient computation for the triangular forward map, with arbitrary block and lift. -/
theorem poleLeadingCoeff_forward (H0 : Polynomial L) (lf : Polynomial SeedField) (P : Source2)
    {em : Fin 3 →₀ ℕ} (hem : em ∈ P.support)
    (hmax : ∀ e ∈ P.support, poleLeadScore P e ≤ poleLeadScore P em) :
    (forward2Gen H0 lf P).coeff em =
      leadingCoefficients (P.coeff em) * (H0.map (algebraMap L SeedField)) ^ grade2 em := by
  classical
  let H := H0.map (algebraMap L SeedField)
  let score := poleLeadScore P
  have hmon_coeff (e : Fin 3 →₀ ℕ) (he : e ∈ P.support) :
      (forward2Gen H0 lf (MvPolynomial.monomial e (P.coeff e))).coeff em =
        if e = em then leadingCoefficients (P.coeff em) * H ^ (grade2 em) else 0 := by
    have him : forward2Gen H0 lf (MvPolynomial.monomial e (P.coeff e)) =
        MvPolynomial.C (leadingCoefficients (P.coeff e)) *
          (MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lf) ^ (e 0) *
          (MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lf.derivative) ^ (e 1) *
          (MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)) ^ (e 2) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three]
      have hC (c : Polynomial SeedPoly) : forward2Gen H0 lf (MvPolynomial.C c) =
          MvPolynomial.C (leadingCoefficients c) := by
        unfold forward2Gen
        exact MvPolynomial.eval₂Hom_C _ _ _
      have hX (j : Fin 3) :
          forward2Gen H0 lf (MvPolynomial.X j) =
            ![MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lf,
              MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 +
                MvPolynomial.C lf.derivative,
              MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)] j := by
        unfold forward2Gen
        exact MvPolynomial.eval₂Hom_X' _ _ _
      simp only [map_mul, map_pow, hC, hX, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hsupp_CX (c : Polynomial SeedField) (j : Fin 3) {d : Fin 3 →₀ ℕ}
        (hd : d ∈ (MvPolynomial.C c * MvPolynomial.X j : RawSource2).support) :
        d = Finsupp.single j 1 := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hd
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
    have hsupp_one {d : Fin 3 →₀ ℕ} (hd : d ∈ (1 : RawSource2).support) : d = 0 := by
      rw [show (1 : RawSource2) = MvPolynomial.C 1 from rfl] at hd
      exact Finset.mem_singleton.mp (MvPolynomial.support_C_subset hd)
    -- For any exponent `d` in the support of `(H X₀ + lf)^(e 0) * (H X₁ + H' X₀ + lf')^(e 1) * (H X₂ + H' X₁ + H₂ X₀ + lf₂)^(e 2)`:
    -- `grade2 d ≤ grade2 e`, and if `grade2 d = grade2 e` then `d 2 ≤ e 2`, and if also `d 2 = e 2` then `d 1 ≤ e 1`!
    -- Equivalently, `score d ≤ score e`, with equality iff `d = e`!
    let A0 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 0 + MvPolynomial.C lf
    let A1 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 1 + MvPolynomial.C H.derivative * MvPolynomial.X 0 + MvPolynomial.C lf.derivative
    let A2 : RawSource2 := MvPolynomial.C H * MvPolynomial.X 2 + MvPolynomial.C H.derivative * MvPolynomial.X 1 + MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)
    -- Degree/lex upper bound on support of `A0^n0 * A1^n1 * A2^n2`:
    have hsupp_bound : ∀ (n0 n1 n2 : ℕ) (d : Fin 3 →₀ ℕ),
        d ∈ (A0 ^ n0 * A1 ^ n1 * A2 ^ n2).support →
        grade2 d ≤ n0 + n1 + n2 ∧
        (grade2 d = n0 + n1 + n2 → d 2 ≤ n2 ∧ (d 2 = n2 → d 1 ≤ n1)) := by
      intro n0 n1 n2
      -- Prove by induction on n0, n1, n2 via a general product helper!
      have hmul_lex : ∀ (p q : RawSource2) (g₁ t₁ s₁ g₂ t₂ s₂ : ℕ),
          (∀ d ∈ p.support, grade2 d ≤ g₁ ∧ (grade2 d = g₁ → d 2 ≤ t₁ ∧ (d 2 = t₁ → d 1 ≤ s₁))) →
          (∀ d ∈ q.support, grade2 d ≤ g₂ ∧ (grade2 d = g₂ → d 2 ≤ t₂ ∧ (d 2 = t₂ → d 1 ≤ s₂))) →
          ∀ d ∈ (p * q).support,
            grade2 d ≤ g₁ + g₂ ∧
            (grade2 d = g₁ + g₂ → d 2 ≤ t₁ + t₂ ∧ (d 2 = t₁ + t₂ → d 1 ≤ s₁ + s₂)) := by
        intro p q g₁ t₁ s₁ g₂ t₂ s₂ hp' hq' d hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
        have h1 := hp' d₁ hd₁; have h2 := hq' d₂ hd₂
        have hgr : grade2 (d₁ + d₂) = grade2 d₁ + grade2 d₂ := by unfold grade2; simp; omega
        refine ⟨by omega, fun heq => ?_⟩
        have hg1 : grade2 d₁ = g₁ := by omega
        have hg2 : grade2 d₂ = g₂ := by omega
        have ht1 := (h1.2 hg1).1; have ht2 := (h2.2 hg2).1
        refine ⟨by simp; omega, fun ht => ?_⟩
        simp only [Finsupp.coe_add, Pi.add_apply] at ht ⊢
        have ht1' : d₁ 2 = t₁ := by omega
        have ht2' : d₂ 2 = t₂ := by omega
        have hs1 := (h1.2 hg1).2 ht1'; have hs2 := (h2.2 hg2).2 ht2'
        omega
      have hpow_lex : ∀ (p : RawSource2) (g t s n : ℕ),
          (∀ d ∈ p.support, grade2 d ≤ g ∧ (grade2 d = g → d 2 ≤ t ∧ (d 2 = t → d 1 ≤ s))) →
          ∀ d ∈ (p ^ n).support,
            grade2 d ≤ n * g ∧ (grade2 d = n * g → d 2 ≤ n * t ∧ (d 2 = n * t → d 1 ≤ n * s)) := by
        intro p g t s n hp'
        induction n with
        | zero =>
          intro d hd
          have h0 : d = 0 := by rw [pow_zero] at hd; exact hsupp_one hd
          subst h0; simp [grade2]
        | succ n ih =>
          intro d hd
          rw [pow_succ'] at hd
          have h := hmul_lex p (p ^ n) g t s (n * g) (n * t) (n * s) hp' ih d hd
          simpa [Nat.succ_mul, add_comm] using h
      have hA0 : ∀ d ∈ A0.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 0 ∧ (d 2 = 0 → d 1 ≤ 0)) := by
        intro d hd
        have hsub := Finset.mem_union.mp (MvPolynomial.support_add hd)
        rcases hsub with h | h
        · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h
          subst rfl_d; simp [grade2]
        · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
          subst h0; simp [grade2]
      have hA1 : ∀ d ∈ A1.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 0 ∧ (d 2 = 0 → d 1 ≤ 1)) := by
        intro d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
          · have rfl_d : d = Finsupp.single 1 1 := hsupp_CX _ 1 h'
            subst rfl_d; simp [grade2]
          · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h'
            subst rfl_d; simp [grade2]
        · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
          subst h0; simp [grade2]
      have hA2 : ∀ d ∈ A2.support, grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ 1 ∧ (d 2 = 1 → d 1 ≤ 0)) := by
        intro d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h') with h'' | h''
            · have rfl_d : d = Finsupp.single 2 1 := hsupp_CX _ 2 h''
              subst rfl_d; simp [grade2]
            · have rfl_d : d = Finsupp.single 1 1 := hsupp_CX _ 1 h''
              subst rfl_d; simp [grade2]
          · have rfl_d : d = Finsupp.single 0 1 := hsupp_CX _ 0 h'
            subst rfl_d; simp [grade2]
        · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
          subst h0; simp [grade2]
      have hp0 := hpow_lex A0 1 0 0 n0 hA0
      have hp1 := hpow_lex A1 1 0 1 n1 hA1
      have hp2 := hpow_lex A2 1 1 0 n2 hA2
      have h01 := hmul_lex (A0 ^ n0) (A1 ^ n1) (n0 * 1) (n0 * 0) (n0 * 0) (n1 * 1) (n1 * 0) (n1 * 1) hp0 hp1
      have h012 := hmul_lex (A0 ^ n0 * A1 ^ n1) (A2 ^ n2)
        (n0 * 1 + n1 * 1) (n0 * 0 + n1 * 0) (n0 * 0 + n1 * 1) (n2 * 1) (n2 * 1) (n2 * 0) h01 hp2
      intro d hd
      simpa using h012 d hd
    -- Also compute exact diagonal coefficient `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff e = H ^ grade2 e`:
    have hdiag : (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)).coeff e = H ^ grade2 e := by
      -- Write `A_k = C H * X k + R_k`, where every term in `R_k` has strictly smaller `(grade2, d 2, d 1)`!
      have hpow_diag : ∀ (k : Fin 3) (n : ℕ) (R : RawSource2),
          (∀ d ∈ R.support, grade2 d < 1 ∨ (grade2 d = 1 ∧ (d 2 < (if k = 2 then 1 else 0) ∨
            (d 2 = (if k = 2 then 1 else 0) ∧ d 1 < (if k = 1 then 1 else 0))))) →
          ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n).coeff (Finsupp.single k n) = H ^ n := by
        intro k n R hR
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, mul_add, MvPolynomial.coeff_add]
          -- First term: `((C H * X k + R)^n * (C H * X k)).coeff (single k (n+1)) = H * coeff (single k n)`:
          have ht1 : ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n * (MvPolynomial.C H * MvPolynomial.X k)).coeff
              (Finsupp.single k (n + 1)) = H ^ (n + 1) := by
            rw [mul_comm _ (MvPolynomial.C H * MvPolynomial.X k), mul_assoc,
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
            have hsub : Finsupp.single k (n + 1) - Finsupp.single k 1 = Finsupp.single k n := by
              ext j; by_cases hj : j = k <;> simp [hj]
            simp [Finsupp.mem_support_iff, hsub, ih, pow_succ']
          -- Second term is 0 because every support element of `(C H * X k + R)^n * R` has strictly smaller lex!
          have ht2 : ((MvPolynomial.C H * MvPolynomial.X k + R) ^ n * R).coeff (Finsupp.single k (n + 1)) = 0 := by
            by_contra hnz
            obtain ⟨d₁, hd₁, d₂, hd₂, hsum⟩ := Finset.mem_add.mp
              (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
            have hstep : ∀ d ∈ (MvPolynomial.C H * MvPolynomial.X k + R).support,
                grade2 d ≤ 1 ∧ (grade2 d = 1 → d 2 ≤ (if k = 2 then 1 else 0) ∧
                  (d 2 = (if k = 2 then 1 else 0) → d 1 ≤ (if k = 1 then 1 else 0))) := by
              intro d hd
              rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
              · have rfl_d : d = Finsupp.single k 1 := hsupp_CX _ k h
                subst rfl_d; fin_cases k <;> simp [grade2]
              · rcases hR d h with hlt | ⟨heq, hlt2 | ⟨heq2, hlt1⟩⟩
                · exact ⟨by omega, fun h => by omega⟩
                · exact ⟨by omega, fun _ => ⟨by omega, fun h => by omega⟩⟩
                · exact ⟨by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩
            -- Bound d₁ from `(C H * X k + R)^n`:
            have hpow_le : ∀ m (d : Fin 3 →₀ ℕ), d ∈ ((MvPolynomial.C H * MvPolynomial.X k + R) ^ m).support →
                grade2 d ≤ m ∧ (grade2 d = m → d 2 ≤ m * (if k = 2 then 1 else 0) ∧
                  (d 2 = m * (if k = 2 then 1 else 0) → d 1 ≤ m * (if k = 1 then 1 else 0))) := by
              intro m
              induction m with
              | zero =>
                intro d hd; rw [pow_zero] at hd
                have rfl_d : d = 0 := hsupp_one hd
                subst rfl_d; simp [grade2]
              | succ m ihm =>
                intro d hd; rw [pow_succ'] at hd
                obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
                have h1 := hstep a ha; have h2 := ihm b hb
                have hgr : grade2 (a + b) = grade2 a + grade2 b := by unfold grade2; simp; omega
                refine ⟨by omega, fun heq => ?_⟩
                have ha1 : grade2 a = 1 := by omega
                have hb1 : grade2 b = m := by omega
                have h12 := (h1.2 ha1).1; have h22 := (h2.2 hb1).1
                refine ⟨by simp only [Finsupp.coe_add, Pi.add_apply]; split_ifs at h12 h22 ⊢ <;> omega, fun ht => ?_⟩
                simp only [Finsupp.coe_add, Pi.add_apply] at ht ⊢
                have h12' : a 2 = if k = 2 then 1 else 0 := by split_ifs at h12 h22 ht ⊢ <;> omega
                have h22' : b 2 = m * if k = 2 then 1 else 0 := by split_ifs at h12 h22 ht ⊢ <;> omega
                have h11 := (h1.2 ha1).2 h12'; have h21 := (h2.2 hb1).2 h22'
                split_ifs at h11 h21 ⊢ <;> omega
            have h1 := hpow_le n d₁ hd₁
            have h2 := hR d₂ hd₂
            have hgr : grade2 (d₁ + d₂) = grade2 d₁ + grade2 d₂ := by unfold grade2; simp; omega
            have hgr_s : grade2 (Finsupp.single k (n + 1)) = n + 1 := by fin_cases k <;> simp [grade2]
            rw [hsum] at hgr
            rcases h2 with hlt | ⟨heq, hlt2 | ⟨heq2, hlt1⟩⟩
            · omega
            · have hd1g : grade2 d₁ = n := by omega
              have h12 := (h1.2 hd1g).1
              have h2s : (Finsupp.single k (n + 1)) 2 = (n + 1) * (if k = 2 then 1 else 0) := by
                fin_cases k <;> simp
              have hadd2 : d₁ 2 + d₂ 2 = (Finsupp.single k (n + 1)) 2 := by
                simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
              rw [h2s, Nat.succ_mul] at hadd2; omega
            · have hd1g : grade2 d₁ = n := by omega
              have h12 := (h1.2 hd1g).1
              have h2s : (Finsupp.single k (n + 1)) 2 = (n + 1) * (if k = 2 then 1 else 0) := by
                fin_cases k <;> simp
              have hadd2 : d₁ 2 + d₂ 2 = (Finsupp.single k (n + 1)) 2 := by
                simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
              rw [h2s, Nat.succ_mul] at hadd2
              have hd1_2 : d₁ 2 = n * (if k = 2 then 1 else 0) := by omega
              have h11 := (h1.2 hd1g).2 hd1_2
              have h1s : (Finsupp.single k (n + 1)) 1 = (n + 1) * (if k = 1 then 1 else 0) := by
                fin_cases k <;> simp
              have hadd1 : d₁ 1 + d₂ 1 = (Finsupp.single k (n + 1)) 1 := by
                simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hsum
              rw [h1s, Nat.succ_mul] at hadd1; omega
          rw [ht1, ht2, add_zero]
      have hD0 : (A0 ^ (e 0)).coeff (Finsupp.single 0 (e 0)) = H ^ (e 0) := by
        apply hpow_diag 0 (e 0) (MvPolynomial.C lf)
        intro d hd
        have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset hd)
        subst h0; left; simp [grade2]
      have hD1 : (A1 ^ (e 1)).coeff (Finsupp.single 1 (e 1)) = H ^ (e 1) := by
        have hA1eq : A1 = MvPolynomial.C H * MvPolynomial.X 1 +
            (MvPolynomial.C H.derivative * MvPolynomial.X 0 + MvPolynomial.C lf.derivative) := by
          simp only [A1]; ring
        rw [hA1eq]
        apply hpow_diag 1 (e 1)
        intro d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · have h0 := hsupp_CX _ 0 h
          subst h0; right; simp [grade2]
        · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
          subst h0; left; simp [grade2]
      have hD2 : (A2 ^ (e 2)).coeff (Finsupp.single 2 (e 2)) = H ^ (e 2) := by
        have hA2eq : A2 = MvPolynomial.C H * MvPolynomial.X 2 +
            (MvPolynomial.C H.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 H) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lf)) := by
          simp only [A2]; ring
        rw [hA2eq]
        apply hpow_diag 2 (e 2)
        intro d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
          · have h0 := hsupp_CX _ 1 h'
            subst h0; right; simp [grade2]
          · have h0 := hsupp_CX _ 0 h'
            subst h0; right; simp [grade2]
        · have h0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset h)
          subst h0; left; simp [grade2]
      -- Combine `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff e`: only `(single 0 (e 0), single 1 (e 1), single 2 (e 2))` sums to `e`!
      have hsplit : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (e 2) := by
        ext j; fin_cases j <;> simp
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single
          (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1), Finsupp.single 2 (e 2))]
      · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single
            (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
        · rw [hD0, hD1, hD2, ← pow_add, ← pow_add]; rfl
        · intro ⟨d₀, d₁⟩ hd hne
          by_cases h0 : (A0 ^ (e 0)).coeff d₀ = 0
          · simp [h0]
          · by_cases h1 : (A1 ^ (e 1)).coeff d₁ = 0
            · simp [h1]
            · exfalso; apply hne
              have hsum := Finset.mem_antidiagonal.mp hd
              have hb0 := hsupp_bound (e 0) 0 0 d₀ (by simpa using MvPolynomial.mem_support_iff.mpr h0)
              have hb1 := hsupp_bound 0 (e 1) 0 d₁ (by simpa using MvPolynomial.mem_support_iff.mpr h1)
              simp only [add_zero, zero_add] at hb0 hb1
              have hgr : grade2 d₀ + grade2 d₁ = e 0 + e 1 := by
                have := congrArg grade2 hsum
                unfold grade2 at this ⊢; simp at this ⊢; omega
              have hg0 : grade2 d₀ = e 0 := by omega
              have hg1 : grade2 d₁ = e 1 := by omega
              have h20 : d₀ 2 = 0 := Nat.eq_zero_of_le_zero (hb0.2 hg0).1
              have h21 : d₁ 2 = 0 := Nat.eq_zero_of_le_zero (hb1.2 hg1).1
              have h10 : d₀ 1 = 0 := Nat.eq_zero_of_le_zero ((hb0.2 hg0).2 h20)
              have h11 : d₁ 1 ≤ e 1 := (hb1.2 hg1).2 h21
              have hs1 : d₀ 1 + d₁ 1 = e 1 := by
                simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) hsum
              have hd1_1 : d₁ 1 = e 1 := by omega
              apply Prod.ext <;> (ext j; fin_cases j <;> simp [grade2] at hg0 hg1 h20 h21 h10 hd1_1 ⊢ <;> omega)
        · intro hm; exact (hm (Finset.mem_antidiagonal.mpr rfl)).elim
      · intro ⟨d01, d2⟩ hd hne
        by_cases h01 : (A0 ^ (e 0) * A1 ^ (e 1)).coeff d01 = 0
        · simp [h01]
        · by_cases h2 : (A2 ^ (e 2)).coeff d2 = 0
          · simp [h2]
          · exfalso; apply hne
            have hsum := Finset.mem_antidiagonal.mp hd
            have hb01 := hsupp_bound (e 0) (e 1) 0 d01 (by simpa using MvPolynomial.mem_support_iff.mpr h01)
            have hb2 := hsupp_bound 0 0 (e 2) d2 (by simpa using MvPolynomial.mem_support_iff.mpr h2)
            simp only [add_zero, zero_add] at hb01 hb2
            have hgr : grade2 d01 + grade2 d2 = grade2 e := by
              have := congrArg grade2 hsum
              unfold grade2 at this ⊢; simp at this ⊢; omega
            have hge : grade2 e = e 0 + e 1 + e 2 := rfl
            have hg01 : grade2 d01 = e 0 + e 1 := by omega
            have hg2 : grade2 d2 = e 2 := by omega
            have h201 : d01 2 = 0 := Nat.eq_zero_of_le_zero (hb01.2 hg01).1
            have h22 : d2 2 ≤ e 2 := (hb2.2 hg2).1
            have hs2 : d01 2 + d2 2 = e 2 := by
              simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hsum
            have hd2_2 : d2 2 = e 2 := by omega
            have h12 : d2 1 = 0 := Nat.eq_zero_of_le_zero ((hb2.2 hg2).2 hd2_2)
            have h02 : d2 0 = 0 := by unfold grade2 at hg2; omega
            have hd2_eq : d2 = Finsupp.single 2 (e 2) := by
              ext j; fin_cases j <;> simp [h02, h12, hd2_2]
            have hd01_eq : d01 = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
              ext j
              have hj := congrArg (fun f : Fin 3 →₀ ℕ => f j) hsum
              rw [hd2_eq] at hj
              fin_cases j <;> simp at hj ⊢ <;> omega
            exact Prod.ext hd01_eq hd2_eq
      · intro hm; exact (hm (Finset.mem_antidiagonal.mpr hsplit.symm)).elim
    rw [him, show MvPolynomial.C (leadingCoefficients (P.coeff e)) * A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2) =
          MvPolynomial.C (leadingCoefficients (P.coeff e)) * (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)) from by ring,
        MvPolynomial.coeff_C_mul]
    split_ifs with heq
    · subst heq; rw [hdiag]
    · -- Show `(A0^(e 0) * A1^(e 1) * A2^(e 2)).coeff em = 0` since `score e ≤ score em` and `e ≠ em`!
      by_contra hnz
      have hnz' : (A0 ^ (e 0) * A1 ^ (e 1) * A2 ^ (e 2)).coeff em ≠ 0 :=
        fun hz => hnz (by rw [hz, mul_zero])
      have hb := hsupp_bound (e 0) (e 1) (e 2) em (MvPolynomial.mem_support_iff.mpr hnz')
      have hsc : score e ≤ score em := hmax e he
      set M := P.support.sup grade2 + 1
      have hM_gt_em : grade2 em < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) hem)
      have hM_gt_e : grade2 e < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) he)
      have hM_e2 : e 2 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_e
      have hM_e1 : e 1 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_e
      have hM_em2 : em 2 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_em
      have hM_em1 : em 1 < M := lt_of_le_of_lt (by unfold grade2; omega) hM_gt_em
      have hsc' : grade2 e * (M * M) + e 2 * M + e 1 ≤ grade2 em * (M * M) + em 2 * M + em 1 := hsc
      -- Compare `grade2 em ≤ grade2 e` vs `score e ≤ score em`:
      have hgr_le : grade2 em ≤ grade2 e := hb.1
      have hgr_eq : grade2 em = grade2 e := by
        by_contra hne_g
        have hlt : grade2 em + 1 ≤ grade2 e := by omega
        nlinarith
      have h2_le : em 2 ≤ e 2 := (hb.2 hgr_eq).1
      have h2_eq : em 2 = e 2 := by
        by_contra hne_2
        have hlt : em 2 + 1 ≤ e 2 := by omega
        rw [hgr_eq] at hsc'
        nlinarith
      have h1_le : em 1 ≤ e 1 := (hb.2 hgr_eq).2 h2_eq
      have h1_eq : em 1 = e 1 := by
        rw [hgr_eq, h2_eq] at hsc'
        omega
      apply heq
      ext j; fin_cases j <;> simp [grade2] at hgr_eq h2_eq h1_eq ⊢ <;> omega
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl hmon_coeff, Finset.sum_ite_eq' P.support em, if_pos hem]

theorem sum_localVal_sub_weight_le {m B d r H : ℕ} {R : Finset L} {mult : L → ℕ}
    (lift : Polynomial SeedField) {θ : Source2}
    (hMult : ∑ α ∈ R, mult α = m)
    (hGrades : ∀ e ∈ θ.support, grade2 e ≤ d ∧ jetOrder2 e ≤ r)
    (hTop : ∃ e ∈ θ.support, grade2 e = d)
    (hWeight : ∀ e a s, coeffAt2 θ e a s ≠ 0 →
      a + (B+m)*grade2 e - jetOrder2 e ≤ H) :
    (∑ α ∈ R, (localVal α (mult α) lift θ : ℤ)) - (H : ℤ) ≤ -(B : ℤ)*d+r := by
  classical
  obtain ⟨top,hTopMem,hTopGrade⟩ := hTop
  have hNe : θ ≠ 0 := MvPolynomial.support_nonempty.mp ⟨top,hTopMem⟩
  obtain ⟨em,hem,hmax⟩ := Finset.exists_max_image θ.support (poleLeadScore θ) ⟨top,hTopMem⟩
  have hGrade : grade2 em = d := by
    let M := θ.support.sup grade2 + 1
    have hsmall : grade2 top < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) hTopMem)
    have hEmSmall : grade2 em < M := Nat.lt_succ_of_le (Finset.le_sup (f := grade2) hem)
    have h2 : em 2 < M := by unfold grade2 at hEmSmall; omega
    have h1 : em 1 < M := by unfold grade2 at hEmSmall; omega
    have hScore : grade2 top * (M*M) + top 2*M+top 1 ≤
        grade2 em * (M*M) + em 2*M+em 1 := hmax top hTopMem
    have hLe := (hGrades em hem).1
    by_contra hn
    have hLt : grade2 em + 1 ≤ grade2 top := by omega
    nlinarith
  set A := θ.coeff em
  set Q := leadingCoefficients A
  have hA : A ≠ 0 := MvPolynomial.mem_support_iff.mp hem
  have hMapInj := Polynomial.map_injective (algebraMap SeedPoly SeedField)
    (IsFractionRing.injective SeedPoly SeedField)
  have hQ : Q ≠ 0 := by
    intro he
    exact hA (hMapInj (he.trans (Polynomial.map_zero _).symm))
  have hQDegree : Q.natDegree = A.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective SeedPoly SeedField) A
  set ν := fun α => localVal α (mult α) lift θ
  set v := fun α => ν α - mult α * d
  have hDiv (α : L) : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v α ∣ Q := by
    let t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    let block : Polynomial L := (Polynomial.X - Polynomial.C α) ^ mult α
    have hBlock : block.map (algebraMap L SeedField) = t ^ mult α := by simp [block,t]
    have hNoZero : forward2Gen block lift θ ≠ 0 := fun h =>
      hNe (forward2Gen_pow_injective α (mult α) lift (h.trans (map_zero _).symm))
    have hFull : (MvPolynomial.C (t ^ ν α) : RawSource2) ∣ forward2Gen block lift θ :=
      (t_pow_dvd_forward2Gen_iff α (mult α) lift θ hNoZero (ν α)).mpr le_rfl
    obtain ⟨G,hG⟩ := hFull
    have eG := congrArg (fun P : RawSource2 => P.coeff em) hG
    rw [poleLeadingCoeff_forward block lift θ hem hmax, hBlock, hGrade, ← pow_mul,
      MvPolynomial.coeff_C_mul] at eG
    change t ^ v α ∣ Q
    by_cases hle : ν α ≤ mult α*d
    · simp [v, Nat.sub_eq_zero_of_le hle]
    · have heq : ν α = mult α*d + v α := by dsimp only [v]; omega
      have hProd : t ^ (mult α*d) * t ^ v α ∣ t ^ (mult α*d) * Q := by
        rw [← pow_add, ← heq, mul_comm _ Q]
        exact ⟨G.coeff em,eG⟩
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))).mp hProd
  let inc : L →+* SeedField := algebraMap L SeedField
  have hProduct : (∏ α ∈ R, (Polynomial.X - Polynomial.C (inc α)) ^ v α) ∣ Q := by
    refine Finset.prod_dvd_of_coprime (fun α _ β _ hne => ?_) fun α _ => hDiv α
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (inc α))
        (Polynomial.X - Polynomial.C (inc β)) := by
      refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun h => hne (inc.injective h)
    exact hlin.pow
  have hDeg := Polynomial.natDegree_le_of_dvd hProduct hQ
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)] at hDeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hDeg
  have hSum : (∑ α ∈ R, ν α) ≤ d*m + Q.natDegree := by
    calc
      _ ≤ ∑ α ∈ R, (d*mult α + v α) := by
        refine Finset.sum_le_sum fun α _ => ?_
        dsimp only [v]
        rw [mul_comm d]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMult]
        exact Nat.add_le_add_left hDeg _
  have hCoeff : A.coeff A.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA
  obtain ⟨seed,hSeed⟩ := MvPolynomial.support_nonempty.mpr hCoeff
  have hW := hWeight em A.natDegree seed (MvPolynomial.mem_support_iff.mp hSeed)
  have hR := (hGrades em hem).2
  rw [hGrade, Nat.add_mul] at hW
  rw [hQDegree] at hSum
  have hZ : ((∑ α ∈ R, ν α : ℕ) : ℤ) ≤ (d : ℤ)*m+(A.natDegree : ℤ) := by
    exact_mod_cast hSum
  push_cast at hZ
  have hWZ : (A.natDegree : ℤ) + (B : ℤ)*d+(m : ℤ)*d ≤ (H : ℤ)+r := by
    exact_mod_cast (show A.natDegree + B*d + m*d ≤ H+r by omega)
  have hMul : (d : ℤ)*m = (m : ℤ)*d := by ring
  rw [hMul] at hZ
  linarith only [hZ,hWZ]

theorem sum_localVal_sub_exactWeight_le {m B : ℕ} {R : Finset L} {mult : L → ℕ}
    (lift : Polynomial SeedField) {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hMult : ∑ α ∈ R, mult α = m) :
    let caps := exactCaps (B+m) θ
    (∑ α ∈ R, (localVal α (mult α) lift θ : ℤ)) - (caps.2.2.2.2 : ℤ) ≤
      -(B : ℤ)*caps.1+caps.2.1 := by
  classical
  dsimp only
  set d := (exactCaps (B+m) θ).1
  set r := (exactCaps (B+m) θ).2.1
  set H := (exactCaps (B+m) θ).2.2.2.2
  have hc (e : Fin 3 →₀ ℕ) (a : ℕ) (s : Fin 2 →₀ ℕ)
      (hn : coeffAt2 θ e a s ≠ 0) :
      grade2 e ≤ d ∧ jetOrder2 e ≤ r ∧ a+(B+m)*grade2 e-jetOrder2 e ≤ H := by
    let em : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0,e 1,e 2,s 0,a]
    have hJet : jetMon3 (em 0) (em 1) (em 2) = e := by
      ext j; fin_cases j <;> simp [em,jetMon3]
    have hSeed : Finsupp.single 0 (em 3) = s := by
      have hs := hθ1 e a s hn
      ext j; fin_cases j <;> simp [em,hs]
    have he : (toPoly5 θ).coeff em ≠ 0 := by
      rw [coeff_toPoly5 hθ1,hJet,hSeed]
      exact hn
    have hMem := MvPolynomial.mem_support_iff.mpr he
    have hd := Finset.le_sup (f := fun q : Fin 5 →₀ ℕ => q 0+q 1+q 2) hMem
    have hr := Finset.le_sup (f := fun q : Fin 5 →₀ ℕ => q 1+2*q 2) hMem
    have hH := Finset.le_sup (f := fun q : Fin 5 →₀ ℕ =>
      q 4+(B+m)*(q 0+q 1+q 2)-(q 1+2*q 2)) hMem
    exact ⟨by simpa [em,grade2,d,exactCaps] using hd,
      by simpa [em,jetOrder2,r,exactCaps] using hr,
      by simpa [em,grade2,jetOrder2,H,exactCaps] using hH⟩
  have hG : ∀ e ∈ θ.support, grade2 e ≤ d ∧ jetOrder2 e ≤ r := by
    intro e he
    obtain ⟨a,ha⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp ha)
    have hh := hc e a s (MvPolynomial.mem_support_iff.mp hs)
    exact ⟨hh.1,hh.2.1⟩
  have hTop : ∃ e ∈ θ.support, grade2 e = d := by
    have hp := MvPolynomial.support_nonempty.mpr (toPoly5_ne_zero hθ1 hθne)
    obtain ⟨em,hem,hmax⟩ := Finset.exists_mem_eq_sup' hp (fun q : Fin 5 →₀ ℕ => q 0+q 1+q 2)
    let e := jetMon3 (em 0) (em 1) (em 2)
    have hne := MvPolynomial.mem_support_iff.mp hem
    rw [coeff_toPoly5 hθ1] at hne
    have hCoeff : θ.coeff e ≠ 0 := by
      intro hz
      exact hne (by change ((θ.coeff e).coeff (em 4)).coeff (Finsupp.single 0 (em 3)) = 0; simp [hz])
    refine ⟨e,MvPolynomial.mem_support_iff.mpr hCoeff,?_⟩
    simpa [e,jetMon3,grade2,d,exactCaps,Finset.sup'_eq_sup hp] using hmax.symm
  exact sum_localVal_sub_weight_le lift hMult hG hTop fun e a s hn => (hc e a s hn).2.2

#print axioms poleLeadingCoeff_forward
#print axioms sum_localVal_sub_weight_le
#print axioms sum_localVal_sub_exactWeight_le

end

end Koala7000.Anchor25Q
