import ProximityPrize.SubmissionLower.Anchor25QIndex2

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Koala7000.Anchor25Q

open Polynomial MvPolynomial
open K1 (K)
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField)
open Koala6971.Order2 (Source2 RawSource2 coeffAt2 evalAt2 evalSeedAt)
open Koala7000.TriNodeRank (LocalJet localShear TriRectAmbient TriSupport RectParam)
open Koala7000.Plucker (jetMon3 forward2Gen)
open scoped Polynomial

variable {F : Type} [Field F]

theorem unmatched_pow_of_sheared_pow {Q : LocalJet F} {v degree : ℕ}
    (hFree : ∀ m ∈ Q.support, m 1 = 0 ∧ m 2 = 0)
    (hDegree : ∀ m ∈ Q.support, m 0 ≤ degree)
    (hDiv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F Q) :
    (MvPolynomial.C (Polynomial.X ^ (v-degree)) : LocalJet F) ∣ Q := by
  let back : LocalJet F →ₐ[Polynomial F] LocalJet F :=
    MvPolynomial.aeval ![MvPolynomial.X 0,
      MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 -
        MvPolynomial.C (Polynomial.X^2) * MvPolynomial.X 0, MvPolynomial.X 2]
  have hback : back (localShear F Q) = evalT_V Q := by
    rw [ZE_free_eq_sum hFree, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    have hCoeff : back (localShear F (MvPolynomial.C (Q.coeff m))) =
        evalT_V (MvPolynomial.C (Q.coeff m)) := by
      simp [back, localShear, evalT_V]
    have hX : back (localShear F (MvPolynomial.X 0)) = evalT_V (MvPolynomial.X 0) := by
      simp [back, localShear, evalT_V, pow_two, pow_succ]
      ring
    rw [hCoeff, hX]
  have hT := map_dvd back hDiv
  rw [hback, show back (MvPolynomial.C (Polynomial.X ^ v)) =
    MvPolynomial.C (Polynomial.X ^ v) by simp [back]] at hT
  rw [C_X_pow_dvd_iff_coeff] at hT ⊢
  intro m s hs
  by_cases hm : m ∈ Q.support
  · obtain ⟨h1,h2⟩ := hFree m hm
    have h0 := hDegree m hm
    have he : jetMon3 (m 0) 0 0 = m := by
      ext j; fin_cases j <;> simp [jetMon3,h1,h2]
    have heq :
        (((evalT_V Q).coeff (jetMon3 0 (m 0) 0))).coeff (s + m 0) =
          (Q.coeff m).coeff s := by
      rw [coeff_evalT_V_of_ZE_free hFree]
      have e0 : (jetMon3 0 (m 0) 0) 0 = 0 := by simp [jetMon3]
      have e1 : (jetMon3 0 (m 0) 0) 1 = m 0 := by simp [jetMon3]
      have e2 : (jetMon3 0 (m 0) 0) 2 = 0 := by simp [jetMon3]
      rw [if_pos ⟨e0,e2⟩, e1, he, Polynomial.coeff_X_pow_mul',
        if_pos (by omega), Nat.add_sub_cancel]
    exact heq ▸ hT (jetMon3 0 (m 0) 0) (s + m 0) (by omega)
  · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]

theorem localIndex2A_degree_one_of_F1_F2_zero {P : LocalJet F}
    (hDegree : ∀ m ∈ (localIndex2A P).support, m 0 ≤ 3)
    (hF1 : localIndex2F 1 P = 0) (hF2 : localIndex2F 2 P = 0)
    (hchar : (3 : F) ≠ 0) :
    ∀ m ∈ (localIndex2A P).support, m 0 ≤ 1 := by
  intro m hm
  by_contra hm1
  obtain ⟨hy,hz⟩ := sliceLocal_ZE_free 0 1 P hm
  have he : jetMon3 (m 0) 0 0 = m := by ext j; fin_cases j <;> simp [jetMon3,hy,hz]
  have hle := hDegree m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  rw [← he] at hnz
  obtain hm0 | hm0 : m 0 = 2 ∨ m 0 = 3 := by omega
  · rw [hm0] at hnz
    have hp := congrArg (fun Q : LocalJet F => Q.coeff (jetMon3 1 0 0)) hF1
    have hq := congrArg (fun Q : LocalJet F => Q.coeff (jetMon3 0 0 0)) hF2
    simp only [localIndex2F, MvPolynomial.coeff_add, coeff_hasseQ, MvPolynomial.coeff_zero] at hp hq
    norm_num [jetMon3, Nat.choose, Polynomial.C_ofNat] at hp hq
    exact hnz (by unfold jetMon3; linear_combination hp - hq)
  · rw [hm0] at hnz
    have hp := congrArg (fun Q : LocalJet F => Q.coeff (jetMon3 2 0 0)) hF1
    have hq := congrArg (fun Q : LocalJet F => Q.coeff (jetMon3 1 0 0)) hF2
    simp only [localIndex2F, MvPolynomial.coeff_add, coeff_hasseQ, MvPolynomial.coeff_zero] at hp hq
    norm_num [jetMon3, Nat.choose, Polynomial.C_ofNat] at hp hq
    have hh : (3 : Polynomial F) * (localIndex2A P).coeff (jetMon3 3 0 0) = 0 := by
      unfold jetMon3
      linear_combination 2 * hp - hq
    have h3 : (3 : Polynomial F) ≠ 0 := by
      simpa only [Polynomial.C_ofNat, ne_eq, Polynomial.C_eq_zero] using
        (Polynomial.C_ne_zero.mpr hchar)
    exact hnz ((mul_eq_zero.mp hh).resolve_left h3)

theorem localIndex2A_unmatched_pow_of_degree_one {P : LocalJet F} {v : ℕ}
    (hSupport : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    (hDegree : ∀ m ∈ (localIndex2A P).support, m 0 ≤ 1)
    (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (MvPolynomial.C (Polynomial.X ^ (v-2)) : LocalJet F) ∣ localIndex2A P := by
  rw [show v - 2 = v - 1 - 1 by omega]
  exact unmatched_pow_of_sheared_pow (fun _ hm => sliceLocal_ZE_free 0 1 P hm) hDegree
    (localIndex2A_ord_dvd hSupport hv)

theorem localIndex2F_two_support_bound {P : LocalJet F}
    (hA : ∀ m ∈ (localIndex2A P).support, m 0 ≤ 3)
    (hC : ∀ m ∈ (localIndex2C P).support, m 0 ≤ 2) :
    ∀ m ∈ (localIndex2F 2 P).support, m 1 = 0 ∧ m 2 = 0 ∧ m 0 ≤ 1 := by
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  have hFree : m 1 = 0 ∧ m 2 = 0 := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with ha | hc
    · exact hasseQ_ZE_free 2 (fun _ hx => sliceLocal_ZE_free 0 1 P hx) m ha
    · exact hasseQ_ZE_free 1 (fun _ hx => sliceLocal_ZE_free 2 0 P hx) m hc
  refine ⟨hFree.1,hFree.2,?_⟩
  by_contra hm1
  have hAz : (localIndex2A P).coeff (jetMon3 (m 0 + 2) (m 1) (m 2)) = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro h
    have h' := hA _ h
    simp [jetMon3] at h'
    omega
  have hCz : (localIndex2C P).coeff (jetMon3 (m 0 + 1) (m 1) (m 2)) = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro h
    have h' := hC _ h
    simp [jetMon3] at h'
    omega
  apply hnz
  simp only [localIndex2F, MvPolynomial.coeff_add, coeff_hasseQ, hAz,
    show 2 - 1 = 1 by decide, hCz, mul_zero, add_zero]

theorem localIndex2F_two_unmatched_pow {P : LocalJet F} {v : ℕ}
    (hSupport : ∀ m ∈ P.support, m 1 + 2 * m 2 ≤ 2 ∧ m 2 ≤ 1)
    (hA : ∀ m ∈ (localIndex2A P).support, m 0 ≤ 3)
    (hC : ∀ m ∈ (localIndex2C P).support, m 0 ≤ 2)
    (hv : (MvPolynomial.C (Polynomial.X ^ v) : LocalJet F) ∣ localShear F P) :
    (MvPolynomial.C (Polynomial.X ^ (psiIndex2 v 2 - 1)) : LocalJet F) ∣ localIndex2F 2 P := by
  have hF := localIndex2F_two_support_bound hA hC
  exact unmatched_pow_of_sheared_pow
    (fun m hm => ⟨(hF m hm).1, (hF m hm).2.1⟩) (fun m hm => (hF m hm).2.2)
    (localIndex2F_ord_dvd hSupport (by decide : 1 ≤ 2) hv)

theorem evalAt2_unmatched_pow_of_affine_forward {P : Source2}
    (α w : L) (v : ℕ) (p0 p1 : Polynomial SeedPoly)
    (hP : P = MvPolynomial.C p0 + MvPolynomial.C p1 * MvPolynomial.X 0)
    (hDiv : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ v) :
      RawSource2) ∣ forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1)
        (Polynomial.C (algebraMap L SeedField w)) P)
    (z : K) (S : Polynomial K) :
    (Polynomial.X - Polynomial.C α) ^ (v-1) ∣ evalAt2 P z S := by
  cases v with
  | zero => simpa using one_dvd (evalAt2 P z S)
  | succ v =>
    set t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    set q : Polynomial SeedPoly := Polynomial.X - Polynomial.C (MvPolynomial.C α)
    set lift : Polynomial SeedField := Polynomial.C (algebraMap L SeedField w)
    set q0 := p0.map (algebraMap SeedPoly SeedField)
    set q1 := p1.map (algebraMap SeedPoly SeedField)
    let fw := forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) lift
    have hC (g : Polynomial SeedPoly) :
        fw (MvPolynomial.C g) = MvPolynomial.C (g.map (algebraMap SeedPoly SeedField)) := by
      unfold fw forward2Gen
      exact MvPolynomial.eval₂Hom_C _ _ _
    have hX : fw (MvPolynomial.X 0) =
        MvPolynomial.C t * MvPolynomial.X 0 + MvPolynomial.C lift := by
      have hX0 : fw (MvPolynomial.X 0) = MvPolynomial.C
          (((Polynomial.X - Polynomial.C α) ^ 1).map (algebraMap L SeedField)) *
          MvPolynomial.X 0 + MvPolynomial.C lift := by
        unfold fw forward2Gen
        exact MvPolynomial.eval₂Hom_X' _ _ _
      simpa [t] using hX0
    change (MvPolynomial.C (t ^ (v+1)) : RawSource2) ∣ fw P at hDiv
    rw [hP, map_add, map_mul, hC, hC, hX] at hDiv
    let atZero := MvPolynomial.eval₂Hom (RingHom.id (Polynomial SeedField)) ![0, 0, 0]
    let atOne := MvPolynomial.eval₂Hom (RingHom.id (Polynomial SeedField)) ![1, 0, 0]
    have hAtZero : t ^ (v+1) ∣ q0 + q1 * lift := by
      simpa [atZero, q0, q1] using map_dvd atZero hDiv
    have hAtOne : t ^ (v+1) ∣ q0 + q1 * (t+lift) := by
      simpa [atOne, q0, q1] using map_dvd atOne hDiv
    have hProd := dvd_sub hAtOne hAtZero
    rw [show q0 + q1 * (t+lift) - (q0 + q1 * lift) = t*q1 by ring,
      pow_succ'] at hProd
    have hQ1 : t ^ v ∣ q1 := (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero _)).mp hProd
    have hPow : t ^ v ∣ t ^ (v+1) := ⟨t, pow_succ t v⟩
    have hQ0 := dvd_sub (hPow.trans hAtZero) (dvd_mul_of_dvd_left hQ1 lift)
    rw [add_sub_cancel_right] at hQ0
    have hMap : q.map (algebraMap SeedPoly SeedField) = t := by
      simp [q,t]
      rfl
    have hMono : (q ^ v).Monic := (Polynomial.monic_X_sub_C _).pow _
    have hDesc (g : Polynomial SeedPoly) (hg : t^v ∣ g.map (algebraMap SeedPoly SeedField)) :
        (Polynomial.X - Polynomial.C α) ^ v ∣ g.map (evalSeedAt z) := by
      have hgMap : (q^v).map (algebraMap SeedPoly SeedField) ∣
          g.map (algebraMap SeedPoly SeedField) := by
        simpa [Polynomial.map_pow,hMap] using hg
      have hgDvd : q^v ∣ g := (Polynomial.map_dvd_map _
        (IsFractionRing.injective SeedPoly SeedField) hMono).mp hgMap
      simpa [q, evalSeedAt] using Polynomial.map_dvd (evalSeedAt z) hgDvd
    rw [show v + 1 - 1 = v by omega, hP]
    change _ ∣ MvPolynomial.eval₂Hom _ _
      (MvPolynomial.C p0 + MvPolynomial.C p1 * MvPolynomial.X 0)
    rw [map_add,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    exact dvd_add (hDesc _ hQ0) (dvd_mul_of_dvd_left (hDesc _ hQ1) _)

theorem source_affine_of_support {P : Source2}
    (hP : ∀ m ∈ P.support, m 1 = 0 ∧ m 2 = 0 ∧ m 0 ≤ 1) :
    P = MvPolynomial.C (P.coeff 0) +
      MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 := by
  classical
  let e : Fin 3 →₀ ℕ := Finsupp.single 0 1
  have hSub : P.support ⊆ {0,e} := by
    intro m hm
    obtain ⟨h1,h2,h0⟩ := hP m hm
    obtain h | h : m 0 = 0 ∨ m 0 = 1 := by omega
    · have he : m = 0 := by ext j; fin_cases j <;> simp [h,h1,h2]
      simp [he]
    · have he : m = e := by ext j; fin_cases j <;> simp [e,h,h1,h2]
      simp [he]
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [Finset.sum_subset hSub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero])]
  have hne : (0 : Fin 3 →₀ ℕ) ≠ e := by
    intro h
    have he := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
    simp [e] at he
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
    MvPolynomial.monomial_zero', MvPolynomial.C_mul_X_eq_monomial]

theorem source_index2F_two_affine_support {a : ℕ} {θ : Source2}
    (hRect : θ ∈ TriRectAmbient 4 2 2 1 a 0) :
    ∀ m ∈ (index2F 2 θ).support, m 1 = 0 ∧ m 2 = 0 ∧ m 0 ≤ 1 := by
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  obtain ⟨b,hb⟩ := Polynomial.support_nonempty.mpr hnz
  obtain ⟨seed,hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
  have hs' : coeffAt2 (index2F 2 θ) m b seed ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  obtain ⟨_,h1,h2,_⟩ := index2F_support_bound 2 hRect m b seed hs'
  refine ⟨h1,h2,?_⟩
  change (((index2F 2 θ).coeff m).coeff b).coeff seed ≠ 0 at hs'
  rw [index2F, MvPolynomial.coeff_add, Polynomial.coeff_add, MvPolynomial.coeff_add] at hs'
  have hor : (((hasseY 2 (index2A θ)).coeff m).coeff b).coeff seed ≠ 0 ∨
      (((hasseY 1 (index2C θ)).coeff m).coeff b).coeff seed ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hs' (by rw [hn.1,hn.2,add_zero])
  rcases hor with h | h
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h
    have h' := right_ne_zero_of_mul h
    rw [index2A, coeff_sliceZE] at h'
    simp [jetMon3,h1,h2] at h'
    have hmem : TriSupport 4 2 2 1 (jetMon3 (m 0 + 2) 0 1) ∧ RectParam a 0 seed := by
      by_contra hnt
      exact h' (hRect _ _ _ hnt)
    have hDegree := hmem.1.1
    simp [jetMon3] at hDegree
    omega
  · rw [coeff_hasseY, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h
    have h' := right_ne_zero_of_mul h
    rw [index2C, coeff_sliceZE] at h'
    simp [jetMon3,h1,h2] at h'
    have hmem : TriSupport 4 2 2 1 (jetMon3 (m 0 + 1) 2 0) ∧ RectParam a 0 seed := by
      by_contra hnt
      exact h' (hRect _ _ _ hnt)
    have hDegree := hmem.1.1
    simp [jetMon3] at hDegree
    omega

theorem source_index2A_affine_of_F1_F2_zero {a : ℕ} {θ : Source2}
    (hRect : θ ∈ TriRectAmbient 4 2 2 1 a 0)
    (hF1 : index2F 1 θ = 0) (hF2 : index2F 2 θ = 0) (h3 : (3 : SeedField) ≠ 0) :
    ∀ m ∈ (index2A θ).support, m 1 = 0 ∧ m 2 = 0 ∧ m 0 ≤ 1 := by
  have hLift : ∀ m, m ∈ (toLocalSF (index2A θ)).support ↔ m ∈ (index2A θ).support := by
    intro m
    simp only [MvPolynomial.mem_support_iff, toLocalSF, MvPolynomial.coeff_map,
      Polynomial.coe_mapRingHom, ne_eq]
    have hinj := Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
    rw [← Polynomial.map_zero (algebraMap SeedPoly SeedField), hinj.eq_iff]
  have hSrc : ∀ m ∈ (index2A θ).support, m 0 ≤ 3 ∧ m 1 = 0 ∧ m 2 = 0 := by
    intro m hm
    obtain ⟨b,hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨seed,hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    obtain ⟨h0,h1,h2,_⟩ := index2A_support_bound hRect m b seed (MvPolynomial.mem_support_iff.mp hs)
    exact ⟨h0,h1,h2⟩
  have hA : ∀ m ∈ (localIndex2A (toLocalSF θ)).support, m 0 ≤ 3 := by
    intro m hm
    rw [← toLocalSF_index2A] at hm
    exact (hSrc m ((hLift m).mp hm)).1
  have h1 : localIndex2F 1 (toLocalSF θ) = 0 := by rw [← toLocalSF_index2F, hF1, map_zero]
  have h2 : localIndex2F 2 (toLocalSF θ) = 0 := by rw [← toLocalSF_index2F, hF2, map_zero]
  intro m hm
  have hSup := (hLift m).mpr hm
  rw [toLocalSF_index2A] at hSup
  exact ⟨(hSrc m hm).2.1, (hSrc m hm).2.2,
    localIndex2A_degree_one_of_F1_F2_zero hA h1 h2 h3 m hSup⟩

theorem index2F_two_unmatched_dvd {a : ℕ} {θ : Source2}
    (hRect : θ ∈ TriRectAmbient 4 2 2 1 a 0) (α w : L) (z : K) (S : Polynomial K) :
    (Polynomial.X - Polynomial.C α) ^
        (psiIndex2 (localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ) 2 - 1) ∣
      evalAt2 (index2F 2 θ) z S := by
  apply evalAt2_unmatched_pow_of_affine_forward α w _
  · exact source_affine_of_support (source_index2F_two_affine_support hRect)
  · exact index2_ord_dvd_F (by decide : 1 ≤ 2) hRect α w

theorem index2A_unmatched_dvd_of_F1_F2_zero {a : ℕ} {θ : Source2}
    (hRect : θ ∈ TriRectAmbient 4 2 2 1 a 0)
    (hF1 : index2F 1 θ = 0) (hF2 : index2F 2 θ = 0) (h3 : (3 : SeedField) ≠ 0)
    (α w : L) (z : K) (S : Polynomial K) :
    (Polynomial.X - Polynomial.C α) ^
        (localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ - 2) ∣
      evalAt2 (index2A θ) z S := by
  rw [show localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ - 2 =
    (localVal α 1 (Polynomial.C (algebraMap L SeedField w)) θ - 1) - 1 by omega]
  apply evalAt2_unmatched_pow_of_affine_forward α w _
  · exact source_affine_of_support (source_index2A_affine_of_F1_F2_zero hRect hF1 hF2 h3)
  · exact index2_ord_dvd_A hRect α w

#print axioms unmatched_pow_of_sheared_pow
#print axioms localIndex2A_unmatched_pow_of_degree_one
#print axioms localIndex2A_degree_one_of_F1_F2_zero
#print axioms localIndex2F_two_unmatched_pow
#print axioms evalAt2_unmatched_pow_of_affine_forward
#print axioms index2F_two_unmatched_dvd
#print axioms index2A_unmatched_dvd_of_F1_F2_zero

end Koala7000.Anchor25Q
