import ProximityPrize.SubmissionLower.Anchor25QCodimSimple

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet LocalTri localShear localTrunc
  coeff_localTrunc localOrdContact triOrdContact_finrank_eq localCenter)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank
  singleBlockPoleSpace singleSlice_pole_codim_le_of_simple)
open scoped Polynomial BigOperators

/-! ### 4. Repeated-Pole (`e ≥ 2`) Local Quotient Codimension Bound -/

/-- `shiftJetAut c` preserves `TriSupport D w w u` (every monomial in the image has smaller or equal
degree, derivative index, and `E`-degree). -/
lemma shiftJetAut_preserves_triSupport {F : Type} [Field F] (c : Polynomial F) {D w u : ℕ}
    {P : LocalJet F} (hP : ∀ m ∈ P.support, TriSupport D w w u m) :
    ∀ m ∈ (shiftJetAut c P).support, TriSupport D w w u m := by
  classical
  have hmul (A B : LocalJet F) (dA tA uA wA dB tB uB wB : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ dA ∧ m 1 + m 2 ≤ tA ∧ m 2 ≤ uA ∧ m 1 + 2 * m 2 ≤ wA)
      (hB : ∀ m ∈ B.support, m 0 + m 1 + m 2 ≤ dB ∧ m 1 + m 2 ≤ tB ∧ m 2 ≤ uB ∧ m 1 + 2 * m 2 ≤ wB) :
      ∀ m ∈ (A * B).support,
        m 0 + m 1 + m 2 ≤ dA + dB ∧ m 1 + m 2 ≤ tA + tB ∧ m 2 ≤ uA + uB ∧ m 1 + 2 * m 2 ≤ wA + wB := by
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul A B hm)
    have h1 := hA a ha; have h2 := hB b hb; simp only [Finsupp.add_apply]; omega
  have hpow (A : LocalJet F) (dA tA uA wA k : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ dA ∧ m 1 + m 2 ≤ tA ∧ m 2 ≤ uA ∧ m 1 + 2 * m 2 ≤ wA) :
      ∀ m ∈ (A ^ k).support,
        m 0 + m 1 + m 2 ≤ k * dA ∧ m 1 + m 2 ≤ k * tA ∧ m 2 ≤ k * uA ∧ m 1 + 2 * m 2 ≤ k * wA := by
    induction k with
    | zero =>
      intro m hm; rw [pow_zero] at hm
      have h0 : m = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
      subst h0; simp
    | succ k ih =>
      rw [pow_succ]; intro m hm
      have := hmul _ _ _ _ _ _ _ _ _ _ ih hA m hm
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC (p : Polynomial F) : ∀ m ∈ (MvPolynomial.C p : LocalJet F).support,
      m 0 + m 1 + m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 0 := by
    intro m hm
    have h0 : m = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
    subst h0; simp
  have hX (j : Fin 3) : ∀ m ∈ (MvPolynomial.X j : LocalJet F).support,
      m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ (if j = 0 then 0 else 1) ∧ m 2 ≤ (if j = 2 then 1 else 0) ∧ m 1 + 2 * m 2 ≤ j.1 := by
    intro m hm
    have h0 : m = Finsupp.single j 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
    subst h0
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  have hadd (A B : LocalJet F) (d0 t0 u0 w0 : ℕ)
      (hA : ∀ m ∈ A.support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0)
      (hB : ∀ m ∈ B.support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0) :
      ∀ m ∈ (A + B).support, m 0 + m 1 + m 2 ≤ d0 ∧ m 1 + m 2 ≤ t0 ∧ m 2 ≤ u0 ∧ m 1 + 2 * m 2 ≤ w0 := by
    intro m hm; rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h <;> [exact hA m h; exact hB m h]
  have hx0 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 0)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 0 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    exact hadd _ _ 1 0 0 0 (fun m hm => by have := hX 0 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  have hx1 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 1)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 1 ∧ m 2 ≤ 0 ∧ m 1 + 2 * m 2 ≤ 1 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact hadd _ _ 1 1 0 1 (fun m hm => by have := hX 1 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  have hx2 : ∀ m ∈ (shiftJetAut c (MvPolynomial.X 2)).support, m 0 + m 1 + m 2 ≤ 1 ∧ m 1 + m 2 ≤ 1 ∧ m 2 ≤ 1 ∧ m 1 + 2 * m 2 ≤ 2 := by
    simp only [shiftJetAut, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hadd _ _ 1 1 1 2 (fun m hm => by have := hX 2 m hm; simp at this; omega) (fun m hm => by have := hC _ m hm; omega)
  intro m hm
  rw [P.as_sum, map_sum] at hm
  obtain ⟨m0, hm0, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have htri := hP m0 hm0
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
    map_mul, map_mul, map_pow, map_pow, map_pow] at hm'
  have hC0 : shiftJetAut c (MvPolynomial.C (P.coeff m0)) = MvPolynomial.C (P.coeff m0) := (shiftJetAut c).commutes _
  rw [hC0] at hm'
  have h01 := hmul _ _ _ _ _ _ _ _ _ _ (hpow _ 1 0 0 0 (m0 0) hx0) (hpow _ 1 1 0 1 (m0 1) hx1)
  have h012 := hmul _ _ _ _ _ _ _ _ _ _ h01 (hpow _ 1 1 1 2 (m0 2) hx2)
  have hbd := hmul _ _ _ _ _ _ _ _ _ _ (hC (P.coeff m0)) h012 m hm'
  unfold TriSupport at htri ⊢; exact ⟨by omega, by omega, by omega, by omega⟩

/-- Lower rank bound for `fwdLocal F e c` modulo `X^P` on `LocalTri F P D2 w2 w2 u2`, yielding
`K_0 = P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2` standard basis monomials whose
images mod `X^P` are `F`-linearly independent. -/
lemma exists_indep_monomials_fwdLocal {F : Type} [Field F] (e P D2 w2 u2 : ℕ) (c : Polynomial F) :
    let S2 := triSupportFinset D2 w2 w2 u2
    let Idx2 := S2 × Fin P
    let K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
    ∃ (pick : Fin K0 → Idx2),
      LinearIndependent F (fun k : Fin K0 =>
        localTrunc F P (fwdLocal F e c (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))) := by
  classical
  set S2 := triSupportFinset D2 w2 w2 u2
  let Idx2 := S2 × Fin P
  let fromVec (v : S2 → Polynomial F) : LocalJet F := ∑ m : S2, MvPolynomial.monomial m.1 (v m)
  let toVec (Q : LocalJet F) : S2 → Polynomial F := fun m => Q.coeff m.1
  have hpres_mon (m : S2) : ∀ m' ∈ (fwdLocal F e 0 (MvPolynomial.monomial m.1 (1 : Polynomial F))).support, m' ∈ S2 := by
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e m.1
    rw [hR_eq]; intro m' hm'
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
    · have : m' = m.1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
      subst this; exact m.2
    · have h1 := hR m' h2; have hm_tri := mem_triSupportFinset.mp m.2
      rw [mem_triSupportFinset]; unfold TriSupport at hm_tri ⊢; unfold grade2 jetOrder2 at h1; omega
  have hpres (v : S2 → Polynomial F) : ∀ m' ∈ (fwdLocal F e 0 (fromVec v)).support, m' ∈ S2 := by
    intro m' hm'; dsimp only [fromVec] at hm'; rw [map_sum] at hm'
    obtain ⟨m, _, hm1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
    rw [show MvPolynomial.monomial m.1 (v m) = MvPolynomial.C (v m) * MvPolynomial.monomial m.1 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, show fwdLocal F e 0 (MvPolynomial.C (v m)) = MvPolynomial.C (v m) by simp [fwdLocal]] at hm1
    have hsub : (MvPolynomial.C (v m) * fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support ⊆
        (fwdLocal F e 0 (MvPolynomial.monomial m.1 1)).support := fun d hd => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
    exact hpres_mon m m' (hsub hm1)
  let T : (S2 → Polynomial F) →ₗ[Polynomial F] (S2 → Polynomial F) :=
    { toFun := fun v => toVec (fwdLocal F e 0 (fromVec v))
      map_add' := fun x y => by
        ext m; have h1 : fromVec (x + y) = fromVec x + fromVec y := by simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
        simp [toVec, h1, map_add]
      map_smul' := fun r x => by
        ext m; have h1 : fromVec (r • x) = MvPolynomial.C r * fromVec x := by simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
        simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
  have hsingle (i : S2) : fromVec (Pi.single i 1) = MvPolynomial.monomial i.1 1 := by
    dsimp only [fromVec]; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hdiag (i : S2) : T (Pi.single i 1) i = Polynomial.X ^ (e * grade2 i.1) := by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, toVec]; rw [hsingle i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl]
    have hR0 : R.coeff i.1 = 0 := by
      by_contra hnz; have := (hR i.1 (MvPolynomial.mem_support_iff.mpr hnz)).2.1; omega
    rw [hR0, add_zero]
  have hlower (i j : S2) (hne : j ≠ i) (hle : jetOrder2 i.1 ≤ jetOrder2 j.1) : T (Pi.single i 1) j = 0 := by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, toVec]; rw [hsingle i]
    obtain ⟨R, hR_eq, hR⟩ := fwdLocal_zero_monomial_tri F e i.1
    rw [hR_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h.symm)), zero_add]
    by_contra hnz; have := (hR j.1 (MvPolynomial.mem_support_iff.mpr hnz)).2.1; omega
  have hker_bd := ((triangular_poly_map_bounds F (fun m : S2 => jetOrder2 m.1) (fun m : S2 => e * grade2 m.1) T hdiag hlower).2 P).1
  let modP (v : S2 → Polynomial F) : S2 → Fin P → F := fun m a => (v m).coeff a.1
  let TP : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F) :=
    { toFun := fun v => modP (T (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (v m a)))
      map_add' := fun x y => by
        ext m a
        have hfun : (fun m => ∑ a : Fin P, Polynomial.monomial a.1 ((x + y) m a)) =
            (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (x m a)) + (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (y m a)) := by
          funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        dsimp only [modP]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
      map_smul' := fun r x => by
        ext m a
        have hfun : (fun m => ∑ a : Fin P, Polynomial.monomial a.1 ((r • x) m a)) =
            Polynomial.C r • (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (x m a)) := by
          funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
        dsimp only [modP]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
  -- Define `Mc : (S2 → Fin P → F) →ₗ[F] LocalJet F` sending `v ↦ localTrunc F P (fwdLocal F e c (liftV v))`!
  let liftV : (S2 → Fin P → F) →ₗ[F] LocalJet F :=
    { toFun := fun v => fromVec (fun m => ∑ a : Fin P, Polynomial.monomial a.1 (v m a))
      map_add' := fun x y => by
        dsimp only [fromVec]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Pi.add_apply, ← map_add (MvPolynomial.monomial m.1), ← Finset.sum_add_distrib, map_add (Polynomial.monomial _)]
      map_smul' := fun r x => by
        dsimp only [fromVec]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [RingHom.id_apply]; apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro k
        simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, Polynomial.coeff_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp
        · simp }
  let Mc : (S2 → Fin P → F) →ₗ[F] LocalJet F :=
    (localTrunc F P).comp (((fwdLocal F e c).restrictScalars F).toLinearMap.comp liftV)
  -- Define shift automorphism `Sc : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F)` via `shiftJetAut c` mod `X^P`!
  let toCoord (Q : LocalJet F) : S2 → Fin P → F := fun m a => (Q.coeff m.1).coeff a.1
  let Sc (d_poly : Polynomial F) : (S2 → Fin P → F) →ₗ[F] (S2 → Fin P → F) :=
    { toFun := fun v => toCoord (shiftJetAut d_poly (liftV v))
      map_add' := fun x y => by ext m a; simp [toCoord, map_add]
      map_smul' := fun r x => by
        ext m a; dsimp only [toCoord]
        have hsc : shiftJetAut d_poly (r • liftV x) = r • shiftJetAut d_poly (liftV x) :=
          map_smul ((shiftJetAut d_poly).restrictScalars F) r (liftV x)
        rw [map_smul, hsc, MvPolynomial.coeff_smul, Polynomial.coeff_smul]; rfl }
  have hSc_comp (d1 d2 : Polynomial F) (v : S2 → Fin P → F) :
      Sc d1 (Sc d2 v) = Sc (d1 + d2) v := by
    funext m a
    dsimp only [Sc, LinearMap.coe_mk, AddHom.coe_mk, toCoord]
    have hdiff : (MvPolynomial.C (Polynomial.X ^ P) : LocalJet F) ∣
        liftV (toCoord (shiftJetAut d2 (liftV v))) - shiftJetAut d2 (liftV v) := by
      rw [← localTrunc_eq_zero_iff, map_sub, sub_eq_zero]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [coeff_localTrunc, coeff_localTrunc]
      split_ifs with hb
      · by_cases hd : d ∈ S2
        · dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨d, hd⟩]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hb⟩]
            · simp [toCoord]
            · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ d from fun h => hk (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · have hnot : d ∉ (shiftJetAut d2 (liftV v)).support := fun hmem => by
            apply hd; rw [mem_triSupportFinset]
            refine shiftJetAut_preserves_triSupport d2 (fun m0 hm0 => ?_) d hmem
            by_contra hnt; apply MvPolynomial.mem_support_iff.mp hm0
            dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ m0 from fun h => hnt (mem_triSupportFinset.mp (h ▸ k.2)))]
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
          dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => by
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ d from fun h => hd (h ▸ k.2)), Polynomial.coeff_zero]
      · rfl
    have hsh_dvd := map_dvd (shiftJetAut d1).toRingHom hdiff
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub] at hsh_dvd
    rw [show shiftJetAut d1 (MvPolynomial.C (Polynomial.X ^ P)) = MvPolynomial.C (Polynomial.X ^ P) from
      (shiftJetAut d1).commutes _] at hsh_dvd
    have h0 := congrArg (fun Q : LocalJet F => (Q.coeff m.1).coeff a.1) ((localTrunc_eq_zero_iff P _).mpr hsh_dvd)
    rw [coeff_localTrunc, if_pos a.2, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
      MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, sub_eq_zero] at h0
    change ((shiftJetAut d1 (liftV (toCoord (shiftJetAut d2 (liftV v))))).coeff m.1).coeff a.1 = _
    rw [h0, shiftJetAut_comp]
  have hSc_zero (v : S2 → Fin P → F) : Sc 0 v = v := by
    funext m a; dsimp only [Sc, LinearMap.coe_mk, AddHom.coe_mk, toCoord]
    rw [shiftJetAut_zero]
    dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ m.1 from fun h => hk (Subtype.ext h)]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hSc_bij : Function.Bijective (Sc c) :=
    Function.bijective_iff_has_inverse.mpr ⟨Sc (-c),
      fun v => by rw [hSc_comp, neg_add_cancel, hSc_zero],
      fun v => by rw [hSc_comp, add_neg_cancel, hSc_zero]⟩
  -- `toCoord ∘ Mc = TP ∘ Sc c`, so `finrank (range Mc) ≥ finrank (range (TP ∘ Sc c)) = finrank (range TP) ≥ K0`!
  have hfactor (v : S2 → Fin P → F) : toCoord (Mc v) = TP (Sc c v) := by
    funext m a
    dsimp only [toCoord, Mc, TP, Sc, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      AlgHom.coe_toLinearMap, AlgHom.coe_restrictScalars', modP, T, toVec]
    rw [coeff_localTrunc, if_pos a.2, fwdLocal_eq_comp_shift]
    have hdiff : (MvPolynomial.C (Polynomial.X ^ P) : LocalJet F) ∣
        liftV (toCoord (shiftJetAut c (liftV v))) - shiftJetAut c (liftV v) := by
      rw [← localTrunc_eq_zero_iff, map_sub, sub_eq_zero]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [coeff_localTrunc, coeff_localTrunc]
      split_ifs with hb
      · by_cases hd : d ∈ S2
        · dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨d, hd⟩]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hb⟩]
            · simp [toCoord]
            · intro k _ hk; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hk]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro k _ hk; simp [MvPolynomial.coeff_monomial, show k.1 ≠ d from fun h => hk (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · have hnot : d ∉ (shiftJetAut c (liftV v)).support := fun hmem => by
            apply hd; rw [mem_triSupportFinset]
            refine shiftJetAut_preserves_triSupport c (fun m0 hm0 => ?_) d hmem
            by_contra hnt; apply MvPolynomial.mem_support_iff.mp hm0
            dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ m0 from fun h => hnt (mem_triSupportFinset.mp (h ▸ k.2)))]
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
          dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => by
            rw [MvPolynomial.coeff_monomial, if_neg (show k.1 ≠ d from fun h => hd (h ▸ k.2)), Polynomial.coeff_zero]
      · rfl
    have hfd := map_dvd (fwdLocal F e 0).toRingHom hdiff
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub] at hfd
    rw [show fwdLocal F e 0 (MvPolynomial.C (Polynomial.X ^ P)) = MvPolynomial.C (Polynomial.X ^ P) from
      (fwdLocal F e 0).commutes _] at hfd
    have h0 := congrArg (fun Q : LocalJet F => (Q.coeff m.1).coeff a.1) ((localTrunc_eq_zero_iff P _).mpr hfd)
    rw [coeff_localTrunc, if_pos a.2, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
      MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero, sub_eq_zero] at h0
    exact h0.symm
  let toCoordLM : LocalJet F →ₗ[F] (S2 → Fin P → F) :=
    { toFun := toCoord
      map_add' := fun _ _ => by funext m a; simp [toCoord]
      map_smul' := fun _ _ => by funext m a; simp [toCoord, smul_eq_mul] }
  have hker_comp_dim : Module.finrank F (LinearMap.ker (TP.comp (Sc c))) = Module.finrank F (LinearMap.ker TP) := by
    let eK : LinearMap.ker (TP.comp (Sc c)) ≃ₗ[F] LinearMap.ker TP :=
      (LinearEquiv.ofBijective (Sc c) hSc_bij).submoduleMap (LinearMap.ker (TP.comp (Sc c))) |>.trans
        (LinearEquiv.ofEq _ _ (by
          ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.ofBijective_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; obtain ⟨x, rfl⟩ := hSc_bij.2 y; exact ⟨x, hy, rfl⟩))
    exact LinearEquiv.finrank_eq eK
  have hrk_Mc : P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2 ≤ Module.finrank F (LinearMap.range Mc) := by
    haveI : Module.Finite F (LinearMap.range Mc) := Module.Finite.range Mc
    have hmap_eq : Submodule.map toCoordLM (LinearMap.range Mc) = LinearMap.range (TP.comp (Sc c)) := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (hfactor v).symm⟩
      · rintro ⟨v, rfl⟩; exact ⟨Mc v, ⟨v, rfl⟩, hfactor v⟩
    have hle_rng : Module.finrank F (LinearMap.range (TP.comp (Sc c))) ≤ Module.finrank F (LinearMap.range Mc) := by
      rw [← hmap_eq]; exact Submodule.finrank_map_le toCoordLM (LinearMap.range Mc)
    have hrk := LinearMap.finrank_range_add_finrank_ker (TP.comp (Sc c))
    have hdom : Module.finrank F (S2 → Fin P → F) = P * triCount D2 w2 w2 u2 := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, smul_eq_mul, mul_one, S2, card_triSupportFinset, mul_comm]
    have hsum_deg : (∑ m : S2, e * grade2 m.1) = e * triDegreeSum D2 w2 w2 u2 := by
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_coe_sort S2 (fun m => grade2 m)]
      exact sum_deg_triSupportFinset D2 w2 w2 u2
    have hker_le : Module.finrank F (LinearMap.ker (TP.comp (Sc c))) ≤ e * triDegreeSum D2 w2 w2 u2 := by
      rw [hker_comp_dim]; exact hker_bd.trans_eq hsum_deg
    omega
  -- `range Mc` is spanned by the standard images `gen idx := Mc (Pi.single idx.1 (Pi.single idx.2 1))`!
  let gen (idx : Idx2) : LocalJet F :=
    localTrunc F P (fwdLocal F e c (MvPolynomial.monomial idx.1.1 (Polynomial.monomial idx.2.1 1)))
  have hgen_eq (idx : Idx2) : Mc (Pi.single idx.1 (Pi.single idx.2 1)) = gen idx := by
    dsimp only [Mc, gen, LinearMap.comp_apply, AlgHom.coe_toLinearMap, AlgHom.coe_restrictScalars']
    congr 2; dsimp only [liftV, LinearMap.coe_mk, AddHom.coe_mk, fromVec]
    rw [Finset.sum_eq_single idx.1]
    · rw [Pi.single_eq_same, Finset.sum_eq_single idx.2]
      · simp
      · intro a _ ha; simp [ha]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro m _ hm; simp [hm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hspan_gen : LinearMap.range Mc = Submodule.span F (Set.range gen) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ idx : Idx2, v idx.1 idx.2 • Pi.single idx.1 (Pi.single idx.2 (1 : F)) := by
        funext m a
        rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro m' _ hm'; refine Finset.sum_eq_zero fun b _ => by simp [hm']
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hv, map_sum]
      refine Submodule.sum_mem _ fun idx _ => ?_
      rw [map_smul, hgen_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩; exact ⟨_, hgen_eq idx⟩
  -- Extract a linearly independent subset `t ⊆ Set.range gen` spanning `range Mc`, hence `|t| = finrank (range Mc) ≥ K0`!
  obtain ⟨t, ht_sub, hts_span, ht_li⟩ := exists_linearIndependent F (Set.range gen)
  have ht_fin : t.Finite := (Set.finite_range gen).subset ht_sub
  let tFin : Finset (LocalJet F) := ht_fin.toFinset
  have hspan_t : Submodule.span F (t : Set (LocalJet F)) = LinearMap.range Mc := by
    rw [hspan_gen, hts_span]
  haveI : Module.Finite F (LinearMap.range Mc) := Module.Finite.range Mc
  have hcard_t : tFin.card = Module.finrank F (LinearMap.range Mc) := by
    haveI : Fintype t := ht_fin.fintype
    let tElem (y : t) : LinearMap.range Mc := ⟨y.1, hspan_t ▸ Submodule.subset_span y.2⟩
    have ht_li_r : LinearIndependent F tElem := ht_li.of_comp (LinearMap.range Mc).subtype
    let bT : Module.Basis t F (LinearMap.range Mc) := Module.Basis.mk ht_li_r ?_
    · have : Module.finrank F (LinearMap.range Mc) = Fintype.card t :=
        Module.finrank_eq_card_basis bT
      have hcard_eq : tFin.card = Fintype.card t := by
        simpa [tFin] using (Set.toFinset_card t).symm
      rw [hcard_eq, ← this]
    · rintro ⟨x, hx⟩ _
      have hx' : x ∈ Submodule.span F (t : Set (LocalJet F)) := hspan_t.symm ▸ hx
      have hsub_eq : Submodule.map (LinearMap.range Mc).subtype (Submodule.span F (Set.range tElem)) =
          Submodule.span F (t : Set (LocalJet F)) := by
        rw [Submodule.map_span]; congr 1; ext z
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, tElem]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact y.2
        · intro hz; exact ⟨⟨z, hspan_t ▸ Submodule.subset_span hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      have hmem : (LinearMap.range Mc).subtype ⟨x, hx⟩ ∈ Submodule.map (LinearMap.range Mc).subtype
          (Submodule.span F (Set.range tElem)) := by
        rw [hsub_eq]; exact hx'
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      simpa [this] using hy
  set K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
  have hK0_le : K0 ≤ tFin.card := by omega
  let eT : Fin tFin.card ≃ tFin := (Fintype.equivFinOfCardEq (Fintype.card_coe tFin)).symm
  have hpre_t : ∀ k : Fin K0, ∃ idx : Idx2, gen idx = (eT ⟨k.1, by omega⟩).1 := fun k =>
    ht_sub (ht_fin.mem_toFinset.mp (eT ⟨k.1, by omega⟩).2)
  choose pick hpick using hpre_t
  refine ⟨pick, ?_⟩
  have heq_fun : (fun k : Fin K0 => gen (pick k)) = (fun y : t => y.1) ∘ (fun k : Fin K0 => ⟨(eT ⟨k.1, by omega⟩).1, ht_fin.mem_toFinset.mp (eT ⟨k.1, by omega⟩).2⟩) := by
    funext k; exact hpick k
  rw [show (fun k : Fin K0 => localTrunc F P (fwdLocal F e c (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))) =
    (fun k : Fin K0 => gen (pick k)) from rfl, heq_fun]
  refine ht_li.comp _ ?_
  intro k1 k2 heq
  dsimp only at heq
  have h1 : eT ⟨k1.1, by omega⟩ = eT ⟨k2.1, by omega⟩ := Subtype.ext (congrArg (fun x : t => x.1) heq)
  have h2 := eT.injective h1
  exact Fin.ext (congrArg (fun x : Fin tFin.card => x.1) h2)

/-- **Repeated-Pole (`e ≥ 2`) Local Quotient Theorem:**
At a root `α` of `Dpole.block 0` with multiplicity `e` (`2 ≤ e < K1.p`, `(X - C α)^e ∣ Dpole.block 0`),
with `ν = localVal α e (singleLift 0 Crt) θ`, `d ≤ D`, `r ≤ w`, `h ≤ u`, `a ≤ A`, `D ≤ A`, `D + w ≤ L_cap`,
there exists an `L`-submodule `K_rep ≤ Source2` such that:
1. For every finite-dimensional `U ≤ TriRectAmbient D w w u A 0`:
   `finrank U - finrank (U ⊓ K_rep) ≤ e * ((A + 1) * (L_cap * yR - yN) + yJ) - (A + 1 - a) * ((e * L_cap - ν) * pR - e * pN)`.
2. Every `M ∈ K_rep ∩ TriRectAmbient D w w u A 0` satisfies `(X - C α)^(e * L_cap) ∣ evalAt2 M z S`
   at every `(z, S)` with `MarkResidues Dpole z S` and `evalAt2 θ z S = 0`. -/
theorem repeated_pole_quotient_codim_le {m e D w u A d r h a L_cap : ℕ}
    (he_lo : 2 ≤ e) (he_hi : e < K1.p)
    (hd : d ≤ D) (hr : r ≤ w) (hh : h ≤ u) (ha : a ≤ A) (hDA : D ≤ A) (hL : D + w ≤ L_cap)
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (α : L)
    (hdvdB : (Polynomial.X - Polynomial.C α) ^ e ∣ Dpole.block 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hν_le : localVal α e (singleLift 0 Crt) θ ≤ e * d + r) :
    let ν := localVal α e (singleLift 0 Crt) θ
    let yR : ℤ := triCount D w w u
    let yN : ℤ := triDegreeSum D w w u
    let yJ : ℤ := triDegSqSum D w w u
    let pR : ℤ := triCount (D - d) (w - r) (w - r) (u - h)
    let pN : ℤ := triDegreeSum (D - d) (w - r) (w - r) (u - h)
    ∃ K_rep : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U],
        U ≤ TriRectAmbient D w w u A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_rep : Submodule L Source2) : ℤ) ≤
          (e : ℤ) * (((A + 1 : ℕ) : ℤ) * ((L_cap : ℤ) * yR - yN) + yJ) -
          ((A + 1 - a : ℕ) : ℤ) * (((e * L_cap - ν : ℕ) : ℤ) * pR - (e : ℤ) * pN)) ∧
      (∀ M ∈ K_rep, M ∈ TriRectAmbient D w w u A 0 →
        ∀ {z : K} {S : Polynomial K},
          MarkResidues Dpole z S → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ (e * L_cap) ∣ evalAt2 M z S) := by
  classical
  dsimp only
  set ν := localVal α e (singleLift 0 Crt) θ
  set D2 := D - d
  set w2 := w - r
  set u2 := u - h
  set A2 := A - a
  set P := e * L_cap - ν
  -- Step 1: Build single-root `PoleData e` `D_α` with `block 0 = (X - C α)^e`, `block 1 = (X - C (α + 1))^e`!
  have hmon0 : ((Polynomial.X - Polynomial.C α) ^ e).Monic := (Polynomial.monic_X_sub_C α).pow e
  have hmon1 : ((Polynomial.X - Polynomial.C (α + 1)) ^ e).Monic := (Polynomial.monic_X_sub_C (α + 1)).pow e
  have hdeg0 : ((Polynomial.X - Polynomial.C α) ^ e).natDegree = e := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg1 : ((Polynomial.X - Polynomial.C (α + 1)) ^ e).natDegree = e := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hcop01 : IsCoprime ((Polynomial.X - Polynomial.C α) ^ e) ((Polynomial.X - Polynomial.C (α + 1)) ^ e) := by
    have hlin : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C (α + 1)) := by
      refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      intro h0; have : (1 : L) = 0 := by linear_combination -h0
      exact one_ne_zero this
    exact hlin.pow
  have hdet0 : IsCoprime (Dpole.offset 0 * Dpole.constant 0) ((Polynomial.X - Polynomial.C α) ^ e) :=
    (Dpole.determinant 0).of_isCoprime_of_dvd_right hdvdB
  let D_α : PoleData e :=
    ⟨![(Polynomial.X - Polynomial.C α) ^ e, (Polynomial.X - Polynomial.C (α + 1)) ^ e],
     ![Dpole.offset 0, 1],
     ![Dpole.constant 0, 1],
     ![Dpole.slope 0, 0],
     Fin.forall_fin_two.mpr ⟨hmon0, hmon1⟩,
     Fin.forall_fin_two.mpr ⟨hdeg0, hdeg1⟩,
     hcop01,
     Fin.forall_fin_two.mpr ⟨hdet0, by simpa using (isCoprime_one_left : IsCoprime (1 : Polynomial L) _)⟩⟩
  let Crt_α : CRTLift D_α := (P0_10_1.crt_lift D_α).some
  -- Step 2: Prove `(X - C (inc α))^e ∣ singleLift 0 Crt - singleLift 0 Crt_α`!
  have hlift_congr : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ e ∣
      singleLift 0 Crt - singleLift 0 Crt_α := by
    let inc : L →+* SeedField := algebraMap L SeedField
    let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
    let linPoly : Polynomial SeedField :=
      (Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc
    have hc1 := singleLift_zero_congr Crt
    have hc2 := singleLift_zero_congr Crt_α
    have hmap_dvd : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣ (Dpole.block 0).map inc := by
      simpa [inc] using Polynomial.map_dvd inc hdvdB
    have hd1 : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣
        linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc := hmap_dvd.trans hc1
    have hd2 : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣
        linPoly * singleLift 0 Crt_α + Polynomial.C z0 * (Dpole.offset 0).map inc := by
      simpa [D_α, inc, linPoly, z0] using hc2
    have hsub : (Polynomial.X - Polynomial.C (inc α)) ^ e ∣ linPoly * (singleLift 0 Crt - singleLift 0 Crt_α) := by
      have h := dvd_sub hd1 hd2
      have heq : linPoly * (singleLift 0 Crt - singleLift 0 Crt_α) =
          (linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc) -
          (linPoly * singleLift 0 Crt_α + Polynomial.C z0 * (Dpole.offset 0).map inc) := by ring
      rwa [heq]
    have hcop_lin : IsCoprime ((Polynomial.X - Polynomial.C (inc α)) ^ e) linPoly := by
      have hlin1 : IsCoprime (Polynomial.X - Polynomial.C (inc α)) linPoly := by
        refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have hbc_ne : (Dpole.constant 0).eval α ≠ 0 := by
          obtain ⟨u0, v0, huv⟩ := hdet0
          have hev := congrArg (Polynomial.eval α) huv
          have hpow0 : ((Polynomial.X - Polynomial.C α) ^ e).eval α = 0 := by
            rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hpow0, mul_zero, add_zero] at hev
          intro h0; simp [h0] at hev
        intro hev0
        simp only [linPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply] at hev0
        have heq_poly : MvPolynomial.C ((Dpole.constant 0).eval α) +
            MvPolynomial.X 0 * MvPolynomial.C ((Dpole.slope 0).eval α) = (0 : SeedPoly) :=
          IsFractionRing.injective SeedPoly SeedField (by
            simp only [map_add, map_mul, map_zero, ← IsScalarTower.algebraMap_apply L SeedPoly SeedField]
            exact hev0)
        have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : L))) heq_poly
        simp at h0; exact hbc_ne h0
      exact hlin1.pow_left
    exact hcop_lin.dvd_of_dvd_mul_left hsub
  have hν_eq : localVal α e (singleLift 0 Crt_α) θ = ν :=
    (localVal_eq_of_lift_congr α e (singleLift 0 Crt) (singleLift 0 Crt_α) hlift_congr θ).symm
  -- Step 3: Upper bound on `Q_rep := C_Sl ⧸ KerC` (diamond-free quotient of `Slice` by `KerSlice`) via `Plucker25P.singleSlice_pole_codim_le_of_simple` + `simple_g0_kernel_finrank_ge`!
  let Slice := SingleSeedSlice L 0 A (e * L_cap) D w w u
  let PoleSp := singleBlockPoleSpace Crt_α 0 L_cap 0
  let KerSlice : Submodule L Slice := Submodule.comap Slice.subtype PoleSp
  haveI : Module.Finite L Slice := Koala7000.Plucker.finite_singleSeedSlice L 0 A (e * L_cap) D w w u
  haveI : Module.Finite L KerSlice := finite_submodule_singleSeedSlice A (e * L_cap) D w u KerSlice
  obtain ⟨nSl, vSl, hvSl⟩ := Module.Finite.exists_fin (R := L) (M := Slice)
  let φSl : (Fin nSl → L) →ₗ[L] Slice := Fintype.linearCombination L vSl
  have hφSl : Function.Surjective φSl := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvSl]
  obtain ⟨C_Sl, hCSl⟩ := Submodule.exists_isCompl (LinearMap.ker φSl)
  have hφSl_bij : Function.Bijective (φSl.domRestrict C_Sl) := by
    constructor
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ LinearMap.ker φSl := by
        rw [LinearMap.mem_ker, show x.1 - y.1 = x.1 + (-1 : L) • y.1 by ext i; simp; ring,
          map_add, map_smul, show φSl x.1 = φSl y.1 from hxy,
          show φSl y.1 + (-1 : L) • φSl y.1 = (1 + (-1 : L)) • φSl y.1 by rw [add_smul, one_smul],
          add_neg_cancel, zero_smul]
      have hbot : x.1 - y.1 ∈ (LinearMap.ker φSl ⊓ C_Sl : Submodule L (Fin nSl → L)) := ⟨hsub, C_Sl.sub_mem x.2 y.2⟩
      rw [hCSl.inf_eq_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · intro u
      obtain ⟨x, rfl⟩ := hφSl u
      have hx : x ∈ (LinearMap.ker φSl ⊔ C_Sl : Submodule L (Fin nSl → L)) := by rw [hCSl.sup_eq_top]; trivial
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, ?_⟩
      change φSl c = φSl (k + c)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let eSl : C_Sl ≃ₗ[L] Slice := LinearEquiv.ofBijective (φSl.domRestrict C_Sl) hφSl_bij
  let KerC : Submodule L C_Sl := Submodule.comap eSl.toLinearMap KerSlice
  let Q_rep := C_Sl ⧸ KerC
  let mkQ_Sl : Slice →ₗ[L] Q_rep := KerC.mkQ.comp eSl.symm.toLinearMap
  have hmkQ_zero (x : Slice) : mkQ_Sl x = 0 ↔ x ∈ KerSlice := by
    change KerC.mkQ (eSl.symm x) = 0 ↔ x ∈ KerSlice
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp
  haveI : Module.Finite L Q_rep := Module.Finite.of_surjective KerC.mkQ (Submodule.mkQ_surjective _)
  have hQ_rep_dim : (Module.finrank L Q_rep : ℤ) ≤
      (e : ℤ) * (((A + 1 : ℕ) : ℤ) * ((L_cap : ℤ) * (triCount D w w u : ℤ) - (triDegreeSum D w w u : ℤ)) +
        (triDegSqSum D w w u : ℤ)) := by
    have hpl := singleSlice_pole_codim_le_of_simple (by omega : 0 < e) he_hi D_α Crt_α 0 A L_cap D w w u 0
      ((A + 1) * triDegreeSum D w w u - triDegSqSum D w w u)
      (fun a0 b0 c0 hb0 => simple_g0_kernel_finrank_ge K1_14_1_7.GenericField 0 A L_cap D w u hL hDA a0 b0 c0 hb0)
    have hker_eq : Module.finrank L KerSlice = Module.finrank L (Slice ⊓ PoleSp : Submodule L Source2) := by
      let eK : KerSlice ≃ₗ[L] (Slice ⊓ PoleSp : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hkerC_eq : Module.finrank L KerC = Module.finrank L KerSlice := by
      let eKC : KerC ≃ₗ[L] KerSlice :=
        { toFun := fun x => ⟨eSl x.1, x.2⟩
          map_add' := fun _ _ => Subtype.ext (map_add eSl _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul eSl _ _)
          invFun := fun y => ⟨eSl.symm y.1, by simp [KerC, Submodule.mem_comap]⟩
          left_inv := fun x => Subtype.ext (eSl.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eSl.apply_symm_apply y.1) }
      exact LinearEquiv.finrank_eq eKC
    have hq_add : Module.finrank L Q_rep + Module.finrank L KerSlice = Module.finrank L Slice := by
      have h0 := Submodule.finrank_quotient_add_finrank KerC
      rw [hkerC_eq, LinearEquiv.finrank_eq eSl] at h0
      exact h0
    have hge_J : triDegSqSum D w w u ≤ (A + 1) * triDegreeSum D w w u := by
      unfold triDegSqSum triDegreeSum; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      have : q * q * triLayerCount q w w u = q * (q * triLayerCount q w w u) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    have hge_N : triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hge_sub : (A + 1) * triDegreeSum D w w u - triDegSqSum D w w u ≤ (A + 1) * L_cap * triCount D w w u := by
      have : (A + 1) * triDegreeSum D w w u ≤ (A + 1) * (L_cap * triCount D w w u) := Nat.mul_le_mul_left _ hge_N
      have : (A + 1) * L_cap * triCount D w w u = (A + 1) * (L_cap * triCount D w w u) := by ring
      omega
    have hrew_nat : (A + 1) * L_cap * triCount D w w u - ((A + 1) * triDegreeSum D w w u - triDegSqSum D w w u) =
        (A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u := by
      zify [hge_J, hge_N, hge_sub]; ring
    rw [hrew_nat] at hpl
    change Module.finrank L Slice ≤
      e * ((A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u) +
        Module.finrank L (Slice ⊓ PoleSp : Submodule L Source2) at hpl
    rw [← hker_eq] at hpl
    have hle : Module.finrank L Q_rep ≤ e * ((A + 1) * (L_cap * triCount D w w u - triDegreeSum D w w u) + triDegSqSum D w w u) := by
      omega
    zify [hge_N] at hle
    exact hle
  -- Step 4: Global reduction map `redMod : TriRectAmbient D w w u A 0 →ₗ[L] Slice` reducing `X` mod `(X - C α)^(e * L_cap)`!
  let modPoly : Polynomial SeedPoly := ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)).map MvPolynomial.C
  have hmod_monic : modPoly.Monic := ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).map MvPolynomial.C
  have hmod_deg : modPoly.natDegree = e * L_cap := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 2) L), Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
  let redRaw (P0 : Source2) : Source2 := ∑ m ∈ P0.support, MvPolynomial.monomial m (P0.coeff m %ₘ modPoly)
  have hred_coeff (P0 : Source2) (m : Fin 3 →₀ ℕ) : (redRaw P0).coeff m = P0.coeff m %ₘ modPoly := by
    dsimp only [redRaw]; rw [MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P0.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hd; simp [MvPolynomial.coeff_monomial, hd]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ m from fun h => hm (h ▸ hd)]),
        MvPolynomial.notMem_support_iff.mp hm, Polynomial.zero_modByMonic]
  have hred_mem_Slice (P0 : Source2) (hP0 : P0 ∈ TriRectAmbient D w w u A 0) : redRaw P0 ∈ Slice := by
    intro m aX s0 hnz
    change (((redRaw P0).coeff m).coeff aX).coeff s0 ≠ 0 at hnz
    rw [hred_coeff] at hnz
    have hm_tri : TriSupport D w w u m := by
      by_contra hnt
      have h0 : P0.coeff m = 0 := by
        apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s'
        exact hP0 m b s' (fun hc => hnt hc.1)
      rw [h0, Polynomial.zero_modByMonic, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hnz
      exact hnz rfl
    have haX_lt : aX < e * L_cap := by
      by_contra hge
      have hne_rem : P0.coeff m %ₘ modPoly ≠ 0 := fun h0 => hnz (by rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply])
      have hlt_deg := Polynomial.degree_modByMonic_lt (P0.coeff m) hmod_monic
      have hnat_lt : (P0.coeff m %ₘ modPoly).natDegree < e * L_cap := by
        rw [← hmod_deg]
        exact (Polynomial.natDegree_lt_natDegree_iff hne_rem).mpr (by
          simpa [Polynomial.degree_eq_natDegree hmod_monic.ne_zero] using hlt_deg)
      exact hnz (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.coeff_zero, Finsupp.zero_apply])
    -- `modPoly` has constant-in-`z` coefficients (`MvPolynomial.C`), so `%ₘ modPoly` preserves `RectParam A 0`!
    have hs0_rect : RectParam A 0 s0 := by
      by_contra hnt
      let coeffPoly (f : Polynomial SeedPoly) : Polynomial L :=
        ∑ k ∈ f.support, Polynomial.monomial k ((f.coeff k).coeff s0)
      have hcp_coeff (f : Polynomial SeedPoly) (k : ℕ) : (coeffPoly f).coeff k = (f.coeff k).coeff s0 := by
        dsimp only [coeffPoly]; rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ∈ f.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
          · intro h'; exact (h' hk).elim
        · rw [Finset.sum_eq_zero (fun b hb => by simp [Polynomial.coeff_monomial, show b ≠ k from fun h => hk (h ▸ hb)]),
            Polynomial.notMem_support_iff.mp hk, MvPolynomial.coeff_zero, Finsupp.zero_apply]
      have hmod_comm (f : Polynomial SeedPoly) :
          coeffPoly (f %ₘ modPoly) =
            coeffPoly f %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) := by
        have hdm := Polynomial.modByMonic_add_div f modPoly
        let g : Polynomial L := coeffPoly (f /ₘ modPoly)
        let r : Polynomial L := coeffPoly (f %ₘ modPoly)
        have hmul_comm (H : Polynomial L) (q : Polynomial SeedPoly) :
            coeffPoly (H.map MvPolynomial.C * q) = H * coeffPoly q := by
          apply Polynomial.ext; intro k
          rw [hcp_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
          rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, hcp_coeff]
        have hlin_add (p q : Polynomial SeedPoly) :
            coeffPoly (p + q) = coeffPoly p + coeffPoly q := by
          apply Polynomial.ext; intro k; rw [hcp_coeff, Polynomial.coeff_add, MvPolynomial.coeff_add,
            Polynomial.coeff_add, hcp_coeff, hcp_coeff]
        have hsum : r + (Polynomial.X - Polynomial.C α) ^ (e * L_cap) * g = coeffPoly f := by
          dsimp only [r, g]; rw [← hmul_comm, ← hlin_add, hdm]
        have hr_deg : r.degree < ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)).degree := by
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.degree_zero,
              Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).ne_zero]
            exact WithBot.bot_lt_coe _
          · have hnat_r : r.natDegree ≤ (f %ₘ modPoly).natDegree := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
              rw [hcp_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, MvPolynomial.coeff_zero, Finsupp.zero_apply]
            have hne_f : f %ₘ modPoly ≠ 0 := fun h0 => hr0 (by
              dsimp only [r]; apply Polynomial.ext; intro k
              rw [hcp_coeff, h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero])
            have hlt_f : (f %ₘ modPoly).natDegree < e * L_cap := by
              have hlt := Polynomial.degree_modByMonic_lt f hmod_monic
              rw [← hmod_deg]
              exact (Polynomial.natDegree_lt_natDegree_iff hne_f).mpr (by
                simpa [Polynomial.degree_eq_natDegree hmod_monic.ne_zero] using hlt)
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree ((Polynomial.monic_X_sub_C α).pow (e * L_cap)).ne_zero,
              Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            exact_mod_cast lt_of_le_of_lt hnat_r hlt_f
        have hmod_eq : coeffPoly f %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) =
            r %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) :=
          Polynomial.modByMonic_eq_of_dvd_sub ((Polynomial.monic_X_sub_C α).pow (e * L_cap))
            ⟨g, by linear_combination hsum.symm⟩
        have hr_self : r %ₘ ((Polynomial.X - Polynomial.C α) ^ (e * L_cap)) = r :=
          (Polynomial.modByMonic_eq_self_iff ((Polynomial.monic_X_sub_C α).pow (e * L_cap))).mpr hr_deg
        exact (hmod_eq.trans hr_self).symm
      have hf0 : coeffPoly (P0.coeff m) = 0 := by
        apply Polynomial.ext; intro b; rw [hcp_coeff, Polynomial.coeff_zero]
        exact hP0 m b s0 (fun hc => hnt hc.2)
      have hc := congrArg (fun p : Polynomial L => p.coeff aX) (hmod_comm (P0.coeff m))
      rw [hcp_coeff, hf0, Polynomial.zero_modByMonic, Polynomial.coeff_zero] at hc
      exact hnz hc
    refine ⟨hm_tri, haX_lt, hs0_rect.1, ?_⟩
    have : otherBlock (0 : Fin 2) = 1 := rfl
    rw [this]; exact Nat.le_zero.mp hs0_rect.2
  have hred_sub_dvd (P0 : Source2) :
      (MvPolynomial.C (modPoly) : Source2) ∣ P0 - redRaw P0 := by
    refine ⟨∑ m ∈ P0.support, MvPolynomial.monomial m (P0.coeff m /ₘ modPoly), ?_⟩
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_sub, hred_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ P0.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        have hdm := Polynomial.modByMonic_add_div (P0.coeff m) modPoly
        linear_combination hdm.symm
      · intro d _ hd; simp [MvPolynomial.coeff_monomial, hd]
      · intro h'; exact (h' hm).elim
    · rw [Finset.sum_eq_zero (fun d hd => by simp [MvPolynomial.coeff_monomial, show d ≠ m from fun h => hm (h ▸ hd)]),
        mul_zero, MvPolynomial.notMem_support_iff.mp hm, Polynomial.zero_modByMonic, sub_zero]
  let redMap : TriRectAmbient D w w u A 0 →ₗ[L] Slice :=
    { toFun := fun M => ⟨redRaw M.1, hred_mem_Slice M.1 M.2⟩
      map_add' := fun P1 P2 => by
        apply Subtype.ext; apply MvPolynomial.ext; intro m
        change (redRaw (P1.1 + P2.1)).coeff m = (redRaw P1.1 + redRaw P2.1).coeff m
        rw [MvPolynomial.coeff_add, hred_coeff, hred_coeff, hred_coeff,
          MvPolynomial.coeff_add, Polynomial.add_modByMonic]
      map_smul' := fun c P1 => by
        apply Subtype.ext; apply MvPolynomial.ext; intro m
        change (redRaw (c • P1.1)).coeff m = (c • redRaw P1.1).coeff m
        rw [MvPolynomial.coeff_smul, hred_coeff, hred_coeff, MvPolynomial.coeff_smul]
        by_cases hc0 : c = 0
        · subst hc0; simp [Polynomial.zero_modByMonic]
        · have hsm_poly (f : Polynomial SeedPoly) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
            apply Polynomial.ext; intro n; apply MvPolynomial.ext; intro s'
            rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
          rw [hsm_poly, hsm_poly]
          set f := P1.1.coeff m
          have hdiv := Polynomial.modByMonic_add_div f modPoly
          have hdeg_r : (Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly)).degree < modPoly.degree := by
            rw [Polynomial.degree_C_mul (MvPolynomial.C_ne_zero.mpr hc0)]
            exact Polynomial.degree_modByMonic_lt f hmod_monic
          exact (Polynomial.div_modByMonic_unique (Polynomial.C (MvPolynomial.C c) * (f /ₘ modPoly))
            (Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly)) hmod_monic ⟨by
              calc Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly) + modPoly * (Polynomial.C (MvPolynomial.C c) * (f /ₘ modPoly))
                  = Polynomial.C (MvPolynomial.C c) * (f %ₘ modPoly + modPoly * (f /ₘ modPoly)) := by ring
                _ = Polynomial.C (MvPolynomial.C c) * f := by rw [hdiv], hdeg_r⟩).2 }
  -- Step 5: Pick `K0 = P * pR - e * pN` independent uncentered `L`-basis monomials `B_k` via `exists_indep_monomials_fwdLocal`!
  set c_sh : Polynomial SeedField :=
    (singleLift 0 Crt_α).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))
  set K0 := P * triCount D2 w2 w2 u2 - e * triDegreeSum D2 w2 w2 u2
  obtain ⟨pick, hpick_li⟩ := exists_indep_monomials_fwdLocal (F := SeedField) e P D2 w2 u2 c_sh
  -- Unshift each basis monomial `e_{m, a}` back by `X ↦ X - α` into `Source2` (`z₀, z₁`-free)!
  let shiftBackX : LocalJet L →+* LocalJet L :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C α)).toRingHom
  let B_src (k : Fin K0) : Source2 :=
    localJetToSource (shiftBackX (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)))
  have hB_rect (k : Fin K0) : B_src k ∈ TriRectAmbient D2 w2 w2 u2 0 0 := by
    intro m aX s0 hnot
    change coeffAt2 (localJetToSource _) m aX s0 = 0
    rw [coeffAt2_localJetToSource]
    split_ifs with hs0
    · subst hs0
      have hm_nt : ¬ TriSupport D2 w2 w2 u2 m := fun ht => hnot ⟨ht, by simp [RectParam]⟩
      have hne : m ≠ (pick k).1.1 := fun h => hm_nt (mem_triSupportFinset.mp (h ▸ (pick k).1.2))
      simp [shiftBackX, MvPolynomial.coeff_map, MvPolynomial.coeff_monomial, hne.symm]
    · rfl
  -- Cofactor map `allowMap : (Fin K0 × Fin (A2 + 1) → L) →ₗ[L] Q_rep` sending `(k, u0) ↦ KerSlice.mkQ (redMap (θ * z₀^u0 * B_src k))`!
  have hprod_mem (k : Fin K0) (u0 : Fin (A2 + 1)) :
      θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k ∈ TriRectAmbient D w w u A 0 := by
    intro m aX s0 hnot
    change (((θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k).coeff m).coeff aX).coeff s0 = 0
    rw [mul_assoc, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨e1, e2⟩ he12 => ?_
    rw [Finset.mem_antidiagonal] at he12; rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
    rw [Finset.mem_antidiagonal] at hs12
    by_cases h1 : TriSupport d r r h e1 ∧ RectParam a 0 s1
    · by_cases h2 : TriSupport D2 w2 w2 u2 e2 ∧ RectParam A2 0 s2
      · exfalso; apply hnot; rw [← he12, ← hs12]
        rcases h1 with ⟨⟨h1D, h1t, h1u, h1w⟩, ⟨h1a, h1b⟩⟩
        rcases h2 with ⟨⟨h2D, h2t, h2u, h2w⟩, ⟨h2a, h2b⟩⟩
        refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩⟩
      · have h0 : (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k).coeff e2).coeff b2).coeff s2 = 0 := by
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
          split_ifs with hle
          · rw [one_mul]; apply hB_rect k e2 b2 (s2 - Finsupp.single 0 u0.1)
            intro ⟨ht, hr0⟩; apply h2; refine ⟨ht, ?_, ?_⟩
            · have h0' := hr0.1; have hle0 := hle 0; simp at h0' hle0; omega
            · have h1' := hr0.2; simp at h1'; exact Nat.le_of_eq h1'
          · rfl
        rw [h0, mul_zero]
    · rw [show (((θ.coeff e1).coeff b1).coeff s1) = 0 from hθ_rect e1 b1 s1 h1, zero_mul]
  let allowElem (idx : Fin K0 × Fin (A2 + 1)) : TriRectAmbient D w w u A 0 :=
    ⟨θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1, hprod_mem idx.1 idx.2⟩
  let allowMap : (Fin K0 × Fin (A2 + 1) → L) →ₗ[L] Q_rep :=
    { toFun := fun v => mkQ_Sl (redMap (∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx))
      map_add' := fun v1 v2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  -- Prove `allowMap` is INJECTIVE using `hpick_li` + `t_pow_dvd_of_dvd_mul_of_not_dvd`!
  have hallow_inj : Function.Injective allowMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set Comb : TriRectAmbient D w w u A 0 := ∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx
    have hmem_ker : redMap Comb ∈ KerSlice := (hmkQ_zero _).mp hv
    have hpole_red : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (redRaw Comb.1) := by
      have h0 := hmem_ker 0 le_rfl
      change (MvPolynomial.C (((D_α.block 0).map (algebraMap L SeedField)) ^ L_cap) : RawSource2) ∣
          forward2Gen (D_α.block 0) (singleLift 0 Crt_α) (sourceHasse2 0 0 (redRaw Comb.1)) at h0
      have hhasse0 : sourceHasse2 0 0 (redRaw Comb.1) = redRaw Comb.1 := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        change coeffAt2 (sourceHasse2 0 0 (redRaw Comb.1)) m b s = coeffAt2 (redRaw Comb.1) m b s
        rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
        simp only [Finsupp.single_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]; rfl
      rw [hhasse0] at h0
      simpa [D_α, Polynomial.map_pow, pow_mul] using h0
    -- Since `modPoly ∣ Comb.1 - redRaw Comb.1`, `forward2Gen` also divides `Comb.1` by `(X - C α)^(e * L_cap)`!
    have hpole_Comb : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) Comb.1 := by
      have hdvd_diff : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (Comb.1 - redRaw Comb.1) := by
        obtain ⟨U, hU⟩ := hred_sub_dvd Comb.1
        rw [hU, map_mul]
        have hC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C modPoly) =
            MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C modPoly) = _
          rw [MvPolynomial.eval₂Hom_C]
          dsimp only [modPoly]
          simp [Polynomial.map_map, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
        rw [hC]; exact dvd_mul_right _ _
      have := dvd_add hdvd_diff hpole_red
      rw [← map_add, sub_add_cancel] at this; exact this
    -- Factor out `θ`: `Comb.1 = θ * ∑ k, C(C(p_k)) * B_src k`!
    let pk (k : Fin K0) : SeedPoly := ∑ u0 : Fin (A2 + 1), MvPolynomial.C (v (k, u0)) * MvPolynomial.X 0 ^ u0.1
    have hComb_eq : Comb.1 = θ * ∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k := by
      dsimp only [Comb]; rw [Submodule.coe_sum, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpk_C : (MvPolynomial.C (Polynomial.C (pk k)) : Source2) =
          ∑ u0 : Fin (A2 + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.C (v (k, u0)))) *
            MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) := by
        dsimp only [pk]; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun u0 _ => by simp [map_mul]
      rw [hpk_C, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      dsimp only [allowElem]
      have hsm : v (k, u0) • (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C (v (k, u0)))) *
            (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ u0.1)) * B_src k) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
      rw [SetLike.val_smul, hsm]; ring
    rw [hComb_eq, map_mul] at hpole_Comb
    -- Cancel `(X - C (inc α))^ν` and then `Θ_0`!
    set tSF : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
    have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) θ ≠ 0 :=
      fun h => hθne (forward2Gen_pow_injective α e _ (h.trans (map_zero _).symm))
    obtain ⟨Θ_0, hΘ_0⟩ := (t_pow_dvd_forward2Gen_iff α e (singleLift 0 Crt_α) θ hFne ν).mpr (by rw [hν_eq])
    have hΘ_0_ndvd : ¬ (MvPolynomial.C tSF : RawSource2) ∣ Θ_0 := by
      rintro ⟨U, hU⟩
      have h1 : (MvPolynomial.C (tSF ^ (ν + 1)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) θ :=
        ⟨U, by rw [hΘ_0, hU, pow_succ, map_mul]; ring⟩
      have := (t_pow_dvd_forward2Gen_iff α e (singleLift 0 Crt_α) θ hFne (ν + 1)).mp h1
      omega
    have hdvd_P : (MvPolynomial.C (tSF ^ P) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
          (∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k) := by
      rw [hΘ_0, mul_assoc] at hpole_Comb
      obtain ⟨U, hU⟩ := hpole_Comb
      have hν_le_eL : ν ≤ e * L_cap := by
        have h1 : e * d + r ≤ e * (D + w) := by nlinarith
        have h2 : e * (D + w) ≤ e * L_cap := Nat.mul_le_mul_left e hL
        omega
      have hsplit : tSF ^ (e * L_cap) = tSF ^ ν * tSF ^ P := by rw [← pow_add, Nat.add_sub_cancel' hν_le_eL]
      rw [hsplit, map_mul, mul_assoc] at hU
      have hdvd1 : (MvPolynomial.C (tSF ^ P) : RawSource2) ∣
          Θ_0 * forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
            (∑ k : Fin K0, MvPolynomial.C (Polynomial.C (pk k)) * B_src k) :=
        ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero ν (Polynomial.X_sub_C_ne_zero _))) hU⟩
      exact t_pow_dvd_of_dvd_mul_of_not_dvd (algebraMap L SeedField α) hΘ_0_ndvd hdvd1
    -- Shift `X ↦ X + α` in `RawSource2 = LocalJet SeedField`: this sends `tSF ↦ X` and `forward2Gen ((X - α)^e) (singleLift 0 Crt_α) (B_src k)` to `fwdLocal SeedField e c_sh (monomial (pick k).1 (monomial (pick k).2 1))`!
    let shFwd : RawSource2 →+* LocalJet SeedField :=
      MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).toRingHom
    have hsh_B (k : Fin K0) :
        shFwd (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (B_src k)) =
        fwdLocal SeedField e c_sh (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1)) := by
      have hhom : shFwd.comp ((forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)).toRingHom.comp
          (localJetToSource.comp shiftBackX)) =
          (fwdLocal SeedField e c_sh).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom (algebraMap L SeedField))) := by
        apply MvPolynomial.ringHom_ext
        · intro f
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftBackX,
            localJetToSource, MvPolynomial.map_C]
          have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α)
              (MvPolynomial.C (((Polynomial.mapRingHom (MvPolynomial.C (R := L))) (Polynomial.aeval (Polynomial.X - Polynomial.C α) f)))) =
              MvPolynomial.C ((((Polynomial.aeval (Polynomial.X - Polynomial.C α) f).map MvPolynomial.C).map (algebraMap SeedPoly SeedField))) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
          rw [h1]; clear h1
          simp only [shFwd, MvPolynomial.map_C, fwdLocal, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Polynomial.coe_mapRingHom, RingHom.coe_coe]
          congr 1
          induction f using Polynomial.induction_on' with
          | add p q hp hq =>
            simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe,
              map_add, Polynomial.map_add] at hp hq ⊢
            rw [hp, hq]
          | monomial n c =>
            simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_sub,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, Polynomial.aeval_C,
              Polynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rw [show (algebraMap SeedPoly SeedField) (MvPolynomial.C c) = algebraMap L SeedField c from
              (IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm,
              show (algebraMap SeedPoly SeedField) (MvPolynomial.C α) = algebraMap L SeedField α from
              (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm]
            ring
        · intro j
          have hsh_poly (g : Polynomial SeedField) :
              Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) g =
              g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := rfl
          have hsh_deriv (g : Polynomial SeedField) :
              (g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).derivative =
              g.derivative.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
            induction g using Polynomial.induction_on' with
            | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
            | monomial n c =>
              simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.derivative_mul,
                Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_add,
                Polynomial.derivative_X, add_zero, mul_one, Polynomial.C_mul, Polynomial.C_eq_natCast]
              cases n with
              | zero => simp
              | succ n => simp; ring
          have hsh_hasse2 (g : Polynomial SeedField) :
              hasse2 (g.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α))) =
              (hasse2 g).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
            induction g using Polynomial.induction_on' with
            | add p q hp hq => simp [Polynomial.eval₂_add, hasse2_add, hp, hq]
            | monomial n c =>
              have hXp : ∀ m : ℕ, hasse2 ((Polynomial.X + Polynomial.C (algebraMap L SeedField α)) ^ m) =
                  (hasse2 (Polynomial.X ^ m)).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) := by
                intro m; induction m with
                | zero =>
                  have h1 : hasse2 (1 : Polynomial SeedField) = 0 := by rw [← map_one Polynomial.C, hasse2_C]
                  simp [h1]
                | succ m ihm =>
                  rw [pow_succ, pow_succ, hasse2_mul, hasse2_mul, hasse2_X,
                    show hasse2 (Polynomial.X + Polynomial.C (algebraMap L SeedField α)) = 0 from by
                      rw [hasse2_add, hasse2_X, hasse2_C, add_zero],
                    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
                    mul_zero, mul_zero, zero_add, zero_add, mul_one, mul_one, Polynomial.eval₂_add,
                    Polynomial.eval₂_mul, ← ihm, ← hsh_deriv (Polynomial.X ^ m), Polynomial.eval₂_X]
                  simp [Polynomial.eval₂_pow, Polynomial.eval₂_X]
              simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
                Polynomial.eval₂_pow, Polynomial.eval₂_X, hasse2_mul, hasse2_C, Polynomial.derivative_C,
                zero_mul, add_zero, hXp]
          have hHsh : (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α)))
              (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) = Polynomial.X ^ e := by
            simp
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, shiftBackX,
            localJetToSource, MvPolynomial.map_X]
          match j with
          | 0 =>
            have hf0 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 0) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt_α) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf0]; simp [shFwd, fwdLocal, hHsh, c_sh, hsh_poly]
          | 1 =>
            have hf1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 1) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 1 +
                MvPolynomial.C ((((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative) * MvPolynomial.X 0 +
                MvPolynomial.C (singleLift 0 Crt_α).derivative := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf1]; simp only [shFwd, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, hHsh, fwdLocal,
              MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hsh_poly, hsh_poly, ← hsh_deriv, ← hsh_deriv, ← hsh_poly, hHsh]
          | 2 =>
            have hf2 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.X 2) =
                MvPolynomial.C (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)) * MvPolynomial.X 2 +
                MvPolynomial.C ((((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField)).derivative) * MvPolynomial.X 1 +
                MvPolynomial.C (hasse2 (((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L SeedField))) * MvPolynomial.X 0 +
                MvPolynomial.C (hasse2 (singleLift 0 Crt_α)) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']; rfl
            rw [hf2]; simp only [shFwd, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe, hHsh, fwdLocal,
              MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            rw [hsh_poly, hsh_poly, hsh_poly, ← hsh_deriv, ← hsh_hasse2, ← hsh_hasse2, ← hsh_poly, hHsh]
      have h := RingHom.congr_fun hhom (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1))
      simpa [B_src] using h
    have hsh_dvd := map_dvd shFwd hdvd_P
    have hsh_tP : shFwd (MvPolynomial.C (tSF ^ P)) = MvPolynomial.C (Polynomial.X ^ P) := by
      simp [shFwd, tSF]
    rw [hsh_tP, map_sum, map_sum] at hsh_dvd
    have hlin_rel : ∑ k : Fin K0, (algebraMap SeedPoly SeedField (pk k)) •
        localTrunc SeedField P (fwdLocal SeedField e c_sh (MvPolynomial.monomial (pick k).1.1 (Polynomial.monomial (pick k).2.1 1))) = 0 := by
      simp_rw [← map_smul (localTrunc SeedField P)]
      rw [← map_sum (localTrunc SeedField P), localTrunc_eq_zero_iff]
      convert hsh_dvd using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, hsh_B k]
      have hC : shFwd (forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C (Polynomial.C (pk k)))) =
          MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField (pk k))) := by
        have h1 : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C (Polynomial.C (pk k))) =
            MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField (pk k))) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _; rw [MvPolynomial.eval₂Hom_C]; simp
        rw [h1]; simp [shFwd]
      rw [hC]
      apply MvPolynomial.ext; intro d; apply Polynomial.ext; intro b
      rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, smul_eq_mul]
    have hpk_zero : ∀ k : Fin K0, algebraMap SeedPoly SeedField (pk k) = 0 := by
      intro k
      have hfs : Finsupp.linearCombination SeedField
          (fun j : Fin K0 => localTrunc SeedField P (fwdLocal SeedField e c_sh
            (MvPolynomial.monomial (pick j).1.1 (Polynomial.monomial (pick j).2.1 1))))
          (Finsupp.equivFunOnFinite.symm fun j => algebraMap SeedPoly SeedField (pk j)) = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        exact hlin_rel
      have h0 : Finsupp.equivFunOnFinite.symm (fun j => algebraMap SeedPoly SeedField (pk j)) = 0 :=
        linearIndependent_iff.mp hpick_li _ hfs
      simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using congrArg (fun f : Fin K0 →₀ SeedField => f k) h0
    funext ⟨k, u0⟩
    have hpk0 : pk k = 0 := IsFractionRing.injective SeedPoly SeedField ((hpk_zero k).trans (map_zero _).symm)
    have hc := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single 0 u0.1)) hpk0
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    dsimp only [pk] at hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u0] at hc
    · simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial] using hc
    · intro u' _ hu'
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
      intro h; apply hu'; apply Fin.ext
      have := congrArg (fun f : Exponent => f 0) h; simpa using this
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  -- Step 6: Define `K_rep ≤ Source2` as preimage of `Allowed := range allowMap` under `mkQ_Sl ∘ redMap`!
  let Allowed : Submodule L Q_rep := LinearMap.range allowMap
  let qRed : TriRectAmbient D w w u A 0 →ₗ[L] Q_rep := mkQ_Sl.comp redMap
  let K_sub : Submodule L (TriRectAmbient D w w u A 0) := Submodule.comap qRed Allowed
  let K_rep : Submodule L Source2 := Submodule.map (TriRectAmbient D w w u A 0).subtype K_sub
  haveI : Module.Finite L Allowed := Module.Finite.range allowMap
  have hdim_Allowed : Module.finrank L Allowed = (A2 + 1) * K0 := by
    rw [LinearMap.finrank_range_of_inj hallow_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  refine ⟨K_rep, ?_, ?_⟩
  · -- Codimension bound:
    intro U hU_fin hU_le
    let inclU : U →ₗ[L] TriRectAmbient D w w u A 0 := Submodule.inclusion hU_le
    let fU : U →ₗ[L] Q_rep := qRed.comp inclU
    have hcomap_eq : Submodule.comap fU Allowed = Submodule.comap U.subtype K_rep := by
      ext x
      simp only [Submodule.mem_comap, fU, LinearMap.comp_apply, Submodule.coe_subtype,
        K_rep, K_sub, Submodule.mem_map]
      constructor
      · intro h; exact ⟨inclU x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩; have : inclU x = y := Subtype.ext hyx.symm; rwa [this]
    have hker_finrank : Module.finrank L (Submodule.comap fU Allowed) = Module.finrank L (U ⊓ K_rep : Submodule L Source2) := by
      rw [hcomap_eq]
      let eK : Submodule.comap U.subtype K_rep ≃ₗ[L] (U ⊓ K_rep : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hineq := finrank_le_finrank_comap_add_sub fU Allowed
    rw [hker_finrank, hdim_Allowed] at hineq
    have hK0_ge : e * triDegreeSum D2 w2 w2 u2 ≤ P * triCount D2 w2 w2 u2 := by
      have hP_ge : e * D2 ≤ P := by
        have h1 : e * (D - d) + e * d = e * D := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
        have h2 : e * (D + w) = e * D + e * w := Nat.mul_add e D w
        have h3 : r ≤ e * w := by nlinarith
        have h4 : e * (D + w) ≤ e * L_cap := Nat.mul_le_mul_left e hL
        have h5 : ν ≤ e * d + r := hν_le
        dsimp only [D2, P]
        omega
      unfold triDegreeSum triCount; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      have h1 : e * (q * triLayerCount q w2 w2 u2) = (e * q) * triLayerCount q w2 w2 u2 := by ring
      rw [h1]; exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left e (by omega)) hP_ge)
    have hcast_K0 : (K0 : ℤ) = (P : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (e : ℤ) * (triDegreeSum D2 w2 w2 u2 : ℤ) := by
      dsimp only [K0]; zify [hK0_ge]
    have hA2_eq : A2 + 1 = A + 1 - a := by omega
    have hZ : (Module.finrank L U : ℤ) + ((A + 1 - a : ℕ) : ℤ) * (K0 : ℤ) ≤
        (Module.finrank L (U ⊓ K_rep : Submodule L Source2) : ℤ) + (Module.finrank L Q_rep : ℤ) := by
      rw [← hA2_eq]; exact_mod_cast hineq
    rw [hcast_K0] at hZ
    dsimp only [P, D2, w2, u2] at hZ
    linarith [hQ_rep_dim]
  · -- Vanishing: `(X - C α)^(e * L_cap) ∣ evalAt2 M z S`!
    intro M hM_ker hM_rect z S hres hθ0
    obtain ⟨M', hM'ker, rfl⟩ := hM_ker
    obtain ⟨v, hv⟩ := hM'ker
    set Comb : TriRectAmbient D w w u A 0 := ∑ idx : Fin K0 × Fin (A2 + 1), v idx • allowElem idx
    have hsub_val : (M' + (-1 : L) • Comb).1 = M'.1 - Comb.1 := by
      rw [Submodule.coe_add, SetLike.val_smul]
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
      simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul, sub_eq_add_neg]
    have hdiff_ker : redMap (M' + (-1 : L) • Comb) ∈ KerSlice := by
      rw [map_add, map_smul]
      exact (hmkQ_zero _).mp (by
        rw [map_add, map_smul]
        change qRed M' + (-1 : L) • allowMap v = 0
        rw [hv, neg_smul, one_smul, add_neg_cancel])
    have hpole_red : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (redRaw (M'.1 - Comb.1)) := by
      have h0 := hdiff_ker 0 le_rfl
      change (MvPolynomial.C (((D_α.block 0).map (algebraMap L SeedField)) ^ L_cap) : RawSource2) ∣
          forward2Gen (D_α.block 0) (singleLift 0 Crt_α) (sourceHasse2 0 0 (redRaw (M' + (-1 : L) • Comb).1)) at h0
      rw [hsub_val] at h0
      have hhasse0 : sourceHasse2 0 0 (redRaw (M'.1 - Comb.1)) = redRaw (M'.1 - Comb.1) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        change coeffAt2 (sourceHasse2 0 0 (redRaw (M'.1 - Comb.1))) m b s = coeffAt2 (redRaw (M'.1 - Comb.1)) m b s
        rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
        simp only [Finsupp.single_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]; rfl
      rw [hhasse0] at h0
      simpa [D_α, Polynomial.map_pow, pow_mul] using h0
    have hpole_diff_α : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (M'.1 - Comb.1) := by
      have hdvd_d : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) ((M'.1 - Comb.1) - redRaw (M'.1 - Comb.1)) := by
        obtain ⟨U, hU⟩ := hred_sub_dvd (M'.1 - Comb.1)
        rw [hU, map_mul]
        have hC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt_α) (MvPolynomial.C modPoly) =
            MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) := by
          change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C modPoly) = _
          rw [MvPolynomial.eval₂Hom_C]; dsimp only [modPoly]
          simp [Polynomial.map_map, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
        rw [hC]; exact dvd_mul_right _ _
      have := dvd_add hdvd_d hpole_red
      rw [← map_add, sub_add_cancel] at this; exact this
    -- Transfer from `singleLift 0 Crt_α` to `singleLift 0 Crt` using `hlift_congr` + `forward2Gen_shift_lift`!
    obtain ⟨Δ, hΔ⟩ := hlift_congr
    have hlift_eq : singleLift 0 Crt = singleLift 0 Crt_α + ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L (SeedFrac L)) * Δ := by
      have hmap : ((Polynomial.X - Polynomial.C α) ^ e).map (algebraMap L (SeedFrac L)) =
          (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ e := by simp
      rw [hmap, ← hΔ]; ring
    have hpole_diff : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ (e * L_cap)) : RawSource2) ∣
        forward2Gen ((Polynomial.X - Polynomial.C α) ^ e) (singleLift 0 Crt) (M'.1 - Comb.1) := by
      rw [forward2Gen_shift_lift _ (singleLift 0 Crt) (singleLift 0 Crt_α) Δ hlift_eq]
      exact (shiftJetAut_dvd_iff Δ _ _).mpr hpole_diff_α
    have hdvd_ev := evalAt2_div_of_local_pole Crt α hdvdB hpole_diff hres
    have hev_sum (s : Finset (Fin K0 × Fin (A2 + 1))) (f : Fin K0 × Fin (A2 + 1) → Source2) :
        evalAt2 (∑ x ∈ s, f x) z S = ∑ x ∈ s, evalAt2 (f x) z S := by
      unfold evalAt2; exact map_sum _ _ _
    have hev_mul (U V : Source2) : evalAt2 (U * V) z S = evalAt2 U z S * evalAt2 V z S := by
      unfold evalAt2; exact map_mul _ _ _
    have hev_sub (U V : Source2) : evalAt2 (U - V) z S = evalAt2 U z S - evalAt2 V z S := by
      unfold evalAt2; exact map_sub _ _ _
    have hComb_zero : evalAt2 Comb.1 z S = 0 := by
      dsimp only [Comb]; rw [Submodule.coe_sum, hev_sum]
      refine Finset.sum_eq_zero fun idx _ => ?_
      dsimp only [allowElem]
      have hsm : v idx • (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1) =
          MvPolynomial.C (Polynomial.C (MvPolynomial.C (v idx))) *
            (θ * MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ idx.2.1)) * B_src idx.1) := by
        apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
      rw [SetLike.val_smul, hsm, hev_mul, hev_mul, hev_mul, hθ0, zero_mul, zero_mul, mul_zero]
    rw [hev_sub, hComb_zero, sub_zero] at hdvd_ev
    exact hdvd_ev


end
end Koala7000.Anchor25Q
