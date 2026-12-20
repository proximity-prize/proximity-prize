import ProximityPrize.SubmissionLower.Anchor25QCodimOrd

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

/-! ### 3. Simple-Pole (`e = 1`) Cleared Local Quotient Codimension Bound -/

/-- Congruence satisfied by `singleLift 0 Crt` in `Polynomial SeedField`:
`(Dpole.block 0).map inc ∣ linPoly * singleLift 0 Crt + C z₀ * (Dpole.offset 0).map inc`. -/
lemma singleLift_zero_congr {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole) :
    let inc : L →+* SeedField := algebraMap L SeedField
    let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
    let linPoly : Polynomial SeedField :=
      (Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc
    (Dpole.block 0).map inc ∣
      linPoly * singleLift 0 Crt + Polynomial.C z0 * (Dpole.offset 0).map inc := by
  let inc : L →+* SeedField := algebraMap L SeedField
  let z0 : SeedField := algebraMap SeedPoly SeedField (MvPolynomial.X 0)
  have hden_ne : seedInField 0 (Crt.denominator 0) ≠ 0 := by
    have hnz := Crt.denominator_ne_zero 0
    intro h0
    apply hnz
    have hsc (p : Polynomial L) : seedInField 0 p =
        algebraMap SeedPoly SeedField (Polynomial.eval₂ (MvPolynomial.C : L →+* SeedPoly) (MvPolynomial.X 0) p) := by
      simp only [seedInField, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L SeedPoly SeedField]
    have hpoly0 : Polynomial.eval₂ (MvPolynomial.C : L →+* SeedPoly) (MvPolynomial.X 0) (Crt.denominator 0) = 0 :=
      IsFractionRing.injective SeedPoly SeedField ((hsc _).symm.trans (h0.trans (map_zero _).symm))
    apply Polynomial.ext; intro n
    have hc := congrArg (fun p : SeedPoly => p.coeff (Finsupp.single 0 n)) hpoly0
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
    rw [Polynomial.coeff_zero, ← hc]
    induction Crt.denominator 0 using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
    | monomial k c =>
      simp only [Polynomial.eval₂_monomial, Polynomial.coeff_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp
      · rw [if_neg (fun h => hkn (by simpa using congrArg (fun f : Exponent => f 0) h))]
        simp [Finsupp.single_apply, hkn, Ne.symm hkn]
  obtain ⟨q, hq⟩ := Crt.congruence 0
  have hmap := congrArg (Polynomial.map (seedInField 0).toRingHom) hq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C] at hmap
  have hfix : (seedInField 0).toRingHom.comp Polynomial.C = inc := by
    ext c; change seedInField 0 (Polynomial.C c) = algebraMap L SeedField c
    simp [seedInField, IsScalarTower.algebraMap_apply L SeedPoly SeedField]
  have hX : (seedInField 0).toRingHom Polynomial.X = z0 := by
    simp [seedInField, z0]
  rw [hfix, hX] at hmap
  refine ⟨(seedInField 0 (Crt.denominator 0))⁻¹ • q.map (seedInField 0).toRingHom, ?_⟩
  unfold singleLift
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  have hdenC : Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * Polynomial.C (seedInField 0 (Crt.denominator 0)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hden_ne, map_one]
  calc ((Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc) *
          (Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * (Crt.numerator 0).map (seedInField 0).toRingHom) +
          Polynomial.C z0 * (Dpole.offset 0).map inc
      = Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ *
          (((Dpole.constant 0).map inc + Polynomial.C z0 * (Dpole.slope 0).map inc) *
            (Crt.numerator 0).map (seedInField 0).toRingHom +
           Polynomial.C (seedInField 0 (Crt.denominator 0) * z0) * (Dpole.offset 0).map inc) := by
          rw [map_mul Polynomial.C]; linear_combination (Polynomial.C z0 * (Dpole.offset 0).map inc) * hdenC.symm
    _ = Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * ((Dpole.block 0).map inc * q.map (seedInField 0).toRingHom) := by
          rw [show (seedInField 0).toRingHom (Crt.denominator 0 * Polynomial.X) = seedInField 0 (Crt.denominator 0) * z0 by
            rw [map_mul, hX]; rfl] at hmap
          rw [hmap]
    _ = (Dpole.block 0).map inc * (Polynomial.C (seedInField 0 (Crt.denominator 0))⁻¹ * q.map (seedInField 0).toRingHom) := by ring

lemma fwdLocal_grade2_le (e : ℕ) {D : ℕ} {P : LocalJet L}
    (hP : ∀ m ∈ P.support, grade2 m ≤ D) :
    ∀ m ∈ (fwdLocal L e 0 P).support, grade2 m ≤ D := by
  intro m hm
  conv at hm => pattern fwdLocal L e 0 P; rw [P.as_sum]
  rw [map_sum] at hm
  obtain ⟨t, ht, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [show MvPolynomial.monomial t (P.coeff t) =
      MvPolynomial.C (P.coeff t) * (MvPolynomial.monomial t 1 : LocalJet L) by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul,
      show fwdLocal L e 0 (MvPolynomial.C (P.coeff t)) = MvPolynomial.C (P.coeff t) by
        simp [fwdLocal]] at hm'
  have hs : m ∈ (fwdLocal L e 0 (MvPolynomial.monomial t 1)).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff] at hm'
    exact MvPolynomial.mem_support_iff.mpr hm'.2
  obtain ⟨R, heq, hR⟩ := fwdLocal_zero_monomial_tri L e t
  rw [heq] at hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · by_cases hmt : t = m
    · exact hmt ▸ hP _ ht
    · exact False.elim <| MvPolynomial.mem_support_iff.mp h (by rw [MvPolynomial.coeff_monomial, if_neg hmt])
  · rw [(hR m h).1]; exact hP _ ht

/-- Exact range rank of `localTrunc L (fwdLocal L e 0)` on `LocalTri L L D w w u` when `e * D + w ≤ L`. -/
lemma fwdLocal_range_finrank_eq (e D w u L_cap : ℕ) (hL : e * D + w ≤ L_cap) :
    let T_loc : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
      ((localTrunc L L_cap).comp ((fwdLocal L e 0).restrictScalars L).toLinearMap).domRestrict
        (LocalTri L L_cap D w w u)
    Module.Finite L (LinearMap.range T_loc) ∧
    Module.finrank L (LinearMap.range T_loc) = L_cap * triCount D w w u - e * triDegreeSum D w w u := by
  classical
  -- Decompose `LocalTri L L_cap D w w u` into `Fin (D + 1)` homogeneous `grade2 = q` layers!
  let LayerQ (q : ℕ) : Finset (Fin 3 →₀ ℕ) := (triSupportFinset D w w u).filter (fun m => grade2 m = q)
  let modL (q : ℕ) (v : LayerQ q → Polynomial L) : LayerQ q → Fin L_cap → L := fun m a => (v m).coeff a.1
  let fromVec (q : ℕ) (v : LayerQ q → Polynomial L) : LocalJet L := ∑ m : LayerQ q, MvPolynomial.monomial m.1 (v m)
  let toVec (q : ℕ) (P : LocalJet L) : LayerQ q → Polynomial L := fun m => P.coeff m.1
  let Tq (q : ℕ) : (LayerQ q → Polynomial L) →ₗ[Polynomial L] (LayerQ q → Polynomial L) :=
    { toFun := fun v => toVec q (fwdLocal L e 0 (fromVec q v))
      map_add' := fun x y => by
        ext m; have h1 : fromVec q (x + y) = fromVec q x + fromVec q y := by
          simp only [fromVec, Pi.add_apply, map_add, Finset.sum_add_distrib]
        simp [toVec, h1, map_add]
      map_smul' := fun c x => by
        ext m; have h1 : fromVec q (c • x) = MvPolynomial.C c * fromVec q x := by
          simp only [fromVec, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]
        simp [toVec, h1, map_mul, MvPolynomial.coeff_C_mul] }
  let TqL (q : ℕ) : (LayerQ q → Fin L_cap → L) →ₗ[L] (LayerQ q → Fin L_cap → L) :=
    { toFun := fun v => modL q (Tq q (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (v m a)))
      map_add' := fun x y => by
        ext m a
        have hfun : (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 ((x + y) m a)) =
            (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (x m a)) +
            (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (y m a)) := by
          funext k; simp only [Pi.add_apply, map_add (Polynomial.monomial _), Finset.sum_add_distrib]
        dsimp only [modL]; rw [hfun, map_add, Pi.add_apply, Polynomial.coeff_add]; rfl
      map_smul' := fun c x => by
        ext m a
        have hfun : (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 ((c • x) m a)) =
            Polynomial.C c • (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (x m a)) := by
          funext k; simp [Finset.mul_sum, Polynomial.C_mul_monomial]
        dsimp only [modL]; rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]; rfl }
  -- Equivalence `eDom : LocalTri L L_cap D w w u ≃ₗ[L] ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L)`!
  let eDom : LocalTri L L_cap D w w u ≃ₗ[L] ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) :=
    { toFun := fun P q m a => (P.1.coeff m.1).coeff a.1
      map_add' := fun P Q => by ext q m a; simp [MvPolynomial.coeff_add, Polynomial.coeff_add]
      map_smul' := fun c P => by ext q m a; simp [MvPolynomial.coeff_smul, Polynomial.coeff_smul]
      invFun := fun v =>
        ⟨∑ q : Fin (D + 1), fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (v q m a)),
          fun e b hnot => by
            rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun q _ => ?_
            dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [MvPolynomial.coeff_monomial]
            split_ifs with hm
            · subst hm
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun a _ => ?_
              by_cases ha : a.1 = b
              · subst ha; exfalso; exact hnot ⟨mem_triSupportFinset.mp (Finset.mem_filter.mp m.2).1, a.2⟩
              · simp [Polynomial.coeff_monomial, ha]
            · simp⟩
      left_inv := fun P => by
        apply Subtype.ext; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        by_cases hcond : TriSupport D w w u e ∧ b < L_cap
        · have hqD : grade2 e < D + 1 := by have := hcond.1.1; unfold grade2; omega
          let q0 : Fin (D + 1) := ⟨grade2 e, hqD⟩
          have he_lay : e ∈ LayerQ q0.1 := Finset.mem_filter.mpr ⟨mem_triSupportFinset.mpr hcond.1, rfl⟩
          rw [Finset.sum_eq_single q0]
          · dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨e, he_lay⟩]
            · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨b, hcond.2⟩]
              · simp
              · intro a _ ha; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne ha]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · intro m _ hm; simp [MvPolynomial.coeff_monomial, show m.1 ≠ e from fun h => hm (Subtype.ext h)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro q _ hq
            dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [MvPolynomial.coeff_monomial, if_neg]
            · simp
            · intro hme; apply hq; apply Fin.ext
              have h1 : grade2 m.1 = q.1 := (Finset.mem_filter.mp m.2).2
              dsimp only [q0]; rw [← hme]; exact h1.symm
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · rw [P.2 e b hcond]
          refine Finset.sum_eq_zero fun q _ => ?_
          dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [MvPolynomial.coeff_monomial]; split_ifs with hm
          · subst hm; rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun a _ => ?_
            by_cases ha : a.1 = b
            · subst ha; exfalso; exact hcond ⟨mem_triSupportFinset.mp (Finset.mem_filter.mp m.2).1, a.2⟩
            · simp [Polynomial.coeff_monomial, ha]
          · simp
      right_inv := fun v => by
        funext q m a; dsimp only
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single q]
        · dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne ha']
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro m' _ hm'; simp [MvPolynomial.coeff_monomial, show m'.1 ≠ m.1 from fun h => hm' (Subtype.ext h)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro q' _ hq'
          dsimp only [fromVec]; rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m' _ => ?_
          rw [MvPolynomial.coeff_monomial, if_neg]
          · simp
          · intro hme; apply hq'; apply Fin.ext
            have h1 : grade2 m'.1 = q'.1 := (Finset.mem_filter.mp m'.2).2
            have h2 : grade2 m.1 = q.1 := (Finset.mem_filter.mp m.2).2
            rw [hme] at h1; exact h1.symm.trans h2
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  haveI : Module.Finite L (LocalTri L L_cap D w w u) := Module.Finite.equiv eDom.symm
  let T_loc : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
    ((localTrunc L L_cap).comp ((fwdLocal L e 0).restrictScalars L).toLinearMap).domRestrict
      (LocalTri L L_cap D w w u)
  have hfin_rng : Module.Finite L (LinearMap.range T_loc) := Module.Finite.range T_loc
  -- `eDom` maps `ker T_loc` isomorphically to `∀ q : Fin (D + 1), ker (TqL q.1)`!
  have hpres (q : Fin (D + 1)) := (layer_g0_kernel_finrank_eq L e D w u L_cap q.1 (by omega) hL).1
  have hker_dim (q : Fin (D + 1)) :
      Module.finrank L (LinearMap.ker (TqL q.1)) = e * q.1 * triLayerCount q.1 w w u :=
    (layer_g0_kernel_finrank_eq L e D w u L_cap q.1 (by omega) hL).2
  have hker_iff (P : LocalTri L L_cap D w w u) :
      P ∈ LinearMap.ker T_loc ↔ ∀ q : Fin (D + 1), eDom P q ∈ LinearMap.ker (TqL q.1) := by
    have hPeq : P.1 = ∑ q : Fin (D + 1), fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a)) :=
      congrArg Subtype.val (eDom.left_inv P).symm
    have hfwd_eq : fwdLocal L e 0 P.1 =
        ∑ q : Fin (D + 1), fwdLocal L e 0 (fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a))) := by
      conv_lhs => rw [hPeq, map_sum]
    constructor
    · intro hP q
      rw [LinearMap.mem_ker]; funext m a
      have h0 := congrArg (fun R : LocalJet L => (R.coeff m.1).coeff a.1) (LinearMap.mem_ker.mp hP)
      change ((localTrunc L L_cap (fwdLocal L e 0 P.1)).coeff m.1).coeff a.1 = 0 at h0
      rw [coeff_localTrunc, if_pos a.2, hfwd_eq, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at h0
      rw [Finset.sum_eq_single q] at h0
      · exact h0
      · intro q' _ hq'
        have hnot : m.1 ∉ (fwdLocal L e 0 (fromVec q'.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q' m a)))).support := by
          intro hmem
          have := hpres q' _ m.1 hmem
          apply hq'; apply Fin.ext
          have h1 := (Finset.mem_filter.mp this).2
          have h2 := (Finset.mem_filter.mp m.2).2
          omega
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro hall
      rw [LinearMap.mem_ker]
      apply MvPolynomial.ext; intro ex; apply Polynomial.ext; intro b
      change ((localTrunc L L_cap (fwdLocal L e 0 P.1)).coeff ex).coeff b = 0
      rw [coeff_localTrunc]
      split_ifs with hb
      · rw [hfwd_eq, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases he : ex ∈ LayerQ q.1
        · exact congrFun (congrFun (LinearMap.mem_ker.mp (hall q)) ⟨ex, he⟩) ⟨b, hb⟩
        · have hnot : ex ∉ (fwdLocal L e 0 (fromVec q.1 (fun m => ∑ a : Fin L_cap, Polynomial.monomial a.1 (eDom P q m a)))).support :=
            fun hmem => he (hpres q _ ex hmem)
          rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · rfl
  let eKer : LinearMap.ker T_loc ≃ₗ[L] ((q : Fin (D + 1)) → LinearMap.ker (TqL q.1)) :=
    { toFun := fun x q => ⟨eDom x.1 q, (hker_iff x.1).mp x.2 q⟩
      map_add' := fun _ _ => by ext q m a; rfl
      map_smul' := fun _ _ => by ext q m a; rfl
      invFun := fun y => ⟨eDom.symm (fun q => (y q).1), (hker_iff _).mpr fun q => by
        have := congrFun (eDom.apply_symm_apply (fun q => (y q).1)) q; rw [this]; exact (y q).2⟩
      left_inv := fun x => Subtype.ext (eDom.left_inv x.1)
      right_inv := fun y => by funext q; exact Subtype.ext (congrFun (eDom.apply_symm_apply (fun q => (y q).1)) q) }
  have hker_total : Module.finrank L (LinearMap.ker T_loc) = e * triDegreeSum D w w u := by
    rw [LinearEquiv.finrank_eq eKer, Module.finrank_pi_fintype]
    simp_rw [hker_dim]
    rw [Fin.sum_univ_eq_sum_range (fun q => e * q * triLayerCount q w w u)]
    unfold triDegreeSum; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by rw [mul_assoc])
  have hdom_total : Module.finrank L (LocalTri L L_cap D w w u) = L_cap * triCount D w w u := by
    rw [LinearEquiv.finrank_eq eDom, Module.finrank_pi_fintype]
    have hcard_lay (q : Fin (D + 1)) : (LayerQ q.1).card = triLayerCount q.1 w w u := by
      have hbi : LayerQ q.1 =
          (Finset.range (min (min q.1 w) (min (w / 2) u) + 1)).biUnion fun i =>
            (Finset.range (min (min q.1 w - i) (w - 2 * i) + 1)).image fun e1 =>
              jetMon3 (q.1 - e1 - i) e1 i := by
        ext m; simp only [LayerQ, Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨htri, hq_eq⟩
          rcases htri with ⟨hD, ht, hu, hw⟩
          unfold grade2 at hq_eq
          refine ⟨m 2, by omega, m 1, by omega, ?_⟩
          ext s; fin_cases s <;> simp [jetMon3] <;> omega
        · rintro ⟨i, hi, e1, he1, rfl⟩
          unfold TriSupport grade2
          simp only [jetMon3_zero', jetMon3_one', jetMon3_two']
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · unfold triLayerCount
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa [jetMon3_one'] using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
          Finset.card_range]
      · intro i1 _ i2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (Eq.symm (by simpa [jetMon3_two'] using congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq))
    have hterm (q : Fin (D + 1)) : Module.finrank L (LayerQ q.1 → Fin L_cap → L) = L_cap * triLayerCount q.1 w w u := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_coe, smul_eq_mul, mul_one, hcard_lay q, mul_comm]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun q => L_cap * triLayerCount q w w u), ← Finset.mul_sum]
    rfl
  -- Compute `finrank (range T_loc)` cleanly by transporting `T_loc` into a finite `Pi` type (zero `AddCommMonoid` diamonds)!
  let IdxR := Fin (D + 1) × Fin (D + 1) × Fin (D + 1) × Fin L_cap
  let evR : LinearMap.range T_loc →ₗ[L] (IdxR → L) :=
    { toFun := fun P idx => (P.1.coeff (jetMon3 idx.1.1 idx.2.1.1 idx.2.2.1.1)).coeff idx.2.2.2.1
      map_add' := fun _ _ => by funext idx; simp
      map_smul' := fun _ _ => by funext idx; simp [smul_eq_mul] }
  have hevR_inj : Function.Injective evR := by
    intro P Q hPQ
    obtain ⟨P0, hP0⟩ := P.2; obtain ⟨Q0, hQ0⟩ := Q.2
    have hbd (X0 : LocalTri L L_cap D w w u) (m : Fin 3 →₀ ℕ) (a : ℕ)
        (hnz : ((T_loc X0).coeff m).coeff a ≠ 0) : grade2 m ≤ D ∧ a < L_cap := by
      change ((localTrunc L L_cap (fwdLocal L e 0 X0.1)).coeff m).coeff a ≠ 0 at hnz
      rw [coeff_localTrunc] at hnz
      by_cases ha : a < L_cap
      · rw [if_pos ha] at hnz
        have hm_supp : m ∈ (fwdLocal L e 0 X0.1).support :=
          MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by rw [h0, Polynomial.coeff_zero])
        refine ⟨fwdLocal_grade2_le e (fun m0 hm0 => ?_) m hm_supp, ha⟩
        by_contra hgt
        apply MvPolynomial.mem_support_iff.mp hm0
        apply Polynomial.ext; intro b
        exact X0.2 m0 b (fun hc => hgt hc.1.1)
      · rw [if_neg ha] at hnz; exact (hnz rfl).elim
    apply Subtype.ext; apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro a
    by_cases hcond : grade2 m ≤ D ∧ a < L_cap
    · have hm0 : m 0 ≤ D := by unfold grade2 at hcond; omega
      have hm1 : m 1 ≤ D := by unfold grade2 at hcond; omega
      have hm2 : m 2 ≤ D := by unfold grade2 at hcond; omega
      have hm_eq : jetMon3 (m 0) (m 1) (m 2) = m := by
        ext j; fin_cases j <;> dsimp only <;> simp [jetMon3]
      have h := congrFun hPQ ⟨⟨m 0, by omega⟩, ⟨m 1, by omega⟩, ⟨m 2, by omega⟩, ⟨a, hcond.2⟩⟩
      dsimp only [evR, LinearMap.coe_mk, AddHom.coe_mk] at h
      rwa [hm_eq] at h
    · have hP_zero : (P.1.coeff m).coeff a = 0 := by
        by_contra hnz; rw [← hP0] at hnz; exact hcond (hbd P0 m a hnz)
      have hQ_zero : (Q.1.coeff m).coeff a = 0 := by
        by_contra hnz; rw [← hQ0] at hnz; exact hcond (hbd Q0 m a hnz)
      rw [hP_zero, hQ_zero]
  let T_pi : ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) →ₗ[L] (IdxR → L) :=
    evR.comp (T_loc.rangeRestrict.comp eDom.symm.toLinearMap)
  have hrk_pi := LinearMap.finrank_range_add_finrank_ker T_pi
  have hpi_dom : Module.finrank L ((q : Fin (D + 1)) → LayerQ q.1 → Fin L_cap → L) = L_cap * triCount D w w u := by
    rw [← LinearEquiv.finrank_eq eDom]; exact hdom_total
  have hpi_rng : Module.finrank L (LinearMap.range T_pi) = Module.finrank L (LinearMap.range T_loc) := by
    have h1 : LinearMap.range T_pi = LinearMap.range evR := by
      ext y; simp only [LinearMap.mem_range, T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨⟨z, ⟨x, rfl⟩⟩, rfl⟩
        refine ⟨eDom x, ?_⟩
        rw [eDom.symm_apply_apply]; rfl
    rw [h1, LinearMap.finrank_range_of_inj hevR_inj]
  have hpi_ker : Module.finrank L (LinearMap.ker T_pi) = Module.finrank L (LinearMap.ker T_loc) := by
    let eKpi : LinearMap.ker T_pi ≃ₗ[L] LinearMap.ker T_loc :=
      { toFun := fun v => ⟨eDom.symm v.1, by
          have hv := LinearMap.mem_ker.mp v.2
          dsimp only [T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hv
          have h0 : T_loc.rangeRestrict (eDom.symm v.1) = 0 := hevR_inj (hv.trans (map_zero evR).symm)
          exact LinearMap.mem_ker.mpr (congrArg Subtype.val h0)⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        invFun := fun x => ⟨eDom x.1, by
          rw [LinearMap.mem_ker]; dsimp only [T_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [eDom.symm_apply_apply]
          have h0 : T_loc.rangeRestrict x.1 = 0 := Subtype.ext (LinearMap.mem_ker.mp x.2)
          rw [h0, map_zero]⟩
        left_inv := fun v => Subtype.ext (eDom.apply_symm_apply v.1)
        right_inv := fun x => Subtype.ext (eDom.symm_apply_apply x.1) }
    exact LinearEquiv.finrank_eq eKpi
  have hge_N : e * triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
    unfold triDegreeSum triCount; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left e (show q ≤ D by omega)) (by omega))
  rw [hpi_rng, hpi_ker, hker_total, hpi_dom] at hrk_pi
  change Module.Finite L (LinearMap.range T_loc) ∧
    Module.finrank L (LinearMap.range T_loc) = L_cap * triCount D w w u - e * triDegreeSum D w w u
  exact ⟨hfin_rng, by omega⟩

/-- **Simple-Pole (`e = 1`) Cleared Local Quotient Theorem:**
At a simple root `α` (`(X - C α) ∣ Dpole.block 0`), with `ν = localVal α 1 (singleLift 0 Crt) θ`,
`d ≤ D`, `r ≤ w`, `h ≤ u`, `a ≤ A`, `D + w ≤ L_cap`, `ν ≤ d + r`, there exists an `L`-submodule
`K_simp ≤ Source2` such that:
1. For every finite-dimensional `U ≤ TriRectAmbient D w w u A 0`:
   `finrank U - finrank (U ⊓ K_simp) ≤ (A + 1 + D) * (L_cap * yR - yN) - (A + 1 - a + D - d) * ((L_cap - ν) * pR - pN)`.
2. Every `M ∈ K_simp ∩ TriRectAmbient D w w u A 0` satisfies `(X - C α)^L_cap ∣ evalAt2 M z S`
   at every `(z, S)` with `MarkResidues Dpole z S` and `evalAt2 θ z S = 0`. -/
theorem simple_pole_quotient_codim_le {m D w u A d r h a L_cap : ℕ}
    (hd : d ≤ D) (hr : r ≤ w) (hh : h ≤ u) (ha : a ≤ A) (hL : D + w ≤ L_cap)
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (α : L)
    (hroot : Polynomial.X - Polynomial.C α ∣ Dpole.block 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hν_le : localVal α 1 (singleLift 0 Crt) θ ≤ d + r) :
    let ν := localVal α 1 (singleLift 0 Crt) θ
    let yR : ℤ := triCount D w w u
    let yN : ℤ := triDegreeSum D w w u
    let pR : ℤ := triCount (D - d) (w - r) (w - r) (u - h)
    let pN : ℤ := triDegreeSum (D - d) (w - r) (w - r) (u - h)
    ∃ K_simp : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U],
        U ≤ TriRectAmbient D w w u A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_simp : Submodule L Source2) : ℤ) ≤
          ((A + 1 + D : ℕ) : ℤ) * ((L_cap : ℤ) * yR - yN) -
          ((A + 1 - a + D - d : ℕ) : ℤ) * (((L_cap - ν : ℕ) : ℤ) * pR - pN)) ∧
      (∀ M ∈ K_simp, M ∈ TriRectAmbient D w w u A 0 →
        ∀ {z : K} {S : Polynomial K},
          MarkResidues Dpole z S → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ L_cap ∣ evalAt2 M z S) := by
  classical
  dsimp only
  set ν := localVal α 1 (singleLift 0 Crt) θ
  set D2 := D - d
  set w2 := w - r
  set u2 := u - h
  set A2 := A - a
  set a_c : L := -(Dpole.offset 0).eval α
  set b_c : L := (Dpole.constant 0).eval α
  set c_c : L := (Dpole.slope 0).eval α
  have hb_ne : b_c ≠ 0 := by
    obtain ⟨u0, v0, huv⟩ := Dpole.determinant 0
    have hev := congrArg (Polynomial.eval α) huv
    have hB0 : (Dpole.block 0).eval α = 0 := Polynomial.dvd_iff_isRoot.mp hroot
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hB0, mul_zero, add_zero] at hev
    intro hb0; simp [b_c, hb0] at hev
  let lin : SeedPoly := MvPolynomial.C b_c + MvPolynomial.C c_c * MvPolynomial.X 0
  let numZ : SeedPoly := MvPolynomial.C a_c * MvPolynomial.X 0
  have hlin_ne : lin ≠ 0 := by
    intro h0; have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : L))) h0
    simp [lin] at this; exact hb_ne this
  let linSF : SeedField := algebraMap SeedPoly SeedField lin
  let numZSF : SeedField := algebraMap SeedPoly SeedField numZ
  have hlinSF_ne : linSF ≠ 0 := fun h => hlin_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let res_α : SeedField := numZSF / linSF
  -- Congruence `(X - C (inc α)) ∣ singleLift 0 Crt - C res_α`:
  have hlift_congr : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ 1 ∣
      singleLift 0 Crt - Polynomial.C res_α := by
    rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    have hc := singleLift_zero_congr Crt
    have hrt : (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ∣
        (Dpole.block 0).map (algebraMap L SeedField) := by
      simpa using Polynomial.map_dvd (algebraMap L SeedField) hroot
    have h0 := Polynomial.dvd_iff_isRoot.mp (hrt.trans hc)
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map_apply] at h0
    have hlin_eval : (algebraMap L SeedField) ((Dpole.constant 0).eval α) +
        (algebraMap SeedPoly SeedField) (MvPolynomial.X 0) * (algebraMap L SeedField) ((Dpole.slope 0).eval α) = linSF := by
      simp [linSF, lin, b_c, c_c, IsScalarTower.algebraMap_apply L SeedPoly SeedField]; ring
    have hnum_eval : (algebraMap SeedPoly SeedField) (MvPolynomial.X 0) *
        (algebraMap L SeedField) ((Dpole.offset 0).eval α) = -numZSF := by
      simp [numZSF, numZ, a_c, IsScalarTower.algebraMap_apply L SeedPoly SeedField]; ring
    rw [hlin_eval, hnum_eval] at h0
    have hmul : linSF * (singleLift 0 Crt).eval (algebraMap L SeedField α) = numZSF := by linear_combination h0
    rw [eq_div_iff hlinSF_ne, mul_comm]; exact hmul
  have hν_eq : localVal α 1 (Polynomial.C res_α) θ = ν :=
    (localVal_eq_of_lift_congr α 1 (singleLift 0 Crt) (Polynomial.C res_α) hlift_congr θ).symm
  -- Cleared centering map `centerSimp deg P` (shifts `X ↦ X + α`, clears `Y ↦ lin Y + numZ, Z ↦ lin Z, E ↦ lin E` with `lin^{deg - grade2 e}`):
  let shiftXα : Source2 →+* Source2 :=
    MvPolynomial.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)))
  let clearY (deg : ℕ) (P : Source2) : Source2 :=
    ∑ m ∈ P.support,
      MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) *
        MvPolynomial.C (P.coeff m) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2
  let centerSimp (deg : ℕ) (P : Source2) : Source2 := clearY deg (shiftXα P)
  -- Key identity: `fwdSource0 (centerSimp deg P)` mapped to `RawSource2` (with `X ↦ X - α`) equals
  -- `linSF^deg * forward2Gen ((X - α)^1) (C res_α) P` (for `P` of `grade2 ≤ deg`)!
  let inc : Source2 →+* RawSource2 := MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))
  let shBack : RawSource2 →+* RawSource2 :=
    MvPolynomial.map (Polynomial.aeval (Polynomial.X - Polynomial.C (algebraMap L SeedField α))).toRingHom
  have hclear_fwd (deg : ℕ) (P : Source2) (hdeg : ∀ m ∈ P.support, grade2 m ≤ deg) :
      shBack (inc (fwdSource0 (centerSimp deg P))) =
        MvPolynomial.C (Polynomial.C (linSF ^ deg)) *
          forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) P := by
    have hshift_supp : ∀ m ∈ (shiftXα P).support, grade2 m ≤ deg := by
      intro m hm; apply hdeg m
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0]
    have hlin_res : linSF * res_α = numZSF := mul_div_cancel₀ _ hlinSF_ne
    have hf0_X0 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.C res_α) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _; rw [MvPolynomial.eval₂Hom_X']; simp [pow_one]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, inc, shBack, MvPolynomial.map_C,
        MvPolynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.algebraMap_eq, RingHom.coe_coe]
      have hmul : MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField lin)) * MvPolynomial.C (Polynomial.C res_α) =
          (MvPolynomial.C (Polynomial.C (algebraMap SeedPoly SeedField numZ)) : RawSource2) := by
        rw [← MvPolynomial.C_mul, ← Polynomial.C_mul]; exact congrArg (fun x => MvPolynomial.C (Polynomial.C x)) hlin_res
      dsimp only [linSF]
      linear_combination -hmul
    have hf0_X1 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 1 + MvPolynomial.X 0 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _; rw [MvPolynomial.eval₂Hom_X']; simp [pow_one]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
        inc, shBack, MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, RingHom.coe_coe, linSF]
    have hf0_X2 : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2))) =
        MvPolynomial.C (Polynomial.C linSF) * forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2) := by
      have hf : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2) =
          MvPolynomial.C (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) * MvPolynomial.X 2 + MvPolynomial.X 1 := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2) = _; rw [MvPolynomial.eval₂Hom_X']
        have h0 : hasse2 (Polynomial.X - Polynomial.C (algebraMap L SeedField α)) = 0 := by
          rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
        simp [pow_one, hasse2_C, h0]
      rw [hf]
      simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        inc, shBack, MvPolynomial.map_C, MvPolynomial.map_X,
        Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq,
        RingHom.coe_coe, linSF]
    have hcoeff_back (f : Polynomial SeedPoly) :
        shBack (inc (fwdSource0 (MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)))))) =
        MvPolynomial.C (f.map (algebraMap SeedPoly SeedField)) := by
      simp only [fwdSource0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, inc, shBack,
        MvPolynomial.map_C, Polynomial.coe_mapRingHom, RingHom.coe_coe]
      congr 1
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
      | monomial k c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_mul, map_pow, map_add,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe,
          Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq]
        rw [show (algebraMap SeedPoly SeedField) (MvPolynomial.C α) = algebraMap L SeedField α from
          (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm]
        ring
    -- Sum over `P.support`: note `(shiftXα P).support ⊆ P.support`!
    have hsum_eq : clearY deg (shiftXα P) =
        ∑ m ∈ P.support,
          MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) *
            MvPolynomial.C ((shiftXα P).coeff m) *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
            (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
      refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
      · rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0]
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    dsimp only [centerSimp]; rw [hsum_eq, map_sum, map_sum, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have hgm : grade2 m ≤ deg := hdeg m hm
    have hmul3 (U V : Source2) :
        shBack (inc (fwdSource0 (U * V))) = shBack (inc (fwdSource0 U)) * shBack (inc (fwdSource0 V)) := by
      rw [map_mul, map_mul, map_mul]
    have hpow3 (U : Source2) (n : ℕ) :
        shBack (inc (fwdSource0 (U ^ n))) = (shBack (inc (fwdSource0 U))) ^ n := by
      rw [map_pow, map_pow, map_pow]
    rw [hmul3, hmul3, hmul3, hmul3, hpow3, hpow3, hpow3, hf0_X0, hf0_X1, hf0_X2]
    have hcoeff_m : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
      simp [shiftXα, MvPolynomial.coeff_map]
    rw [hcoeff_m, hcoeff_back (P.coeff m)]
    have hlin_deg : shBack (inc (fwdSource0 (MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m)))))) =
        MvPolynomial.C (Polynomial.C (linSF ^ (deg - grade2 m))) := by
      simp [fwdSource0, inc, shBack, linSF]
    rw [hlin_deg, mul_pow, mul_pow, mul_pow]
    have hmon_rhs : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.monomial m (P.coeff m)) =
        MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0)) ^ m 0 *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1)) ^ m 1 *
          (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2)) ^ m 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
      have hfC : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.C (P.coeff m)) =
          MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) := by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (P.coeff m)) = _; rw [MvPolynomial.eval₂Hom_C]; rfl
      simp only [map_mul, map_pow, hfC]; ring
    rw [hmon_rhs]
    have hpow_lin : MvPolynomial.C (Polynomial.C (linSF ^ (deg - grade2 m))) *
        MvPolynomial.C (Polynomial.C linSF) ^ m 0 * MvPolynomial.C (Polynomial.C linSF) ^ m 1 *
        MvPolynomial.C (Polynomial.C linSF) ^ m 2 = (MvPolynomial.C (Polynomial.C (linSF ^ deg)) : RawSource2) := by
      simp only [← map_pow MvPolynomial.C, ← map_pow Polynomial.C, ← map_mul MvPolynomial.C, ← map_mul Polynomial.C]
      congr 1; congr 1; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; unfold grade2 at hgm ⊢; omega
    linear_combination
      (MvPolynomial.C ((P.coeff m).map (algebraMap SeedPoly SeedField)) *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 0)) ^ m 0 *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 1)) ^ m 1 *
        (forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) (MvPolynomial.X 2)) ^ m 2) * hpow_lin
  -- `centerSimp` is `L`-linear on `TriRectAmbient deg w_c w_c u_c A_c 0` and maps into `TriRectAmbient deg w_c w_c u_c (A_c + deg) 0`!
  have hclear_mem (deg w_c u_c A_c : ℕ) (P : Source2) (hP : P ∈ TriRectAmbient deg w_c w_c u_c A_c 0) :
      centerSimp deg P ∈ TriRectAmbient deg w_c w_c u_c (A_c + deg) 0 := by
    dsimp only [centerSimp, clearY]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_tri : TriSupport deg w_c w_c u_c m := by
      have hnz : (shiftXα P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hnzP : P.coeff m ≠ 0 := fun h0 => hnz (by simp [shiftXα, MvPolynomial.coeff_map, h0])
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr hnzP
      obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
      by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hP m b0 s0 (fun hc => hnt hc.1))
    have hcoeff_rect : ∀ b s0, (((shiftXα P).coeff m).coeff b).coeff s0 ≠ 0 → RectParam A_c 0 s0 := by
      intro b s0 hnz
      have hsh_eq : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
        simp [shiftXα, MvPolynomial.coeff_map]
      rw [hsh_eq] at hnz
      by_contra hnt
      have hzero : (((P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))).coeff b).coeff s0 = 0 := by
        have hP_s0 : ∀ k, ((P.coeff m).coeff k).coeff s0 = 0 := fun k => hP m k s0 (fun hc => hnt hc.2)
        -- Direct expansion via `Finset.sum`:
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul]
        have hconst : ((Polynomial.X ^ j * Polynomial.C (MvPolynomial.C α) ^ (k - j) * ((k.choose j : ℕ) : Polynomial SeedPoly)).coeff b) =
            MvPolynomial.C (((Polynomial.X ^ j * Polynomial.C α ^ (k - j) * ((k.choose j : ℕ) : Polynomial L)).coeff b)) := by
          rw [← Polynomial.coeff_map (MvPolynomial.C (σ := Fin 2) (R := L))]
          congr 1
          simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_natCast]
        rw [hconst, mul_comm, MvPolynomial.coeff_C_mul, hP_s0 k, mul_zero]
      exact hnz hzero
    -- Check the monomial expansion of `lin^{deg - grade2 m} * ((shiftXα P).coeff m) * (lin X0 + numZ)^{m 0} * (lin X1)^{m 1} * (lin X2)^{m 2}`!
    have hlin_deg : ∀ s ∈ lin.support, s 0 ≤ 1 ∧ s 1 = 0 := by
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
      · have : s = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp h1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        subst this; simp
      · obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
        have h1' : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
        have h2' : u2 = Finsupp.single 0 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
        subst h1'; subst h2'; simp
    have hnum_deg : ∀ s ∈ numZ.support, s 0 ≤ 1 ∧ s 1 = 0 := by
      intro s hs
      obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      have h1' : u1 = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu1 (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
      have h2' : u2 = Finsupp.single 0 1 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hu2 (by rw [MvPolynomial.coeff_X', if_neg (Ne.symm hne)])
      subst h1'; subst h2'; simp
    have hpow_deg (q : SeedPoly) (n : ℕ) (hq : ∀ s ∈ q.support, s 0 ≤ 1 ∧ s 1 = 0) :
        ∀ s ∈ (q ^ n).support, s 0 ≤ n ∧ s 1 = 0 := by
      induction n with
      | zero =>
        intro s hs; rw [pow_zero] at hs
        have : s = 0 := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hs (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)])
        subst this; simp
      | succ n ihn =>
        rw [pow_succ]; intro s hs
        obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
        have h1 := ihn u1 hu1; have h2 := hq u2 hu2; simp; omega
    rw [add_pow (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) (MvPolynomial.C (Polynomial.C numZ)) (m 0),
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hrew : MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) * MvPolynomial.C ((shiftXα P).coeff m) *
        ((MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0) ^ k * MvPolynomial.C (Polynomial.C numZ) ^ (m 0 - k) *
          ((m 0).choose k : Source2)) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 =
        MvPolynomial.monomial (jetMon3 k (m 1) (m 2))
          (Polynomial.C (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)) *
            (shiftXα P).coeff m) := by
      rw [mul_pow, mul_pow, mul_pow, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro l; simp),
        Fin.prod_univ_three]
      simp only [jetMon3_zero', jetMon3_one', jetMon3_two', map_mul, map_pow, map_natCast, pow_add]; ring
    rw [hrew]
    intro e b s0 hnot
    unfold coeffAt2
    rw [MvPolynomial.coeff_monomial]
    split_ifs with he
    · subst he
      have htri : TriSupport deg w_c w_c u_c (jetMon3 k (m 1) (m 2)) := by
        unfold TriSupport at hm_tri ⊢; simp only [jetMon3_zero', jetMon3_one', jetMon3_two']; omega
      have hnt_s0 : ¬ RectParam (A_c + deg) 0 s0 := fun hr0 => hnot ⟨htri, hr0⟩
      rw [Polynomial.coeff_C_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
      rw [Finset.mem_antidiagonal] at hs12
      by_cases hnz1 : (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)).coeff s1 = 0
      · rw [hnz1, zero_mul]
      · by_cases hnz2 : (((shiftXα P).coeff m).coeff b).coeff s2 = 0
        · rw [hnz2, mul_zero]
        · exfalso; apply hnt_s0
          have hs2 := hcoeff_rect b s2 hnz2
          have hs1_supp : s1 ∈ (lin ^ (deg - grade2 m + k + m 1 + m 2) * numZ ^ (m 0 - k) * ((m 0).choose k : SeedPoly)).support :=
            MvPolynomial.mem_support_iff.mpr hnz1
          obtain ⟨u12, hu12, u3, hu3, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs1_supp)
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu12)
          have h3 : u3 = 0 := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hu3 (by rw [← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
          have hu1_b := hpow_deg lin _ hlin_deg u1 hu1
          have hu2_b := hpow_deg numZ _ hnum_deg u2 hu2
          have hgm : grade2 m ≤ deg := hm_tri.1
          unfold grade2 at hgm hu1_b
          rw [← hs12]
          refine ⟨by simp [h3]; have := hs2.1; omega, by simp [h3]; have := hs2.2; omega⟩
    · simp
  -- Step 1: Target `TgtSub := Fin (A + D + 1) → range T_big` where `T_big := localTrunc L_cap ∘ fwdLocal L 1 0` on `LocalTri L L_cap D w w u`!
  let T_big : LocalTri L L_cap D w w u →ₗ[L] LocalJet L :=
    ((localTrunc L L_cap).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict (LocalTri L L_cap D w w u)
  let T_sm : LocalTri L (L_cap - ν) D2 w2 w2 u2 →ₗ[L] LocalJet L :=
    ((localTrunc L (L_cap - ν)).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).domRestrict
      (LocalTri L (L_cap - ν) D2 w2 w2 u2)
  have hbig_stat := fwdLocal_range_finrank_eq 1 D w u L_cap (by omega)
  simp only [one_mul] at hbig_stat
  have hL2 : D2 + w2 ≤ L_cap - ν := by omega
  have hsm_stat := fwdLocal_range_finrank_eq 1 D2 w2 u2 (L_cap - ν) (by omega)
  simp only [one_mul] at hsm_stat
  have hbig_ff : Module.Finite L (LinearMap.range T_big) ∧ Module.Free L (LinearMap.range T_big) := by
    refine range_localTrunc_free_finite L_cap D (LinearMap.range T_big) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_f : m ∈ (fwdLocal L 1 0 Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L L_cap (fwdLocal L 1 0 Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz; split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨fwdLocal1_grade2_le hQ_supp m hm_f, fun a ha => ?_⟩
    have hnz : ((localTrunc L L_cap (fwdLocal L 1 0 Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  have hsm_ff : Module.Finite L (LinearMap.range T_sm) ∧ Module.Free L (LinearMap.range T_sm) := by
    refine range_localTrunc_free_finite (L_cap - ν) D2 (LinearMap.range T_sm) fun P hP m hm => ?_
    obtain ⟨Q, rfl⟩ := hP
    have hQ_supp : ∀ e ∈ Q.1.support, grade2 e ≤ D2 := fun e he => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      by_contra hgt; exact Polynomial.mem_support_iff.mp hb (Q.2 e b (fun hc => hgt hc.1.1))
    have hm_f : m ∈ (fwdLocal L 1 0 Q.1).support := by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      have hnz : ((localTrunc L (L_cap - ν) (fwdLocal L 1 0 Q.1)).coeff m).coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
      rw [coeff_localTrunc] at hnz; split_ifs at hnz
      · exact MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
      · exact (hnz rfl).elim
    refine ⟨fwdLocal1_grade2_le hQ_supp m hm_f, fun a ha => ?_⟩
    have hnz : ((localTrunc L (L_cap - ν) (fwdLocal L 1 0 Q.1)).coeff m).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
    rw [coeff_localTrunc] at hnz; split_ifs at hnz with hlt
    · exact hlt
    · exact (hnz rfl).elim
  haveI : Module.Finite L (LinearMap.range T_big) := hbig_ff.1
  haveI : Module.Free L (LinearMap.range T_big) := hbig_ff.2
  haveI : Module.Finite L (LinearMap.range T_sm) := hsm_ff.1
  haveI : Module.Free L (LinearMap.range T_sm) := hsm_ff.2
  let Target := Fin (A + D + 1) → LocalJet L
  let TgtSub : Submodule L Target := Submodule.pi Set.univ fun _ => LinearMap.range T_big
  have hfin_TgtSub : Module.Finite L TgtSub := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + D + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Module.Finite.equiv ePi.symm
  have hdim_TgtSub : Module.finrank L TgtSub = (A + 1 + D) * (L_cap * triCount D w w u - triDegreeSum D w w u) := by
    let ePi : TgtSub ≃ₗ[L] (Fin (A + D + 1) → LinearMap.range T_big) :=
      { toFun := fun x j => ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨fun j => (y j).1, fun j _ => (y j).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hbig_stat.2, show A + D + 1 = A + 1 + D by omega]
  -- `centerSimp D` is `L`-linear on `TriRectAmbient D w w u A 0`:
  have hclear_add (P Q : Source2) (hP : ∀ m ∈ P.support, grade2 m ≤ D) (hQ : ∀ m ∈ Q.support, grade2 m ≤ D) :
      centerSimp D (P + Q) = centerSimp D P + centerSimp D Q := by
    -- Check using injectivity of `shBack ∘ inc ∘ fwdSource0`? Even easier: `clearY D` is a sum over `P.support ∪ Q.support`!
    dsimp only [centerSimp, clearY]
    rw [map_add shiftXα]
    let S := (shiftXα P).support ∪ (shiftXα Q).support
    have hsub1 : (shiftXα P + shiftXα Q).support ⊆ S := MvPolynomial.support_add
    have hsubP : (shiftXα P).support ⊆ S := Finset.subset_union_left
    have hsubQ : (shiftXα Q).support ⊆ S := Finset.subset_union_right
    let term (R : Source2) (m : Fin 3 →₀ ℕ) : Source2 :=
      MvPolynomial.C (Polynomial.C (lin ^ (D - grade2 m))) * MvPolynomial.C (R.coeff m) *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
        (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2
    have hrew (R : Source2) (hsub : R.support ⊆ S) :
        ∑ m ∈ R.support, term R m = ∑ m ∈ S, term R m :=
      Finset.sum_subset hsub fun m _ hm => by simp [term, MvPolynomial.notMem_support_iff.mp hm]
    change ∑ m ∈ (shiftXα P + shiftXα Q).support, term (shiftXα P + shiftXα Q) m =
      (∑ m ∈ (shiftXα P).support, term (shiftXα P) m) + (∑ m ∈ (shiftXα Q).support, term (shiftXα Q) m)
    rw [hrew _ hsub1, hrew _ hsubP, hrew _ hsubQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [term]; rw [MvPolynomial.coeff_add, map_add]; ring
  have hclear_smul (c : L) (P : Source2) : centerSimp D (c • P) = c • centerSimp D P := by
    dsimp only [centerSimp, clearY]
    have hsh : shiftXα (c • P) = c • shiftXα P := by
      apply MvPolynomial.ext; intro m; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s
      simp only [shiftXα, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, Polynomial.coeff_smul,
        Polynomial.coe_eval₂RingHom]
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.smul_sum]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hsm_poly (f : Polynomial SeedPoly) : c • f = Polynomial.C (MvPolynomial.C c) * f := by
          apply Polynomial.ext; intro n; apply MvPolynomial.ext; intro s'
          rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, smul_eq_mul]
        have hdeg_eq : (c • P.coeff m).natDegree = (P.coeff m).natDegree := by
          rw [hsm_poly, Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr hc0)]
        rw [hdeg_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coeff_smul, MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc,
          Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
    rw [hsh, Finset.smul_sum]
    have hsub : (c • shiftXα P).support ⊆ (shiftXα P).support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, show MvPolynomial.C (c • (shiftXα P).coeff m) =
        c • (MvPolynomial.C ((shiftXα P).coeff m) : Source2) by
      apply MvPolynomial.ext; intro e; simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C]]
    simp only [smul_mul_assoc, mul_smul_comm]
  -- Linear map `simpMap : TriRectAmbient D w w u A 0 →ₗ[L] Target`:
  let simpMap : TriRectAmbient D w w u A 0 →ₗ[L] Target :=
    { toFun := fun M j => localTrunc L L_cap (z0Slice j.1 (fwdSource0 (centerSimp D M.1)))
      map_add' := fun P Q => by
        funext j
        have hP : ∀ m ∈ P.1.support, grade2 m ≤ D := fun m hm => by
          obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
          obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
          by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (P.2 m b s (fun hc => hnt hc.1.1))
        have hQ : ∀ m ∈ Q.1.support, grade2 m ≤ D := fun m hm => by
          obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
          obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
          by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (Q.2 m b s (fun hc => hnt hc.1.1))
        simp only [Submodule.coe_add, hclear_add P.1 Q.1 hP hQ, map_add, Pi.add_apply]; rfl
      map_smul' := fun c P => by
        funext j
        simp only [SetLike.val_smul, hclear_smul c P.1, fwdSource0_smul, map_smul, RingHom.id_apply, Pi.smul_apply]; rfl }
  have hsimp_mem_TgtSub (M : TriRectAmbient D w w u A 0) : simpMap M ∈ TgtSub := by
    intro j _
    have hcm := hclear_mem D w u A M.1 M.2
    dsimp only [simpMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [z0Slice_fwdSource0]
    set P0 := z0Slice j.1 (centerSimp D M.1)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      intro e he
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      have hnz : coeffAt2 (centerSimp D M.1) e b0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb0
      by_contra hnt; exact hnz (hcm e b0 _ (fun hc => hnt hc.1))
    have htr : localTrunc L L_cap P0 ∈ LocalTri L L_cap D w w u := by
      intro e b hnot; rw [coeff_localTrunc]; split_ifs with hb
      · by_contra hnz; exact hnot ⟨hP0_supp e (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])), hb⟩
      · rfl
    refine ⟨⟨localTrunc L L_cap P0, htr⟩, ?_⟩
    change localTrunc L L_cap (fwdLocal L 1 0 (localTrunc L L_cap P0)) = localTrunc L L_cap (fwdLocal L 1 0 P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd : (MvPolynomial.C (Polynomial.X ^ L_cap) : LocalJet L) ∣ localTrunc L L_cap P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]; split_ifs <;> simp
    simpa [fwdLocal] using map_dvd (fwdLocal L 1 0).toRingHom hdvd
  -- Step 2: Allowed subspace `Allowed_simp ≤ TgtSub` via `Θ_s = fwdSource0 (centerSimp d θ)`!
  set Θ_s : Source2 := fwdSource0 (centerSimp d θ)
  have hθ_supp : ∀ m ∈ θ.support, grade2 m ≤ d := fun m hm => by
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (hθ_rect m b s (fun hc => hnt hc.1.1))
  have hΘ_dvd_iff (k : ℕ) : (MvPolynomial.C (Polynomial.X ^ k : Polynomial SeedPoly) : Source2) ∣ Θ_s ↔ k ≤ ν := by
    have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ 1) (Polynomial.C res_α) θ ≠ 0 :=
      fun h => hθne (forward2Gen_pow_injective α 1 _ (h.trans (map_zero _).symm))
    rw [← hν_eq, ← t_pow_dvd_forward2Gen_iff α 1 (Polynomial.C res_α) θ hFne k]
    have hid := hclear_fwd d θ hθ_supp
    let shFwd : RawSource2 →+* RawSource2 :=
      MvPolynomial.map (Polynomial.aeval (Polynomial.X + Polynomial.C (algebraMap L SeedField α))).toRingHom
    have hcomp1 : shFwd.comp shBack = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro f; simp only [RingHom.comp_apply, RingHom.id_apply, shFwd, shBack, MvPolynomial.map_C]
        congr 1; induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [RingHom.coe_coe, map_add, hp, hq]
        | monomial n c =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Polynomial.algebraMap_eq, map_sub, add_sub_cancel_right]
      · intro j; simp [shFwd, shBack]
    have hstep1 : (MvPolynomial.C (Polynomial.X ^ k : Polynomial SeedPoly) : Source2) ∣ Θ_s ↔
        (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) ∣ inc Θ_s := by
      constructor
      · intro h; simpa [inc, MvPolynomial.map_C] using map_dvd inc h
      · intro hdvd
        have hzero (e : Fin 3 →₀ ℕ) (b : ℕ) (hb : b < k) : (Θ_s.coeff e).coeff b = 0 := by
          obtain ⟨U, hU⟩ := hdvd
          have hc := congrArg (fun R : RawSource2 => (R.coeff e).coeff b) hU
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
          simp only [inc, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map] at hc
          exact IsFractionRing.injective SeedPoly SeedField (hc.trans (map_zero _).symm)
        refine ⟨∑ e ∈ Θ_s.support, MvPolynomial.monomial e (Θ_s.coeff e /ₘ Polynomial.X ^ k), ?_⟩
        apply MvPolynomial.ext; intro e; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        by_cases he : e ∈ Θ_s.support
        · rw [Finset.sum_eq_single e]
          · rw [MvPolynomial.coeff_monomial, if_pos rfl]
            have hXd : Polynomial.X ^ k ∣ Θ_s.coeff e := Polynomial.X_pow_dvd_iff.mpr (hzero e)
            have hdm := Polynomial.modByMonic_add_div (Θ_s.coeff e) (Polynomial.X ^ k)
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow k)).mpr hXd, zero_add] at hdm
            exact hdm.symm
          · intro d' _ hd'; rw [MvPolynomial.coeff_monomial, if_neg hd']
          · intro h'; exact (h' he).elim
        · rw [Finset.sum_eq_zero (fun d' hd' => by rw [MvPolynomial.coeff_monomial, if_neg (show d' ≠ e from fun h => he (h ▸ hd'))]),
            mul_zero, MvPolynomial.notMem_support_iff.mp he]
    have hstep2 : (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) ∣ inc Θ_s ↔
        (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k) : RawSource2) ∣ shBack (inc Θ_s) := by
      constructor
      · intro h
        have h2 := map_dvd shBack h
        rwa [show shBack (MvPolynomial.C (Polynomial.X ^ k)) =
            (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k) : RawSource2) by
          simp only [shBack, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe, map_pow, Polynomial.aeval_X]] at h2
      · intro h; have h2 := map_dvd shFwd h
        rw [show shFwd (shBack (inc Θ_s)) = inc Θ_s from RingHom.congr_fun hcomp1 _] at h2
        rwa [show shFwd (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap L SeedField α)) ^ k)) =
            (MvPolynomial.C (Polynomial.X ^ k) : RawSource2) by
          simp only [shFwd, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            RingHom.coe_coe]
          congr 1; simp] at h2
    rw [hstep1, hstep2, hid]
    have hunit : IsUnit (MvPolynomial.C (Polynomial.C (linSF ^ d)) : RawSource2) :=
      isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (Polynomial.C (linSF ^ d)⁻¹), by
        rw [← MvPolynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero d hlinSF_ne), map_one, map_one]⟩
    exact hunit.dvd_mul_left
  obtain ⟨Θ_0, hΘ_0⟩ := (hΘ_dvd_iff ν).mpr le_rfl
  have hΘ_0_ndvd : ¬ (MvPolynomial.C Polynomial.X : Source2) ∣ Θ_0 := by
    rintro ⟨U, hU⟩
    have h1 : (MvPolynomial.C (Polynomial.X ^ (ν + 1) : Polynomial SeedPoly) : Source2) ∣ Θ_s :=
      ⟨U, by rw [hΘ_0, hU, pow_succ, map_mul]; ring⟩
    have := (hΘ_dvd_iff (ν + 1)).mp h1; omega
  -- Right inverse on `range T_sm`:
  let bSm := Module.finBasis L (LinearMap.range T_sm)
  have hpre : ∀ idx, ∃ q : LocalTri L (L_cap - ν) D2 w2 w2 u2, T_sm q = (bSm idx).1 := fun idx => (bSm idx).2
  choose qSm hqSm using hpre
  let qLift : LinearMap.range T_sm →ₗ[L] LocalJet L := bSm.constr L fun idx => (qSm idx).1
  have hqLift_spec (y : LinearMap.range T_sm) : localTrunc L (L_cap - ν) (fwdLocal L 1 0 (qLift y)) = y.1 := by
    have hlin : ((localTrunc L (L_cap - ν)).comp ((fwdLocal L 1 0).restrictScalars L).toLinearMap).comp qLift =
        (LinearMap.range T_sm).subtype := by
      apply bSm.ext; intro idx
      simp only [LinearMap.comp_apply, qLift, Module.Basis.constr_basis, Submodule.coe_subtype]; exact hqSm idx
    exact LinearMap.congr_fun hlin y
  have hqLift_mem (y : LinearMap.range T_sm) : qLift y ∈ LocalTri L (L_cap - ν) D2 w2 w2 u2 := by
    have hspan : qLift y ∈ Submodule.span L (Set.range fun idx => (qSm idx).1) := by
      rw [← bSm.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun idx _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (by simp only [qLift, Module.Basis.constr_basis]; exact Submodule.subset_span ⟨idx, rfl⟩)
    exact (Submodule.span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact (qSm idx).2)) hspan
  set degQ := A2 + D2
  let qSrc : (Fin (degQ + 1) → LinearMap.range T_sm) →ₗ[L] Source2 :=
    { toFun := fun y => ∑ k : Fin (degQ + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
          localJetToSource (qLift (y k))
      map_add' := fun y1 y2 => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _
        simp only [Pi.smul_apply, map_smul]
        have hsc : localJetToSource (c • qLift (y k)) = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) *
            localJetToSource (qLift (y k)) := by
          apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'; apply MvPolynomial.ext; intro s'
          rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          change coeffAt2 (localJetToSource (c • qLift (y k))) e' b' s' =
            (MvPolynomial.C c * (((localJetToSource (qLift (y k))).coeff e').coeff b')).coeff s'
          rw [MvPolynomial.coeff_C_mul]
          change coeffAt2 (localJetToSource (c • qLift (y k))) e' b' s' =
            c * coeffAt2 (localJetToSource (qLift (y k))) e' b' s'
          rw [coeffAt2_localJetToSource, coeffAt2_localJetToSource, MvPolynomial.coeff_smul,
            Polynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp
        rw [hsc]; apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s0
        simp only [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, smul_eq_mul]
        rw [← mul_assoc, mul_comm (MvPolynomial.X 0 ^ k.1), mul_assoc, MvPolynomial.coeff_C_mul] }
  let allowMap : (Fin (degQ + 1) → LinearMap.range T_sm) →ₗ[L] Target :=
    { toFun := fun y j => localTrunc L L_cap (z0Slice j.1 (Θ_s * fwdSource0 (qSrc y)))
      map_add' := fun y1 y2 => by funext j; simp only [Pi.add_apply, map_add, mul_add]; rfl
      map_smul' := fun c y => by
        funext j; simp only [RingHom.id_apply, Pi.smul_apply, map_smul, fwdSource0_smul, mul_smul_comm]; rfl }
  have hprod_rect (y : Fin (degQ + 1) → LinearMap.range T_sm) :
      centerSimp d θ * qSrc y ∈ TriRectAmbient D w w u (A + D) 0 := by
    have hθc := hclear_mem d r h a θ hθ_rect
    have hq_rect : qSrc y ∈ TriRectAmbient D2 w2 w2 u2 degQ 0 := by
      dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun k _ => ?_
      intro e b s0 hnot
      change (((MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k.1)) *
        localJetToSource (qLift (y k))).coeff e).coeff b).coeff s0 = 0
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k))) e b (s0 - Finsupp.single 0 k.1) = 0
        rw [coeffAt2_localJetToSource]; split_ifs with hsub
        · have hs0_eq : s0 = Finsupp.single 0 k.1 := le_antisymm (tsub_eq_zero_iff_le.mp hsub) hle
          have hrect : RectParam degQ 0 s0 := by rw [hs0_eq]; exact ⟨by simpa using Nat.lt_succ_iff.mp k.2, by simp⟩
          exact (hqLift_mem (y k)) e b (fun hc => hnot ⟨hc.1, hrect⟩)
        · rfl
      · rfl
    intro e b s0 hnot
    change (((centerSimp d θ * qSrc y).coeff e).coeff b).coeff s0 = 0
    rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨e1, e2⟩ he12 => ?_
    rw [Finset.mem_antidiagonal] at he12; rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun ⟨b1, b2⟩ _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨s1, s2⟩ hs12 => ?_
    rw [Finset.mem_antidiagonal] at hs12
    by_cases h1 : TriSupport d r r h e1 ∧ RectParam (a + d) 0 s1
    · by_cases h2 : TriSupport D2 w2 w2 u2 e2 ∧ RectParam degQ 0 s2
      · exfalso; apply hnot; rw [← he12, ← hs12]
        rcases h1 with ⟨⟨h1D, h1t, h1u, h1w⟩, ⟨h1a, h1b⟩⟩
        rcases h2 with ⟨⟨h2D, h2t, h2u, h2w⟩, ⟨h2a, h2b⟩⟩
        refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩,
          ⟨by simp; omega, by simp; omega⟩⟩
      · rw [show (((qSrc y).coeff e2).coeff b2).coeff s2 = 0 from hq_rect e2 b2 s2 h2, mul_zero]
    · rw [show (((centerSimp d θ).coeff e1).coeff b1).coeff s1 = 0 from hθc e1 b1 s1 h1, zero_mul]
  have hallow_mem_TgtSub (y : Fin (degQ + 1) → LinearMap.range T_sm) : allowMap y ∈ TgtSub := by
    intro j _
    dsimp only [allowMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_mul fwdSource0, z0Slice_fwdSource0]
    set P0 := z0Slice j.1 (centerSimp d θ * qSrc y)
    have hP0_supp : ∀ e ∈ P0.support, TriSupport D w w u e := by
      intro e he
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
      have hnz : coeffAt2 (centerSimp d θ * qSrc y) e b0 (Finsupp.single 0 j.1) ≠ 0 := by
        rw [← coeff_z0Slice]; exact Polynomial.mem_support_iff.mp hb0
      by_contra hnt; exact hnz (hprod_rect y e b0 _ (fun hc => hnt hc.1))
    have htr : localTrunc L L_cap P0 ∈ LocalTri L L_cap D w w u := by
      intro e b hnot; rw [coeff_localTrunc]; split_ifs with hb
      · by_contra hnz; exact hnot ⟨hP0_supp e (MvPolynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])), hb⟩
      · rfl
    refine ⟨⟨localTrunc L L_cap P0, htr⟩, ?_⟩
    change localTrunc L L_cap (fwdLocal L 1 0 (localTrunc L L_cap P0)) = localTrunc L L_cap (fwdLocal L 1 0 P0)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, localTrunc_eq_zero_iff]
    have hdvd : (MvPolynomial.C (Polynomial.X ^ L_cap) : LocalJet L) ∣ localTrunc L L_cap P0 - P0 := by
      rw [← localTrunc_eq_zero_iff, map_sub]
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      simp only [MvPolynomial.coeff_sub, Polynomial.coeff_sub, coeff_localTrunc,
        MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]; split_ifs <;> simp
    simpa [fwdLocal] using map_dvd (fwdLocal L 1 0).toRingHom hdvd
  -- `fwdSource0` preserves `IsOnePole` and `z₀`-degree cap `A + D`:
  have hfwd_rect (R : Source2) (hR : R ∈ TriRectAmbient D w w u (A + D) 0) :
      IsOnePole (fwdSource0 R) ∧ ∀ e b s0, coeffAt2 (fwdSource0 R) e b s0 ≠ 0 → s0 0 ≤ A + D := by
    have h1 : IsOnePole (fwdSource0 R) := isOnePole_fwdSource0 (isOnePole_of_rect hR)
    refine ⟨h1, fun e b s0 hnz => ?_⟩
    have hs1 := h1 e b s0 hnz
    have hseq : s0 = Finsupp.single 0 (s0 0) := by ext l; fin_cases l <;> dsimp only <;> simp [hs1]
    by_contra hgt
    rw [hseq, ← coeff_z0Slice, z0Slice_fwdSource0] at hnz
    have hz : z0Slice (s0 0) R = 0 := by
      apply MvPolynomial.ext; intro e'; apply Polynomial.ext; intro b'
      rw [coeff_z0Slice, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero]
      exact hR e' b' (Finsupp.single 0 (s0 0)) (fun hc => hgt (by simpa using hc.2.1))
    rw [hz, map_zero, MvPolynomial.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hnz
    exact hnz rfl
  -- Injectivity of `allowMap`:
  have hallow_inj : Function.Injective allowMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hfr := hfwd_rect (centerSimp d θ * qSrc y) (hprod_rect y)
    rw [map_mul fwdSource0] at hfr
    have hdvd_L : (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly) : Source2) ∣ Θ_s * fwdSource0 (qSrc y) := by
      rw [source_eq_sum_z0Slice hfr.1 hfr.2]
      refine Finset.dvd_sum fun j _ => ?_
      have hj0 : localTrunc L L_cap (z0Slice j.1 (Θ_s * fwdSource0 (qSrc y))) = 0 := congrFun hy j
      obtain ⟨Q, hQ⟩ := (localTrunc_eq_zero_iff L_cap _).mp hj0
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource Q, ?_⟩
      rw [hQ, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ L_cap)) = MvPolynomial.C (Polynomial.X ^ L_cap) from by
        simp [localJetToSource]]; ring
    have hdvd_Lν : (MvPolynomial.C (Polynomial.X ^ (L_cap - ν) : Polynomial SeedPoly) : Source2) ∣ fwdSource0 (qSrc y) := by
      rw [hΘ_0, mul_assoc] at hdvd_L
      obtain ⟨U, hU⟩ := hdvd_L
      have hsplit : (Polynomial.X : Polynomial SeedPoly) ^ L_cap = Polynomial.X ^ ν * Polynomial.X ^ (L_cap - ν) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, map_mul, mul_assoc] at hU
      have hdvd1 : (MvPolynomial.C (Polynomial.X ^ (L_cap - ν) : Polynomial SeedPoly) : Source2) ∣ Θ_0 * fwdSource0 (qSrc y) :=
        ⟨U, mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero ν Polynomial.X_ne_zero)) hU⟩
      exact X_pow_dvd_of_dvd_mul_of_not_dvd hΘ_0_ndvd hdvd1
    funext k; apply Subtype.ext
    rw [← hqLift_spec (y k)]
    have hk_eq : z0Slice k.1 (qSrc y) = qLift (y k) := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
      rw [coeff_z0Slice]; dsimp only [qSrc, LinearMap.coe_mk, AddHom.coe_mk]
      change (((∑ k' : Fin (degQ + 1), MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ k'.1)) *
        localJetToSource (qLift (y k'))).coeff e).coeff b).coeff (Finsupp.single 0 k.1) = _
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
      · rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul', if_pos le_rfl, one_mul]
        change coeffAt2 (localJetToSource (qLift (y k))) e b (Finsupp.single 0 k.1 - Finsupp.single 0 k.1) = _
        rw [tsub_self, coeffAt2_localJetToSource, if_pos rfl]
      · intro k' _ hne
        rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]; change coeffAt2 (localJetToSource (qLift (y k'))) e b (Finsupp.single 0 k.1 - Finsupp.single 0 k'.1) = 0
          rw [coeffAt2_localJetToSource, if_neg]
          intro hsub; apply hne; apply Fin.ext
          have h0 := congrArg (fun f : Exponent => f 0) hsub; have hle0 := hle 0; simp at h0 hle0; omega
        · rfl
      · intro h'; exact (h' (Finset.mem_univ k)).elim
    change localTrunc L (L_cap - ν) (fwdLocal L 1 0 (qLift (y k))) = 0
    rw [← hk_eq, ← z0Slice_fwdSource0, localTrunc_eq_zero_iff]
    obtain ⟨U, hU⟩ := hdvd_Lν
    refine ⟨z0Slice k.1 U, ?_⟩
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b
    rw [coeff_z0Slice, hU]; unfold coeffAt2
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp [coeffAt2, coeff_z0Slice]
  -- Step 3: Define `K_simp ≤ Source2` as the image of `comap simpMap Allowed` under `TriRectAmbient.subtype`!
  let Allowed : Submodule L Target := LinearMap.range allowMap
  let K_sub : Submodule L (TriRectAmbient D w w u A 0) := Submodule.comap simpMap Allowed
  let K_simp : Submodule L Source2 := Submodule.map (TriRectAmbient D w w u A 0).subtype K_sub
  have hAllowed_le : Allowed ≤ TgtSub := by rintro _ ⟨y, rfl⟩; exact hallow_mem_TgtSub y
  have hfin_Allowed : Module.Finite L Allowed := by
    haveI : Module.Finite L (Fin (degQ + 1) → LinearMap.range T_sm) := Module.Finite.pi
    exact Module.Finite.range allowMap
  have hdim_Allowed : Module.finrank L Allowed =
      (A + 1 - a + D - d) * ((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2) := by
    rw [LinearMap.finrank_range_of_inj hallow_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsm_stat.2, show degQ + 1 = A + 1 - a + D - d by omega]
  refine ⟨K_simp, ?_, ?_⟩
  · -- Codimension bound:
    intro U hU_fin hU_le
    let inclU : U →ₗ[L] TriRectAmbient D w w u A 0 := Submodule.inclusion hU_le
    let fU : U →ₗ[L] TgtSub :=
      LinearMap.codRestrict TgtSub (simpMap.comp inclU) fun x => hsimp_mem_TgtSub (inclU x)
    let ASub : Submodule L TgtSub := Submodule.comap TgtSub.subtype Allowed
    have hcomap_eq : Submodule.comap fU ASub = Submodule.comap U.subtype K_simp := by
      ext x
      simp only [Submodule.mem_comap, fU, ASub, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.coe_subtype, K_simp, K_sub, Submodule.mem_map]
      constructor
      · intro h; exact ⟨inclU x, h, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have : inclU x = y := Subtype.ext hyx.symm
        rwa [this]
    have hker_finrank : Module.finrank L (Submodule.comap fU ASub) = Module.finrank L (U ⊓ K_simp : Submodule L Source2) := by
      rw [hcomap_eq]
      let eK : Submodule.comap U.subtype K_simp ≃ₗ[L] (U ⊓ K_simp : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eK
    have hcomap_dim : Module.finrank L ASub = Module.finrank L Allowed := by
      let eA : ASub ≃ₗ[L] Allowed :=
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hAllowed_le y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq eA
    have hineq := finrank_le_finrank_comap_add_sub fU ASub
    rw [hker_finrank, hcomap_dim, hdim_Allowed, hdim_TgtSub] at hineq
    have hge1 : triDegreeSum D w w u ≤ L_cap * triCount D w w u := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hge2 : triDegreeSum D2 w2 w2 u2 ≤ (L_cap - ν) * triCount D2 w2 w2 u2 := by
      unfold triDegreeSum triCount; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_; rw [Finset.mem_range] at hq
      exact Nat.mul_le_mul_right _ (by omega)
    have hcast1 : ((L_cap * triCount D w w u - triDegreeSum D w w u : ℕ) : ℤ) =
        (L_cap : ℤ) * (triCount D w w u : ℤ) - (triDegreeSum D w w u : ℤ) := by omega
    have hcast2 : (((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2 : ℕ) : ℤ) =
        ((L_cap - ν : ℕ) : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (triDegreeSum D2 w2 w2 u2 : ℤ) := by omega
    have hZ : (Module.finrank L U : ℤ) + ((A + 1 - a + D - d : ℕ) : ℤ) *
        (((L_cap - ν) * triCount D2 w2 w2 u2 - triDegreeSum D2 w2 w2 u2 : ℕ) : ℤ) ≤
        (Module.finrank L (U ⊓ K_simp : Submodule L Source2) : ℤ) +
        ((A + 1 + D : ℕ) : ℤ) * ((L_cap * triCount D w w u - triDegreeSum D w w u : ℕ) : ℤ) := by
      exact_mod_cast hineq
    rw [hcast1, hcast2] at hZ
    linarith
  · -- Vanishing: `(X - C α)^L_cap ∣ evalAt2 M z S`!
    intro M hM_ker hM_rect z S hres hθ0
    obtain ⟨M', hM'ker, rfl⟩ := hM_ker
    obtain ⟨y, hy⟩ := hM'ker
    -- `X^L_cap ∣ fwdSource0 (centerSimp D M'.1 - centerSimp d θ * qSrc y)`!
    set Δ := centerSimp D M'.1 - centerSimp d θ * qSrc y
    have hΔ_rect : Δ ∈ TriRectAmbient D w w u (A + D) 0 := by
      intro e b s0 hnot
      dsimp only [Δ]; unfold coeffAt2
      rw [MvPolynomial.coeff_sub, Polynomial.coeff_sub, MvPolynomial.coeff_sub]
      change coeffAt2 (centerSimp D M'.1) e b s0 - coeffAt2 (centerSimp d θ * qSrc y) e b s0 = 0
      rw [hclear_mem D w u A M'.1 M'.2 e b s0 hnot, hprod_rect y e b s0 hnot, sub_zero]
    have hΔ_fr := hfwd_rect Δ hΔ_rect
    have hdvd_Δ : (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly) : Source2) ∣ fwdSource0 Δ := by
      rw [source_eq_sum_z0Slice hΔ_fr.1 hΔ_fr.2]
      refine Finset.dvd_sum fun j _ => ?_
      have hj0 : localTrunc L L_cap (z0Slice j.1 (fwdSource0 Δ)) = 0 := by
        dsimp only [Δ]; rw [map_sub, map_sub, map_sub, map_mul, sub_eq_zero]
        exact (congrFun hy j).symm
      obtain ⟨U, hU⟩ := (localTrunc_eq_zero_iff L_cap _).mp hj0
      refine ⟨MvPolynomial.C (Polynomial.C (MvPolynomial.X 0 ^ j.1)) * localJetToSource U, ?_⟩
      rw [hU, map_mul, show localJetToSource (MvPolynomial.C (Polynomial.X ^ L_cap)) = MvPolynomial.C (Polynomial.X ^ L_cap) from by
        simp [localJetToSource]]; ring
    -- Evaluate at `(z, S)`: first verify `evalSeedAt z lin ≠ 0` and `(X - C α) ∣ liftPoly S - C (evalSeedAt z numZ / evalSeedAt z lin)`!
    have hlin_z_ne : evalSeedAt z lin ≠ 0 := by
      have hcop := (hres 0).1
      obtain ⟨u0, v0, huv⟩ := hcop
      have hev := congrArg (Polynomial.eval α) huv
      have hB0 : (Dpole.block 0).eval α = 0 := Polynomial.dvd_iff_isRoot.mp hroot
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hB0, mul_zero, add_zero] at hev
      have heq : evalSeedAt z lin = (residueAt Dpole 0 (seedPair z 0)).eval α := by
        simp [evalSeedAt, lin, residueAt, b_c, c_c, seedPair]; ring
      rw [heq]; intro h0; simp [h0] at hev
    set val_z : L := evalSeedAt z numZ / evalSeedAt z lin
    have hS_congr : Polynomial.X - Polynomial.C α ∣ liftPoly S - Polynomial.C val_z := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
      have h0 := Polynomial.dvd_iff_isRoot.mp (hroot.trans (hres 0).2)
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h0
      have hlin_ev : (residueAt Dpole 0 (seedPair z 0)).eval α = evalSeedAt z lin := by
        simp [evalSeedAt, lin, residueAt, b_c, c_c, seedPair]; ring
      have hnum_ev : seedPair z 0 * (Dpole.offset 0).eval α = -evalSeedAt z numZ := by
        simp [evalSeedAt, numZ, a_c, seedPair]; ring
      rw [hlin_ev, hnum_ev] at h0
      have hmul : evalSeedAt z lin * (liftPoly S).eval α = evalSeedAt z numZ := by linear_combination h0
      dsimp only [val_z]; rw [eq_div_iff hlin_z_ne, mul_comm]; exact hmul
    obtain ⟨Q_S, hQ_S⟩ := hS_congr
    have hS_eq : liftPoly S = (Polynomial.X - Polynomial.C α) * Q_S + Polynomial.C val_z := by
      rw [← hQ_S, sub_add_cancel]
    -- Apply ring hom `evZ : Source2 →+* Polynomial L` sending `z₀ ↦ z, X ↦ X - α, (Y, Z, E) ↦ (Q_S, Q_S', hasse2 Q_S)`!
    let evZ : Source2 →+* Polynomial L :=
      MvPolynomial.eval₂Hom
        (Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) (Polynomial.X - Polynomial.C α))
        ![Q_S, Q_S.derivative, hasse2 Q_S]
    have hevZ_clear (deg : ℕ) (P : Source2) (hdeg : ∀ m ∈ P.support, grade2 m ≤ deg) :
        evZ (fwdSource0 (centerSimp deg P)) = Polynomial.C (evalSeedAt z lin ^ deg) * evalAt2 P z S := by
      have hmul_val : evalSeedAt z lin * val_z = evalSeedAt z numZ := mul_div_cancel₀ _ hlin_z_ne
      have hsum_eq : clearY deg (shiftXα P) =
          ∑ m ∈ P.support,
            MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))) * MvPolynomial.C ((shiftXα P).coeff m) *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ)) ^ m 0 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1) ^ m 1 *
              (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2) ^ m 2 := by
        refine Finset.sum_subset (fun m hm => by rw [MvPolynomial.mem_support_iff] at hm ⊢; intro h0; apply hm; simp [shiftXα, MvPolynomial.coeff_map, h0])
          (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp)
      have hev_sum (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → Source2) :
          evalAt2 (∑ x ∈ s, f x) z S = ∑ x ∈ s, evalAt2 (f x) z S := by
        unfold evalAt2; exact map_sum _ _ _
      have hev_mul (U V : Source2) : evalAt2 (U * V) z S = evalAt2 U z S * evalAt2 V z S := by
        unfold evalAt2; exact map_mul _ _ _
      have hev_pow (U : Source2) (n : ℕ) : evalAt2 (U ^ n) z S = evalAt2 U z S ^ n := by
        unfold evalAt2; exact map_pow _ _ _
      dsimp only [centerSimp]; rw [hsum_eq, map_sum, map_sum]
      conv_rhs => rw [P.as_sum, hev_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hgm : grade2 m ≤ deg := hdeg m hm
      have hev_X0 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C numZ))) =
          Polynomial.C (evalSeedAt z lin) * liftPoly S := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        rw [hS_eq, mul_add, ← Polynomial.C_mul, hmul_val]
      have hev_X1 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 1)) =
          Polynomial.C (evalSeedAt z lin) * (liftPoly S).derivative := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.tail_cons, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        rw [hS_eq, Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]; ring
      have hev_X2 : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C lin) * MvPolynomial.X 2)) =
          Polynomial.C (evalSeedAt z lin) * hasse2 (liftPoly S) := by
        simp only [fwdSource0, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, evZ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply]
        have h0 : hasse2 (Polynomial.X - Polynomial.C α) = 0 := by
          rw [sub_eq_add_neg, hasse2_add, hasse2_X, ← map_neg, hasse2_C, add_zero]
        rw [hS_eq, hasse2_add, hasse2_C, add_zero, hasse2_mul, h0, zero_mul, add_zero,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
      have hev_C (f : Polynomial SeedPoly) :
          evZ (fwdSource0 (MvPolynomial.C (f.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α))))) =
          f.map (evalSeedAt z) := by
        simp only [fwdSource0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evZ, MvPolynomial.eval₂Hom_C,
          Polynomial.coe_eval₂RingHom]
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [Polynomial.eval₂_add, Polynomial.map_add, hp, hq]
        | monomial k c =>
          simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_C,
            Polynomial.eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
            RingHom.comp_apply]
          have hα : evalSeedAt z (MvPolynomial.C α) = α := by simp [evalSeedAt]
          rw [hα]; ring
      have hmul2 (U V : Source2) : evZ (fwdSource0 (U * V)) = evZ (fwdSource0 U) * evZ (fwdSource0 V) := by
        rw [map_mul, map_mul]
      have hpow2 (U : Source2) (n : ℕ) : evZ (fwdSource0 (U ^ n)) = (evZ (fwdSource0 U)) ^ n := by
        rw [map_pow, map_pow]
      rw [hmul2, hmul2, hmul2, hmul2, hpow2, hpow2, hpow2, hev_X0, hev_X1, hev_X2]
      have hcm : (shiftXα P).coeff m = (P.coeff m).eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C α)) := by
        simp [shiftXα, MvPolynomial.coeff_map]
      rw [hcm, hev_C (P.coeff m)]
      have hlin_ev : evZ (fwdSource0 (MvPolynomial.C (Polynomial.C (lin ^ (deg - grade2 m))))) =
          Polynomial.C (evalSeedAt z lin ^ (deg - grade2 m)) := by
        simp [fwdSource0, evZ]
      rw [hlin_ev, mul_pow, mul_pow, mul_pow]
      have hev_rhs : evalAt2 (MvPolynomial.monomial m (P.coeff m)) z S =
          (P.coeff m).map (evalSeedAt z) * liftPoly S ^ m 0 * (liftPoly S).derivative ^ m 1 *
            hasse2 (liftPoly S) ^ m 2 := by
        rw [MvPolynomial.monomial_eq, hev_mul, Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_three]
        have hC : evalAt2 (MvPolynomial.C (P.coeff m)) z S = (P.coeff m).map (evalSeedAt z) := by
          simp [evalAt2]
        have hX0 : evalAt2 (MvPolynomial.X 0) z S = liftPoly S := by simp [evalAt2]
        have hX1 : evalAt2 (MvPolynomial.X 1) z S = (liftPoly S).derivative := by simp [evalAt2]
        have hX2 : evalAt2 (MvPolynomial.X 2) z S = hasse2 (liftPoly S) := by simp [evalAt2]
        simp only [hev_mul, hev_pow, hC, hX0, hX1, hX2]; ring
      rw [hev_rhs]
      have hpow_l : Polynomial.C (evalSeedAt z lin ^ (deg - grade2 m)) *
          Polynomial.C (evalSeedAt z lin) ^ m 0 * Polynomial.C (evalSeedAt z lin) ^ m 1 *
          Polynomial.C (evalSeedAt z lin) ^ m 2 = Polynomial.C (evalSeedAt z lin ^ deg) := by
        simp only [← map_pow Polynomial.C, ← map_mul Polynomial.C]
        congr 1; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; unfold grade2 at hgm ⊢; omega
      linear_combination ((P.coeff m).map (evalSeedAt z) * liftPoly S ^ m 0 * (liftPoly S).derivative ^ m 1 *
        hasse2 (liftPoly S) ^ m 2) * hpow_l
    have hdvd_ev := map_dvd evZ hdvd_Δ
    have hev_X : evZ (MvPolynomial.C (Polynomial.X ^ L_cap : Polynomial SeedPoly)) =
        (Polynomial.X - Polynomial.C α) ^ L_cap := by
      simp [evZ]
    have hM'_supp : ∀ m ∈ M'.1.support, grade2 m ≤ D := fun m hm => by
      obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm)
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
      by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs (M'.2 m b s (fun hc => hnt hc.1.1))
    have hev_Δ : evZ (fwdSource0 Δ) = Polynomial.C (evalSeedAt z lin ^ D) * evalAt2 M'.1 z S := by
      dsimp only [Δ]
      rw [map_sub, map_mul, map_sub, map_mul, hevZ_clear D M'.1 hM'_supp, hevZ_clear d θ hθ_supp, hθ0,
        mul_zero, zero_mul, sub_zero]
    rw [hev_X, hev_Δ] at hdvd_ev
    have hdvd_scaled := dvd_mul_of_dvd_right hdvd_ev (Polynomial.C (evalSeedAt z lin ^ D)⁻¹)
    have hrew : Polynomial.C (evalSeedAt z lin ^ D)⁻¹ * (Polynomial.C (evalSeedAt z lin ^ D) * evalAt2 M'.1 z S) =
        evalAt2 M'.1 z S := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero D hlin_z_ne), map_one, one_mul]
    rwa [hrew] at hdvd_scaled


end
end Koala7000.Anchor25Q
