import ProximityPrize.SubmissionLower.ThinDef
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

private theorem forward2Gen_eq_eval₂ {F : Type} [Field F]
    (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    (forward2Gen H lift).toRingHom =
      MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
        (fun j : Fin 3 =>
          let h := H.map (algebraMap F (SeedFrac F))
          ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
            MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
              MvPolynomial.C lift.derivative,
            MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j) :=
  rfl

private theorem hasse2_X_sub_C {R : Type*} [CommRing R] (a : R) :
    hasse2 (Polynomial.X - Polynomial.C a) = 0 := by
  have h1 : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
    rw [map_neg, sub_eq_add_neg]
  rw [h1, hasse2_add, hasse2_X, hasse2_C, add_zero]

/-- Transfer local divisibility from `(X - C α, C z)` to any `(H, lift)` vanishing at `α` with value `z`. -/
private theorem transfer_dvd2 {F : Type} [Field F] (H : Polynomial F)
    (lift : Polynomial (SeedFrac F)) (α : F) (z : SeedFrac F) (N : ℕ) (P : TrueSource2 F)
    (hH : H.eval α = 0) (hz : lift.eval (algebraMap F (SeedFrac F) α) = z)
    (hd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  let h := H.map (algebraMap F (SeedFrac F))
  have hh : x ∣ h := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [h, Polynomial.IsRoot, hH, a]
  have hl : x ∣ lift - Polynomial.C z := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, hz, a]
  obtain ⟨u, hu⟩ := hh
  obtain ⟨δ, hδ⟩ := hl
  have hlift : lift = x * δ + Polynomial.C z := by rw [← hδ, sub_add_cancel]
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  let c : Polynomial (SeedFrac F) →+* JetPolys2 (SeedFrac F) := MvPolynomial.C
  let E : JetPolys2 (SeedFrac F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.eval₂Hom c
      ![c u * MvPolynomial.X 0 + c δ,
        c u * MvPolynomial.X 1 + c u.derivative * MvPolynomial.X 0 + c δ.derivative,
        c u * MvPolynomial.X 2 + c u.derivative * MvPolynomial.X 1 +
          c (hasse2 u) * MvPolynomial.X 0 + c (hasse2 δ)]
  have he : E.comp (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom =
      (forward2Gen H lift).toRingHom := by
    rw [forward2Gen_eq_eval₂, forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [E, c]
    · intro j
      have hu' : H.map (algebraMap F (SeedFrac F)) = x * u := hu
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_zero,
          hmap, map_add, map_mul, E, c, MvPolynomial.eval₂Hom_C, hu', hlift]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, hmap, hx1, Polynomial.derivative_C, map_add, map_mul, map_one,
          map_zero, one_mul, add_zero, E, c, MvPolynomial.eval₂Hom_C, hu', hlift,
          Polynomial.derivative_mul]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, hmap, hx1, hx2,
          hasse2_C, map_add, map_mul, map_one, map_zero, one_mul, zero_mul, add_zero, E, c,
          MvPolynomial.eval₂Hom_C, hu', hlift, Polynomial.derivative_mul, hasse2_add, hasse2_mul]
        ring
  have hp := map_dvd E hd
  rw [show E (MvPolynomial.C (x ^ N)) = MvPolynomial.C (x ^ N) from MvPolynomial.eval₂Hom_C _ _ _] at hp
  exact (DFunLike.congr_fun he P) ▸ hp

private def undoTaylor2 {R : Type} [CommRing R] (a : R) : JetPolys2 R →+* JetPolys2 R :=
  MvPolynomial.map (Polynomial.taylorAlgHom (-a)).toRingHom

/-- Reduce local linear-pole divisibility to `K1_13_4_2_3_1.canonical Polynomial.X`. -/
private theorem linear_pole_dvd2 {F : Type} [Field F] (α : F) (z : SeedFrac F) (N : ℕ)
    (P : TrueSource2 F)
    (hd : (MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ N) : JetPolys2 (SeedFrac F)) ∣
      canonical (Polynomial.X : Polynomial (SeedFrac F)) (centered2 α z P)) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have ht : Polynomial.taylor (-a) Polynomial.X = x := by simp [x, sub_eq_add_neg]
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  have he : (undoTaylor2 a).comp ((canonical (Polynomial.X : Polynomial (SeedFrac F))).comp (centered2 α z)) =
      (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom := by
    rw [forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_C, canonical_C,
        undoTaylor2, MvPolynomial.map_C]
      change MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.taylor a _)) = MvPolynomial.C _
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    · intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_zero, map_add, canonical_X, canonicalJet, canonical_C,
          undoTaylor2, MvPolynomial.map_C, MvPolynomial.map_X, map_mul, hmap]
        change MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.C z)) = _
        rw [ht, Polynomial.taylor_C]
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, Polynomial.derivative_C, map_one, map_zero, one_mul, add_zero]
        change MvPolynomial.X 0 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 1 = _
        rw [ht]; ring
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, hx2, hasse2_C, map_one, map_zero, one_mul, zero_mul, add_zero]
        change MvPolynomial.X 1 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 2 = _
        rw [ht]; ring
  have hp := map_dvd (undoTaylor2 a) hd
  rw [show undoTaylor2 a (MvPolynomial.C ((Polynomial.X (R := SeedFrac F)) ^ N)) =
      MvPolynomial.C (x ^ N) by
    simp only [undoTaylor2, MvPolynomial.map_C]
    change MvPolynomial.C (Polynomial.taylor (-a) ((Polynomial.X (R := SeedFrac F)) ^ N)) = _
    rw [Polynomial.taylor_pow, ht]] at hp
  exact (DFunLike.congr_fun he P) ▸ hp


theorem tri_transfer {F : Type} [Field F] (H : Polynomial F)
    (lift : Polynomial (SeedFrac F)) (α : F) (z : SeedFrac F) (N : ℕ) (P : TrueSource2 F)
    (hH : H.eval α = 0) (hz : lift.eval (algebraMap F (SeedFrac F) α) = z)
    (hd : (MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ N) : JetPolys2 (SeedFrac F)) ∣
      canonical (Polynomial.X : Polynomial (SeedFrac F)) (centered2 α z P)) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P :=
  transfer_dvd2 H lift α z N P hH hz (linear_pole_dvd2 α z N P hd)

end
end Koala6971.Order2
