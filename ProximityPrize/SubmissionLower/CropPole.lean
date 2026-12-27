import ProximityPrize.SubmissionLower.CropPhysical
import ProximityPrize.SubmissionLower.CropInverse
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

def embed := Polynomial.mapRingHom (algebraMap SeedPoly SeedField)
def liftBlock (H : Polynomial L) := H.map (algebraMap L SeedField)

theorem forward_eq (H : Polynomial L) (G : Polynomial SeedField) :
    (forward2Gen H G).toRingHom =
      (fwd (liftBlock H) (liftBlock H).derivative (hasse2 (liftBlock H))
        G G.derivative (hasse2 G)).comp (MvPolynomial.map embed) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    change forward2Gen H G (MvPolynomial.C p) = _
    rw [RingHom.comp_apply, MvPolynomial.map_C, fwd, MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p) = _
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  · intro i
    change forward2Gen H G (MvPolynomial.X i) = _
    rw [RingHom.comp_apply, MvPolynomial.map_X, fwd, MvPolynomial.eval₂Hom_X']
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂Hom_X']
    rfl

theorem weighted_small {D w A B k W : ℕ} {F : Source2}
    (hF : F ∈ TriWeightedAmbient D w w (w/2) A B k W) :
    small (MvPolynomial.map embed F) (D+w) := by
  intro e he
  have he' : F.coeff e ≠ 0 := by
    intro h
    exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_map,h,map_zero])
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr he'
  obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
  have hel : triWeightedEligible D w w (w/2) A B k W e (F.coeff e).natDegree s := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hs (hF e _ s hnot)
  have hh := hel.1
  unfold TriSupport at hh
  unfold wt
  omega

theorem pole_one {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (i : Fin 2) (n g : ℕ) {F : Source2} (hF : small (MvPolynomial.map embed F) n)
    (hp : F ∈ singleBlockPoleSliceSpace Crt i n g) (e : Exp) :
    liftBlock (Dpole.block i) ^ idx e ∣ embed (F.coeff e) := by
  have h := (mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
  rw [Koala7054.Contact.hasse_id] at h
  let G := singleLift i Crt
  let H := liftBlock (Dpole.block i)
  change (MvPolynomial.C (H ^ n) : RawSource2) ∣
    (forward2Gen (Dpole.block i) G).toRingHom F at h
  rw [forward_eq,RingHom.comp_apply] at h
  have hh : H ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hd := div_of_fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G) hh hF h e
  rw [MvPolynomial.coeff_map] at hd
  exact hd

theorem pole_floor {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (D w g f A B k W P : ℕ) :
    floorDeg w P (2*h*(w-P)) (bothPoles Crt D w g f A B k W) := by
  intro F hF e he htop
  have hsmall := weighted_small hF.1.1
  let H := fun i : Fin 2 => liftBlock (Dpole.block i)
  have hm (i : Fin 2) : H i ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hdeg (i : Fin 2) : (H i).natDegree = h := by
    unfold H liftBlock
    rw [Polynomial.natDegree_map,Dpole.degree]
  have hc : IsCoprime (H 0) (H 1) :=
    Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
  have hd : H 0 ^ idx e * H 1 ^ idx e ∣ embed (F.coeff e) :=
    (hc.pow (m:=idx e) (n:=idx e)).mul_dvd
      (pole_one Crt 0 (D+w) g hsmall hF.1.2 e)
      (pole_one Crt 1 (D+w) f hsmall hF.2 e)
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have hnz : embed (F.coeff e) ≠ 0 :=
    (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have hbound := Polynomial.natDegree_le_of_dvd hd hnz
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
  have hle : (embed (F.coeff e)).natDegree ≤ (F.coeff e).natDegree :=
    Polynomial.natDegree_map_le
  have hi : w-P ≤ idx e := by unfold idx; omega
  linarith only [hbound,hle,Nat.mul_le_mul_left h hi]

end
end Atlas71.Crop.Pole
