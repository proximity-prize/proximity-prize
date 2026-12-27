import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.DiagWeight
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift)
open Koala6971.Order2 (Source2 RawSource2 hasse2 grade2)
open Koala7000.TriNodeRank Koala7000.Plucker Atlas71.Crop.Pole
open scoped Classical

def floorTop (n c : ℕ) (U : Submodule L Source2) : Prop :=
  ∀ F ∈ U, ∀ e ∈ F.support, top F e → c*(n-grade2 e) ≤ (F.coeff e).natDegree

theorem one_top {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (i : Fin 2) (n g : ℕ) {F : Source2}
    (hp : F ∈ singleBlockPoleSliceSpace Crt i n g) (e : Exp)
    (he : e ∈ F.support) (ht : top F e) :
    liftBlock (Dpole.block i) ^ (n-grade2 e) ∣ embed (F.coeff e) := by
  have h := (mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hp) 0 (Nat.zero_le _)
  rw [Koala7054.Contact.hasse_id] at h
  let G := singleLift i Crt
  let H := liftBlock (Dpole.block i)
  change (MvPolynomial.C (H ^ n) : RawSource2) ∣
    (forward2Gen (Dpole.block i) G).toRingHom F at h
  rw [forward_eq,RingHom.comp_apply] at h
  have hh : H ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have he' : e ∈ (MvPolynomial.map embed F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
    exact (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have ht' : top (MvPolynomial.map embed F) e := by
    intro d hd ha
    apply ht _ _ ha
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hd
    exact MvPolynomial.mem_support_iff.mpr ((map_ne_zero_iff embed hinj).mp hd)
  obtain ⟨Q,hQ⟩ := h
  have hc := congrArg (fun T : RawSource2 => T.coeff e) hQ
  change (fwd H H.derivative (hasse2 H) G G.derivative (hasse2 G)
      (MvPolynomial.map embed F)).coeff e = (MvPolynomial.C (H ^ n) * Q).coeff e at hc
  rw [top_coeff _ _ _ _ _ _ _ e he' ht',MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul] at hc
  by_cases hn : grade2 e ≤ n
  · refine ⟨Q.coeff e,mul_left_cancel₀ (pow_ne_zero (grade2 e) hh) ?_⟩
    change H ^ grade2 e * embed (F.coeff e) = H ^ grade2 e * (H ^ (n-grade2 e) * Q.coeff e)
    rw [hc,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]
  · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _

theorem both_top {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (D w g f A B k W : ℕ) :
    floorTop (D+w) (2*h) (bothPoles Crt D w g f A B k W) := by
  intro F hF e he ht
  let H := fun i : Fin 2 => liftBlock (Dpole.block i)
  have hm (i : Fin 2) : H i ≠ 0 := ((Dpole.monic i).map (algebraMap L SeedField)).ne_zero
  have hdeg (i : Fin 2) : (H i).natDegree = h := by
    unfold H liftBlock
    rw [Polynomial.natDegree_map,Dpole.degree]
  have hc : IsCoprime (H 0) (H 1) :=
    Dpole.coprime.map (Polynomial.mapRingHom (algebraMap L SeedField))
  have hd : H 0 ^ (D+w-grade2 e) * H 1 ^ (D+w-grade2 e) ∣ embed (F.coeff e) :=
    (hc.pow (m:=D+w-grade2 e) (n:=D+w-grade2 e)).mul_dvd
      (one_top Crt 0 (D+w) g hF.1.2 e he ht)
      (one_top Crt 1 (D+w) f hF.2 e he ht)
  have hinj : Function.Injective embed :=
    Polynomial.map_injective _ (IsFractionRing.injective SeedPoly SeedField)
  have hnz : embed (F.coeff e) ≠ 0 :=
    (map_ne_zero_iff embed hinj).mpr (MvPolynomial.mem_support_iff.mp he)
  have hbound := Polynomial.natDegree_le_of_dvd hd hnz
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (hm 0)) (pow_ne_zero _ (hm 1)),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,hdeg,hdeg] at hbound
  have hle : (embed (F.coeff e)).natDegree ≤ (F.coeff e).natDegree :=
    Polynomial.natDegree_map_le
  linarith only [hbound,hle]

end
end Atlas71.Crop.Diag
