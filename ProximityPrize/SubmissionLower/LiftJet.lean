import ProximityPrize.SubmissionLower.LegacyPart177
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

variable {R : Type} [CommRing R]

def JetD (x y z : R) : RingDeriv (Triple R) :=
  plusD (linD (MvPolynomial.C x) (partialD 0))
    (plusD (linD (MvPolynomial.C y) (partialD 1)) (linD (MvPolynomial.C z) (partialD 2)))

lemma jetD_C (x y z c : R) : JetD x y z (MvPolynomial.C c) = 0 := by
  simp [JetD,plusD_eq,linD_eq,partialD_val]

lemma jetD_X (x y z : R) (i : Fin 3) :
    JetD x y z (MvPolynomial.X i) = MvPolynomial.C (![x,y,z] i) := by
  fin_cases i <;> simp [JetD,plusD_eq,linD_eq,partialD_val,MvPolynomial.pderiv_X,Pi.single_apply]

lemma jetD_tri (x y z a b c l m n : R) (i : Fin 3) :
    JetD x y z (triMap a b c l m n i) = MvPolynomial.C
      (![a*x,a*y+b*x,a*z+b*y+c*x] i) := by
  fin_cases i <;> simp [triMap,RingDeriv.leibniz,jetD_X,jetD_C]

lemma coeffDeriv_C (D : RingDeriv R) (a : R) :
    polyCoeffDeriv D (Polynomial.C a) = Polynomial.C (D a) := by
  ext i
  simp only [polyCoeffDeriv_coeff,Polynomial.coeff_C]
  split_ifs <;> simp

lemma coeffDeriv_hasse (D : RingDeriv R) (i : ℕ) (f : Polynomial R) :
    polyCoeffDeriv D (Polynomial.hasseDeriv i f) = Polynomial.hasseDeriv i (polyCoeffDeriv D f) := by
  have hnat (n : ℕ) : D (n : R) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [ih]
  ext j
  simp only [polyCoeffDeriv_coeff,Polynomial.hasseDeriv_coeff,D.leibniz,hnat,mul_zero,add_zero]

abbrev ambient (U : Polynomial L) := U.map (algebraMap L SeedPoly)
abbrev tangent (U : Polynomial L) : RingDeriv Source2 :=
  JetD (ambient U) (ambient U.derivative) (ambient (hasse2 U))

def seed (a : SeedPoly) : Source2 := MvPolynomial.C (Polynomial.C a)
def adjust (i : Fin 2) (a : SeedPoly) (U : Polynomial L) : RingDeriv Source2 :=
  plusD (tangent U) (linD (seed a) (src i))

abbrev dS (i : Fin 2) : RingDeriv (Polynomial SeedField) :=
  polyCoeffDeriv (liftDerivFrac (seedD i))

lemma dS_block (i : Fin 2) (H : Polynomial L) : dS i (block H) = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
    MvPolynomial.algebraMap_eq,seedD_const,map_zero]

lemma varyD_X {ι : Type} (D : RingDeriv R) (i : ι) :
    varyD D (MvPolynomial.X i) = 0 := by
  ext d
  rw [varyD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
  split_ifs <;> simp

abbrev scalar (a : SeedPoly) : Polynomial SeedField := Polynomial.C (algebraMap SeedPoly SeedField a)

lemma shift_ambient (H : Polynomial L) (G : Polynomial SeedField) (U : Polynomial L) :
    shift H G (MvPolynomial.C (ambient U)) = MvPolynomial.C (block U) := by
  rw [shift_C,ambient,Polynomial.map_map]
  have he : (algebraMap SeedPoly SeedField).comp (algebraMap L SeedPoly) = algebraMap L SeedField :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply L SeedPoly SeedField a).symm
  rw [he]

lemma shift_seed (H : Polynomial L) (G : Polynomial SeedField) (a : SeedPoly) :
    shift H G (seed a) = MvPolynomial.C (scalar a) := by
  rw [seed,shift_C,Polynomial.map_C]

lemma outD_tri (i : Fin 2) (H : Polynomial L) (G : Polynomial SeedField) (j : Fin 3) :
    outD i (shift H G (MvPolynomial.X j)) = MvPolynomial.C
      (![dS i G, (dS i G).derivative, hasse2 (dS i G)] j) := by
  have hd (P : Polynomial SeedField) : dS i P.derivative = (dS i P).derivative := by
    simpa only [Polynomial.hasseDeriv_one] using coeffDeriv_hasse (liftDerivFrac (seedD i)) 1 P
  have hh (P : Polynomial SeedField) : dS i (hasse2 P) = hasse2 (dS i P) :=
    coeffDeriv_hasse _ 2 P
  have hc (P : Polynomial SeedField) : outD i (MvPolynomial.C P) = MvPolynomial.C (dS i P) :=
    varyD_C _ _
  have hx (k : Fin 3) : outD i (MvPolynomial.X k) = 0 := varyD_X _ _
  have hz : hasse2 (0 : Polynomial SeedField) = 0 := map_zero (Polynomial.hasseDeriv 2)
  rw [shift_X]
  fin_cases j <;> simp [triMap,RingDeriv.leibniz,hc,hx,hd,hh,dS_block,hz]

lemma adjust_transfer (i : Fin 2) (a : SeedPoly) (H U T : Polynomial L) (G : Polynomial SeedField)
    (x y z : Polynomial SeedField)
    (he : block H*x = block T*(block U - scalar a*dS i G))
    (hf : block H*y+(block H).derivative*x =
      block T*(block U.derivative - scalar a*(dS i G).derivative))
    (hg : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block T*(block (hasse2 U) - scalar a*hasse2 (dS i G))) :
    ∃ E : RingDeriv RawSource2,
      (∀ K : Polynomial L, E (MvPolynomial.C (block K)) = 0) ∧
      ∀ P, MvPolynomial.C (block T) * shift H G (adjust i a U P) = E (shift H G P) := by
  let E := plusD (JetD x y z) (linD (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (outD i))
  refine ⟨E,fun K => by simp [E,plusD_eq,linD_eq,jetD_C,outD_block],?_⟩
  refine transfer (shift H G) (adjust i a U) E (MvPolynomial.C (block T)) ?_ ?_
  · intro c
    have hs : shift H G (src i (MvPolynomial.C c)) = outD i (shift H G (MvPolynomial.C c)) := by
      rw [src,varyD_C,shift_C,shift_C,outD,varyD_C,
        varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
    rw [adjust,plusD_eq,linD_eq,tangent,jetD_C,zero_add,map_mul,hs,shift_seed,shift_C]
    simp [E,plusD_eq,linD_eq,jetD_C,mul_assoc]
  · intro j
    have hi : src i (MvPolynomial.X j) = 0 := varyD_X _ _
    unfold E
    rw [adjust,plusD_eq,linD_eq,hi,mul_zero,add_zero,tangent,jetD_X,
      plusD_eq,linD_eq,outD_tri,shift_X,jetD_tri]
    have hz {A : Type} (x y z : A) : ![x,y,z] ⟨0, by decide⟩ = x := rfl
    have ho {A : Type} (x y z : A) : ![x,y,z] ⟨1, by decide⟩ = y := rfl
    have ht {A : Type} (x y z : A) : ![x,y,z] ⟨2, by decide⟩ = z := rfl
    fin_cases j <;> simp only [hz,ho,ht] <;>
      rw [shift_ambient] <;> first | rw [he] | rw [hf] | rw [hg]
    all_goals simp only [map_mul,map_sub]; ring

def protectedAt (H : Polynomial L) (G : Polynomial SeedField) (n : ℕ)
    (T : Polynomial L) (P : Source2) :=
  MvPolynomial.C (block H) ^ n ∣ MvPolynomial.C (block T) * shift H G P

lemma protectedAt.start {H : Polynomial L} {G : Polynomial SeedField} {n : ℕ} {P : Source2}
    (h : validAt H G n P) : protectedAt H G n 1 P := by
  unfold protectedAt
  simpa [block,validAt] using h

lemma protectedAt.iter {H T K : Polynomial L} {G : Polynomial SeedField} {n : ℕ}
    {P : Source2} (h : protectedAt H G n K P)
    {D : RingDeriv Source2} {E : RingDeriv RawSource2}
    (hf : ∀ R : Polynomial L, E (MvPolynomial.C (block R)) = 0)
    (he : ∀ P, MvPolynomial.C (block T) * shift H G (D P) = E (shift H G P)) (m : ℕ) :
    protectedAt H G n (K*T^m) (D^[m] P) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh := dvd_diff E (hf H) ih
    rw [E.leibniz,hf,← he,mul_zero,add_zero,← mul_assoc] at hh
    rw [Function.iterate_succ_apply',protectedAt]
    simpa only [pow_succ,← mul_assoc,block,Polynomial.map_mul,map_mul] using hh

end
end Atlas71.Lift
