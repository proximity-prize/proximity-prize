import ProximityPrize.SubmissionLower.LegacyPart177
set_option linter.all false
set_option Elab.async false

section AgMerge_LiftJet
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
end AgMerge_LiftJet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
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

variable {H K₀ M U T R D : Polynomial L} {G : Polynomial SeedField} {n : ℕ}
variable {P : Source2} {i : Fin 2} {a : SeedPoly}

/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma protectedAt.move (h : protectedAt H G n T P)
    (hH : H=M*K₀) (ha : block M ∣ block U - scalar a*dS i G) (j : ℕ) :
    protectedAt H G n (T*(K₀^3)^j) ((adjust i a U)^[j] P) := by
  obtain ⟨N,hN⟩ := ha
  have hN₁ : block U.derivative - scalar a*(dS i G).derivative =
      block M*N.derivative + (block M).derivative*N := by
    have he := congrArg Polynomial.derivative hN
    rw [map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
      zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
    exact he.trans (add_comm _ _)
  have hN₂ : block (hasse2 U) - scalar a*hasse2 (dS i G) =
      block M*hasse2 N+(block M).derivative*N.derivative + hasse2 (block M)*N := by
    have he := congrArg hasse2 hN
    rw [show ∀ x y : Polynomial SeedField, hasse2 (x-y) = hasse2 x - hasse2 y
      from fun x y => map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
      Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
      block,hasse2_map] at he
    exact he
  let k := block K₀
  let x := k^2*N
  let y := k^2*N.derivative-k*k.derivative*N
  let z := k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
  have hd : block H = block M*k := by rw [hH]; exact Polynomial.map_mul _
  have ht : block (K₀^3) = k^3 := Polynomial.map_pow _ _
  have hh : block H*x = block (K₀^3)*(block U - scalar a*dS i G) := by
    rw [hd,ht,hN]
    unfold x
    ring
  have hh₁ : block H*y+(block H).derivative*x =
      block (K₀^3)*(block U.derivative - scalar a*(dS i G).derivative) := by
    rw [hd,ht,hN₁,Polynomial.derivative_mul]
    unfold x y
    ring
  have hh₂ : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (K₀^3)*(block (hasse2 U) - scalar a*hasse2 (dS i G)) := by
    rw [hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
    unfold x y z
    ring
  obtain ⟨_,he,hf⟩ := adjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
  exact h.iter he hf j

/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure Clears (H R : Polynomial L) : Prop where
  regular : H ≠ 0
  first : H ∣ R*H.derivative
  second : H ∣ R^2*hasse2 H

lemma protectedAt.seed_step (h : protectedAt H G n T P)
    (hc : Clears H R) (i : Fin 2) (j : ℕ) :
    protectedAt H G n (T*(H*R^2)^j) ((src i)^[j] P) := by
  obtain ⟨B,hB⟩ := hc.first
  obtain ⟨C,hC⟩ := hc.second
  let r := block R
  let b := block B
  let c := block C
  have h₁ : r*(block H).derivative = block H*b := by
    rw [block,Polynomial.derivative_map]
    simpa only [r,b,block,Polynomial.map_mul] using congrArg block hB
  have h₂ : r^2*hasse2 (block H) = block H*c := by
    rw [block,hasse2_map]
    simpa only [r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
  have ht : block (H*R^2) = block H*r^2 := by simp [block,r,Polynomial.map_mul,Polynomial.map_pow]
  let F := dS i G
  let x := -(r^2*F)
  let y := -(r^2*F.derivative-r*b*F)
  let z := -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
  have hs : scalar 1 = 1 := by simp [scalar]
  have hz : block 0 = 0 := by simp [block]
  have hz' : hasse2 (0 : Polynomial L) = 0 := map_zero (Polynomial.hasseDeriv 2)
  have ha : block H*x = block (H*R^2)*(block 0 - scalar 1*dS i G) := by
    rw [ht,hz,hs]
    unfold x F
    ring
  have hb : block H*y+(block H).derivative*x =
      block (H*R^2)*(block (0:Polynomial L).derivative - scalar 1*(dS i G).derivative) := by
    rw [ht,map_zero,hz,hs]
    unfold x y F
    linear_combination -(r * dS i G) * h₁
  have hd : block H*z+(block H).derivative*y+hasse2 (block H)*x =
      block (H*R^2)*(block (hasse2 0) - scalar 1*hasse2 (dS i G)) := by
    rw [ht,hz',hz,hs]
    unfold x y z F
    linear_combination (b*dS i G-r*(dS i G).derivative)*h₁ - dS i G*h₂
  obtain ⟨E,he,hf⟩ := adjust_transfer i 1 H 0 (H*R^2) G x y z ha hb hd
  have hsame (Q : Source2) : adjust i 1 0 Q = src i Q := by
    simp [adjust,seed,tangent,ambient,JetD,plusD_eq,linD_eq,hz']
  simp_rw [hsame] at hf
  exact h.iter he hf j

lemma atL.mul_ambient (P : Source2) (z : K) (S U : Polynomial L) :
    atL (MvPolynomial.C (ambient U)*P) z S = U*atL P z S := by
  rw [atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,ambient,
    Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma protectedAt.atValue {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {z : K}
    {f : Polynomial K} (hp : protectedAt (D.block i) (singleLift i Crt) n T P)
    (hr : MarkResidues D z f) :
    (D.block i)^n ∣ T*atL P z (liftPoly f) := by
  have hv : validAt (D.block i) (singleLift i Crt) n (MvPolynomial.C (ambient T)*P) := by
    rw [validAt,map_mul,shift_ambient]
    exact hp
  rw [← atL.mul_ambient]
  exact shifted_pole Crt i hv hr _ (by simp)

def SplitAt (H : Polynomial L) (C b : ℕ) : Prop :=
  ∃ R K : Polynomial L, ∃ S : Finset L, Clears H R ∧ R ≠ 0 ∧
    H.natDegree + 2*R.natDegree ≤ C ∧ K.natDegree ≤ b ∧
    H = K * ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ∧ ∀ x ∈ S, K.eval x ≠ 0

end
end Atlas71.Lift
