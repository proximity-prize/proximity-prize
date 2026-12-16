import ProximityPrize.SubmissionLower.PolarMod90
import ProximityPrize.SubmissionLower.PolarW90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L atX liftPoly seedEmbedding)
open scoped Polynomial nonZeroDivisors
private abbrev Dual (B : Type*) := TrivSqZeroExt B B
private def dualPair {B : Type*} (a b : B) : Dual B := (a, b)
private abbrev fstHom (B : Type*) [CommRing B] : Dual B →+* B :=
  (TrivSqZeroExt.fstHom B B B).toRingHom
private def liftDual {A L B : Type*} [CommRing A] [IsDomain A] [Field L] [Field B]
    [Algebra A L] [IsFractionRing A L] (g : A →+* Dual B)
    (hg : Function.Injective ((fstHom B).comp g)) : L →+* Dual B :=
  IsLocalization.lift (M := A⁰) (g := g) fun d =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (by
      change ((fstHom B).comp g) (d : A) ≠ 0
      intro h
      exact (mem_nonZeroDivisors_iff_ne_zero.mp d.2) (hg (h.trans (map_zero _).symm))))
private theorem liftDual_apply {A L B : Type*} [CommRing A] [IsDomain A] [Field L] [Field B]
    [Algebra A L] [IsFractionRing A L] (g : A →+* Dual B)
    (hg : Function.Injective ((fstHom B).comp g)) (a : A) :
    liftDual (L := L) g hg (algebraMap A L a) = g a :=
  IsLocalization.lift_eq _ _
private def polyJet {B : Type*} [CommRing B] (g : (Polynomial K1_14.L) →+* B) : (Polynomial K1_14.L) →+* Dual B where
  toFun p := (g p, g p.derivative)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add g p q
    · change g (p + q).derivative = g p.derivative + g q.derivative
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul g p q
    · change g (p * q).derivative = g p * g q.derivative + g p.derivative * g q
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm]
section FractionField
variable {A B : Type*} [CommRing A] [IsDomain A] [Field B] [Algebra A B] [IsFractionRing A B]
private def fractionJet (q : A →+* Dual B)
    (hq : (fstHom B).comp q = algebraMap A B) : B →+* Dual B :=
  liftDual (L := B) q (by rw [hq]; exact IsFractionRing.injective A B)
private theorem fractionJet_apply (q : A →+* Dual B)
    (hq : (fstHom B).comp q = algebraMap A B) (a : A) :
    fractionJet q hq (algebraMap A B a) = q a :=
  liftDual_apply _ _ _
private theorem fractionJet_fst (q : A →+* Dual B)
    (hq : (fstHom B).comp q = algebraMap A B) (b : B) : (fractionJet q hq b).fst = b := by
  have h : (fstHom B).comp (fractionJet q hq) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (A⁰)
    apply RingHom.ext
    intro a
    change (fractionJet q hq (algebraMap A B a)).fst = _
    rw [fractionJet_apply]
    exact RingHom.congr_fun hq a
  exact RingHom.congr_fun h b
private def fractionDeriv (q : A →+* Dual B)
    (hq : (fstHom B).comp q = algebraMap A B) : Derivation ℕ B B :=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom (R := B) (M := B)).toAddMonoidHom.comp
      (fractionJet q hq).toAddMonoidHom).toNatLinearMap (by
        intro a b
        change (fractionJet q hq (a * b)).snd =
          a * (fractionJet q hq b).snd + b * (fractionJet q hq a).snd
        rw [map_mul]
        change (fractionJet q hq a).fst * (fractionJet q hq b).snd +
          (fractionJet q hq a).snd * (fractionJet q hq b).fst = _
        rw [fractionJet_fst, fractionJet_fst, mul_comm (fractionJet q hq a).snd b])
private theorem fractionDeriv_apply (q : A →+* Dual B)
    (hq : (fstHom B).comp q = algebraMap A B) (a : A) :
    fractionDeriv q hq (algebraMap A B a) = (q a).snd := by
  change (fractionJet q hq (algebraMap A B a)).snd = _
  rw [fractionJet_apply]
end FractionField

attribute [local instance 5000] Semiring.toNatAlgebra
def Dx : Derivation ℕ FX FX :=
  fractionDeriv (polyJet (algebraMap (Polynomial L) FX)) rfl
@[simp] theorem Dx_poly (p:Polynomial L) :
    Dx (algebraMap (Polynomial L) FX p) = algebraMap (Polynomial L) FX p.derivative :=
  fractionDeriv_apply (polyJet (algebraMap (Polynomial L) FX)) rfl p
@[simp] theorem Dx_atX (p : Polynomial K1.K) : Dx (atX p) = atX p.derivative :=by
  simp [atX,liftPoly,Polynomial.derivative_map]
@[simp] theorem Dx_const (x:K1.K) : Dx (seedEmbedding x)=0:=by
  simp [seedEmbedding]
theorem dx_leib (a b:FX) : Dx (a*b)= Dx a*b+a*Dx b:=by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

open K1_14_2 (Ambient)
def coeffD : Ambient →+ Ambient :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom Dx.toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
lemma coeffD_coeff (P:Ambient) (d:Fin 4 →₀ ℕ) :
    (coeffD P).coeff d=Dx (P.coeff d):=rfl
lemma coeffD_leib : Leib coeffD := by
  intro P Q
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul,
    coeffD_coeff,map_sum,dx_leib,Finset.sum_add_distrib]
@[simp] lemma coeffD_C (a:FX) : coeffD (MvPolynomial.C a)=MvPolynomial.C (Dx a):=by
  ext d
  simp only [coeffD_coeff,MvPolynomial.coeff_C]
  split <;>simp
@[simp] lemma coeffD_X (i:Fin 4) : coeffD (MvPolynomial.X i)=0:=by
  ext d
  simp only [coeffD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
  split <;>simp
lemma w_coeffD {P:Ambient} {b j u k:ℕ} (h:W b j u P ≤ k) : W b j u (coeffD P) ≤ k :=by
  change MvPolynomial.weightedTotalDegree _ _ ≤ _ at h ⊢
  apply le_trans _ h
  apply Finset.sup_mono
  intro d hd
  refine MvPolynomial.mem_support_iff.mpr (fun z=>MvPolynomial.mem_support_iff.mp hd ?_)
  rw [coeffD_coeff,z,map_zero]

end Band78A1.Chart90
end

