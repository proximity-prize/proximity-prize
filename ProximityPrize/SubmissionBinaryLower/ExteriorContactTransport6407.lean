import ProximityPrize.SubmissionBinaryLower.ScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.MixedRegularTests6407
set_option Elab.async false

-- merged module ExteriorLowList6407
section Merged_ExteriorLowList6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp
open B6402PrimarySystem B6402FibreSlice B6407HomogeneousShear B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L : Type} [Field L] [CharP L 2] {E : Type*} [Fintype E]

def nodes (ι : K→+*L) (ξ : E↪L) (apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠ξ j) : (I⊕E)↪L where
  toFun := Sum.elim (fun i => ι (BinaryIRSProfile.domain i)) ξ
  inj' := by
    intro a b e
    rcases a with i|i <;> rcases b with j|j
    · exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (ι.injective e))
    · exact (apart i j e).elim
    · exact (apart j i e.symm).elim
    · exact congrArg Sum.inr (ξ.injective e)

def ordinates (ι : K→+*L) (u : I→K) (v : E→L) : I⊕E→L :=
  Sum.elim (fun i => ι (u i)) v

def orderKinds : I⊕E→ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
def fibrePowers : I⊕E→ℕ := Sum.elim (fun _ => 4) (fun _ => 2)

/-- The local data required over the extension field. The Laurent/common-site
construction supplies these hypotheses separately. -/
structure ExteriorSitesAt (ι : K→+*L) (u : I→K) (F₀ : ContactPoly K) (ξ : E↪L) (v : E→L)
    (WF : ℕ) where
  apart : ∀ i j,ι (BinaryIRSProfile.domain i)≠ξ j
  irreducible : Irreducible (mapCPoly ι F₀)
  fc : KerDIdx wY WF 1 → Polynomial L
  eq : constLift (mapCPoly ι F₀)=∑ e,cC (fc e)*kerDBasisPoly e.1
  ord : ∀ i,twOrdGE (localized (nodes ι ξ apart i) (C (ordinates ι u v i)) fc) (orderKinds i)
  exactOrd : ∀ i,∃ a b,a+b=orderKinds i ∧
    twCoeff (localized (nodes ι ξ apart i) (C (ordinates ι u v i)) fc) a b≠0
  c : I⊕E→L
  shape : ∀ i,ordinateHom (nodes ι ξ apart i) (C (ordinates ι u v i))
    ((constLift (mapCPoly ι F₀)).coeff 1)=monomial (fibrePowers i) (C (c i))
  cne : ∀ i,c i≠0

abbrev ExteriorSites (ι : K→+*L) (u : I→K) (F₀ : ContactPoly K) (ξ : E↪L) (v : E→L) :=
  ExteriorSitesAt ι u F₀ ξ v 5510000

private theorem log_relation {F : Type*} [Field F] [CharP F 2] (Q : ContactPoly F)
    (linear : Q.natDegree≤1) (inv : contactDeriv Q=0) :
    (Q.coeff 0).coeff 5=((Q.coeff 1).coeff 4).derivative := by
  have rel := (B6407ScalarSecant.contact_coefficients Q linear inv).2
  have hc := congrArg (fun t : BiPoly F => t.coeff 4) rel
  rw [coeff_derivative,coeff_dXPoly] at hc
  have two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
  have four : (4:F[X])=0 := by linear_combination 2*two
  simpa only [show (4:ℕ)+1=5 by decide,Nat.cast_ofNat,four,zero_add,mul_one] using hc

private theorem evalContact_sum_degree {M : Type*} [Field M]
    (G : ContactPoly M) (Q : M[X]) (s : ℕ) (hs : G.natDegree≤s) :
    evalContact G Q=∑ j∈Finset.range (s+1),(G.coeff j).eval Q*Q.derivative^j := by
  unfold evalContact
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_eq_sum_range' (evalRingHom Q) (Nat.lt_succ_of_le hs) Q.derivative

theorem map_evalContact {A B : Type*} [Field A] [Field B] (ι : A→+*B)
    (F : ContactPoly A) (P : A[X]) :
    evalContact (mapCPoly ι F) (P.map ι)=(evalContact F P).map ι := by
  let s := F.natDegree
  have gs : (mapCPoly ι F).natDegree≤s := (mapCPoly_slope _ ι.injective F).le
  rw [evalContact_sum_degree _ _ s gs,evalContact_sum_degree F P s le_rfl,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mapCPoly,coe_mapRingHom,coeff_map,Polynomial.derivative_map,
    Polynomial.map_mul,Polynomial.map_pow]
  have e := Polynomial.eval_map_apply (f:=mapRingHom ι) (p:=F.coeff j) P
  simpa only [coe_mapRingHom] using congrArg (fun q => q * (P.derivative.map ι)^j) e

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

end Merged_ExteriorLowList6407

-- merged module ExteriorContactTransport6407
section Merged_ExteriorContactTransport6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402FibreSlice
open B6407MixedRegular
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

variable {K L : Type} [Field K] [Field L] [CharP K 2] [CharP L 2]

theorem double_lift (ι : K→+*L) (F : ContactPoly K) :
    constLift (mapCPoly ι F)=mapCPoly (mapRingHom ι) (constLift F) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  simp [constLift,mapCPoly,coeff_map]

theorem transported_coords (ι : K→+*L) {w W s : ℕ}
    (fc : KerDIdx w W s→K[X]) :
    mapCPoly (mapRingHom ι) (∑ e,cC (fc e)*kerDBasisPoly e.val)=
      ∑ e,cC ((fc e).map ι)*kerDBasisPoly e.val := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [kerDBasisPoly,map_mul,map_add,map_pow,mapCPoly,cC,cY,cR,cX]

theorem transported_local (ι : K→+*L) {w W s : ℕ}
    (x y : K) (fc : KerDIdx w W s→K[X]) :
    mapCPoly (mapRingHom ι) (localized x (C y) fc)=
      localized (ι x) (C (ι y)) (fun e => (fc e).map ι) := by
  unfold localized
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [map_mul,map_add,map_pow,mapCPoly,kerDLocalPoly,locC,locW,locT,locR,localU]

theorem transported_order (ι : K→+*L) {w W s : ℕ}
    (x y : K) (fc : KerDIdx w W s→K[X]) (m : ℕ) :
    let G := localized x (C y) fc
    let H := localized (ι x) (C (ι y)) (fun e => (fc e).map ι)
    (twOrdGE G m ↔ twOrdGE H m) ∧
      (∀ p q,twCoeff G p q≠0 ↔ twCoeff H p q≠0) := by
  let G := localized x (C y) fc
  let H := localized (ι x) (C (ι y)) (fun e => (fc e).map ι)
  have shape : H=mapCPoly (mapRingHom ι) G := (transported_local ι x y fc).symm
  have h (p q : ℕ) : twCoeff H p q=(twCoeff G p q).map (mapRingHom ι) := by
    rw [shape]
    simp [twCoeff,mapCPoly,coeff_map]
  have inj := Polynomial.map_injective _ ι.injective
  constructor
  · constructor
    · intro o p q lt
      rw [h,o p q lt,Polynomial.map_zero]
    · intro o p q lt
      have e := o p q lt
      rw [h] at e
      exact (Polynomial.map_eq_zero_iff inj).mp e
  · intro p q
    rw [h,Polynomial.map_ne_zero_iff inj]

/-- Seed-constant specialization of the ordinate fibre commutes with the
ordinary field-coordinate translation. -/
theorem ordinate_constLift (F : ContactPoly L) (x y : L) (j : ℕ) :
    ordinateHom x (C y) ((constLift F).coeff j)=
      (taylor y ((F.coeff j).map (evalRingHom x))).map C := by
  have co : (constLift F).coeff j=(F.coeff j).map (mapRingHom Polynomial.C) := by
    simp [mapCPoly,coeff_map]
  rw [co]
  change (taylor (C y) (((F.coeff j).map (mapRingHom C)).map (evalRingHom (C x))))=
    (taylor y ((F.coeff j).map (evalRingHom x))).map C
  have e : (evalRingHom (C x)).comp (mapRingHom (C : L→+*Polynomial L))=
      (Polynomial.C : L→+*Polynomial L).comp (evalRingHom x) := by
    apply RingHom.ext
    intro p
    exact eval_map_apply (f:=(Polynomial.C : L→+*Polynomial L)) (p:=p) x
  rw [Polynomial.map_map,e,←Polynomial.map_map]
  simp [taylor_apply,Polynomial.map_comp]

theorem order_one_of_fibres {w W : ℕ} (hw : 0 < w) (x y : L)
    (fc : KerDIdx w W 1 → Polynomial L) (F : ContactPoly (Polynomial L))
    (eq : F=∑ e,cC (fc e)*kerDBasisPoly e.val) (lin : F.natDegree=1)
    (inv : contactDeriv F=0) (f4 : (F.coeff 1).natDegree≤4)
    (c : L) (cn : c≠0)
    (f0 : (ordinateHom x (C y) (F.coeff 0)).coeff 0=0)
    (shape : ordinateHom x (C y) (F.coeff 1)=monomial 2 (C c)) :
    twOrdGE (localized x (C y) fc) 1 ∧
      (∃ a b,a+b=1 ∧ twCoeff (localized x (C y) fc) a b≠0) := by
  have ord : twOrdGE (localized x (C y) fc) 1 := by
    intro p q lt
    have pz : p=0 := by omega
    have qz : q=0 := by omega
    subst p
    subst q
    unfold twCoeff
    rw [localized_slice,←eq,linear_slice _ _ F lin.le,shape]
    simp [coeff_add,coeff_mul_C,coeff_map,f0,coeff_monomial,Finsupp.single_apply]
  refine ⟨ord,?_⟩
  by_contra! no
  have too : twOrdGE (localized x (C y) fc) 2 := by
    intro p q lt
    by_cases h : p+q<1
    · exact ord p q h
    · exact no p q (by omega)
  have impossible := B6402OrderTwoFibres.form hw x (C y) fc F eq too lin inv f4
  change ordinateHom x (C y) (F.coeff 1)=
    monomial 4 ((ordinateHom x (C y) (F.coeff 1)).coeff 4) at impossible
  have e := congrArg (fun p : (Polynomial L)[X] => p.coeff 2) impossible
  rw [shape] at e
  exact cn (C_injective (by simpa [coeff_monomial,Finsupp.single_apply] using e))

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

end Merged_ExteriorContactTransport6407
