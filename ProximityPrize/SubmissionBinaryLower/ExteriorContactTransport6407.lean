import ProximityPrize.SubmissionBinaryLower.ExteriorLowBudget6407
import ProximityPrize.SubmissionBinaryLower.ExteriorScalarSplit6407
import ProximityPrize.SubmissionBinaryLower.ScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
set_option Elab.async false

-- merged module ExteriorLowList6407
section Merged_ExteriorLowList6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp
open B6402PrimarySystem B6402FibreSlice B6407HomogeneousShear B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6407HardScalarResidual (fits)
open B6407HybridP64 (A)
open B6407ExteriorIncidence (exteriorFitsOver highCells LowFactorCap)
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

/-- The low-fit subset at a selected high-tail interval, with both original
and exterior orders imposed in the same extension field and the list counted
over the original field. -/
theorem low_filter_of_cell_over (ι : K→+*L) (u : I→K) (F₀ : ContactPoly K)
    (ξ : E↪L) (v : E→L) (geom : ExteriorSites ι u F₀ ξ v)
    (lin : F₀.natDegree=1) (inv : contactDeriv F₀=0) (wt : wdeg wY F₀=5510000)
    (quart : (F₀.coeff 1).natDegree=4) (f0 : (F₀.coeff 0).natDegree≤5)
    {l h n r : ℕ} (row : (l,h,n,r)∈highCells) (nE : Fintype.card E=n)
    (hi : (denominator ((F₀.coeff 1).coeff 4)).natDegree≤h)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (onF : ∀ P∈S,evalContact F₀ P=0) :
    (S.filter fun P => (exteriorFitsOver ι ξ v P).card<r).card≤10031 := by
  obtain ⟨T,good⟩ := exterior_ticket_of_cell row hi
  let F := mapCPoly ι F₀
  let a₀ := (F₀.coeff 1).coeff 4
  let d := denominator a₀
  let a := d.map ι
  have a₀ne : a₀≠0 := by
    change (F₀.coeff 1).coeff 4≠0
    rw [←quart,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    rw [z,natDegree_zero] at quart
    exact (by decide : (0:ℕ)≠4) quart
  have dn := (denominator_nonzero_and_relation a₀ a₀ne).1
  have an : a≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr dn
  have ar : IsCoprime a a.derivative := by
    change IsCoprime (d.map ι) ((d.map ι).derivative)
    rw [Polynomial.derivative_map]
    exact (reduced_coprime a₀ a₀ne).map (mapRingHom ι)
  have ad : a.natDegree=d.natDegree := natDegree_map_eq_of_injective ι.injective _
  have fi : contactDeriv F=0 := by rw [←mapCPoly_contact,inv,map_zero]
  have fl : F.natDegree=1 := (mapCPoly_slope _ ι.injective _).trans lin
  have fw : wdeg wY F=5510000 := (mapCPoly_weight _ ι.injective _ _).trans wt
  have f4 : (F.coeff 1).natDegree=4 := (mapCPoly_coeff_degree _ ι.injective _ _).trans quart
  have f5 : (F.coeff 0).natDegree≤5 := (mapCPoly_coeff_degree _ ι.injective _ _).le.trans f0
  have log : a*((F.coeff 1).coeff 4).derivative=a.derivative*(F.coeff 1).coeff 4 := by
    have e : (F.coeff 1).coeff 4=a₀.map ι := by simp [F,a₀,mapCPoly,coeff_map]
    rw [e,Polynomial.derivative_map]
    change d.map ι * a₀.derivative.map ι = (d.map ι).derivative * a₀.map ι
    rw [Polynomial.derivative_map,←Polynomial.map_mul,←Polynomial.map_mul]
    exact congrArg (Polynomial.map ι) (denominator_nonzero_and_relation a₀ a₀ne).2
  have ordCap := changedOrdinate_factor fl f5 f4 (log_relation F fl.le fi) a an log
  let M : I⊕E→ℕ := Sum.elim (fun _ => T.m) (fun _ => T.p)
  let B : I⊕E→ℕ := Sum.elim (fun _ => T.b) (fun _ => T.d)
  let W := T.weight 1482349 2097152 n r
  have nI : Fintype.card I=2097152 := BinaryLargeGap.index_card
  have bgt : T.numeric wY 5510000 1482349 2097152 n r a.natDegree := by
    rw [ad]
    exact good.budget
  have mb : mixedBudget wY W 5510000 T.s T.J a.natDegree M orderKinds B :=
    T.to_mixedBudget _ _ _ _ _ _ _ (by decide) nI nE bgt
  have ks : ∀ i : I⊕E,1≤orderKinds i := by
    rintro (i|i) <;> simp [orderKinds]
  obtain ⟨Q,ne,cap,zero⟩ := low_equation (w:=wY) (by decide) good.slope a an ar
    (nodes ι ξ geom.apart) (ordinates ι u v) M orderKinds B fibrePowers ks geom.fc F geom.eq
    fl geom.irreducible fi fw ordCap geom.ord geom.exactOrd geom.c geom.shape geom.cne mb
  let S₀ := S.filter fun P => (exteriorFitsOver ι ξ v P).card<r
  let polyMap : K[X]↪L[X] := ⟨Polynomial.map ι,Polynomial.map_injective _ ι.injective⟩
  have all : ∀ R∈S₀.map polyMap,Q.eval R=0 := by
    intro R hR
    obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨hS,hr⟩ := Finset.mem_filter.mp hP
    apply zero _ (natDegree_map_le.trans (pd P hS))
    · rw [map_evalContact,onF P hS,Polynomial.map_zero]
    · have original : 1482349≤(Finset.univ.filter fun i : I =>
          (P.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (u i)).card := by
        have e : (Finset.univ.filter fun i : I =>
            (P.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (u i))=fits u P := by
          ext i
          simp only [fits,Finset.mem_filter,Finset.mem_univ,true_and,eval_map_apply,ι.injective.eq_iff]
        rw [e]
        exact pa P hS
      have load := T.load 1482349 2097152 n r nI nE
        (fun i : I => (P.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (u i))
        (fun i : E => (P.map ι).eval (ξ i)=v i) original hr good.rsmall good.bsmall good.psmall good.load_pos
      apply load.trans_le
      apply Finset.sum_le_sum
      rintro (i|i) _ <;> exact le_rfl
  have counted := (cardinality_of_equation Q ne _ all).trans (cap.trans good.cap)
  simpa only [Finset.card_map] using counted

/-- The complete priced stress list given one selected common exterior-site
configuration. High and low parts use the same nodes and cutoff. -/
theorem list_of_exterior_cell_over (ι : K→+*L) (u : I→K) (F₀ : ContactPoly K)
    (ξ : E↪L) (v : E→L) (geom : ExteriorSites ι u F₀ ξ v)
    (lin : F₀.natDegree=1) (inv : contactDeriv F₀=0) (wt : wdeg wY F₀=5510000)
    (quart : (F₀.coeff 1).natDegree=4) (f0 : (F₀.coeff 0).natDegree≤5)
    {l h n r : ℕ} (row : (l,h,n,r)∈highCells) (nE : Fintype.card E=n)
    (hi : (denominator ((F₀.coeff 1).coeff 4)).natDegree≤h)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (onF : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤LowFactorCap :=
  B6407ExteriorIncidence.split_list_of_cell_over ι ξ u v geom.apart row nE S pd pa
    (low_filter_of_cell_over ι u F₀ ξ v geom lin inv wt quart f0 row nE hi S pd pa onF)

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
