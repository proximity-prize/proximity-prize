import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401PointSurplus
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option Elab.async false
set_option linter.all false
section UnitScalarLift
section
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQQ
open Polynomial
local notation (priority := high) "X" => Polynomial.X
lemma utY {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   ·subst h;simp
   ·have h2:2*m≠2*n:=by omega
    simp[h,h2]
lemma uvd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 ·intro h;ext n
  have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
  rw[utY,coeff_zero] at this
  exact this
 ·rintro rfl;simp
end uAQQ
end ProximityPrize.SubmissionBinaryLower
end
section
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048
namespace ProximityPrize.SubmissionBinaryLower
namespace udD
open Polynomial ubl ubi ubw umb
open ucn ukp
open utP ucq u9M ukB
open uAQQ ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma dXBi_zero {F:Type*} [CommRing F]:dXBi (0:BiPoly F)=0:=by
 apply Polynomial.ext;intro j;simp[coeff_dXBi]
lemma u9I {F:Type*} [Field F] (wY:ℕ) (f:BiPoly F) (hf:f≠0):
  f.natDegree*wY≤wdegBi wY f:=by
 have hj:f.natDegree∈f.support:=Polynomial.mem_support_iff.mpr (by
  rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hf)
 exact (Nat.le_add_left _ _).trans
  (Finset.le_sup (f:=fun j=> (f.coeff j).natDegree+j*wY) hj)
lemma uu2 {A:Type*} [CommRing A] (wY:ℕ) (f:BiPoly A) (hf:f≠0):
  f.natDegree*wY≤wdegBiDom wY f:=by
 have hj:f.natDegree∈f.support:=Polynomial.mem_support_iff.mpr (by
  rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hf)
 exact (Nat.le_add_left _ _).trans
  (Finset.le_sup (f:=fun j=> (f.coeff j).natDegree+j*wY) hj)
lemma uxR {A:Type*} [CommRing A] [IsDomain A] {wY W:ℕ} {Fpoly:ContactPoly A}
  (hW:wdeg wY Fpoly≤W) (k:ℕ) (hne:Fpoly.coeff k≠0):
  wdegBiDom wY (Fpoly.coeff k)+k*(wY-1)≤W:=by
 have hsupp:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr hne
 have hle:wdegBiDom wY (Fpoly.coeff k)≤W-k*(wY-1):=by
  rw[urH];intro j i hnz
  have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
 have hkw:k*(wY-1)≤W:=by
  obtain ⟨j,hj⟩:=hsupp
  have hne_j:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr hne_j)
  omega
 omega
lemma u5x {A:Type*} [CommRing A] [IsDomain A] {wY W:ℕ} {Fpoly:ContactPoly A}
  (hW:wdeg wY Fpoly≤W) (k:ℕ):
  wdegBiDom wY (Fpoly.coeff k)≤W-k*(wY-1):=by
 rw[urH];intro j i hnz
 have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
lemma uAdz {F:Type*} [Field F] [CharP F 2]
  (Q:ContactPoly F) (P:Polynomial F):
  evalContact (contactDeriv Q) P=(evalContact Q P).derivative:=by
 have h2P: ∀ f:Polynomial F,f+f=0:=CharTwo.add_self_eq_zero
 have hddP:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[hrew,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[hrew,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 have hbi: ∀ g:BiPoly F,(dXBi g).eval P+P.derivative*g.derivative.eval P=(g.eval P).derivative:=by
  intro g
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>
    rw[dXBi_add,Polynomial.derivative_add,Polynomial.eval_add,Polynomial.eval_add,
     Polynomial.eval_add,Polynomial.derivative_add,← ha,← hb]
    ring
  | monomial j p=>
    have hdX:dXBi (Polynomial.monomial j p)=Polynomial.monomial j p.derivative:=by
     apply Polynomial.ext;intro m
     rw[coeff_dXBi,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
     simp only[Finsupp.single_apply];split_ifs<;>simp
    rw[hdX,Polynomial.derivative_monomial,Polynomial.eval_monomial,Polynomial.eval_monomial,
     Polynomial.eval_monomial,Polynomial.derivative_mul,Polynomial.derivative_pow]
    cases j with
    | zero=> simp
    | succ j'=>
      simp only[Nat.succ_sub_one,nsmul_eq_mul,Nat.cast_succ,map_add,map_one,map_natCast]
      ring
 induction Q using Polynomial.induction_on' with
 | add A B hA hB=>
   rw[u37,uAEq,uAEq,Polynomial.derivative_add,hA,hB]
 | monomial k g=>
   have hcd:contactDeriv (Polynomial.monomial k g) =
     Polynomial.monomial k (dXBi g)+Polynomial.monomial (k+1) g.derivative:=by
    apply Polynomial.ext;intro m
    rw[uhv,Polynomial.coeff_add]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply]
    cases m with
    | zero=> simp only[↓reduceIte,add_zero,Nat.succ_ne_zero];split_ifs<;>simp[dXBi_zero]
    | succ m'=>
      simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Nat.succ.injEq]
      split_ifs<;>simp[dXBi_zero]
   have hev_mon: ∀ (m:ℕ) (h:BiPoly F),
     evalContact (Polynomial.monomial m h) P=h.eval P*P.derivative^m:=fun m h=> by
    unfold evalContact
    rw[Polynomial.map_monomial,Polynomial.eval_monomial,Polynomial.coe_evalRingHom]
   rw[hcd,uAEq,hev_mon,hev_mon,hev_mon,Polynomial.derivative_mul,
    Polynomial.derivative_pow,hddP,mul_zero,mul_zero,add_zero,← hbi g]
   rw[pow_succ];ring
def G_val (W_F:ℕ) (k:Idx→ℕ) (Az:Finset Idx):ℤ:=
 (W_F:ℤ)-((wY-1:ℕ):ℤ) -
  (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
   5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) +
  ((Az.filter fun i=> k i=0).card:ℤ)
lemma uDg0 (W_F:ℕ) (k:Idx→ℕ) (Az:Finset Idx):
  (W_F:ℤ)-((wY-1:ℕ):ℤ) - ∑ i∈Az,(2*(k i:ℤ)-1)≤G_val W_F k Az:=by
 unfold G_val
 have hsum:
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ) ≤ ∑ i∈Az,(2*(k i:ℤ)-1):=by
  have hrew:
    (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
     5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
    ((Az.filter fun i=> k i=0).card:ℤ) =
    ∑ i∈Az,((if k i=1 then (1:ℤ) else 0)+(if k i=2 then 3 else 0) +
     (if 3≤k i then 5 else 0)-(if k i=0 then 1 else 0)):=by
   simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
    Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
   push_cast;ring
  rw[hrew]
  apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 omega
lemma uqg (P:Polynomial (Polynomial Fld)) {H:ℕ}
  (hP:P≠0) (hH: ∀ a,(P.coeff a).natDegree≤H) (S:Finset Fld):
  (S.filter fun z=> P.map (Polynomial.evalRingHom z)=0).card≤H:=by
 classical
 have hex: ∃ a,P.coeff a≠0:=by
  by_contra hall;push Not at hall;apply hP;apply Polynomial.ext;intro a;exact hall a
 obtain ⟨a,ha⟩:=hex
 let q:=P.coeff a
 have hsub:(S.filter fun z=> P.map (Polynomial.evalRingHom z)=0) ⊆ q.roots.toFinset:=by
  intro z hz
  rw[Finset.mem_filter] at hz
  rw[Multiset.mem_toFinset,Polynomial.mem_roots ha,Polynomial.IsRoot.def]
  have h0:=congrArg (fun r:Polynomial Fld=> r.coeff a) hz.2
  simpa [q] using h0
 calc
  (S.filter fun z=> P.map (Polynomial.evalRingHom z)=0).card
   ≤ q.roots.toFinset.card:=Finset.card_le_card hsub
  _≤q.roots.card:=Multiset.toFinset_card_le _
  _≤q.natDegree:=Polynomial.card_roots' q
  _≤H:=hH a
lemma u3t (G:BiPoly (Polynomial Fld)) {H:ℕ}
  (hG:G≠0) (hH: ∀ j a,((G.coeff j).coeff a).natDegree≤H) (S:Finset Fld):
  (S.filter fun z=> ¬ (uep G z≠0∧(uep G z).natDegree=G.natDegree)).card≤H:=by
 classical
 have hlc:G.coeff G.natDegree≠0:=by
  rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hG
 have hsub:(S.filter fun z=> ¬ (uep G z≠0∧(uep G z).natDegree=G.natDegree)) ⊆
   S.filter fun z=> (G.coeff G.natDegree).map (Polynomial.evalRingHom z)=0:=by
  intro z hz
  rw[Finset.mem_filter] at hz ⊢
  refine ⟨hz.1, ?_⟩
  by_contra hnz
  apply hz.2
  have hcoeff:(uep G z).coeff G.natDegree≠0:=by simpa [uep] using hnz
  refine ⟨fun h0=> hcoeff (by simp[h0]),le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hcoeff)⟩
 exact (Finset.card_le_card hsub).trans (uqg _ hlc (fun a=> hH G.natDegree a) S)
lemma uxs (G:BiPoly (Polynomial Fld)) {H:ℕ}
  (hG:G≠0) (hH: ∀ j a,((G.coeff j).coeff a).natDegree≤H) (S:Finset Fld):
  (S.filter fun z=> (uep G z).natDegree≠G.natDegree).card≤H:=by
 classical
 refine (Finset.card_le_card fun z hz=> ?_).trans (u3t G hG hH S)
 rw[Finset.mem_filter] at hz ⊢
 exact ⟨hz.1,fun h=> hz.2 h.2⟩
lemma ur6 {A B:Polynomial (Polynomial Fld)} {DA DB:ℕ}
  (hA: ∀ a,(A.coeff a).natDegree≤DA) (hB: ∀ a,(B.coeff a).natDegree≤DB) (a:ℕ):
  ((A*B).coeff a).natDegree≤DA+DB:=by
 rw[Polynomial.coeff_mul]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA x.1) (hB x.2))
lemma uAEe {ι:Type*} (s:Finset ι) (f:ι→Polynomial (Polynomial Fld)) (D:ℕ)
  (hf: ∀ i∈s,∀ a,((f i).coeff a).natDegree≤D) (a:ℕ):
  ((∏ i∈s,f i).coeff a).natDegree≤s.card*D:=by
 classical
 induction s using Finset.induction_on generalizing a with
 | empty=>
   simp only[Finset.prod_empty,Polynomial.coeff_one,Finset.card_empty,zero_mul]
   split_ifs<;>simp
 | insert i s hi ih=>
   rw[Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_one_mul]
   have h1:=ur6 (hf i (Finset.mem_insert_self i s))
    (ih fun j hj=> hf j (Finset.mem_insert_of_mem hj)) a
   omega
lemma uvk (f g:BiPoly (Polynomial Fld)) (df dg D:ℕ)
  (hf: ∀ j a,((f.coeff j).coeff a).natDegree≤D)
  (hg: ∀ j a,((g.coeff j).coeff a).natDegree≤D) (a:ℕ):
  ((Polynomial.resultant f g df dg).coeff a).natDegree≤(df+dg)*D:=
 ukB.uvk f g df dg D hf hg a
lemma u8Y {R:Type*} [CommRing R] [IsDomain R]
  {f0 f1:Polynomial R} (hd0:f0.natDegree≤5) (hd1:f1.natDegree=4)
  (hf1:f1≠0) (hres:Polynomial.resultant f0 f1 f0.natDegree 4≠0):
  Polynomial.resultant f0 f1 5 4≠0:=by
 have h5:f0.natDegree+(5-f0.natDegree)=5:=Nat.add_sub_of_le hd0
 rw[← h5,Polynomial.resultant_add_left_deg f0 f1 f0.natDegree 4 (5-f0.natDegree) le_rfl]
 have hlc:f1.coeff 4≠0:=by rw[← hd1,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hf1
 refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hlc)) hres
 have:((-1:R)^(4*(5-f0.natDegree)))=1:=by
  rw[pow_mul];norm_num
 rw[this];exact one_ne_zero
noncomputable def PjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3):
  Polynomial (Polynomial Fld):=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=0∧e.1.2.1=0∧e.1.2.2.1=j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0
noncomputable def CjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3):
  Polynomial (Polynomial Fld):=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=1∧e.1.2.1=0∧e.1.2.2.1=j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0
noncomputable def BjZ {W_F:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld) (j:Fin 3):
  Polynomial (Polynomial Fld):=
 ∑ e:KerDIdx wY W_F 1,
  if e.1.1=0∧e.1.2.1=1∧e.1.2.2.1=j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0
lemma uvj {W_F D_ZF:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld)
  (hfc: ∀ e,(f_coord e).natDegree≤D_ZF) (j:Fin 3) (a:ℕ):
  ((PjZ f_coord j).coeff a).natDegree≤D_ZF:=by
 unfold PjZ;rw[udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
 dsimp only[Function.comp_apply]
 split_ifs
 ·simp only[Polynomial.coeff_monomial,Finsupp.single_apply];split_ifs<;>simp[hfc e]
 ·simp
lemma uvi {W_F D_ZF:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld)
  (hfc: ∀ e,(f_coord e).natDegree≤D_ZF) (j:Fin 3) (a:ℕ):
  ((CjZ f_coord j).coeff a).natDegree≤D_ZF:=by
 unfold CjZ;rw[udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
 dsimp only[Function.comp_apply]
 split_ifs
 ·simp only[Polynomial.coeff_monomial,Finsupp.single_apply];split_ifs<;>simp[hfc e]
 ·simp
lemma uvh {W_F D_ZF:ℕ} (f_coord:KerDIdx wY W_F 1→Polynomial Fld)
  (hfc: ∀ e,(f_coord e).natDegree≤D_ZF) (j:Fin 3) (a:ℕ):
  ((BjZ f_coord j).coeff a).natDegree≤D_ZF:=by
 unfold BjZ;rw[udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
 dsimp only[Function.comp_apply]
 split_ifs
 ·simp only[Polynomial.coeff_monomial,Finsupp.single_apply];split_ifs<;>simp[hfc e]
 ·simp
noncomputable def utk (pZ cZ bZ:Polynomial (Polynomial Fld)):BiPoly (Polynomial Fld):=
 Polynomial.C (bZ.comp (Polynomial.X^2)+Polynomial.X*cZ.comp (Polynomial.X^2)) +
 Polynomial.C (pZ.comp (Polynomial.X^2))*Polynomial.X
lemma uAGT {pZ cZ bZ:Polynomial (Polynomial Fld)} (hp:pZ≠0):
  utk pZ cZ bZ≠0:=by
 intro h0
 have h1:=congrArg (fun q:BiPoly (Polynomial Fld)=> q.coeff 1) h0
 simp only[utk,Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero, ↓reduceIte,
  zero_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_zero] at h1
 apply hp;apply Polynomial.ext;intro a
 have ha:=congrArg (fun q:Polynomial (Polynomial Fld)=> q.coeff (2*a)) h1
 rw[utY,Polynomial.coeff_zero] at ha
 exact ha
lemma uAGS (pZ cZ bZ:Polynomial (Polynomial Fld)):
  (utk pZ cZ bZ).natDegree≤1:=by
 unfold utk
 refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw[Polynomial.natDegree_C];exact Nat.zero_le 1) ?_)
 exact (Polynomial.natDegree_mul_le).trans (by simp[Polynomial.natDegree_C,Polynomial.natDegree_X])
lemma uAGR {pZ cZ bZ:Polynomial (Polynomial Fld)} {H:ℕ}
  (hp: ∀ a,(pZ.coeff a).natDegree≤H) (hc: ∀ a,(cZ.coeff a).natDegree≤H)
  (hb: ∀ a,(bZ.coeff a).natDegree≤H) (j a:ℕ):
  (((utk pZ cZ bZ).coeff j).coeff a).natDegree≤H:=by
 unfold utk
 have hcomp_deg: ∀ (q:Polynomial (Polynomial Fld)),(∀ t,(q.coeff t).natDegree≤H) →
   ∀ m,((q.comp (Polynomial.X^2)).coeff m).natDegree≤H:=fun q hq m=> by
  by_cases he:m % 2=0
  ·rw[show m=2*(m/2) by omega,utY];exact hq _
  ·rw[show m=2*(m/2)+1 by omega,uvd];simp
 rw[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
 split_ifs with h0 h1
 ·subst h0;omega
 ·simp only[add_zero,Polynomial.coeff_add]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (hcomp_deg bZ hb a) ?_)
  cases a with
  | zero=> rw[Polynomial.coeff_X_mul_zero];simp
  | succ a'=> rw[Polynomial.coeff_X_mul];exact hcomp_deg cZ hc a'
 ·simp only[zero_add];exact hcomp_deg pZ hp a
 ·simp
lemma uAP3 (pZ cZ bZ:Polynomial (Polynomial Fld)) (z:Fld) (P:Polynomial Fld):
  triEval (utk pZ cZ bZ) z P =
   (pZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X^2)*P +
   (bZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X^2) +
   Polynomial.X*(cZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X^2):=by
 unfold triEval utk
 have hmap_comp: ∀ q:Polynomial (Polynomial Fld),
   (q.comp (Polynomial.X^2)).map (Polynomial.evalRingHom z) =
    (q.map (Polynomial.evalRingHom z)).comp (Polynomial.X^2):=fun q=> by
  rw[Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X]
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X,hmap_comp]
 ring
noncomputable def cLiftZ (F0:ContactPoly Fld):ContactPoly (Polynomial Fld):=
 F0.map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C))
lemma umT (F0:ContactPoly Fld) (z:Fld):
  ubu (cLiftZ F0) z=F0:=by
 unfold ubu cLiftZ
 simp only[Polynomial.map_map]
 have hid:(Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C))=RingHom.id (BiPoly Fld):=by
  apply Polynomial.ringHom_ext'
  ·apply Polynomial.ringHom_ext'
   ·ext a;simp
   ·simp
  ·simp
 rw[hid,Polynomial.map_id]
lemma uz7 {W_F d:ℕ} (f_coord:KerDIdx wY W_F d→Fld):
  cLiftZ (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1) =
   ∑ e:KerDIdx wY W_F d,cC (Polynomial.C (f_coord e))*ucS e.1:=by
 unfold cLiftZ;rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 rw[Polynomial.map_mul]
 congr 1
 ·unfold cC;simp[Polynomial.map_C]
 ·unfold ucS cR cY cX
  simp[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
lemma uADz {F0:ContactPoly Fld}:wdeg wY (cLiftZ F0)=wdeg wY F0:=by
 have h1: ∀ W,wdeg wY (cLiftZ F0)≤W↔wdeg wY F0≤W:=fun W=> by
  rw[ug4,ug4]
  constructor<;>intro h k j i hnz
  ·exact h k j i (by simpa [cLiftZ] using hnz)
  ·exact h k j i (by simpa [cLiftZ] using hnz)
 exact le_antisymm ((h1 _).mpr le_rfl) ((h1 _).mp le_rfl)
lemma uADy (F0:ContactPoly Fld):(cLiftZ F0).natDegree=F0.natDegree:=by
 unfold cLiftZ
 exact Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (Polynomial.map_injective _ Polynomial.C_injective)) F0
end udD
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ut1
open Polynomial ubi ubw ucq udD
open ul7 uck uf8 ucz
open ubo ucV
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
private theorem uAls (x:K) (y:K[X]) (n:ℕ) (p:BiPoly (Polynomial K)):
  C (Polynomial.X:(Polynomial K)[X])^n∣uiq x y p ↔
  C ((Polynomial.X:(Polynomial K)[X])-C (C x))^n∣p:=by
 let inv:=ukO.shiftHom (-(C x)) (-y)
 have unshift (f:BiPoly (Polynomial K)):inv (uiq x y f)=f:=by
  change ukO.shiftHom _ _ (ukO.shiftHom (C x) y f)=f
  simpa using ut7.uAlo (-(C x)) (-y) f
 have xi:inv (C (Polynomial.X:(Polynomial K)[X]))=C (Polynomial.X-C (C x)):=by
  simp[inv,ukO.shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
 have xj:uiq x y (C ((Polynomial.X:(Polynomial K)[X])-C (C x)))=C Polynomial.X:=by
  rw[map_sub,map_sub,uAUh,u7h,←map_sub,add_sub_cancel_right]
 constructor
 ·rintro ⟨a,ha⟩
  refine ⟨inv a,?_⟩
  have h:=congrArg inv ha
  simpa only [unshift,map_mul,map_pow,xi] using h
 ·rintro ⟨a,ha⟩
  rw[ha,map_mul,map_pow,xj]
  exact dvd_mul_right _ _
theorem uAUq (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (b s J order:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0)
  (hreg: ¬C ((Polynomial.X:(Polynomial K)[X])-C (C x))∣F.coeff 1)
  (hdeg:(resultant F G 1 s).natDegree≤ J+4*s)
  (hord:OrdGE (resultant F G 1 s) x y (order))
  (htest: ∀ i< b,∀ j,order≤2*i+j→j≤ J+4*s →
    (((uiq x y (resultant F G 1 s)).coeff j).coeff (2*i))=0):
  C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s:=by
 let r:=resultant F G 1 s
 let p:=uiq x y r
 have hcap:p.natDegree≤ J+4*s:=(u9l.uAUj r x y).trans hdeg
 have step (i:ℕ) (hi:i< b) (ih:C (Polynomial.X:(Polynomial K)[X])^(2*i)∣p):
   C (Polynomial.X:(Polynomial K)[X])^(2*(i+1))∣p:=by
  have middle:C (Polynomial.X:(Polynomial K)[X])^(2*i+1)∣p:=by
   rw[←map_pow,C_dvd_iff_dvd_coeff] at ih ⊢
   intro j
   rw[X_pow_dvd_iff]
   intro n hn
   rcases lt_or_eq_of_le (show n≤2*i by omega) with lt|rfl
   ·exact X_pow_dvd_iff.mp (ih j) n lt
   by_cases high:J+4*s< j
   ·simp only[coeff_eq_zero_of_natDegree_lt (hcap.trans_lt high),coeff_zero]
   by_cases low:2*i+j< order
   ·exact hord (2*i) j low
   ·exact htest i hi j (by omega) (by omega)
  have un:=(uAls x y _ r).mp middle
  have hnext:=uDG7 F G (C x) s i hF hG dF dG hreg un
  apply (uAls x y _ r).mpr
  simpa only [Nat.mul_add,Nat.mul_one] using hnext
 apply (uAls x y _ r).mp
 have all (j:ℕ) (hj:j≤ b):C (Polynomial.X:(Polynomial K)[X])^(2*j)∣p:=by
  induction j with
  | zero=> simp
  | succ j ih=> exact step j (by omega) (ih (by omega))
 exact all b le_rfl
theorem u5O (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b s J:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0)
  (hreg: ¬C ((Polynomial.X:(Polynomial K)[X])-C (C x))∣F.coeff 1)
  (hdeg:(resultant F G 1 s).natDegree≤ J+4*s)
  (hord:OrdGE (resultant F G 1 s) x y (2*m+3*s))
  (htest: ∀ i< b,∀ j,2*m+3*s≤2*i+j→j≤ J+4*s →
    (((uiq x y (resultant F G 1 s)).coeff j).coeff (2*i))=0):
  C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s:=
 uAUq F G x y b s J (2*m+3*s) hF hG dF dG hreg hdeg hord htest
end ProximityPrize.SubmissionBinaryLower.ut1
namespace ProximityPrize.SubmissionBinaryLower.ujb
open Polynomial ubi ubw ucq ucz
open udC ueF ucV
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
local notation "A" => Polynomial K
noncomputable def ordinateHom (x:K) (y:A):BiPoly A →+* Polynomial A:=
 (compRingHom (Polynomial.X+C y)).comp (mapRingHom (evalRingHom (C x)))
noncomputable def fibreHom (x:K) (y:A):ContactPoly A →+* Fibre K:=
 eval₂RingHom ((mapRingHom (C:A →+* Polynomial A)).comp (ordinateHom x y)) (C Polynomial.X)
private theorem onC (x:K) (y u:A):fibreHom x y (cC u)=C (C u):=by
 simp[fibreHom,ordinateHom,cC]
private theorem onX (x:K) (y:A):fibreHom x y cX=C (C (C x)):=by
 simp[fibreHom,ordinateHom,cX]
private theorem onY (x:K) (y:A):fibreHom x y cY=Polynomial.X+C (C y):=by
 simp[fibreHom,ordinateHom,cY]
private theorem onR (x:K) (y:A):fibreHom x y cR=C Polynomial.X:=by
 simp[fibreHom,cR]
theorem uBU2 (x:K) (y:A) (e:ℕ×ℕ×ℕ×ℕ):
  (udF (C x) y e).coeff 0=fibreHom x y (ucS e):=by
 rw[coeff_zero_eq_eval_zero]
 unfold udF ucS localU
 simp only[locC,locR,locW,locT,eval_mul,eval_add,eval_pow,eval_C,eval_X,zero_mul,add_zero,
  map_mul,map_add,map_pow,onX,onY,onR]
 have htwo:(2:Fibre K)=0:=CharP.cast_eq_zero _ 2
 have hsq:(Polynomial.X+C (C y):Fibre K)^2=Polynomial.X^2+C (C y)^2:=by
  rw[add_sq,htwo,zero_mul,zero_mul,add_zero]
 simp only[hsq,add_assoc,add_left_comm,add_comm,map_pow]
theorem u2N {w W s:ℕ} (x:K) (y:A) (fc:KerDIdx w W s→A):
  (localized x y fc).coeff 0=fibreHom x y (∑ e,cC (fc e)*ucS e.1):=by
 unfold localized
 rw[finsetSum_coeff,map_sum]
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,onC,show locC (fc e)=C (C (C (fc e))) from rfl,coeff_C_mul,uBU2]
theorem u2M (x:K) (y:A) (F:ContactPoly A) (hs:F.natDegree≤1):
  fibreHom x y F=(ordinateHom x y (F.coeff 0)).map C+
    (ordinateHom x y (F.coeff 1)).map C*C Polynomial.X:=by
 unfold fibreHom
 rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
 simp[Finset.sum_range_succ]
theorem uABU (x:K) (y:A) (f:BiPoly A) (j:ℕ):
  (ordinateHom x y f).coeff j=((uiq x y f).coeff j).coeff 0:=
 (uAF9 f x y j).symm
theorem uAi6 (x:K) (y:A) (F:ContactPoly A) (hirr:Irreducible F)
  (hs:F.natDegree=1) (bad:evalXAt (F.coeff 1) x=0):ordinateHom x y (F.coeff 0)≠0:=by
 intro hf
 have hzero0:evalXAt (F.coeff 0) x=0:=by
  change taylor y (evalXAt (F.coeff 0) x)=0 at hf
  exact (taylor_eq_zero _ _).mp hf
 have div:C (C ((Polynomial.X:Polynomial A)-C (C x)))∣F:=by
  rw[C_dvd_iff_dvd_coeff];intro j
  rw[C_dvd_iff_dvd_coeff];intro k
  have hzero:evalXAt (F.coeff j) x=0:=by
   rcases j with _|(_|j)
   ·exact hzero0
   ·exact bad
   ·simp[coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree< j+2),evalXAt]
  apply dvd_iff_isRoot.mpr
  have hh:=congrArg (fun p:Polynomial A=> p.coeff k) hzero
  simpa [evalXAt,coeff_map,IsRoot.def] using hh
 obtain ⟨h,eq⟩:=div
 obtain hu|hu:=hirr.isUnit_or_isUnit eq
 ·exact not_isUnit_X_sub_C _ (isUnit_C.mp (isUnit_C.mp hu))
 ·have hn:h≠0:=hu.ne_zero
  have hl:(C (C ((Polynomial.X:Polynomial A)-C (C x))):ContactPoly A)≠0:=
   C_ne_zero.mpr (C_ne_zero.mpr (X_sub_C_ne_zero _))
  have hh:=congrArg Polynomial.natDegree eq
  rw[natDegree_mul hl hn,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hh
  omega
end ProximityPrize.SubmissionBinaryLower.ujb
namespace ProximityPrize.SubmissionBinaryLower.uBQs
open Polynomial ubi ubw udD utP ucV
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.uBQs
section
namespace ProximityPrize.SubmissionBinaryLower.u9P
open Polynomial ubi ubw ucq
open ujb ucz ucK umH uAYJ
open udC ueF ucV
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
theorem uCWX {w WF:ℕ} (hw:0< w) (x:K) (y:K[X])
  (fc:KerDIdx w WF 1→K[X]) (F:ContactPoly (Polynomial K))
  (he:F=∑ e,cC (fc e)*ucS e.1) (hord:twOrdGE (localized x y fc) 2):
  ∀ j<3,(ordinateHom x y (F.coeff 0)).coeff j=0∧(ordinateHom x y (F.coeff 1)).coeff j=0:=by
 have h:=uADv (k:=2) hw x y fc hord
 intro j hj
 rw[he,uABU,uABU]
 exact ⟨h.1 0 j (by omega),h.2 0 j (by omega)⟩
theorem form {w WF:ℕ} (hw:0< w) (x:K) (y:K[X]) (fc:KerDIdx w WF 1→K[X])
  (F:ContactPoly (Polynomial K)) (he:F=∑ e,cC (fc e)*ucS e.1)
  (hord:twOrdGE (localized x y fc) 2) (slope:F.natDegree=1) (dF:contactDeriv F=0)
  (hd4:(F.coeff 1).natDegree≤4):
  let p:=ordinateHom x y (F.coeff 1)
  p=monomial 4 (p.coeff 4):=by
 intro p
 have hf2:F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
 have dz:dXBi (0:BiPoly (Polynomial K))=0:=by apply Polynomial.ext;intro j;simp[coeff_dXBi]
 have hf1:(F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K)=> g.coeff 2) dF
  simpa [uhv,hf2,dz] using h
 have dp:p.derivative=0:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
  rw[←taylor_derivative,derivative_map,hf1,Polynomial.map_zero,map_zero]
 have h3:p.coeff 3=0:=by
  have hz:=congrArg (fun h:Polynomial (Polynomial K)=> h.coeff 2) dp
  have three:(3:Polynomial K)=1:=by
   have two:(2:Polynomial K)=0:=CharTwo.two_eq_zero
   calc
    (3:Polynomial K)=2+1:=by norm_num
    _=_:=by rw[two,zero_add]
  have hcoef:p.coeff 3*((2:Polynomial K)+1)=0:=by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using hz
  rwa [CharTwo.two_eq_zero,zero_add,mul_one] at hcoef
 have hdeg:p.natDegree≤4:=by
  change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree≤4
  rw[natDegree_taylor];exact natDegree_map_le.trans hd4
 apply Polynomial.ext;intro j
 rw[coeff_monomial,Finsupp.single_apply]
 by_cases hj:4=j
 ·subst j;simp
 ·rw[if_neg hj]
  by_cases big:4< j
  ·exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt big)
  by_cases low:j<3
  ·exact (uCWX hw x y fc F he hord j low).2
  ·have e:j=3:=by omega
   exact e ▸ h3
end ProximityPrize.SubmissionBinaryLower.u9P
end
section
namespace ProximityPrize.SubmissionBinaryLower.und
open Polynomial ubi ubw ucq ucK
open ujb ul7 ucz ucV
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [CharP K 2]
noncomputable def quartic (F:ContactPoly (Polynomial K)) (x:K):=((F.coeff 1).coeff 4).eval (C x)
theorem top (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (h:(F.coeff 1).natDegree≤4):
  (ordinateHom x y (F.coeff 1)).coeff 4=quartic F x:=by
 let p:=evalXAt (F.coeff 1) x
 have hdeg:p.natDegree≤4:=natDegree_map_le.trans h
 have he:p.coeff 4=quartic F x:=by simp[p,evalXAt,quartic,coeff_map]
 rw[←he];change (taylor y p).coeff 4=p.coeff 4
 by_cases heq:p.natDegree=4
 ·rw[←heq,coeff_taylor_natDegree,coeff_natDegree]
 ·have h':(taylor y p).natDegree<4:=by rw[natDegree_taylor];omega
  rw[coeff_eq_zero_of_natDegree_lt h',coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree<4)]
theorem u8H {q H:ℕ} (F:ContactPoly (Polynomial K)) (x:K) (hf:mixed q F≤ H):
  (quartic F x).natDegree≤ H:=by
 unfold quartic
 apply uoN.uAGa ((F.coeff 1).coeff 4) x H
 intro a;by_cases hz:((F.coeff 1).coeff 4).coeff a=0
 ·simp[hz]
 ·have hi:=(ujW _ _ _).mp hf 1 4 a hz;omega
theorem uBPr (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (z:K) (P:K[X])
  (r:ℕ) (c:K[X])
  (quart:ordinateHom x y (F.coeff 1)=monomial r c)
  (retained:c.eval z≠0) (miss:P.eval x≠y.eval z):
  IsCoprime (Polynomial.X-C x) (((ubu F z).coeff 1).eval P):=by
 apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
 intro hv
 have hz:=dvd_iff_isRoot.mp hv
 have ec:(ubu F z).coeff 1=BCHKSSubstitutionVanish.specializeZ (F.coeff 1) z:=by
  unfold ubu BCHKSSubstitutionVanish.specializeZ;rw[coeff_map];rfl
 rw[IsRoot.def,ec] at hz
 change (BCHKSSubstitutionVanish.triEval (F.coeff 1) z P).eval x=0 at hz
 have siteZero:=(uoN.uAEs (F.coeff 1) P x z).symm.trans hz
 let a:=P.eval x-y.eval z
 have ha:a≠0:=sub_ne_zero.mpr miss
 have hs:=congrArg (fun p:Polynomial (Polynomial K)=> (p.map (evalRingHom z)).eval a) quart
 have he:((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a=
   uoN.biEval (uoN.urG (F.coeff 1) x) (P.eval x) z:=by
  change (((evalXAt (F.coeff 1) x).comp (Polynomial.X+C y)).map (evalRingHom z)).eval a=_
  rw[Polynomial.map_comp];simp[eval_comp,a,uoN.biEval,uoN.urG,evalXAt]
 change ((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a= _ at hs
 rw[he,siteZero] at hs
 have neq:c.eval z*a^r ≠0:=mul_ne_zero retained (pow_ne_zero _ ha)
 apply neq
 simpa [Polynomial.map_monomial,eval_monomial] using hs.symm
theorem uDz7 (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (z:K) (P:K[X])
  (quart:ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
  (retained:(quartic F x).eval z≠0) (miss:P.eval x≠y.eval z):
  IsCoprime (Polynomial.X-C x) (((ubu F z).coeff 1).eval P):=
 uBPr F x y z P 4 (quartic F x) quart retained miss
theorem uAWl (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (z:K) (P:K[X]) (s b:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s) (onF:evalContact (ubu F z) P=0)
  (quart:ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
  (retained:(quartic F x).eval z≠0) (miss:P.eval x≠y.eval z)
  (hd:C ((Polynomial.X:(Polynomial K)[X])-C (C x))^(2*b)∣resultant F G 1 s):
  (Polynomial.X-C x)^(2*b)∣evalContact (ubu G z) P:=by
 let φ:=Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
 apply uA88 (ubu F z) (ubu G z) P x s b
  (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (uDz7 F x y z P quart retained miss)
 obtain ⟨p,hp⟩:=hd
 refine ⟨φ p,?_⟩
 have he:=congrArg φ hp
 rw[map_mul,map_pow] at he
 have hj:φ (C ((Polynomial.X:(Polynomial K)[X])-C (C x)))=C (Polynomial.X-C x):=by simp[φ]
 rw[hj] at he
 change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
 exact (Polynomial.resultant_map_map F G 1 s φ).trans he
end ProximityPrize.SubmissionBinaryLower.und
end
section
namespace ProximityPrize.SubmissionBinaryLower.u1O
open Polynomial ubi ucK und ujb ucV
open scoped BigOperators
variable {K:Type} {I:Type*} [Field K] [CharP K 2]
theorem uAVn (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (reg:evalXAt (F.coeff 1) x≠0)
  (form:ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x)):
  quartic F x≠0:=by
 intro hz
 rw[hz,monomial_zero_right] at form
 change taylor y (evalXAt (F.coeff 1) x)=0 at form
 exact reg ((taylor_eq_zero _ _).mp form)
theorem excluded (F:ContactPoly (Polynomial K)) (q H:ℕ) (height:mixed q F≤ H)
  (x:I→K) (good:Finset I) (nonzero: ∀ i∈good,quartic F (x i)≠0):
  ∃ E:Finset K,E.card≤ good.card*H∧∀ z∉E,∀ i∈good,(quartic F (x i)).eval z≠0:=by
 classical
 let E:=good.biUnion fun i=> (quartic F (x i)).roots.toFinset
 refine ⟨E,?_,?_⟩
 ·calc
   E.card ≤ ∑ i∈good,(quartic F (x i)).roots.toFinset.card:=Finset.card_biUnion_le
   _ ≤ ∑ _i∈good,H:=by
       apply Finset.sum_le_sum;intro i _
       exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (u8H F (x i) height))
   _=_:=by simp
 ·intro z hz i hi he
  apply hz;apply Finset.mem_biUnion.mpr
  exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (nonzero _ hi)).mpr he)⟩
end ProximityPrize.SubmissionBinaryLower.u1O
end
end
namespace ProximityPrize.SubmissionBinaryLower.uu5
open Polynomial ubi ubw udD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
noncomputable def lift:ContactPoly K →+* ContactPoly (Polynomial K):=
 mapRingHom (mapRingHom (mapRingHom C))
noncomputable def spec (z:K):ContactPoly (Polynomial K) →+* ContactPoly K:=
 mapRingHom (mapRingHom (mapRingHom (evalRingHom z)))
theorem left (f:ContactPoly K) (z:K):spec z (lift f)=f:=by
 apply Polynomial.ext;intro k
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 simp[spec,lift,coeff_map]
theorem u36 (f:ContactPoly K):wYZ 0 (lift f)=0:=by
 apply Nat.eq_zero_of_le_zero;rw[wYZ_le_iff];intro k j i _
 simp[lift,coeff_map]
theorem uBFm (f:ContactPoly (Polynomial K)) (h:wYZ 0 f≤0):lift (spec 0 f)=f:=by
 apply Polynomial.ext;intro k
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 simp only[lift,spec,coe_mapRingHom,coeff_map,coe_evalRingHom]
 let p:=((f.coeff k).coeff j).coeff i
 have hp:p.natDegree≤0:=unG h k j i
 change C (p.eval 0)=p
 rw[←coeff_zero_eq_eval_zero]
 exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)).symm
theorem irreducible (f:ContactPoly K) (hi:Irreducible f):Irreducible (cLiftZ f):=by
 change Irreducible (lift f)
 have hn:lift f≠0:=fun hz=> hi.ne_zero (by rw[←left f 0,hz,map_zero])
 constructor
 ·intro hu;exact hi.not_isUnit (left f 0 ▸ hu.map (spec 0))
 ·intro a b he
  have hne:=he ▸ hn
  have ha:=left_ne_zero_of_mul hne
  have hb:=right_ne_zero_of_mul hne
  have total:=wYZ_mul 0 ha hb
  rw[←he,u36] at total
  have aa:=uBFm a (by omega)
  have bb:=uBFm b (by omega)
  have hh:f=spec 0 a*spec 0 b:=by rw[←map_mul,←he,left]
  rcases hi.isUnit_or_isUnit hh with ua|ub
  ·exact Or.inl (aa ▸ ua.map lift)
  ·exact Or.inr (bb ▸ ub.map lift)
end ProximityPrize.SubmissionBinaryLower.uu5
end UnitScalarLift

section UnitGroupOfHardScalarResidual6407
section
section
set_option maxHeartbeats 800000
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`, generalized to arbitrary `q₀ ∈ {1, 2}`,
agreement threshold `A = 1482831`, and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`), eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `6 d + 2 q h + 2` (saving 40% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace uAnj
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
noncomputable def linePow (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx):Fld[X]:=
 Polynomial.C (u₀ i)+Polynomial.X^q*Polynomial.C (u₁ i)
end uAnj
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uBQo
open ubl ubi
open scoped BigOperators
end uBQo
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.ucZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open uAnj (linePow)
open ubi ubw ucq
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Model (u₀ u₁:I→K) (q:ℕ) where
 WF:ℕ
 fc:KerDIdx wY WF 1→K[X]
 F:ContactPoly (Polynomial K)
 eq:F=∑ e,cC (fc e)*ucS e.1
 fw:wdeg wY F=WF
 qz:wYZ q F≤1811
 slope:F.natDegree=1
 invariant:contactDeriv F=0
 irreducible:Irreducible F
 lifted:Irreducible (liftCRat F)
 degree: ∀ j,(F.coeff j).natDegree≤5
 quartic:(F.coeff 1).natDegree=4
 lower:wY-1≤ WF
 k:I→ℕ
 ord: ∀ i,twOrdGE (ucz.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) (k i)
 exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (ucz.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) a b≠0
end ProximityPrize.SubmissionBinaryLower.ucZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryOrderCap
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial ubi ubw ucq
open ucz ujb ucV
open scoped BigOperators
theorem uv1 {K:Type} [Field K] [CharP K 2] {w W k:ℕ} (hw:0< w)
  (x:K) (y:K[X]) (fc:KerDIdx w W 1→K[X]) (F:ContactPoly (Polynomial K))
  (he:F=∑ e,cC (fc e)*ucS e.1) (hi:Irreducible F) (hs:F.natDegree=1)
  (hd: ∀ j,(F.coeff j).natDegree≤5) (ord:twOrdGE (localized x y fc) k):k≤3:=by
 by_contra! big
 have h:=uADv hw x y fc ord
 have van (l:ℕ) (hl:l=0∨l=1):ordinateHom x y (F.coeff l)=0:=by
  apply Polynomial.ext
  intro j
  rw[coeff_zero]
  by_cases low:j≤5
  ·rw[uABU,he]
   rcases hl with rfl | rfl
   ·exact h.1 0 j (by omega)
   ·exact h.2 0 j (by omega)
  ·apply coeff_eq_zero_of_natDegree_lt
   change (taylor y (evalXAt (F.coeff l) x)).natDegree< j
   rw[natDegree_taylor]
   exact lt_of_le_of_lt (natDegree_map_le.trans (hd l)) (by omega)
 have h1:=van 1 (Or.inr rfl)
 change taylor y (evalXAt (F.coeff 1) x)=0 at h1
 exact uAi6 x y F hi hs ((taylor_eq_zero _ _).mp h1) (van 0 (Or.inl rfl))
end ProximityPrize.SubmissionBinaryLower.BinaryOrderCap
end
section
set_option maxHeartbeats 800000
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`, generalized to arbitrary `q₀ ∈ {1, 2}`,
agreement threshold `A = 1478101`, and cofactor defect budget `Δ_max`).
Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`), eliminating
  any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
  `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
  valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `6 d + 2 q h + 2` (saving 40% vs P64's `10 d`) with `q · h = q₀ · h_orig`
  invariant under Frobenius descent!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace ubx
open Polynomial ReedSolomon ubl ukA
open BCHKSSubstitutionVanish ucV unf uiw usk
open ukO urr urq urp ufW
open umQ upF PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => ucT.Weighted.ubm
local notation "yzd" => ucT.YZ.uiM
def A:ℕ:=1476740
def ufs (u₀ u₁:Idx→Fld) (Az:Finset Idx):Prop:=
 ¬ ∃ p₀ p₁:Fld[X],p₀.natDegree≤wY∧p₁.natDegree≤wY ∧
  ∀ i∈Az,p₀.eval (BinaryIRSProfile.domain i)=u₀ i ∧
   p₁.eval (BinaryIRSProfile.domain i)=u₁ i
noncomputable def linePow (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx):Fld[X]:=
 Polynomial.C (u₀ i)+Polynomial.X^q*Polynomial.C (u₁ i)
lemma ugF (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx):
  (linePow u₀ u₁ q i).natDegree≤q:=by
 unfold linePow
 refine natDegree_add_le_of_degree_le (by simp) ?_
 exact natDegree_mul_le.trans (by simp)
lemma udz (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx) (z:Fld):
  (linePow u₀ u₁ q i).eval z=u₀ i+z^q*u₁ i:=by
 simp[linePow];ring
lemma uATN (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx):
  Polynomial.expand Fld 2 (linePow u₀ u₁ q i)=linePow u₀ u₁ (2*q) i:=by
 unfold linePow
 simp only[map_add,map_mul,map_pow,Polynomial.expand_C,Polynomial.expand_X,← pow_mul]
lemma uA27 (u₀ u₁:Idx→Fld) (i:Idx):
  linePow u₀ u₁ 1 i=u3e.lineOf u₀ u₁ i:=by
 simp[linePow,u3e.lineOf]
def uhQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma uAGy (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) ≤
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have hsub:B-2*wY-1=B-(2*wY+1):=by omega
   have hB1:1≤2*B:=by omega
   have hw1:1≤2*wY:=by norm_num[wY]
   rw[hsub]
   push_cast
   rw[Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw[heq]
  exact le_max_right _ _
theorem un4
  (u₀ u₁:Idx→Fld) (q:ℕ) (hq:1≤q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree≤B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree≤H)
  (Vs:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree≤wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A≤(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈Vs,ufs u₀ u₁ (Az z)):
  (Vs.card:ℚ)≤max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let u₀':Fin BinaryIRSProfile.domainSize→Fld:=u₀
 let u₁':Fin BinaryIRSProfile.domainSize→Fld:=u₁
 let values:Fin (q+1)→Fin BinaryIRSProfile.domainSize→Fld:=
  fun t=> if t.val=0 then u₀' else if t.val=q then u₁' else 0
 have hword: ∀ z:Fld,powerBatchedWord (ℓ:=q) values z=fun i=> u₀' i+z^q*u₁' i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[values,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have hval:last.val+1=q:=by dsimp[last];omega
   simp[hval]
  ·intro b _ hb
   have hne:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[hne]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have hQne:ulR R≠0:=uAZ8 hR
 have hdeg:(ulR R).degreeOf (some 0)≤B:=
  (uAcu R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  uAan R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (ulR R) wY H B (wY+1) A
  hQne (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[uAc9]
   exact hcurve z hz
  have hagree:A≤(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (hcard z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) hPdeg hdiff hagree
  apply hbad z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact uzz.u4u (hPvec_deg 0) le_rfl
  ·exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i hi
   have hmem:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
   have hdom_eq: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have hval_eq:(fun t j=> (RingHom.id Fld) (values t j))=values:=rfl
   rw[hdom_eq,hval_eq] at hPvec_ag
   rw[hPvec_ag] at hmem
   have hmem':=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
   have h0:=hmem' 0
   have hq':=hmem' ⟨q,by omega⟩
   simp only[values,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have hle:(Vs.card:ℚ)≤(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have hexcard':(ex.card:ℚ)≤ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (hexcard'.trans (uAGy q B H))
end ubx
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace usf
open ubl ubi
open scoped BigOperators
end usf
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.uu6
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ucZ ucz uck ucK
open ubx (A linePow)
open udD (cLiftZ G_val)
open scoped BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def fits (u:I→K) (P:K[X]):Finset I:=
 Finset.univ.filter fun i=> P.eval (BinaryIRSProfile.domain i)=u i
end ProximityPrize.SubmissionBinaryLower.uu6
end
end UnitGroupOfHardScalarResidual6407
