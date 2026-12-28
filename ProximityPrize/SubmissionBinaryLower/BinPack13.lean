import Mathlib.Data.Finsupp.Basic
import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.uoI
open Polynomial
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
def residue (m r:ℕ) (p:K[X]):K[X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=> n % m=r))
@[simp] theorem coeff_residue (m r:ℕ) (p:K[X]) (j:ℕ):
  (residue m r p).coeff j=if j%m=r then p.coeff j else 0:=by
 rw[residue,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
@[simp] theorem residue_add (m r:ℕ) (p q:K[X]):
  residue m r (p+q)=residue m r p+residue m r q:=by
 ext j
 simp only[coeff_residue,coeff_add]
 split_ifs<;>simp
end ProximityPrize.SubmissionBinaryLower.uoI
section
namespace ProximityPrize.SubmissionBinaryLower.ucF
section
open Polynomial ubi ubw
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation "PP" R => Polynomial (Polynomial R)
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi ubw ucq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
end ProximityPrize.SubmissionBinaryLower.ucF
namespace ProximityPrize.SubmissionBinaryLower.uBQw
section
open Polynomial ubi ubw ucq uoI ucV
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw
open uoI BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 800000
variable {K:Type*} [Field K]
local notation (priority := high) "X" => Polynomial.X
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end
section
open Polynomial ubi ucq uoI ucV BCHKSSubstitutionVanish
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
local notation (priority := high) "X" => Polynomial.X
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi ubw ucq ucz
open ubY uoI ucV BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.uBQw
namespace ProximityPrize.SubmissionBinaryLower.uc1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucK ucZ
open ubx (A ufs linePow udz)
open ueK uwO
open ujb
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def exceptions {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i
noncomputable def forced {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=3
noncomputable def charge {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (exceptions f).card+3*(forced f).card
end ProximityPrize.SubmissionBinaryLower.uc1
section
namespace ProximityPrize.SubmissionBinaryLower.ucg
open utQ uwO
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600
end ProximityPrize.SubmissionBinaryLower.ucg
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujF
open utQ
open scoped BigOperators
set_option maxHeartbeats 1500000
end ProximityPrize.SubmissionBinaryLower.ujF
end
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ucF ucq
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def changedOrdinate (r:F) (P:PP R):PP F:=
 Polynomial.Bivariate.swap (shift r (baseChange P))
private theorem uBOs {R:Type*} [CommRing R] (P:Polynomial (Polynomial R)) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem u97 (r:F) (P:PP R) (J:ℕ):
  (changedOrdinate r P).natDegree≤ J↔∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree≤ J:=by
 change (Polynomial.Bivariate.swap (shift r (baseChange (F:=F) P))).natDegree≤ J↔_
 constructor
 ·intro wt k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[←uBOs,coeff_eq_zero_of_natDegree_lt (wt.trans_lt hj),coeff_zero]
 ·intro wt
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[uBOs,coeff_eq_zero_of_natDegree_lt ((wt k).trans_lt hj),coeff_zero]
private theorem uA3y:Function.Injective (loc (F:=F) (R:=R)):=IsFractionRing.injective _ _
theorem baseCoeff (P:PP R) (j:ℕ):(baseChange (F:=F) P).coeff j=(P.coeff j).map loc:=by
 simp[baseChange,coeff_map]
theorem uASA (P:PP R):(baseChange (F:=F) P).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective (Polynomial.map_injective _ uA3y) _
theorem uAGo (r:F) (P G:PP R) (s J:ℕ)
  (lin:P.natDegree=1) (slG:G.natDegree≤ s)
  (capF:(changedOrdinate r P).natDegree≤4) (capG:(changedOrdinate r G).natDegree≤ J):
  (resultant P G 1 s).natDegree≤ J+4*s:=by
 let f:=shift r (baseChange (F:=F) P)
 let g:=shift r (baseChange (F:=F) G)
 have fD:=(u97 r P 4).mp capF
 have gD:=(u97 r G J).mp capG
 have bound:(resultant f g 1 s).natDegree≤ J+4*s:=by
  rw[unr]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have z:j≤ s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a:=natDegree_pow_le_of_le j (fD 0)
  have b:=natDegree_pow_le_of_le (s-j) (fD 1)
  have c:=natDegree_mul_le (p:=g.coeff j) (q:=f.coeff 0^j)
  have d:=gD j
  change (f.coeff 0^j).natDegree≤_ at a
  change (f.coeff 1^(s-j)).natDegree≤_ at b
  change (g.coeff j).natDegree≤_ at d
  exact natDegree_mul_le.trans (by omega)
 have e:resultant f g 1 s=(resultant P G 1 s).map loc:=by
  change resultant (taylor (C r*X) (baseChange (F:=F) P)) (taylor (C r*X) (baseChange (F:=F) G)) 1 s=_
  rw[uAYR.uBNz _ _ _ _ _
   ((uASA (F:=F) P).trans lin) ((uASA (F:=F) G).le.trans slG)]
  exact resultant_map_map _ _ _ _ _
 rwa [e,natDegree_map_eq_of_injective uA3y] at bound
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial udk
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem uCcp {I:Type*} (x:I↪K) (y:I→ K) (high:Finset I)
  (a c M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative) (kd:κ.natDegree≤0)
  (cube: ∀ i∈high,(X-C (x i))^3∣a*(C (y i))^4+c)
  (dom: ∀ i∈high,M.eval (x i)=0)
  (degree:2*a.natDegree+M.natDegree+c.natDegree<4*high.card):
  op a κ (M*c)=0:=by
 let x': ↥high ↪ K:=⟨fun i=> x i.val,x.injective.comp Subtype.val_injective⟩
 apply uCco x' (fun i=> y i.val) a c M κ hκ kd
  (fun i=> cube i.val i.property) (fun i=> dom i.val i.property)
 simpa only [Fintype.card_coe] using degree
theorem u0w (g a κ J:K[X]):
  op (g*a) κ (g*J)=g^3*op a κ J:=by
 unfold op
 simp only[unR,derivative_mul]
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination two*(g^2*a^2*g.derivative*J.derivative+
  (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
   2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uea
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
section
private theorem uBiF {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I→ℕ) (outside:Finset F) (r:F→ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^(r x)∣R):
  (∑ i,inside i)+(∑ x∈outside,r x)≤ R.natDegree:=by
 classical
 let Nodes:=I ⊕ (↥outside)
 let point:Nodes→ F:=Sum.elim (fun i=> j (BinaryIRSProfile.domain i)) Subtype.val
 let ord:Nodes→ℕ:=Sum.elim inside (fun x=> r x.val)
 have distinct:Function.Injective point:=by
  intro a b e
  rcases a with i|x<;>rcases b with k|y
  ·exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
  ·exact (apart y.val y.property i e).elim
  ·exact (apart x.val x.property k e.symm).elim
  ·exact congrArg Sum.inr (Subtype.ext e)
 have dvd (i:Nodes) (_:i∈(Finset.univ:Finset Nodes)):(X-C (point i))^(ord i)∣R:=by
  rcases i with i|x
  ·exact original i
  ·exact exterior x.val x.property
 have b:=ubY.utE Finset.univ point distinct R rn ord dvd
 change (∑ i:Nodes,ord i)≤ R.natDegree at b
 rw[Fintype.sum_sum_type] at b
 simp only[Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
 exact b
private theorem uBiG {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I→ℕ) (outside:Finset F) (r:ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^r∣R):
  (∑ i,inside i)+r*outside.card≤ R.natDegree:=by
 have b:=uBiF j inj R rn inside outside (fun _=> r) apart original exterior
 simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b
noncomputable def fitLoad (D:ubN):ℕ:=
 ∑ i∈D.Az,(2*D.k i-1)
theorem uCCK {D:ubN} (T:Finset L)
  (away: ∀ x∈T,∀ i:I,ι (BinaryIRSProfile.domain i)≠x)
  (roots: ∀ x∈T,((spatialContent D).map ι).eval x=0):
  T.card≤ D.W_F-wY+1-fitLoad D:=by
 let f:=D.f1.eval D.P
 let F:=f.map ι
 have fn:F≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.u0K
 have dv:spatialContent D∣f:=by
  have d10:spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0):=EuclideanDomain.gcd_dvd_right _ _
  have dj: ∀ j:Fin 3,spatialContent D∣D.gj j:=by
   intro j
   fin_cases j
   ·exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
   ·exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
   ·exact uBhm D
  unfold f
  rw[D.umE,←coe_evalRingHom,map_sum]
  apply Finset.dvd_sum
  intro j _
  simp only[coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  exact dvd_mul_of_dvd_left (dj j) _
 let inside (i:I):=if i∈D.Az then 2*D.k i-1 else 0
 have original (i:I):(X-C (ι (BinaryIRSProfile.domain i)))^(inside i)∣F:=by
  unfold inside
  split_ifs with h
  ·have d:=_root_.map_dvd (Polynomial.mapRingHom ι) (D.uABc i h)
   simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C] using d
  ·rw[pow_zero]
   exact one_dvd _
 have extra (x:L) (hx:x∈T):(X-C x)^1∣F:=by
  rw[pow_one]
  exact (dvd_iff_isRoot.mpr (roots x hx)).trans (_root_.map_dvd (mapRingHom ι) dv)
 have q:=uBiG ι ι.injective F fn inside T 1 away original extra
 have sum_eq:(∑ i,inside i)=fitLoad D:=by
  unfold inside fitLoad
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 rw[sum_eq,one_mul,natDegree_map_eq_of_injective ι.injective] at q
 have d:=q.trans D.uAGb
 omega
noncomputable def ueL {D:ubN} (S:ubh D):Finset I:=
 (planeIndices S).filter (fun i=> 2≤ D.k i)
end
section
private theorem uDGg (D:ubN) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have f1_at:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring
 have shift:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e
 rw[←f1_at]
 apply uum _ x _
 intro j hj
 rw[shift]
 exact (D.unm i).2 j 0 (by omega)
private theorem uABT (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) ∧
  (R.eval x=δ.eval x*y→(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
private theorem uAnV {J:Type*} [Fintype J] [DecidableEq J] (G:Finset J) (k:J→ℕ):
  (∑ i,((if i∈G then 4 else 0)+(if 3≤ k i then 3 else 0))) =
   4*G.card+3*(Finset.univ.filter fun i=> 3≤k i).card:=by
 have ge:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,ge,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
theorem uCcx {D:ubN} (S:ubh D)
  (budget:2*(D.gj 2).natDegree+
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
    4*(ueL S).card+3*D.n3):
  ∃ κ:K[X],κ.natDegree≤0∧hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
   op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0:=by
 obtain ⟨κ,kd,hκ⟩:=u7l
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=ueL S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 refine ⟨κ,kd,hκ,?_⟩
 change P=0
 by_contra pn
 let w (i:I):=(if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=uDGg D i
  have md:=ujA.ul2 (D:=D) i
  by_cases three:3≤ D.k i
  ·have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.utB i)
   have dd:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (uif _) (ujw i) ad
    ((pow_dvd_pow _ (by omega:2≤2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4≤2*D.k i-1)).trans rb)
   by_cases good:i∈G
   ·simp only[w,if_pos good,if_pos three]
    exact dd.2 (uvu S (Finset.mem_filter.mp good).1)
   ·simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  ·obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact u42 a b c δ S.R Ndom κ hκ (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans rb)
  ·simp[w,good,three]
 have low:=utE Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P pn w dv
 have eq: ∑ i,w i=4*G.card+3*D.n3:=by
  unfold ubN.n3
  exact uAnV G D.k
 rw[eq] at low
 exact (not_le_of_gt ((op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt budget)) low
end
end ProximityPrize.SubmissionBinaryLower.uea
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:= @ubx.un4
end u1T
namespace uBQ0
end uBQ0
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uAYd
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem uAXM {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt≤ yWt)
  (cap:q*(yWt/(w-1))≤ T+1):
  sourceSize w xWt d q T≤sourceSize w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
 rw[←u25 w xWt d q T hw capX,←u25 w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
 let incl (e:Slots w xWt d q T):Slots w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=> z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=> z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem unD:udw wY W s=30493417058435 ∧ gMoment wY W s=10508370517674910:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem u7O:udw wY (W-5242874) (s-1)=29981546083077 ∧ gMoment wY (W-5242874) (s-1)=10272692480049020:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzP:udw wY (W-5272529) (s-1)=29979257473490 ∧ gMoment wY (W-5272529) (s-1)=10271617652751980:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzQ:udw wY (W-5306927) (s-1)=29976602825039 ∧ gMoment wY (W-5306927) (s-1)=10270370918224760:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzR:udw wY (W-5346825) (s-1)=29973523716838 ∧ gMoment wY (W-5346825) (s-1)=10268924839552540:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzS:udw wY (W-5393103) (s-1)=29969953071170 ∧ gMoment wY (W-5393103) (s-1)=10267248223780240:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzT:udw wY (W-5446783) (s-1)=29965815953570 ∧ gMoment wY (W-5446783) (s-1)=10265307336955440:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzU:udw wY (W-5509045) (s-1)=29961017421230 ∧ gMoment wY (W-5509045) (s-1)=10263056154103620:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzV:udw wY (W-5581263) (s-1)=29955451579970 ∧ gMoment wY (W-5581263) (s-1)=10260444996042640:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzW:udw wY (W-5665029) (s-1)=29948995734350 ∧ gMoment wY (W-5665029) (s-1)=10257416301449380:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem uAzO:udw wY (W-5762189) (s-1)=29941507613150 ∧ gMoment wY (W-5762189) (s-1)=10253903325221780:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=13905115 ∧ localMoment m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=13855870 ∧ localMoment (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=13752115 ∧ localMoment (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=13648779 ∧ localMoment (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=13545862 ∧ localMoment (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uCTZ {q k:ℕ} (hq:q=1∨q=2) (hk:k≤3):
  localSize (m-3) (s-1) q (delay q)≤localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1∨q=2) (hH:124*q+1≤ H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,unD.1,unD.2,u7O.1,u7O.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0≤ slope:=by dsimp only[slope];rw[unD.1,unE.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)≤(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem uCPU {q H WF:ℕ} (hq:q=1∨q=2) (high:124*q+1≤ H)
  (wf:minWF≤ WF) (k:I→ℕ) (hk: ∀ i,k i≤3):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-minWF)/(wY-1))≤ delay q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (uCTZ hq (hk i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem uAaa (k:I→ℕ) (S:Finset I):
  (-5*(N:ℤ)≤0-∑ i∈S,charge (k i))∧(0-∑ i∈S,charge (k i)≤(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)≤ charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)≤(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card≤ N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem uARk {q:ℕ} (hq:q=1∨q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) ≤
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (hf:mixed q F≤ H) (hg:mixed q G≤ H+D) (hu:H≤ U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree≤(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree≤_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree≤(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem uApG {q:ℕ} (hq:q=1∨q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem uApH {u₀ u₁:I→K} {q:ℕ} (qpos:1≤ q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF≤ wfCap) (hs:1≤σ)
  (wc:q*(weight/(wY-1))≤ delayCap+1) (mc:q*(σ+2*μ)≤ delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)≤max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H≤1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H≤ T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))≤ T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))≤ T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:ubm R wY≤weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree≤(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree rcoeff
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree≤(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=uAaa f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=> by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem uCNr {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:124*q+1≤ mixed q f.F)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=uCPU hq high lo f.k hk
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 50066573 else 100029810
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:(h₀*q+1)≤ H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0≤ slope:=by dsimp only[slope];rw[unD.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1∨q=2) (hj:j≤3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) ≤
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<bandSurplus 0 w₀ q (40*q+1)+(r₀:ℤ)*umX q)
  (hq:q=1∨q=2) (high:40*q+1≤ H) (wf:w₀≤ WF) (k:I→ℕ) (hk:∀ i,k i≤3)
  (short:r₀+((Finset.univ.filter fun i=> k i=3).card:ℤ)≤
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let c:=umX q
 have cp:0≤c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)≤
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=uAh3 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) ≤
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))≤ delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 40 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem uAZw {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5242874 q (40*q+1)+(103493:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,u7O.1,u7O.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUf {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5272529 q (40*q+1)+(86294:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzP.1,uAzP.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUg {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5306927 q (40*q+1)+(66345:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzQ.1,uAzQ.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUh {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5346825 q (40*q+1)+(43206:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzR.1,uAzR.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUi {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5393103 q (40*q+1)+(16366:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzS.1,uAzS.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUj {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5446783 q (40*q+1)+(-14765:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzT.1,uAzT.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUk {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5509045 q (40*q+1)+(-50874:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzU.1,uAzU.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUl {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5581263 q (40*q+1)+(-92757:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzV.1,uAzV.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUm {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5665029 q (40*q+1)+(-141337:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzW.1,uAzW.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem uBUn {q:ℕ} (hq:q=1∨q=2):
  0<bandSurplus 0 5762189 q (40*q+1)+(-197685:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,unD.1,unD.2,uAzO.1,uAzO.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
theorem uCNs {u₀ u₁:I→K} {q:ℕ}
  (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (high:(40*q+1)≤ mixed q f.F)
  (short:236640+2*(Finset.univ.filter fun i=> f.k i=3).card≤ f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY) (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<3001000000000000000:=by
 have qpos:1≤ q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5272529
  ·exact uw2 (103493) 5242874 (uAZw hq) hq high (by omega) f.k hk (by omega)
  by_cases h1:f.WF<5306927
  ·exact uw2 (86294) 5272529 (uBUf hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5346825
  ·exact uw2 (66345) 5306927 (uBUg hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5393103
  ·exact uw2 (43206) 5346825 (uBUh hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5446783
  ·exact uw2 (16366) 5393103 (uBUi hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5509045
  ·exact uw2 (-14765) 5446783 (uBUj hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5581263
  ·exact uw2 (-50874) 5509045 (uBUk hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5665029
  ·exact uw2 (-92757) 5581263 (uBUl hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5762189
  ·exact uw2 (-141337) 5665029 (uBUm hq) hq high (by omega) f.k hk (by omega)
  exact uw2 (-197685) 5762189 (uBUn hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)≤ delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
end ProximityPrize.SubmissionBinaryLower.uAYd
end
