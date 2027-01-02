-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.LegacyPart104
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
open abk.Square
theorem mE5(h:aAx u f s P Q R)(i:I)(j:Fin 2):
  degreeOf j (defect u P Q R i)≤1:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=affine h
 have hp:∀j,degreeOf j P≤bd3 40121 0 (0+1) j:=by
  intro j
  fin_cases j
  · exact h.red.ca 0
  · exact h₁.le
  · exact h₂
 have hq:∀j,degreeOf j Q≤bd3 40121 (0+1) 0 j:=by
  intro j
  fin_cases j
  · exact h.red.cb 0
  · exact h₃
  · exact h₄.le
 have hr:∀j,degreeOf j R≤bd3 176546 (0+1) (0+1) j:=by
  intro j
  fin_cases j
  · exact h.red.cr 0
  · exact h₅
  · exact h₆
 let r:Data 40121 40121 0 0:=
  (⟨P,(lKo _).mpr hp⟩,⟨Q,(lKo _).mpr hq⟩,⟨R,(lKo _).mpr hr⟩)
 have ht:=(lKo _).mp (fits u i r) j
 have hx:bd2 (0+1) (0+1) j=1:=by fin_cases j<;>rfl
 exact ht.trans_eq hx
theorem dN4(h:aAx u f t P Q R)(i:I)(s:Finset K):
  (s.filter fun z=>point z (defect u P Q R i)=0∧defect u P Q R i≠0).card≤1+p*1:=by
 let V:=defect u P Q R i
 by_cases hv:V=0
 · simp[show defect u P Q R i=0 from hv]
 have hx:encode V≠0:=fun he=>hv (dNO V ((mE5 h i 0).trans_lt (by decide)) he)
 apply le_trans _ ((dNN V).trans
  (Nat.add_le_add (mE5 h i 0) (Nat.mul_le_mul_left p (mE5 h i 1))))
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
 intro z hz
 change ((Polynomial.evalRingHom z).comp encode) V=0
 rw[dN2]
 exact(mem_filter.mp hz).2.1
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.h4A
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:a5j}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
abbrev Forms(J:Type):=MvPolynomial J Generic
variable{B:Forms J}{G:ℕ→Forms J}
abbrev j4l:K →+* Generic:=toGeneric.comp Polynomial.C
def shift(i:I):Generic:=j4l (P1.node i)-toGeneric Polynomial.X
theorem j4I:Function.Injective shift:=
 fun _ _ he↦P1.node.injective (j4l.injective (sub_left_inj.mp he))
theorem j4J(i:I):shift i≠0:=
 sub_ne_zero.mpr (fun h↦Polynomial.X_ne_C _ (j4w h.symm))
def anN(x:K→J→Generic)(g:a5j)(u:Finset K)
  (B:Forms J)(G:ℕ→Forms J)(d:ℕ):=
 ∀z∈u, ∀l≤d,eval (x z) (G l) =
  eval (x z) B^l*toGeneric (Polynomial.hasseDeriv l (g z))
def azj(x:K→J→Generic)(B:Forms J)(u:Finset K):=
 u.filter fun z↦eval (x z) B≠0
def j4D(d:ℕ)(r:I→K)(B:Forms J)(G:ℕ→Forms J):=
 lAZ d shift (j4l ∘ r) B G
theorem value(h:anN x g u B G d)(hz:z∈u)(hd:(g z).natDegree≤d)(i:I):
  eval (x z) (j4D d r B G i) =
   eval (x z) B^d*j4l (Polynomial.eval (P1.node i) (g z)-r i):=by
 have hh:=congrArg toGeneric (kZ0 (g z) (P1.node i) d hd)
 simp only[map_sum,map_mul,map_pow,map_sub] at hh
 rw[j4D,lAZ,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
 congr 1
 · change _=_*toGeneric _
   rw[hh,Finset.mul_sum]
   refine sum_congr rfl fun l hl↦ ?_
   have hj:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[map_mul,eval_C,map_mul,map_pow,h z hz l hj,←mul_assoc _ _ (toGeneric _)]
   let b:=eval (x z) B
   have ht:b^(d-l)*b^l=b^d:=by rw[←pow_add,Nat.sub_add_cancel hj]
   rw[ht]
   unfold shift j4l
   simp only[RingHom.comp_apply]
   ring
 · rw[mul_comm]
end abk.a5m.Orbit.h4A
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{A B:Type*} [CommRing A][CommRing B]{c:A}
  {E d m:ℕ}{f g:A[X]}{q r:Polynomial (Polynomial A)}
theorem mE7(q:Polynomial (Polynomial A))(i j:ℕ):
  ((Bivariate.swap q).coeff j).coeff i=(q.coeff i).coeff j:=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
 | monomial n f=>
  rw[Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
  by_cases h:i=n
  · simp[h]
  · simp[h]
theorem mE1:
  (Bivariate.swap q).natDegree≤E↔ ∀i,(q.coeff i).natDegree≤E:=by
 simp only[natDegree_le_iff_coeff_eq_zero]
 constructor
 · intro h i j hj
   rw[←mE7,h j hj,coeff_zero]
 intro h j hj
 ext i:2
 rw[mE7,h i j hj,coeff_zero]
section
variable[IsDomain A]
def aDU(d:ℕ)(q:Polynomial (Polynomial A)):=
 q.comp (C ((Polynomial.X:A[X])^d)*Polynomial.X)
theorem mE6(hq:q≠0):aDU d q≠0:=
 fun h=>hq ((comp_C_mul_X_eq_zero_iff
  (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))).mp h)
theorem mE8:
  Fit q E d↔(Bivariate.swap (aDU d q)).natDegree≤E:=by
 rw[mE1]
 simp only[aDU,comp_C_mul_X_coeff]
 have ht (i:ℕ) (hi:q.coeff i≠0):
   (q.coeff i*((Polynomial.X:A[X])^d)^i).natDegree=(q.coeff i).natDegree+i*d:=by
  rw[natDegree_mul hi (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
   natDegree_pow,natDegree_X_pow]
 constructor
 · intro h i
   by_cases hi:q.coeff i=0
   · simp[hi]
   rw[ht i hi]
   exact h i hi
 intro h i hi
 rw[←ht i hi]
 exact h i
theorem Fit.factor(h:Fit q E d)(hn:q≠0)(hr:r∣q):Fit r E d:=by
 rw[mE8] at h ⊢
 apply le_trans _ h
 have hd:aDU d r∣aDU d q:=by
  obtain⟨b,rfl⟩:=hr
  exact⟨aDU d b,by rw[aDU,aDU,aDU,mul_comp]⟩
 exact natDegree_le_of_dvd (_root_.map_dvd Bivariate.swap hd)
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (mE6 hn))
end
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open abk.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
def mE9(P:Aj):=
 Bivariate.swap (P.map (Bivariate.swap (R:=F)).toRingEquiv.toRingHom)
def mE2(P:Aj):=(mE9 P).natDegree
theorem mFa(hp:P≠0):mE9 P≠0:=
 (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr
  ((Polynomial.map_ne_zero_iff (Bivariate.swap (R:=F)).injective).mpr hp)
theorem mE4{T:Aj}(hp:P≠0)(ht:T≠0):
  mE2 (P*T)=mE2 P+mE2 T:=by
 rw[mE2,mE2,mE2,show mE9 (P*T)=mE9 P*mE9 T by
  rw[mE9,mE9,mE9,Polynomial.map_mul,map_mul]]
 exact natDegree_mul (mFa hp) (mFa ht)
theorem mE3:mE2 P≤H↔ ∀i,narrow (P.coeff i) H:=by
 rw[mE2,mE9,mE1]
 simp only[coeff_map,lH5]
 rfl
end abk.Polar
end
end
end
