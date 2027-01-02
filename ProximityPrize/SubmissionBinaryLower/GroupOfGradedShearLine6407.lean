import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.dgZ
open Polynomial ubi ubw ucq
open uck uf8 ucK u3T
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable def fyF {A:Type*} [CommRing A](P:ContactPoly A):ℕ:=
 (Polynomial.Bivariate.swap P).natDegree
private lemma D{R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma mfe{A:Type*} [CommRing A](P:ContactPoly A)(d:ℕ):
  fyF P<=d↔∀ k,(P.coeff k).natDegree<=d:=by
 constructor
 ·intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j a
  rw[<-D P j k]
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_lt a),coeff_zero]
 ·intro h
  unfold fyF
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j a
  apply Polynomial.ext
  intro k
  rw[D,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt a),coeff_zero]
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.dgZ
section
namespace ProximityPrize.SubmissionBinaryLower.BE
open Polynomial ubi dgZ sY
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority:=high) "X" => Polynomial.X
local notation "PP" R=>Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
lemma lWI{ι:Type*}(s:Finset ι)(p:ι->PP R)(d:ℕ)
  (h: ∀ i∈s,avb d (p i)):avb d (∑ i∈s,p i):=by
 intro k j b
 simp only[finsetSum_coeff]
 exact Finset.sum_eq_zero fun i a=>h i a k j b
lemma cK4(a:R)(k j:ℕ):
  avb (k+j) (monomial k (monomial j a)):=by
 intro l i b
 by_cases h:k=l
 ·subst l
  have e:j≠i:=by omega
  simp[coeff_monomial,Finsupp.single_apply,e]
 ·simp[coeff_monomial,Finsupp.single_apply,h]
lemma ftd{p:PP R}{d:ℕ}(h:avb d p)(n:ℕ):
  avb (n*d) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  simpa only[monomial_zero_left,C_1,Nat.zero_add] using cK4 (1:R) 0 0
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact u7S ih h
noncomputable def shift (r:R):(PP R)→+*(PP R):=
 (taylorAlgHom (C r*X)).toRingHom
lemma efC{p:PP R}{d:ℕ}(h:avb d p)(r:R):
  avb d (shift r p):=by
 have c:homogenize d (aTl p)=p:=
  hHs (efB _ _) h (hHr _ _ (hHq h))
 have o:avb 1 ((X:PP R)+C (C r*X)):=by
  intro k j q
  have a:=cK4 (1:R) 1 0 k j
  have b:=cK4 r 0 1 k j q
  have e:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp[monomial_one_one_eq_X]
  have f:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp[<-C_mul_X_pow_eq_monomial]
  rw[e] at a
  rw[f] at b
  rw[coeff_add,coeff_add,a oQ,b,add_zero]
 rw[<-c]
 unfold homogenize
 rw[map_sum]
 apply lWI
 intro k m
 have n:k<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp m)
 have l:shift r (monomial k (monomial (d-k) ((aTl p).coeff k)))=
   C (monomial (d-k) ((aTl p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp[shift,<-C_mul_X_pow_eq_monomial]
 rw[l]
 have g:avb (d-k) (C (monomial (d-k) ((aTl p).coeff k)):PP R):=by
  simpa only[zero_add,monomial_zero_left] using cK4 ((aTl p).coeff k) 0 (d-k)
 have a:avb k (((X:PP R)+C (C r*X))^k):=by
  simpa only[Nat.mul_one] using ftd o k
 simpa only[Nat.sub_add_cancel n] using u7S g a
lemma hHu(r:R)(p:PP R):aTl (shift r p)=taylor r (aTl p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw[map_comp]
 simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
lemma uAz0{R:Type*} [CommRing R]{p:PP R}{d J:ℕ}
  (h:avb d p):
  (∀ k,(p.coeff k).natDegree<=J)↔(X:R[X])^(d-J)∣aTl p:=by
 rw[X_pow_dvd_iff]
 constructor
 ·intro a k c
  rw[cLl h,if_pos oQ]
  apply coeff_eq_zero_of_natDegree_lt
  have f:=a k
  omega
 ·intro a k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  by_cases e:k+j=d
  ·have z:=a k oQ
   rw[cLl h,if_pos oQ,show d-k=j by omega] at z
   exact z
  ·exact h k j e
end Field
end ProximityPrize.SubmissionBinaryLower.BE
end
section
namespace ProximityPrize.SubmissionBinaryLower.BE
open Polynomial ubi ubw dgZ sY
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.BE
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial BE
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation (priority:=high) "X" => Polynomial.X
local notation "PP" R=>Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
noncomputable def line (a b:R):R[X]:=C a*X+C b
private noncomputable abbrev B:R→+*F:=algebraMap R F
noncomputable def baseChange:(PP R)→+*(PP F):=
 mapRingHom (mapRingHom (algebraMap R F))
lemma efA{p:PP R}{d:ℕ}(h:avb d p):
  avb d (baseChange (F:=F) p):=by
 intro k j a
 simp only[baseChange,coe_mapRingHom,coeff_map,h k j a,map_zero]
lemma hHp(p:PP R):
  aTl (baseChange (F:=F) p)=(aTl p).map (algebraMap R F):=by
 ext k
 simp[aTl,baseChange,coeff_map,eval_map,eval_map_apply]
lemma hO2{a b:R}(k:a≠0)(g:(line a b).IsPrimitive)
  (P:R[X])(c:ℕ):
  line a b^c∣P ↔
   (X:F[X])^c∣taylor (B b/B a) (P.map B):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have j:(B a:F)≠0:=fun h=>k ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have f:(line a b^c).IsPrimitive:=by
  induction c with
  | zero=>simpa only[pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=>rw[pow_succ];exact ih.mul g
 rw[f.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
 let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (B b/B a)
 have d:e ((line a b).map B)=C (B a)*X:=by
  change taylor (B b/B a) ((line a b).map B)=_
  simp only[line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw[mul_add,<-C_mul,mul_div_cancel₀ (B b) j,add_assoc,<-map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^c∣e (P.map B)
 have l:=map_dvd_iff (a:=((line a b).map B)^c) (b:=P.map B) e
 rw[<-l,map_pow]
 change e ((line a b).map B)^c∣_↔_
 rw[d,mul_pow]
 rw[mul_comm]
 exact((isUnit_C.mpr (isUnit_iff_ne_zero.mpr j)).pow c).mul_right_dvd
noncomputable def apj (a b:R):PP R:=
 C (C a)*X+C (C b*X)
lemma hBP(a b:R):avb 1 (apj a b):=by
 have e:apj a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp[apj,<-C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw[e]
 intro k j h
 rw[coeff_add,coeff_add,cK4 a 1 0 k j oQ,
  cK4 b 0 1 k j oQ,add_zero]
lemma hHt(a b:R):aTl (apj a b)=line a b:=by
 simp[apj,aTl,line]
lemma fOf{a b:R}(c:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp[line]))
 ·apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
lemma lK3{a b:R}(f:a≠0)(n:(line a b).IsPrimitive)
  {P:PP R}(d J:ℕ)(H:avb d P)
  (cap: ∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree<=J):
  ∃ Q:PP R,avb (d-(d-J)) Q /\
   P=apj a b^(d-J)*Q:=by
 let c:=d-J
 let r:=algebraMap R F b/algebraMap R F a
 have j:=(uAz0 (efC (efA (F:=F) H) r)).mp cap
 rw[hHu,hHp] at j
 obtain⟨q,e⟩:=(hO2 (F:=F) f n (aTl P) c).mpr j
 have s:q.natDegree<=d-c:=by
  by_cases m:q=0
  ·rw[m,natDegree_zero]
   exact Nat.zero_le _
  have p:line a b≠0:=by
   intro z
   have h:=fOf (b:=b) f
   rw[z,natDegree_zero] at h
   contradiction
  have g:=hHq H
  rw[e,natDegree_mul (pow_ne_zero _ p) m,natDegree_pow,fOf f,mul_one] at g
  omega
 let Q:=homogenize (d-c) q
 have l:avb (d-c) Q:=efB _ _
 refine⟨Q,l,?_⟩
 apply hHs H
 ·have o:=u7S (ftd (hBP a b) c) l
  simpa only[Nat.mul_one,Nat.add_sub_of_le (show c<=d from Nat.sub_le d J)] using o
 ·rw[map_mul,map_pow,hHt]
  change aTl P=line a b^c*aTl (homogenize (d-c) q)
  rw[hHr _ _ s,e]
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {A:Type*} [CommRing A] [IsDomain A] [CharP A 2]
lemma hRZ(p:A[X]):p.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with a | b
 ·have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr oQ
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 ·have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr oQ
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
lemma hJQ[IsGCDMonoid A[X]](a:A[X])(k:a≠0):
  ∃ g d:A[X],g≠0/\d≠0/\g.derivative=0/\a=g*d /\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative
 obtain⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative
 change a=g*d at ad
 change a.derivative=g*e at ae
 have m:g≠0:=fun z=>k (by rw[ad,z,zero_mul])
 have p:d≠0:=fun z=>k (by rw[ad,z,mul_zero])
 have r:g∣g.derivative*d:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,ae] at h
  have c:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm
  rw[c]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have s:g∣g.derivative*e:=by
  have h:=congrArg derivative ae
  rw[hRZ,derivative_mul] at h
  have c:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm
  rw[c]
  exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
 have j:g∣g.derivative:=by
  have h:=(dvd_gcd r s).trans (gcd_mul_left' g.derivative d e).dvd
  exact(ude.dvd_mul_right).mp h
 have o:g.derivative=0:=by
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra w
  exact(Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd j w)
 have l:d.derivative=e:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,o,zero_mul,zero_add,ae] at h
  exact mul_left_cancel₀ m h.symm
 refine⟨g,d,m,p,o,ad,by rwa [l],?_⟩
 rw[l,isPrimitive_iff_isUnit_of_C_dvd]
 intro q v
 obtain⟨f,hf⟩:=v
 have b (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw[hf,coeff_C_mul]⟩
 have u:q∣e:=by simpa [line,coeff_mul_X] using b 0
 have t:q∣d:=by simpa [line,coeff_mul_X] using b 1
 exact isUnit_of_dvd_unit (dvd_gcd t u) ude
example (K:Type*) [Field K] [CharP K 2](a:K[X][X])(an:a≠0):
  ∃ g d:K[X][X],g≠0/\d≠0/\g.derivative=0/\a=g*d /\
   a.derivative=g*d.derivative/\(line d d.derivative).IsPrimitive:=
 hJQ a an
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw ucK
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
noncomputable def TS (a:R):ℕ:=mixed 0 (C (C a):CP)
lemma uur(a:R)(h:ℕ):
  TS a<=h↔∀ i,(a.coeff i).natDegree<=h:=by
 rw[TS,ujW]
 constructor
 ·intro h i
  by_cases z:a.coeff i=0
  ·simp[z]
  ·simpa using h 0 0 i (by simpa using z)
 ·intro h k j i b
  by_cases d:k=0
  ·subst k
   by_cases c:j=0
   ·subst j
    simpa using h i
   ·simp[coeff_C,c] at b
  ·simp[coeff_C,d] at b
lemma ehG{a b:R}(c:a≠0)(d:b≠0):
  TS (a*b)=TS a+TS b:=by
 unfold TS
 rw[map_mul,map_mul,bOI _ (C_ne_zero.mpr (C_ne_zero.mpr c)) (C_ne_zero.mpr (C_ne_zero.mpr d))]
lemma mmk(a:R):TS a.derivative<=TS a:=by
 apply(uur _ _).mpr
 intro i
 rw[coeff_derivative]
 have n:((i:K[X])+1).natDegree=0:=by rw[<-Nat.cast_succ,<-C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw[n,add_zero];exact(uur _ _).mp le_rfl (i+1))
lemma u2L(a b:R)(k j:ℕ):
  ((apj a b).coeff k).coeff j=
   if k=1/\j=0 then a else if k=0/\j=1 then b else 0:=by
 unfold apj
 simp only[coeff_add,coeff_C_mul_X,coeff_C]
 split_ifs<;>simp_all [coeff_C,coeff_C_mul_X,coeff_X]<;>(intro c;omega)
lemma diU{a b:R}(c:a≠0):(apj a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k e
  ext j
  rw[u2L,coeff_zero]
  split_ifs with h d
  ·omega
  ·omega
  ·rfl
 ·apply le_natDegree_of_ne_zero
  intro z
  have t:=u2L a b 1 0
  rw[z,coeff_zero] at t
  exact c (by simpa using t.symm)
lemma hzP(w:ℕ)(l:1<=w){a:R}(d:a≠0):
  wdeg w (apj a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 ·apply(ug4 _ _ _).mpr
  intro k j i b
  rw[u2L] at b
  split_ifs at b with h e
  ·rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero b
   omega
  ·rcases e with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero b).trans (natDegree_derivative_le a)
   have g:a.natDegree≠0:=fun f=>b (by rw[derivative_of_natDegree_zero f,coeff_zero])
   omega
  ·simp at b
 ·have c:(((apj a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw[u2L]
   simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr d
  have h:=(ug4 w _ _).mp le_rfl 1 0 a.natDegree c
  omega
lemma hzO(q:ℕ){a:R}(d:a≠0):
  mixed q (apj a a.derivative)=q+TS a:=by
 apply Nat.le_antisymm
 ·apply(ujW _ _ _).mpr
  intro k j i b
  rw[u2L] at b ⊢
  split_ifs at b ⊢ with h e
  ·rcases h with ⟨rfl,rfl⟩
   have v:=(uur a _).mp le_rfl i
   omega
  ·rcases e with ⟨rfl,rfl⟩
   have v:=(uur _ _).mp (mmk a) i
   omega
  ·simp at b
 ·have h:TS a<=mixed q (apj a a.derivative)-q:=by
   apply(uur _ _).mpr
   intro i
   by_cases z:a.coeff i=0
   ·simp[z]
   ·have v:=(ujW q _ _).mp le_rfl 1 0 i
     (show (((apj a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [u2L] using z)
    simpa [u2L] using (Nat.le_sub_of_add_le (by simpa [u2L] using v))
  have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr d
  have c:=(ujW q _ _).mp le_rfl 1 0 a.natDegree
   (show (((apj a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [u2L] using z)
  simp only[Nat.zero_add,Nat.mul_one] at c
  omega
private lemma M(p:R):
  contactDeriv (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rcases k with _|(_|k)<;>rcases j with _|j<;>
  simp[uhv,coeff_dXBi,coeff_C,Finsupp.single_apply]
lemma hzM(a:R):contactDeriv (apj a a.derivative)=0:=by
 have b:apj a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp[apj,cR,cY,C_mul]
 rw[b,u37,urS,urS,M,M,
  hRZ,fpF,hHC]
 simpa only[map_zero,mul_zero,zero_mul,add_zero,zero_add] using
  (CharTwo.add_self_eq_zero (C (C a.derivative)*cR:CP))
end ProximityPrize.SubmissionBinaryLower.LG
end
namespace ProximityPrize.SubmissionBinaryLower.u9N
open Polynomial ubi ubw ucz
open LA ukL
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def eVw (x:K)(y:K[X])(z:K)(P:K[X]):
  LocalPoly (Polynomial K) →+* K[X]:=
 (aEV x (y.eval z) P).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z))))
lemma eeG{w W s:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])(a:KerDIdx w W s->K[X]):
  eVw x y z P (localized x y a)=
   evalContact (ubu (∑ e,cC (a e)*ucS e.1) z) P:=by
 have b: ∀ f g:ContactPoly (Polynomial K),ubu (f*g) z=ubu f z*ubu g z:=by
  intro f g;unfold ubu;rw[Polynomial.map_mul]
 rw[show ubu (∑ e:KerDIdx w W s,cC (a e)*ucS e.1) z=
    ∑ e:KerDIdx w W s,ubu (cC (a e)*ucS e.1) z by
    unfold ubu;rw[Polynomial.map_sum],u4J]
 unfold localized
 rw[map_sum];apply Finset.sum_congr rfl;intro e _
 change aEV x (y.eval z) P (akV _ z)=_
 rw[usr,uwo,uya,map_mul,uwm,u4K,
  b,utc,utd,upN,u4I]
lemma cpB{w WF W s d:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])
  (j:KerDIdx w WF d->K[X])(k:KerDIdx w W s->K[X])(h b:ℕ)(L:Nu K)
  (n:(localized x y j).coeff 0=(Polynomial.X:Nu K)^h*L)
  (rows:ato (localized x y j) ((Polynomial.X:Nu K)^h) L b (localized x y k))
  (m:evalContact (ubu (∑ e,cC (j e)*ucS e.1) z) P=0)
  (g:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b)∣evalContact (ubu (∑ e,cC (k e)*ucS e.1) z) P:=by
 let a:=eVw x y z P
 have q:a aee=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change aEV x (y.eval z) P (akV aee z)=_
  rw[uAuO,fpT]
 have p:a (Polynomial.X:(Nu K)[X])=(Polynomial.X-C x)^2:=by
  change aEV x (y.eval z) P (akV ags z)=_
  rw[hJA,fpS]
 have c:IsCoprime ((Polynomial.X:K[X])-C x) (a aee):=by
  apply(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro o
  have l:=dvd_iff_isRoot.mp o
  change (a aee).eval x=0 at l
  rw[q] at l
  exact g (by simpa [sub_eq_zero] using l)
 have f:a (C ((Polynomial.X:Nu K)^h))=(a aee)^h:=by
  calc
   _=a ((C (Polynomial.X:Nu K))^h):=congrArg a (map_pow _ _ _)
   _=_:=map_pow a _ _
 rw[<-eeG x y z P k]
 exact iNw a _ _ _ ((Polynomial.X:Nu K)^h) L n b rows
  ((eeG x y z P j).trans m) p (f ▸ c.pow_right)
end u9N
namespace urK
open Polynomial ubi ubw ucq ucz
open u9N ul7 BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
lemma uzR(w W:ℕ)(G:ContactPoly (Polynomial K))(a:wdeg w G<=W)(z:K):
  wdeg w (ubu G z)<=W:=by
 rw[ug4] at a ⊢
 intro k j i b
 apply a k j i
 intro h
 apply b
 simp[ubu,coeff_map,h]
lemma al6{w W WF s d:ℕ}(x:K)(y:K[X])(z:K)(P:K[X])
  (a:KerDIdx w WF d->K[X])(c:KerDIdx w W s->K[X])(V:LocalPoly (Polynomial K))
  (m:ℕ)(g:twOrdGE (localized x y c-localized x y a*V) m)
  (f:evalContact (ubu (∑ e,cC (a e)*ucS e.1) z) P=0)(b:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m)∣evalContact (ubu (∑ e,cC (c e)*ucS e.1) z) P:=by
 have h:=djw x (y.eval z) P b (u9B g z)
 change (Polynomial.X-C x)^(2*m)∣eVw x y z P (localized x y c-localized x y a*V) at h
 rwa [map_sub,map_mul,eeG,eeG,f,zero_mul,sub_zero] at h
end urK
namespace ueP
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
open ul7 Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2]{I:Type*} [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
lemma cNe(x:I↪K)(Q:K[X])(n:I->ℕ)
  (a: ∀ i,(X-C (x i))^(n i)∣Q)(b:Q.natDegree<∑ i,n i):Q=0:=by
 have c:(∏ i:I,(X-C (x i))^(n i))∣Q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ f
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e=>f (x.injective e))))
  ·exact fun i _=>a i
 by_contra q
 have d:=natDegree_le_of_dvd c q
 rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at d
 omega
