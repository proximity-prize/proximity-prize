import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
end ProximityPrize.SubmissionBinaryLower.ut2
section
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw BE ucK
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
local notation (priority:=high) "X" => Polynomial.X
local notation "PP" R=>Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
lemma iy5(r:F)(P:PP R)(g:P.natDegree=1)
  (m:(P.coeff 0).natDegree<=5)(h:(P.coeff 1).natDegree=4)
  (a:loc ((P.coeff 0).coeff 5)+r*loc ((P.coeff 1).coeff 4)=0):
  (alI r P).natDegree=4:=by
 have b:=IsFractionRing.injective R F
 let Q:=shift r (baseChange (F:=F) P)
 have f:Q=C ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc)+
   C ((P.coeff 1).map loc)*X:=by
  have c:baseChange (F:=F) P=C ((P.coeff 0).map loc)+C ((P.coeff 1).map loc)*X:=by
   have q:(baseChange (F:=F) P).natDegree=1:=(edV (F:=F) P).trans g
   apply Polynomial.ext
   intro k
   rcases k with _|(_|k)
   ·rw[eqk]
    simp[coeff_mul_X]
   ·rw[eqk]
    simp[coeff_mul_X]
   ·rw[coeff_eq_zero_of_natDegree_lt (by omega:(baseChange (F:=F) P).natDegree< k+2)]
    simp[coeff_mul_X]
  change taylor (C r*X) (baseChange (F:=F) P)=_
  rw[c]
  simp[taylor_mul,mul_add,C_mul,add_comm,add_left_comm]<;>ring
 have o:Q.coeff 0=(P.coeff 0).map loc+C r*X*(P.coeff 1).map loc:=by
  rw[f]
  simp[coeff_mul_X]
 have p:Q.coeff 1=(P.coeff 1).map loc:=by
  rw[f]
  simp[coeff_mul_X]
 have q:Q.natDegree=1:=by
  change (taylor (C r*X) (baseChange (F:=F) P)).natDegree=1
  rw[natDegree_taylor,edV,g]
 have d:(Q.coeff 1).natDegree=4:=by
  rw[p,natDegree_map_eq_of_injective b,h]
 have n:(Q.coeff 0).natDegree<=4:=by
  rw[o]
  have l:((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc).natDegree<=5:=by
   apply(natDegree_add_le _ _).trans
   apply max_le (natDegree_map_le.trans m)
   rw[mul_assoc]
   apply(natDegree_C_mul_le _ _).trans
   exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_map_le.trans h.le))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j s
  by_cases e:j=5
  ·subst j
   rw[coeff_add,coeff_map,mul_assoc,coeff_C_mul,show (5:ℕ)=4+1 by decide,coeff_X_mul,coeff_map]
   exact a
  ·exact coeff_eq_zero_of_natDegree_lt (l.trans_lt (by omega))
 apply Nat.le_antisymm
 ·apply(u97 r P 4).mpr
  intro k
  change (Q.coeff k).natDegree<=4
  rcases k with _|(_|k)
  ·exact n
  ·exact d.le
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
   decide
 ·have le:=(u97 r P _).mp le_rfl 1
  change (Q.coeff 1).natDegree<=_ at le
  simpa only[d] using le
end General
section Ra
variable {K:Type*} [Field K] [CharP K 2]
lemma hHF(F:ContactPoly (Polynomial K))(g:F.natDegree<=1)
  (c:contactDeriv F=0):
  (F.coeff 1).derivative=0/\(F.coeff 0).derivative=aHn (F.coeff 1):=by
 have b:=congrArg (fun f:ContactPoly (Polynomial K)=>f.coeff 1) c
 have e:=congrArg (fun f:ContactPoly (Polynomial K)=>f.coeff 2) c
 rw[uhv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<2)] at e
 have h:(F.coeff 1).derivative=0:=by
  simpa [ubi.KN] using e
 refine⟨h,?_⟩
 rw[uhv,coeff_zero] at b
 have d:KN (F.coeff 1)=aHn (F.coeff 1):=by
  ext j
  rw[coeff_dXBi,coeff_dXPoly]
 simp only[one_ne_zero,if_false,Nat.sub_self,d] at b
 have a (p:BiPoly (Polynomial K)): -p=p:=by
  apply neg_eq_iff_add_eq_zero.mpr
  rw[<-two_mul]
  have h:(2:BiPoly (Polynomial K))=0:=CharP.cast_eq_zero (BiPoly (Polynomial K)) 2
  rw[h,zero_mul]
 calc
  (F.coeff 0).derivative=-aHn (F.coeff 1):=by linear_combination b
  _=aHn (F.coeff 1):=a _
lemma hHH(P:ContactPoly (Polynomial K))(c:P.natDegree<=1)
  (b:contactDeriv P=0):(P.coeff 0).coeff 5=((P.coeff 1).coeff 4).derivative:=by
 have e:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 4) (hHF P c b).2
 rw[coeff_derivative,coeff_dXPoly] at e
 have a:(5:(Polynomial K)[X])=1:=by
  have z:(2:(Polynomial K)[X])=0:=CharTwo.two_eq_zero
  linear_combination 2*z
 norm_num at e
 rw[a,mul_one] at e
 exact e
end Ra
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw ucK
open scoped Classical
set_option maxHeartbeats 1600000
local notation "R" K=>Polynomial (Polynomial K)
local notation "CP" K=>ContactPoly (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def ajt (d:R K):FractionRing (R K):=
 algebraMap (R K) (FractionRing (R K)) d.derivative /
 algebraMap (R K) (FractionRing (R K)) d
def IsReduced(a d:R K):Prop:=
 d≠0/\(line d d.derivative).IsPrimitive /\
  ∃ g:R K,g≠0/\a=g*d/\a.derivative=g*d.derivative
lemma ue6(P:CP K)(q w:ℕ)
  (l:P.natDegree=1)(j:contactDeriv P=0)
  (o:(P.coeff 0).natDegree<=5)(f:(P.coeff 1).natDegree=4)
  (d:R K)(b:IsReduced ((P.coeff 1).coeff 4) d):
  (alI (ajt d) P).natDegree=4 /\
   d.natDegree+4*w+(w-1)<=wdeg w P/\TS d+5*q<=mixed q P:=by
 let a:=(P.coeff 1).coeff 4
 have k:a≠0:=by
  change (P.coeff 1).coeff 4≠0
  rw[<-f,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro z
  rw[z,natDegree_zero] at f
  contradiction
 obtain⟨dn,_,g,gn,ad,ae⟩:=b
 change a=g*d at ad
 change a.derivative=g*d.derivative at ae
 refine⟨?_,?_,?_⟩
 ·let i:=algebraMap (R K) (FractionRing (R K))
  have n:i d≠0:=fun h=>dn ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have c:i a.derivative=(ajt d)*i a:=by
   change i a.derivative=(i d.derivative/i d)*i a
   rw[ae,ad,map_mul,map_mul]
   field_simp[n]
  apply iy5 _ _ l o f
  rw[hHH P l.le j]
  change i a.derivative+ajt d*i a=0
  rw[<-c]
  exact CharTwo.add_self_eq_zero _
 ·have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr k
  have s:=(ug4 w _ P).mp le_rfl 1 4 a.natDegree z
  have r:d.natDegree<=a.natDegree:=natDegree_le_of_dvd ⟨g,ad.trans (mul_comm _ _)⟩ k
  omega
 ·have p:5*q<=mixed q P:=u8I q P f
  have m:TS a<=mixed q P-5*q:=by
   apply(uur _ _).mpr
   intro i
   by_cases e:a.coeff i=0
   ·simp[e]
   ·have v:=(ujW q _ P).mp le_rfl 1 4 i e
    change (a.coeff i).natDegree+q*(4+1)<=mixed q P at v
    omega
  rw[ad,ehG gn dn] at m
  omega
end ProximityPrize.SubmissionBinaryLower.LG
end
namespace ProximityPrize.SubmissionBinaryLower.lfh
open Polynomial ubl lY
open NQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end ProximityPrize.SubmissionBinaryLower.lfh
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq NQ ubw ucz ucZ
open LG
open ubx (A linePow)
open Fa
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority:=high) "X" => Polynomial.X
def bOl{a b:I->K}{q:ℕ}(f:Model a b q):Prop:=
 (f.F.coeff 1).coeff 2=0
end ProximityPrize.SubmissionBinaryLower.ujV
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq NQ ubw ucz ucZ
open lY lY.kA
open ukB (usp u1H)
open ukA (uep)
open ubx (A linePow udz)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def djK {a b:I->K}{q:ℕ}(f:Model a b q)
  (p:5242874<=f.WF)(o:f.WF<=5872020)
  (z:K)(P:K[X])(Az:Finset I)
  (deg:P.natDegree<=wY)(d:A<=Az.card)
  (g: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=a i+z^q*b i)
  (m:evalContact (ubu f.F z) P=0)
  (c:(uep (f.F.coeff 1) z).natDegree=4)
  (l:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0):
  {D:kA // D.W_F=f.WF/\D.k=f.k/\D.f1=uep (f.F.coeff 1) z/\D.P=P/\D.Az=Az}:=by
 let fc (e:KerDIdx wY f.WF 1):=(f.fc e).eval z
 have eq:ubu f.F z=∑ e,cC (fc e)*ucS e.1:=by
  rw[f.eq,usp]
 have coeff (j:ℕ):(∑ e,cC (fc e)*ucS e.1).coeff j=uep (f.F.coeff j) z:=by
  rw[<-eq]
  simp only[ubu,uep,coeff_map,Polynomial.coe_mapRingHom]
 let D:kA:={
  W_F:=f.WF
  hWF_lo:=by have n:wY=1048575:=rfl;omega
  hWF_hi:=by have n:wY=1048575:=rfl;omega
  f_coord:=fc
  y:=fun i=>a i+z^q*b i
  k:=f.k
  hvan:=fun i=>by
   have h:=u1H (BinaryIRSProfile.domain i) (linePow a b q i) f.fc z (f.ord i)
   simpa only[udz] using h
  P:=P
  hPdeg:=deg
  Az:=Az
  hAz_card:=d
  hagree:=g
  hFvan:=by rw[<-eq];exact m
  hf1_deg:=by rw[coeff];exact c
  hRes_ne:=by rw[coeff 0,coeff 1];exact l}
 refine⟨D,rfl,rfl,?_,rfl,rfl⟩
 unfold kA.f1 kA.F
 exact coeff 1
end ProximityPrize.SubmissionBinaryLower.ujV
end
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
section
open ubi ucq ubw ucz ucZ
open ubx (A linePow)
open Fa
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority:=high) "X" => Polynomial.X
end
section
open ubi ubw ucq lY ucZ
open ubx (A linePow)
open lY.kA
open uu6 (fits)
open ukB (u1H usp)
open udD (cLiftZ umT)
open ukA (uep)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma efT{L:Type*} [Field L] [DecidableEq L]
  {a b:L[X]}(h: ∀ d:L[X],d∣a->d∣b->IsUnit d):IsCoprime a b:=by
 have e:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain⟨u,hu'⟩:=e
 have c:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<- hu'] at c
 refine⟨EuclideanDomain.gcdA a b*(u⁻¹:L[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:L[X]ˣ), ?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[<- c]
  _=1:=Units.mul_inv u
lemma fwZ(D:kA)
  (O:2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i)
  {c b:K[X]}(M:c≠0\/b≠0)
  (y: ∀ d:K[X],d∣c->d∣b->IsUnit d)
  (N: ∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0):False:=by
 have n:IsCoprime c b:=efT y
 have B: ∀ j:Fin 3,∃ q:K[X],D.Cj j=b*q/\D.Bj j=c*q:=by
  intro j
  have v:c*D.Cj j=b*D.Bj j:=by
   have h:=N j
   have G:=congrArg (·+b*D.Bj j) h
   have hc:=CharTwo.add_self_eq_zero (b*D.Bj j)
   linear_combination G-hc
  by_cases H:b=0
  ·subst H
   have W:c≠0:=M.resolve_right (by simp)
   rw[zero_mul] at v
   have U:D.Cj j=0:=(mul_eq_zero.mp v).resolve_left W
   have J:IsUnit c:=y c dvd_rfl (dvd_zero c)
   obtain⟨u,rfl⟩:=J
   exact⟨(u⁻¹:K[X]ˣ)*D.Bj j,by rw[U,zero_mul],by rw[<- mul_assoc,Units.mul_inv,one_mul]⟩
  ·have t:b∣D.Cj j:=n.symm.dvd_of_dvd_mul_left ⟨D.Bj j,v⟩
   rcases t with ⟨q,B⟩
   refine⟨q,B, ?_⟩
   apply mul_left_cancel₀ H
   rw[<- v,B];ring
 let z:Fin 3->K[X]:=fun j=>Classical.choose (B j)
 have E: ∀ j:Fin 3,D.Cj j=b*z j/\D.Bj j=c*z j:=fun j=>Classical.choose_spec (B j)
 let R:K[X]:=b.comp (X^2)+X*c.comp (X^2)
 have g:R≠0:=by
  intro Q;rcases(lM2 b c).mp Q with ⟨rfl,rfl⟩
  exact M.elim (fun h=>h rfl) (fun h=>h rfl)
 have l: ∀ j:Fin 3,D.gj j=R*(z j).comp (X^2):=by
  intro j;unfold gj R
  rw[(E j).1,(E j).2,mul_comp,mul_comp];ring
 have s:R.natDegree<=D.W_F+1-5*wY:=by
  have A:D.gj 2=R*(z 2).comp (X^2):=l 2
  have r:(z 2).comp (X^2)≠0:=by
   intro Q;rw[Q,mul_zero] at A;exact D.GV A
  have wb:R.natDegree<=(D.gj 2).natDegree:=by
   rw[A,natDegree_mul g r];omega
  exact wb.trans (D.uh3 2)
 let S:K[X]:= ∑ j:Fin 3,bmI (z j)*D.P^j.val
 have e:R*D.f1.eval D.P=(R*S)^2:=by
  have w:D.f1.eval D.P=R*S^2:=by
   have p:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
    rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
   rw[p]
   have V:S^2 = ∑ j:Fin 3,(z j).comp (X^2)*D.P^(2*j.val):=by
    dsimp only[S]
    have T:(2:K[X])=0:=CharTwo.two_eq_zero
    have wa: ∀ (f:Fin 3->K[X]),(∑ j:Fin 3,f j)^2 = ∑ j:Fin 3,f j^2:=fun f=>by
     rw[Fin.sum_univ_three,Fin.sum_univ_three]
     calc
      (f 0+f 1+f 2)^2
       = f 0^2+f 1^2+f 2^2+2*(f 0*f 1+f 0*f 2+f 1*f 2):=by ring
      _=f 0^2+f 1^2+f 2^2:=by rw[T];ring
    rw[wa];apply Finset.sum_congr rfl;intro j _
    rw[mul_pow,drx,<- pow_mul,mul_comm j.val 2]
   rw[V,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
   rw[eval_mul,eval_C,eval_pow,eval_X,l j];ring
  rw[w];ring
 have a:(R*S)^2≠0:=by rw[<- e];exact mul_ne_zero g D.u0K
 have m:((R*S)^2).natDegree<=2*D.W_F-6*wY+2:=by
  rw[<- e,natDegree_mul g D.u0K]
  have h1:=s;have h2:=D.cMR;have h5:=D.hWF_lo
  omega
 have L: ∀ i∈D.Az,(X-C (BinaryIRSProfile.domain i))^(2*D.k i)∣(R*S)^2:=by
  intro i hi
  set x:=BinaryIRSProfile.domain i
  have F:(X-C x)^(2*D.k i-1)∣(R*S)^2:=by
   rw[<-e]
   exact dvd_mul_of_dvd_right (D.cpb i hi) R
  have o:=(le_rootMultiplicity_iff a).mpr F
  have nr:R*S≠0:=fun h=>a (by simp[h])
  have wc:((R*S)^2).rootMultiplicity x=2*(R*S).rootMultiplicity x:=by
   rw[sq,rootMultiplicity_mul (mul_ne_zero nr nr)]
   omega
  exact(le_rootMultiplicity_iff a).mp (by omega)
 have h:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  ((R*S)^2) a _ L
 exact(Nat.not_le_of_gt O) (h.trans m)
lemma epb(D:kA)
  (b:3*D.W_F-8*wY+1<2*(∑ i:I,a2u (D.k i))):D.bbc=0:=by
 by_contra d
 have a:=utE Finset.univ (fun i:I=>BinaryIRSProfile.domain i^2)
  hIR D.bbc d _ (fun i _=>D.lKH i)
 have c:=D.m1f
 omega
end
end ProximityPrize.SubmissionBinaryLower.uzq
section
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ubw ucZ ucK
open lY lY.kA Fa
open ubx (A linePow ufs)
open ukA (uep)
open ukB (u06)
open udD (u8Y uxs
 uqg uvk)
open scoped Classical BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] ujV.djK
end ProximityPrize.SubmissionBinaryLower.uzq
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw NQ lY lY.kA
open Ew
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw NQ lY lY.kA
open Ew
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
open Fa ucK
open ukA (uep)
lemma hSc{L:Type*} [Field L]
  (P:BiPoly (Polynomial L))(x:L)(y:L[X])(z:L):
  uep (ad8 P x y) z=tU x (y.eval z) (uep P z):=by
 let e:=evalRingHom z
 let f:=Polynomial.mapRingHom e
 have a:f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
   (compRingHom (C x+X)).comp f:=by
  apply RingHom.ext
  intro Q
  change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
   (Q.map e).comp (C x+X)
  simp[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
 change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
  ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
 rw[Polynomial.map_map,a,<-Polynomial.map_map]
 simp only[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
 rw[add_comm (X:BiPoly L)]
 simp[f,e,coe_compRingHom,C_comp]
open ucZ
open ubx (linePow udz)
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi utQ uwO
open urL uzp BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi BCHKSSubstitutionVanish uzp
open ecL (hAR)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK
open lY uzp
open ubx (A ufs linePow udz)
open urL (aGo)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK ucz
open lY ucq umH
open ubx (A ufs linePow udz)
open ukA (uep)
open ukB (usp u06)
open udD (PjZ CjZ BjZ u8Y uxs
 uqg uvk)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "Fld" => BinaryIRSProfile.Field
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma f2n{W_F:ℕ}(f_coord:KerDIdx wY W_F 1->Polynomial Fld)(j:Fin 3)(z:Fld)
  (D:kA)(a:D.W_F=W_F)
  (b: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,a ▸ e.2⟩):
  (PjZ f_coord j).map (Polynomial.evalRingHom z)=D.Pj j:=by
 subst a
 unfold PjZ kA.Pj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,b e]
 ·rw[Polynomial.map_zero]
lemma f2m{W_F:ℕ}(f_coord:KerDIdx wY W_F 1->Polynomial Fld)(j:Fin 3)(z:Fld)
  (D:kA)(a:D.W_F=W_F)
  (b: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,a ▸ e.2⟩):
  (CjZ f_coord j).map (Polynomial.evalRingHom z)=D.Cj j:=by
 subst a
 unfold CjZ kA.Cj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,b e]
 ·rw[Polynomial.map_zero]
lemma f2l{W_F:ℕ}(f_coord:KerDIdx wY W_F 1->Polynomial Fld)(j:Fin 3)(z:Fld)
  (D:kA)(a:D.W_F=W_F)
  (b: ∀ e:KerDIdx wY W_F 1,(f_coord e).eval z=D.f_coord ⟨e.1,a ▸ e.2⟩):
  (BjZ f_coord j).map (Polynomial.evalRingHom z)=D.Bj j:=by
 subst a
 unfold BjZ kA.Bj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 ·rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,b e]
 ·rw[Polynomial.map_zero]
noncomputable def pivot {c d:I->K}{q:ℕ}(f:Model c d q)
  (i:I)(a b j:ℕ):K[X]:=
 (acO (localized (BinaryIRSProfile.domain i) (linePow c d q i) f.fc) a b).coeff j
lemma ehg{d e:I->K}{q:ℕ}(f:Model d e q):
  ∃ a b j:I->ℕ,∀ i,a i+b i=f.k i/\pivot f i (a i) (b i) (j i)≠0:=by
 have c (i:I): ∃ a b j,a+b=f.k i/\pivot f i a b j≠0:=by
  obtain⟨a,b,sum,ne⟩:=f.exactOrd i
  by_contra! g
  apply ne
  apply Polynomial.ext
  intro j
  exact(g a b j sum).trans (coeff_zero _).symm
 choose a b j h using c
 exact⟨a,b,j,h⟩
lemma ehf{c d:I->K}{q H:ℕ}(f:Model c d q)(h:mixed q f.F<=H)
  (i:I)(a b j:ℕ):(pivot f i a b j).natDegree<=H:=by
 unfold pivot acO
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n l
 by_contra k
 have g:=fq1 (by decide:0< wY) (BinaryIRSProfile.domain i) (linePow c d q i)
  (ubx.ugF c d q i) f.fc f.F f.eq h f.degree a
 have e:=g.seed j b n k
 simp only[zero_mul,zero_add,one_mul] at e
 omega
end ProximityPrize.SubmissionBinaryLower.uwP
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY N)
open ubi ubw ucq lY
open ucZ ucK ucz umH Fa
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot ehg ehf)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
structure Hz {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (z:K)(P:K[X])(Az:Finset I) where
 D:kA
 weight:D.W_F=f.WF
 orders:D.k=f.k
 received: ∀ i,D.y i=u₀ i+z^q*u₁ i
 aed:D.F=ubu f.F z
 coord: ∀ e:KerDIdx wY f.WF 1,
  (f.fc e).eval z=D.f_coord ⟨e.val,by rw[weight];exact e.property⟩
 message:D.P=P
 fitSet:D.Az=Az
 exactOrder: ∀ i,¬twOrdGE
  (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
 slopeFibre: ∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i
 primitiveFibre: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 oddStable: ∀ i j,j=3\/j=5 ->
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff j=0 ↔
   (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff j=0)
 shift4Stable72: ∀ i,((taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0 ↔
   (taylor (linePow u₀ u₁ q i) (GU (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0)
 oddStable4: ∀ i,((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0 ↔
   (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0)
 forcedFits: ∀ i,D.k i=3->i∈D.Az
 fullFits: ∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i
 slopeDegree71: ∀ i,¬exceptional f i ->
   (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree =
     (GU (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree
private lemma ctH{F:Type*} [Field F](g:BiPoly (Polynomial F))(x z:F):
  (GU g x).map (evalRingHom z)=(uep g z).map (evalRingHom x):=by
 apply Polynomial.ext_iff.mpr
 intro j
 simpa only[GU,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private lemma hSa{a c:I->K}{q H:ℕ}(f:Model a c q)
  (height:mixed q f.F<=H)(x:K)(j:ℕ):
  ((GU (f.F.coeff 0) x).coeff j).natDegree<=H-q*j:=by
 let g:=GU (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff j
 change (g.coeff j).natDegree<=H-q*j
 rw[show g.coeff j=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[GU,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro k _
 apply natDegree_mul_le.trans
 have d:((C x:K[X])^k).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[d,add_zero]
 by_cases n:b.coeff k=0
 ·simp[n]
 exact Nat.le_sub_of_add_le (by simpa using (ujW q H f.F).mp height 0 j k n)
private lemma l2O{b c:I->K}{q:ℕ}(f:Model b c q)
  (o:mixed q f.F<=42*q)(i:I):
  ((taylor (linePow b c q i) (GU (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4).natDegree<=38*q:=by
 let a:=GU (f.F.coeff 0) (BinaryIRSProfile.domain i)
 let l:=linePow b c q i
 have m:a.natDegree<6:=Nat.lt_succ_of_le (natDegree_map_le.trans (f.degree 0))
 have g (j:ℕ):(a.coeff j).natDegree<=42*q-q*j:=hSa f o _ j
 have r:l.natDegree<=q:=ubx.ugF _ _ _ _
 have h:(taylor l a).coeff 4=∑ j∈Finset.range 6,a.coeff j*(l^(j-4)*(j.choose 4:K[X])):=by
  nth_rw 1 [a.as_sum_range' 6 m]
  simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 change ((taylor l a).coeff 4).natDegree<=38*q
 rw[h]
 apply natDegree_sum_le_of_forall_le
 intro j n
 by_cases d:j<4
 ·simp[Nat.choose_eq_zero_of_lt d]
 have p:4<=j:=by omega
 have e:j<=5:=by have k:=Finset.mem_range.mp n;omega
 refine natDegree_mul_le.trans (Nat.add_le_add (g j) natDegree_mul_le |>.trans ?_)
 rw[natDegree_pow,natDegree_natCast,add_zero]
 interval_cases j<;>norm_num<;>omega
private lemma mF7{a c:I->K}{q H:ℕ}(f:Model a c q)
  (height:mixed q f.F<=H)(x:K):
  (GU (f.F.coeff 1) x).leadingCoeff.natDegree<=H:=by
 let g:=GU (f.F.coeff 1) x
 let b:=(f.F.coeff 1).coeff g.natDegree
 change g.leadingCoeff.natDegree<=H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[GU,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have d:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[d,add_zero]
 by_cases n:b.coeff j=0
 ·simp[n]
 exact((ujW q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)
private lemma hNY{p:K[X][X]}{z:K}
  (b:p.leadingCoeff.eval z≠0):p.map (evalRingHom z)≠0:=by
 intro c
 have h:=congrArg (fun a:K[X]=>a.coeff p.natDegree) c
 rw[coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
 exact b h
private lemma hRC(p:I->K[X])(q:ℕ)
  (h: ∀ i,(p i).natDegree<=42*q):
  (Finset.univ.biUnion fun i=>(p i).roots.toFinset).card<=2097152*(42*q):=by
 classical
 calc
  _ <= ∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _ <= ∑ _i:I,42*q:=by
   apply Finset.sum_le_sum
   intro i _
   exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private lemma hQp(p:I->K[X])(q:ℕ)
  (h: ∀ i,(p i).natDegree<=q):
  (Finset.univ.biUnion fun i=>(p i).roots.toFinset).card<=2097152*(q):=by
 classical
 calc
  _ <= ∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _ <= ∑ _i:I,q:=by
   apply Finset.sum_le_sum
   intro i _
   exact(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private lemma lNd{a b:I->K}{q:ℕ}(f:Model a b q)
  (p:5242874<=f.WF)(n:f.WF<=5872020)
  (z:K)(P:K[X])(Az:Finset I)
  (s:P.natDegree<=wY)(r:A<=Az.card)
  (h: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=a i+z^q*b i)
  (l:evalContact (ubu f.F z) P=0)
  (g:(uep (f.F.coeff 1) z).natDegree=4)
  (j:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0)
  (i:I)(j₁ j₂ j₃:ℕ)(m:j₁+j₂=f.k i)(d:(pivot f i j₁ j₂ j₃).eval z≠0):
  let D:=(ujV.djK f p n z P Az s r h l g j).val
  ¬twOrdGE (∑ e,locC (D.f_coord e)*udF
   (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1):=by
 let D:=(ujV.djK f p n z P Az s r h l g j).val
 have u:D.k i=f.k i:=rfl
 have c:
   akV (localized (BinaryIRSProfile.domain i) (linePow a b q i) f.fc) z=
    ∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val:=by
  unfold localized
  rw[show (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)=
    ∑ e:KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
     udF (BinaryIRSProfile.domain i) (a i+z^q*b i) e.val from rfl]
  unfold akV
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change akV (locC (f.fc e)*udF (C (BinaryIRSProfile.domain i)) (linePow a b q i) e.val) z=_
  rw[usr,uwo,
   uya,ubx.udz]
 have t:=congrArg (fun Q:LocalPoly K=>(acO Q j₁ j₂).coeff j₃) c
 have v:
   (pivot f i j₁ j₂ j₃).eval z=
    (acO (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)
     j₁ j₂).coeff j₃:=by
  simpa only[akV,acO,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using t
 change ¬twOrdGE _ (D.k i+1)
 intro o
 apply d
 rw[v,o j₁ j₂ (by rw[u,<-m];omega),coeff_zero]
private lemma diW{F J:Type*} [Field F] [Fintype J] [DecidableEq F]
  (p:J->F[X])(z:F)(a:z∉Finset.univ.biUnion (fun i=>(p i).roots.toFinset))
  (i:J)(b:p i≠0):(p i).eval z≠0:=by
 classical
 intro e
 exact a (Finset.mem_biUnion.mpr
  ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots b).mpr e)⟩)
private lemma iu8{F:Type*} [DecidableEq F](z:F)(A B C D:Finset F)
  (h:z∉(A∪B)∪(C∪D)):z∉A/\z∉B/\z∉C/\z∉D:=by
 simpa [not_or] using h
lemma hRm{H J:I->K}{q:ℕ}(hq:q=1\/q=2)(f:Model H J q)
  (lo:5242874<=f.WF)(hi:f.WF<=5872020)(U:wYZ q f.F<=1902)(ht:mixed q f.F<=42*q)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (pd: ∀ z∈S,(P z).natDegree<=wY)
  (W: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (pa: ∀ z∈S,A<=(Az z).card)
  (L: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=H i+z^q*J i):
  ∃ E:Finset K,E.card<=500000000*q/\∀ z∈S\E,Nonempty (Hz f z (P z) (Az z)):=by
 classical
 obtain⟨a,b,j,piv⟩:=ehg f
 let α (i:I):=pivot f i (a i) (b i) (j i)
 let β (i:I):=if exceptional f i then leading f i
  else (GU (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
 have βne (i:I):β i≠0:=by
  unfold β
  split_ifs with h
  ·exact leading_ne f i h
  ·exact leadingCoeff_ne_zero.mpr h
 have βcap (i:I):(β i).natDegree<=42*q:=by
  unfold β
  split_ifs
  ·exact usK f ht i
  ·exact mF7 f ht _
 let B:=Finset.univ.biUnion fun i=>(α i).roots.toFinset
 let C:=Finset.univ.biUnion fun i=>(β i).roots.toFinset
 have wf:B.card<=2097152*(42*q):=hRC α q (fun i=>ehf f ht i _ _ _)
 have wg:C.card<=2097152*(42*q):=hRC β q βcap
 let n:=f.F.coeff 0
 let g:=f.F.coeff 1
 have ne:g≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant n g 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((n.coeff j).coeff a).natDegree<=1902:=fun j a=>unG U 0 j a
 have h1: ∀ j a,((g.coeff j).coeff a).natDegree<=1902:=fun j a=>unG U 1 j a
 let w:=S.filter fun z=>(uep g z).natDegree≠4
 let G:=S.filter fun z=>R.map (evalRingHom z)=0
 have wh:w.card<=1902:=by
  simpa only[w,show g.natDegree=4 from f.quartic] using uxs g ne h1 S
 have wi:G.card<=9*1902:=uqg R Rn
  (uvk n g 5 4 1902 h0 h1) S
 let s (j:ℕ)(i:I):=(GU n (BinaryIRSProfile.domain i)).coeff j
 let c (j:ℕ):=Finset.univ.biUnion fun i=>(s j i).roots.toFinset
 have T (j:ℕ):(c j).card<=2097152*(42*q-q*j):=
  hQp (s j) _ (fun i=>hSa f ht _ _)
 let v (i:I):=(taylor (linePow H J q i) (GU n (BinaryIRSProfile.domain i))).coeff 4
 let p:=Finset.univ.biUnion fun i=>(v i).roots.toFinset
 have cm:p.card<=2097152*(38*q):=hQp v _ (l2O f ht)
 let M:=(B∪C)∪(w∪G)
 let E:=M∪((c 3∪c 5)∪(c 4∪p))
 refine⟨E,?_,?_⟩
 ·have e:=(Finset.card_union_le (B∪C) (w∪G)).trans
   (Nat.add_le_add (Finset.card_union_le B C) (Finset.card_union_le w G))
  change M.card<=_ at e
  have e':E.card<=M.card+((2097152*(42*q-q*3)+2097152*(42*q-q*5))+
    (2097152*(42*q-q*4)+2097152*(38*q))):=by
   exact(Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (T 3) (T 5)))
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (T 4) cm)))) _)
  omega
 intro z hz
 have u:=(Finset.mem_sdiff.mp hz).1
 have m:z ∉ M∪((c 3∪c 5)∪(c 4∪p)):=(Finset.mem_sdiff.mp hz).2
 simp only[Finset.mem_union,not_or] at m
 have wd:=m.1
 have no (j:ℕ)(hj:j=3\/j=5):z ∉ c j:=by
  rcases hj with rfl|rfl
  ·exact m.2.1.1
  ·exact m.2.1.2
 obtain⟨out₀,out₁,out₂,out₃⟩:=iu8 z B C w G wd
 have O (i:I):(α i).eval z≠0:=diW α z out₀ i (piv i).2
 have o (i:I):(β i).eval z≠0:=diW β z out₁ i (βne i)
 have Q:(uep g z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨u,h⟩)
 have V:R.map (evalRingHom z)≠0:=fun e=>out₃ (Finset.mem_filter.mpr ⟨u,e⟩)
 have r:resultant (uep n z) (uep g z) 5 4≠0:=by
  have e:=resultant_map_map n g 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant n g 5 4).map (evalRingHom z)≠0 at V
  rw[<-Polynomial.coe_mapRingHom,<-e] at V
  simpa only[uep] using V
 let wb: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=H i+z^q*J i:=
  fun i hi=>(L z u i).mp hi
 let d:=ujV.djK f lo hi z (P z) (Az z)
  (pd z u) (pa z u) wb (W z u) Q r
 let D:=d.val
 have wa:D.F=ubu f.F z:=by
  rw[f.eq,usp,kA.F]
  rfl
 have x:D.f0=uep n z:=by
  rw[kA.f0,wa]
  simp only[ubu,uep,coeff_map,Polynomial.coe_mapRingHom]
  rfl
 have N:D.f1=uep g z:=d.property.2.2.1
 have slope (i:I):D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔exceptional f i:=by
  rw[N,<-ctH]
  constructor
  ·intro z0
   by_contra h
   have l:=o i
   simp only[β,ite_eq_right h] at l
   exact(hNY l) z0
  ·intro h
   change GU g (BinaryIRSProfile.domain i)=0 at h
   rw[h,Polynomial.map_zero]
 refine⟨{
  D:=D,weight:=d.property.1,orders:=d.property.2.1,
  received:=fun _=>rfl,aed:=wa,coord:=fun _=>rfl,message:=d.property.2.2.2.1,fitSet:=d.property.2.2.2.2,
  exactOrder:=fun i=>lNd f lo hi z (P z) (Az z)
   (pd z u) (pa z u) wb (W z u) Q r i (a i) (b i) (j i) (piv i).1 (O i),
  slopeFibre:=slope,
  slopeDegree71:=by
    intro i we
    rw[N,<-ctH]
    apply natDegree_map_of_leadingCoeff_ne_zero
    simpa only[β,ite_eq_right we,Polynomial.coe_evalRingHom] using o i,
  oddStable:=?_,shift4Stable72:=?_,oddStable4:=?_,
  primitiveFibre:=?_,forcedFits:=?_,fullFits:=fun i=>L z u i}⟩
 ·intro i
  by_cases ex:exceptional f i
  ·left
   rw[x,<-ctH]
   exact hNY (by simpa only[β,ite_eq_left ex,leading,n] using o i)
  ·exact Or.inr (fun e=>ex ((slope i).mp e))
 ·intro i j hj
  rw[x,<-ctH,coeff_map,Polynomial.coe_evalRingHom]
  change (s j i).eval z=0↔s j i=0
  exact⟨fun h=>by
   by_contra hn
   exact diW (s j) z (no j hj) i hn h,fun h=>by rw[h,eval_zero]⟩
 ·intro i
  rw[x,<-ctH]
  have ey:D.y i=evalRingHom z (linePow H J q i):=by
   rw[Polynomial.coe_evalRingHom,ubx.udz]
   rfl
  rw[ey,<-Polynomial.map_taylor,coeff_map,Polynomial.coe_evalRingHom]
  change (v i).eval z=0↔v i=0
  exact⟨fun h=>by
   by_contra hn
   exact diW v z m.2.2.2 i hn h,fun h=>by rw[h,eval_zero]⟩
 ·intro i
  rw[x,<-ctH,coeff_map,Polynomial.coe_evalRingHom]
  change (s 4 i).eval z=0↔s 4 i=0
  exact⟨fun h=>by
   by_contra hn
   exact diW (s 4) z m.2.2.1 i hn h,fun h=>by rw[h,eval_zero]⟩
 ·intro i th
  have t:f.k i=3:=by rw[<-d.property.2.1];exact th
  have be:=uqz f i t
  have wc:(leading f i).eval z≠0:=by simpa only[β,ite_eq_left be] using o i
  exact(L z u i).mpr (ura f i t z wc (P z) (W z u))
end
section
open ubl (wY)
open ubi BCHKSSubstitutionVanish Fa
open Og Fe.Gl
open ubx (A ufs linePow uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
inductive adN (u₀ u₁:I->K)(q:ℕ)(S:Finset K)
  (P:K->K[X])(Az:K->Finset I)(budget:ℕ):Prop
 | bEW (Q:BiPoly (Polynomial K))(degree height:ℕ)
   (nonzero:Q≠0)(deg:Q.natDegree<=degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree<=height)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (paid:max (height:ℚ) (uhQ q degree height)<=budget)
 | lineOrder (Q:BiPoly (Polynomial K))(m degree height weight gap:ℕ)
   (witness:aax)
   (check:uhe.ail m degree weight gap q height budget witness=true)
   (nonzero:Q≠0)(deg:Q.natDegree<=degree)
   (seed: ∀ j x,((Q.coeff j).coeff x).natDegree<=height)
   (aBS:tG Q wY<=weight)
   (capture: ∀ z∈S,triEval Q z (P z)=0)
   (arE: ∀ z∈S,(tG Q wY:ℤ)-
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    (2*(m:ℤ))*((Az z).card-(A:ℤ))<=(gap:ℤ))
lemma adN.card_le{b c:I->K}{q:ℕ}(l:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{a:ℕ}
  (t:adN b c q S P Az a)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (f: ∀ z∈S,A<=(Az z).card)
  (e: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=b i+z^q*c i)
  (j: ∀ z∈S,ufs b c (Az z)):S.card<=a:=by
 cases t with
 | bEW Q d T qn qd hs van paid=>
  have o:1<=q:=by omega
  have h:=ubx.un4 b c q o Q d T qn qd hs S P Az
   deg van f (fun z n i k=>(e z n i).mp k) j
  exact(Nat.cast_le (α:=ℚ)).mp (h.trans paid)
 | lineOrder Q m d T W g wit chk qn qd hs qw van dg=>
  exact(Nat.cast_le (α:=ℚ)).mp
   (flt.hOZ b c m d T W g q a wit l chk Q qn qw qd hs
    S P Az deg van f e j dg)
def PC(b c:I->K)(q:ℕ)(S:Finset K)
  (P:K->K[X])(Az:K->Finset I)(a:ℕ):Prop:=
 ∃ (E:Finset K)(n:ℕ)(parts:Fin n->Finset K)(cost:Fin n->ℕ),
  (∀ i,parts i⊆S)/\S⊆E∪Finset.univ.biUnion parts /\
   (∀ i,adN b c q (parts i) P Az (cost i))/\E.card+(∑ i,cost i)<=a
lemma lkF{b c:I->K}{q:ℕ}(j:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{a:ℕ}
  (pay:PC b c q S P Az a)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (g: ∀ z∈S,A<=(Az z).card)
  (e: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=b i+z^q*c i)
  (h: ∀ z∈S,ufs b c (Az z)):
  S.card<=a:=by
 classical
 obtain⟨E,n,parts,cost,sub,cover,tickets,total⟩:=pay
 have d: ∀ i,(parts i).card<=cost i:=fun i=>
  (tickets i).card_le j (fun z f=>deg z (sub i f)) (fun z f=>g z (sub i f))
   (fun z f=>e z (sub i f)) (fun z f=>h z (sub i f))
 calc
  _<=(E∪Finset.univ.biUnion parts).card:=Finset.card_le_card cover
  _<=E.card+(Finset.univ.biUnion parts).card:=Finset.card_union_le _ _
  _<=E.card+(∑ i,(parts i).card):=Nat.add_le_add_left Finset.card_biUnion_le _
  _<=E.card+(∑ i,cost i):=Nat.add_le_add_left (Finset.sum_le_sum (fun i _=>d i)) _
  _<=_:=total
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucZ ucK
open lY lY.kA
open ubx (A ufs linePow)
open udD (G_val)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
structure Xo {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Prop where
 lower:5242874<=f.WF
 upper:f.WF<5872020
 weightCap:f.WF<=5677590
 seed:wYZ q f.F<=1902
 height:mixed q f.F<=42*q
 charge:uc1.charge f<299640
lemma cbV(D:kA):
  G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ):=by
 unfold G_val
 simp only[kA.a0,kA.a1,kA.a2,kA.a3]
 rfl
private lemma mfw(D:kA)(d:D.Az.card<=1483004)
  (c:G_val D.W_F D.k D.Az<86001):
  D.W_F<=5583586+2*D.n3:=by
 have a:=D.u9z
 have b:=D.cxh.2.2.2
 rw[cbV] at c
 push_cast at c
 omega
private lemma l6N(D:kA):0<=G_val D.W_F D.k D.Az:=by
 have a:=D.fmT
 have c:=D.hWF_lo
 have d:wY<=D.W_F:=by norm_num[wY] at c ⊢;omega
 have b:=Int.ofNat_le.mpr a
 push_cast [Nat.cast_sub d] at b
 rw[cbV]
 norm_num[wY] at b
 push_cast
 omega
structure ami {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):Prop where
 shell:d.D.Az.card<=1483004
 gapLo:0<=G_val d.D.W_F d.D.k d.D.Az
 gapHi:G_val d.D.W_F d.D.k d.D.Az<=86000
 b02:2*(d.D.W_F:ℤ)-6*wY+2< u3U.b02 d.D.k d.D.Az
 orderCap: ∀ i,d.D.k i<=3
 weightHi:d.D.W_F<=5583586+2*d.D.n3
 n3Cap:d.D.n3<=99880
 degreeHi:d.D.W_F<=5677590
lemma hA8{m n:I->K}{q:ℕ}{f:Model m n q}
  {z:K}{P:K[X]}{Az:Finset I}(b:Xo f)(d:Hz f z P Az)
  (t:Az.card<1483005)(o:G_val f.WF f.k Az<86001)
  (j:2*(f.WF:ℤ)-6*wY+2< u3U.b02 f.k Az):
  ami d:=by
 have g:d.D.Az.card<=1483004:=by rw[d.fitSet];omega
 have r:G_val d.D.W_F d.D.k d.D.Az<86001:=by rw[d.weight,d.orders,d.fitSet];exact o
 have c:2*(d.D.W_F:ℤ)-6*wY+2< u3U.b02 d.D.k d.D.Az:=by
  rw[d.weight,d.orders,d.fitSet]
  exact j
 have e (i:I):d.D.k i<=3:=by
  rw[d.orders]
  exact bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have n3:d.D.n3=(uc1.forced f).card:=by
  unfold kA.n3 uc1.forced
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,<-d.orders]
  have p:=e i
  omega
 have l:d.D.n3<=99880:=by
  have a:=b.charge
  unfold uc1.charge at a
  omega
 have s:=mfw d.D g r
 have h:d.D.W_F<=5677590:=d.weight.symm ▸ b.weightCap
 exact⟨g,l6N d.D,by omega,c,e,s,l,h⟩
lemma hB6(D:kA)
  (a:3*D.W_F-8*wY+1<2*(∑ i:I,a2u (D.k i)))
  (e:2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i):
  cPt D\/Nonempty (pX D):=by
 obtain⟨p,c,b,ne,XA,rel⟩:=D.lNm (uzq.epb D a)
 have f:p≠0:=by
  intro g
  subst p
  exact uzq.fwZ D e
   (ne.resolve_left (not_not.mpr rfl)) (fun d=>XA d (dvd_zero _))
   (fun j=>by simpa using rel j)
 by_cases h:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
 ·exact Or.inl ⟨p,c,b,f,XA,rel,h⟩
 ·exact Or.inr ⟨⟨p,c,b,f,XA,rel,h⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ucZ
open utQ uwO
open BCHKSSubstitutionVanish Fa
open ubx (linePow udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open udD (G_val)
open ucZ lY
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure fz5 {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):Prop where
 gapLo:0<=G_val d.D.W_F d.D.k d.D.Az
 degreeHi:d.D.W_F<=5677590
 orderCap: ∀ i,d.D.k i<=3
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.nUE
open Polynomial ubl lY
set_option maxHeartbeats 600000
