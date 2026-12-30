import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2
end ProximityPrize.SubmissionBinaryLower.ut2
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucF ucK
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
private noncomputable abbrev loc:R→+*F:=algebraMap R F
theorem OeJ (r:F) (P:PP R) (lin:P.natDegree=1)
  (f0:(P.coeff 0).natDegree<=5) (f1:(P.coeff 1).natDegree=4)
  (cancel:loc ((P.coeff 0).coeff 5)+r*loc ((P.coeff 1).coeff 4)=0):
  (BAr r P).natDegree=4:=by
 have EH5:=IsFractionRing.injective R F
 let Q:=shift r (baseChange (F:=F) P)
 have eqQ:Q=C ((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc)+
   C ((P.coeff 1).map loc)*X:=by
  have shape:baseChange (F:=F) P=C ((P.coeff 0).map loc)+C ((P.coeff 1).map loc)*X:=by
   have sl:(baseChange (F:=F) P).natDegree=1:=(IAc (F:=F) P).trans lin
   apply Polynomial.ext
   intro k
   rcases k with _|(_|k)
   .rw[Icw]
    simp[coeff_mul_X]
   .rw[Icw]
    simp[coeff_mul_X]
   .rw[coeff_eq_zero_of_natDegree_lt (by omega:(baseChange (F:=F) P).natDegree<k+2)]
    simp[coeff_mul_X]
  change taylor (C r*X) (baseChange (F:=F) P)=_
  rw[shape]
  simp[taylor_mul,mul_add,C_mul,add_comm,add_left_comm]<;>ring
 have q0:Q.coeff 0=(P.coeff 0).map loc+C r*X*(P.coeff 1).map loc:=by
  rw[eqQ]
  simp[coeff_mul_X]
 have q1:Q.coeff 1=(P.coeff 1).map loc:=by
  rw[eqQ]
  simp[coeff_mul_X]
 have sl:Q.natDegree=1:=by
  change (taylor (C r*X) (baseChange (F:=F) P)).natDegree=1
  rw[natDegree_taylor,IAc,lin]
 have eq1:(Q.coeff 1).natDegree=4:=by
  rw[q1,natDegree_map_eq_of_injective EH5,f1]
 have h0:(Q.coeff 0).natDegree<=4:=by
  rw[q0]
  have bd:((P.coeff 0).map loc+C r*X*(P.coeff 1).map loc).natDegree<=5:=by
   apply (natDegree_add_le _ _).trans
   apply max_le (natDegree_map_le.trans f0)
   rw[mul_assoc]
   apply (natDegree_C_mul_le _ _).trans
   exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (natDegree_map_le.trans f1.le))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j jh
  by_cases e:j=5
  .subst j
   rw[coeff_add,coeff_map,mul_assoc,coeff_C_mul,show (5:ℕ)=4+1 by decide,coeff_X_mul,coeff_map]
   exact cancel
  .exact coeff_eq_zero_of_natDegree_lt (bd.trans_lt (by omega))
 apply Nat.le_antisymm
 .apply (u97 r P 4).mpr
  intro k
  change (Q.coeff k).natDegree<=4
  rcases k with _|(_|k)
  .exact h0
  .exact eq1.le
  .rw[coeff_eq_zero_of_natDegree_lt (by omega),natDegree_zero]
   decide
 .have le:=(u97 r P _).mp le_rfl 1
  change (Q.coeff 1).natDegree<=_ at le
  simpa only [eq1] using le
end General
section Native
variable {K:Type*} [Field K] [CharP K 2]
theorem MwB (F:Wa (Polynomial K)) (linear:F.natDegree<=1)
  (inv:ADM F=0):
  (F.coeff 1).derivative=0/\(F.coeff 0).derivative=Bx8 (F.coeff 1):=by
 have one:=congrArg (fun f:Wa (Polynomial K)=>f.coeff 1) inv
 have two:=congrArg (fun f:Wa (Polynomial K)=>f.coeff 2) inv
 rw[uhv,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<2)] at two
 have hz:(F.coeff 1).derivative=0:=by
  simpa [ubi.ABp] using two
 refine ⟨hz,?_⟩
 rw[uhv,coeff_zero] at one
 have oY:ABp (F.coeff 1)=Bx8 (F.coeff 1):=by
  ext j
  rw[ATa,EVq]
 simp only[one_ne_zero,if_false,Nat.sub_self,oY] at one
 have neg_two (p:Nd (Polynomial K)): -p=p:=by
  apply neg_eq_iff_add_eq_zero.mpr
  rw[<-two_mul]
  have hz:(2:Nd (Polynomial K))=0:=CharP.cast_eq_zero (Nd (Polynomial K)) 2
  rw[hz,zero_mul]
 calc
  (F.coeff 0).derivative= -Bx8 (F.coeff 1):=by linear_combination one
  _=Bx8 (F.coeff 1):=neg_two _
theorem MwC (P:Wa (Polynomial K)) (sl:P.natDegree<=1)
  (inv:ADM P=0):(P.coeff 0).coeff 5=((P.coeff 1).coeff 4).derivative:=by
 have e:=congrArg (fun p:Nd (Polynomial K)=>p.coeff 4) (MwB P sl inv).2
 rw[coeff_derivative,EVq] at e
 have Bst:(5:(Polynomial K)[X])=1:=by
  have z:(2:(Polynomial K)[X])=0:=CharTwo.two_eq_zero
  linear_combination 2*z
 norm_num at e
 rw[Bst,mul_one] at e
 exact e
end Native
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucK
open scoped Classical
set_option maxHeartbeats 1600000
local notation "R" K => Polynomial (Polynomial K)
local notation "CP" K => Wa (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def A3Q (d:R K):FractionRing (R K):=
 algebraMap (R K) (FractionRing (R K)) d.derivative/
 algebraMap (R K) (FractionRing (R K)) d
def IsReduced (a d:R K):Prop:=
 d≠0/\(line d d.derivative).IsPrimitive/\
  ∃ g:R K,g≠0/\a=g*d/\a.derivative=g*d.derivative
theorem ue6 (P:CP K) (q w:ℕ)
  (sl:P.natDegree=1) (inv:ADM P=0)
  (f0:(P.coeff 0).natDegree<=5) (f1:(P.coeff 1).natDegree=4)
  (d:R K) (reduced:IsReduced ((P.coeff 1).coeff 4) d):
  (BAr (A3Q d) P).natDegree=4/\
   d.natDegree+4*w+(w-1)<=AAE w P/\AND d+5*q<=UT q P:=by
 let a:=(P.coeff 1).coeff 4
 have an:a≠0:=by
  change (P.coeff 1).coeff 4≠0
  rw[<-f1,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro z
  rw[z,natDegree_zero] at f1
  contradiction
 obtain ⟨dn,_,g,gn,ad,ae⟩:=reduced
 change a=g*d at ad
 change a.derivative=g*d.derivative at ae
 refine ⟨?_,?_,?_⟩
 .let i:=algebraMap (R K) (FractionRing (R K))
  have di:i d≠0:=fun h=>dn ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have c:i a.derivative=(A3Q d)*i a:=by
   change i a.derivative=(i d.derivative/i d)*i a
   rw[ae,ad,map_mul,map_mul]
   field_simp[di]
  apply OeJ _ _ sl f0 f1
  rw[MwC P sl.le inv]
  change i a.derivative+A3Q d*i a=0
  rw[<-c]
  exact CharTwo.add_self_eq_zero _
 .have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have wt:=(ug4 w _ P).mp le_rfl 1 4 a.natDegree z
  have da:d.natDegree<=a.natDegree:=natDegree_le_of_dvd ⟨g,ad.trans (mul_comm _ _)⟩ an
  omega
 .have low:5*q<=UT q P:=u8I q P f1
  have bd:AND a<=UT q P-5*q:=by
   apply (uur _ _).mpr
   intro i
   by_cases e:a.coeff i=0
   .simp[e]
   .have v:=(ujW q _ P).mp le_rfl 1 4 i e
    change (a.coeff i).natDegree+q*(4+1)<=UT q P at v
    omega
  rw[ad,IDb gn dn] at bd
  omega
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.uBQz
open Polynomial ubl ubY
open ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
end ProximityPrize.SubmissionBinaryLower.uBQz
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ucn ubw ucz ucZ
open udR
open ubx (A Tg)
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
def DzU {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop:=
 (f.F.coeff 1).coeff 2=0
end ProximityPrize.SubmissionBinaryLower.ujV
end
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ucn ubw ucz ucZ
open ubY ubY.Mt
open ukB (usp u1H)
open ukA (uep)
open ubx (A Tg udz)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def G4F {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020)
  (z:K) (P:K[X]) (Az:Finset I)
  (deg:P.natDegree<=wY) (many:A<=Az.card)
  (SP:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (van:ABm (ZG f.F z) P=0)
  (Ajo:(uep (f.F.coeff 1) z).natDegree=4)
  (res:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0):
  {D:Mt//D.Mg=f.WF/\D.k=f.k/\D.f1=uep (f.F.coeff 1) z/\D.P=P/\D.Az=Az}:=by
 let fc (e:UK wY f.WF 1):=(f.fc e).eval z
 have eq:ZG f.F z=∑ e,cC (fc e)*ucS e.1:=by
  rw[f.eq,usp]
 have coeff (j:ℕ):(∑ e,cC (fc e)*ucS e.1).coeff j=uep (f.F.coeff j) z:=by
  rw[<-eq]
  simp only[ZG,uep,coeff_map,Polynomial.coe_mapRingHom]
 let D:Mt:={
  Mg:=f.WF
  ARc:=by have hw:wY=1048575:=rfl;omega
  ByD:=by have hw:wY=1048575:=rfl;omega
  WZ:=fc
  y:=fun i=>Kc i+z^q*Kl i
  k:=f.k
  Amv:=fun i=>by
   have h:=u1H (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc z (f.ord i)
   simpa only [udz] using h
  P:=P
  Azg:=deg
  Az:=Az
  A5a:=many
  BSG:=SP
  A1m:=by rw[<-eq];exact van
  GWb:=by rw[coeff];exact Ajo
  FnF:=by rw[coeff 0,coeff 1];exact res}
 refine ⟨D,rfl,rfl,?_,rfl,rfl⟩
 unfold Mt.f1 Mt.F
 exact coeff 1
end ProximityPrize.SubmissionBinaryLower.ujV
end
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
section
open ubi ucq ubw ucz ucZ
open ubx (A Tg)
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X
end
section
open ubi ubw ucq ubY ucZ
open ubx (A Tg)
open ubY.Mt
open uu6 (AGy)
open ukB (u1H usp)
open udD (AtI umT)
open ukA (uep)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma IB1 {L:Type*} [Field L] [DecidableEq L]
  {a b:L[X]} (h:∀ d:L[X],d∣a→d∣b->IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have CAi:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<-hu'] at CAi
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:L[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:L[X]ˣ),?_⟩
 calc
  EuclideanDomain.gcdA a b*↑u⁻¹*a+EuclideanDomain.gcdB a b*↑u⁻¹*b
   =(a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b)*↑u⁻¹:=by ring
  _=↑u*↑u⁻¹:=by rw[<-CAi]
  _=1:=Units.mul_inv u
theorem Jsq (D:Mt)
  (load:2*D.Mg-6*wY+2<∑ i∈D.Az,2*D.k i)
  {c b:K[X]} (UA:c≠0\/b≠0)
  (BHW:∀ d:K[X],d∣c→d∣b->IsUnit d)
  (EeH:∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0):False:=by
 have LL:IsCoprime c b:=IB1 BHW
 have hK:∀ j:Fin 3,∃ aux:K[X],D.Cj j=b*aux/\D.Bj j=c*aux:=by
  intro j
  have heq:c*D.Cj j=b*D.Bj j:=by
   have h:=EeH j
   have AyQ:=congrArg (·+b*D.Bj j) h
   have hc:=CharTwo.add_self_eq_zero (b*D.Bj j)
   linear_combination AyQ-hc
  by_cases hb0:b=0
  .subst hb0
   have hc0:c≠0:=UA.resolve_right (by simp)
   rw[zero_mul] at heq
   have hC0:D.Cj j=0:=(mul_eq_zero.mp heq).resolve_left hc0
   have Ls:IsUnit c:=BHW c dvd_rfl (dvd_zero c)
   obtain ⟨u,rfl⟩:=Ls
   exact ⟨(u⁻¹:K[X]ˣ)*D.Bj j,by rw[hC0,zero_mul],by rw[<-mul_assoc,Units.mul_inv,one_mul]⟩
  .have Ln:b∣D.Cj j:=LL.symm.dvd_of_dvd_mul_left ⟨D.Bj j,heq⟩
   rcases Ln with ⟨aux,hK⟩
   refine ⟨aux,hK,?_⟩
   apply mul_left_cancel₀ hb0
   rw[<-heq,hK];ring
 let Kj:Fin 3->K[X]:=fun j=>Classical.choose (hK j)
 have L8:∀ j:Fin 3,D.Cj j=b*Kj j/\D.Bj j=c*Kj j:=fun j=>Classical.choose_spec (hK j)
 let R:K[X]:=b.comp (X^2)+X*c.comp (X^2)
 have Gb9:R≠0:=by
  intro h0;rcases (SB4 b c).mp h0 with ⟨rfl,rfl⟩
  exact UA.elim (fun h=>h rfl) (fun h=>h rfl)
 have K7:∀ j:Fin 3,D.gj j=R*(Kj j).comp (X^2):=by
  intro j;unfold gj R
  rw[(L8 j).1,(L8 j).2,mul_comp,mul_comp];ring
 have Lg:R.natDegree<=D.Mg+1-5*wY:=by
  have hg2:D.gj 2=R*(Kj 2).comp (X^2):=K7 2
  have LR:(Kj 2).comp (X^2)≠0:=by
   intro h0;rw[h0,mul_zero] at hg2;exact D.ucc hg2
  have hle:R.natDegree<=(D.gj 2).natDegree:=by
   rw[hg2,natDegree_mul Gb9 LR];omega
  exact hle.trans (D.uh3 2)
 let S:K[X]:=∑ j:Fin 3,DaJ (Kj j)*D.P^j.val
 have K6:R*D.f1.eval D.P=(R*S)^2:=by
  have Ilr:D.f1.eval D.P=R*S^2:=by
   have FnK:D.f1.eval D.P=∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
    rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
   rw[FnK]
   have hS2:S^2=∑ j:Fin 3,(Kj j).comp (X^2)*D.P^(2*j.val):=by
    dsimp only[S]
    have h2p:(2:K[X])=0:=CharTwo.two_eq_zero
    have hfr:∀ (f:Fin 3->K[X]),(∑ j:Fin 3,f j)^2=∑ j:Fin 3,f j^2:=fun f=>by
     rw[Fin.sum_univ_three,Fin.sum_univ_three]
     calc
      (f 0+f 1+f 2)^2
       =f 0^2+f 1^2+f 2^2+2*(f 0*f 1+f 0*f 2+f 1*f 2):=by ring
      _=f 0^2+f 1^2+f 2^2:=by rw[h2p];ring
    rw[hfr];apply Finset.sum_congr rfl;intro j _
    rw[mul_pow,HCf,<-pow_mul,mul_comm j.val 2]
   rw[hS2,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
   rw[eval_mul,eval_C,eval_pow,eval_X,K7 j];ring
  rw[Ilr];ring
 have K4:(R*S)^2≠0:=by rw[<-K6];exact mul_ne_zero Gb9 D.u0K
 have LI:((R*S)^2).natDegree<=2*D.Mg-6*wY+2:=by
  rw[<-K6,natDegree_mul Gb9 D.u0K]
  have h1:=Lg;have h2:=D.G3H;have h5:=D.ARc
  omega
 have AuL:∀ i∈D.Az,(X-C (BinaryIRSProfile.domain i))^(2*D.k i)∣(R*S)^2:=by
  intro i hi
  set x:=BinaryIRSProfile.domain i
  have hd1:(X-C x)^(2*D.k i-1)∣(R*S)^2:=by
   rw[<-K6]
   exact dvd_mul_of_dvd_right (D.GAP i hi) R
  have o:=(le_rootMultiplicity_iff K4).mpr hd1
  have nr:R*S≠0:=fun h=>K4 (by simp[h])
  have even:((R*S)^2).rootMultiplicity x=2*(R*S).rootMultiplicity x:=by
   rw[sq,rootMultiplicity_mul (mul_ne_zero nr nr)]
   omega
  exact (le_rootMultiplicity_iff K4).mp (by omega)
 have h:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  ((R*S)^2) K4 _ AuL
 exact (Nat.not_le_of_gt load) (h.trans LI)
theorem Ibv (D:Mt)
  (load:3*D.Mg-8*wY+1<2*(∑ i:I,CWu (D.k i))):D.DIL=0:=by
 by_contra ne
 have total:=utE Finset.univ (fun i:I=>BinaryIRSProfile.domain i^2)
  Mw4 D.DIL ne _ (fun i _=>D.SAB i)
 have deg:=D.S7y
 omega
end
end ProximityPrize.SubmissionBinaryLower.uzq
section
namespace ProximityPrize.SubmissionBinaryLower.uzq
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ucq ubw ucZ ucK
open ubY ubY.Mt ucV
open ubx (A Tg ufs)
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] ujV.G4F
end ProximityPrize.SubmissionBinaryLower.uzq
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ubY ubY.Mt
open ucD
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ubY ubY.Mt
open ucD
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open ucV ucK
open ukA (uep)
theorem M44 {L:Type*} [Field L]
  (P:Nd (Polynomial L)) (x:L) (y:L[X]) (z:L):
  uep (AaO P x y) z=VZ x (y.eval z) (uep P z):=by
 let e:=evalRingHom z
 let f:=Polynomial.mapRingHom e
 have hx:f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
   (compRingHom (C x+X)).comp f:=by
  apply RingHom.ext
  intro Q
  change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
   (Q.map e).comp (C x+X)
  simp[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
 change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
  ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
 rw[Polynomial.map_map,hx,<-Polynomial.map_map]
 simp only[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
  Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
 rw[add_comm (X:Nd L)]
 simp[f,e,coe_compRingHom,C_comp]
open ucZ
open ubx (Tg udz)
end ProximityPrize.SubmissionBinaryLower.uzp
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi utQ uwO
open urL uzp BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ubi BCHKSSubstitutionVanish uzp
open uAQS (MrD)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK
open ubY uzp
open ubx (A ufs Tg udz)
open urL (Buv)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uwP
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucZ ucK ucz
open ubY ucq umH
open ubx (A ufs Tg udz)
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
local notation (priority := high) "X" => Polynomial.X
lemma LRw {Mg:ℕ} (WZ:UK wY Mg 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:Mt) (hWF:D.Mg=Mg)
  (hfc:∀ e:UK wY Mg 1,(WZ e).eval z=D.WZ ⟨e.1,hWF ▸ e.2⟩):
  (PjZ WZ j).map (Polynomial.evalRingHom z)=D.Pj j:=by
 subst hWF
 unfold PjZ Mt.Pj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 .rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 .rw[Polynomial.map_zero]
lemma LRv {Mg:ℕ} (WZ:UK wY Mg 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:Mt) (hWF:D.Mg=Mg)
  (hfc:∀ e:UK wY Mg 1,(WZ e).eval z=D.WZ ⟨e.1,hWF ▸ e.2⟩):
  (CjZ WZ j).map (Polynomial.evalRingHom z)=D.Cj j:=by
 subst hWF
 unfold CjZ Mt.Cj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 .rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 .rw[Polynomial.map_zero]
lemma LRu {Mg:ℕ} (WZ:UK wY Mg 1->Polynomial Fld) (j:Fin 3) (z:Fld)
  (D:Mt) (hWF:D.Mg=Mg)
  (hfc:∀ e:UK wY Mg 1,(WZ e).eval z=D.WZ ⟨e.1,hWF ▸ e.2⟩):
  (BjZ WZ j).map (Polynomial.evalRingHom z)=D.Bj j:=by
 subst hWF
 unfold BjZ Mt.Bj
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 split_ifs
 .rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,hfc e]
 .rw[Polynomial.map_zero]
noncomputable def pivot {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (i:I) (a b j:ℕ):K[X]:=
 (AVm (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc) a b).coeff j
theorem IC9 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  ∃ a b j:I->ℕ,∀ i,a i+b i=f.k i/\pivot f i (a i) (b i) (j i)≠0:=by
 have AwS (i:I):∃ a b j,a+b=f.k i/\pivot f i a b j≠0:=by
  obtain ⟨a,b,sum,ne⟩:=f.ATb i
  by_contra! no
  apply ne
  apply Polynomial.ext
  intro j
  exact (no a b j sum).trans (coeff_zero _).symm
 choose a b j h using AwS
 exact ⟨a,b,j,h⟩
theorem IC8 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q) (hf:UT q f.F<=H)
  (i:I) (a b j:ℕ):(pivot f i a b j).natDegree<=H:=by
 unfold pivot AVm
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 by_contra nz
 have Kw:=Jmz (by decide:0<wY) (BinaryIRSProfile.domain i) (Tg Kc Kl q i)
  (ubx.ugF Kc Kl q i) f.fc f.F f.eq hf f.degree a
 have goal:=Kw.AAq j b n nz
 simp only[zero_mul,zero_add,one_mul] at goal
 omega
end ProximityPrize.SubmissionBinaryLower.uwP
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A Tg ufs)
open ukA (uep)
open ukB (usp u06)
open udD (VJ u8Y uxs
 uqg uvk)
open ueK (yY leading B4r usK ura uqz)
open uwP (pivot IC9 IC8)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
structure yK {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (z:K) (P:K[X]) (Az:Finset I) where
 D:Mt
 weight:D.Mg=f.WF
 orders:D.k=f.k
 Atw:∀ i,D.y i=Kc i+z^q*Kl i
 AV0:D.F=ZG f.F z
 coord:∀ e:UK wY f.WF 1,
  (f.fc e).eval z=D.WZ ⟨e.val,by rw[weight];exact e.property⟩
 message:D.P=P
 ARs:D.Az=Az
 HSx:∀ i,¬AHM
  (∑ e,YS (D.WZ e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
 CiL:∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔yY f i
 DO4:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 Dmo:∀ i j,j=3\/j=5 ->
  ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff j=0↔
   (yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff j=0)
 LEw:∀ i,((taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0↔
   (taylor (Tg Kc Kl q i) (yN (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0)
 LHd:∀ i,((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0↔
   (yN (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0)
 BO1:∀ i,D.k i=3→i∈D.Az
 BR9:∀ i,i∈D.Az↔D.P.eval (BinaryIRSProfile.domain i)=D.y i
 LFT:∀ i,¬yY f i ->
   (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree=
     (yN (f.F.coeff 1) (BinaryIRSProfile.domain i)).natDegree
private theorem K2 {F:Type*} [Field F] (g:Nd (Polynomial F)) (x z:F):
  (yN g x).map (evalRingHom z)=(uep g z).map (evalRingHom x):=by
 apply Polynomial.ext_iff.mpr
 intro j
 simpa only [yN,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.coe_evalRingHom,eval_C] using
  (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm
private theorem L6 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (x:K) (j:ℕ):
  ((yN (f.F.coeff 0) x).coeff j).natDegree<=H-q*j:=by
 let g:=yN (f.F.coeff 0) x
 let b:=(f.F.coeff 0).coeff j
 change (g.coeff j).natDegree<=H-q*j
 rw[show g.coeff j=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[yN,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro k _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^k).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff k=0
 .simp[n]
 exact Nat.le_sub_of_add_le (by simpa using (ujW q H f.F).mp height 0 j k n)
private theorem Lx {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (ht:UT q f.F<=42*q) (i:I):
  ((taylor (Tg Kc Kl q i) (yN (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4).natDegree<=38*q:=by
 let a:=yN (f.F.coeff 0) (BinaryIRSProfile.domain i)
 let l:=Tg Kc Kl q i
 have hd:a.natDegree<6:=Nat.lt_succ_of_le (natDegree_map_le.trans (f.degree 0))
 have ha (j:ℕ):(a.coeff j).natDegree<=42*q-q*j:=L6 f ht _ j
 have hl:l.natDegree<=q:=ubx.ugF _ _ _ _
 have h:(taylor l a).coeff 4=∑ j∈Finset.range 6,a.coeff j*(l^(j-4)*(j.choose 4:K[X])):=by
  nth_rw 1 [a.as_sum_range' 6 hd]
  simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
 change ((taylor l a).coeff 4).natDegree<=38*q
 rw[h]
 apply natDegree_sum_le_of_forall_le
 intro j hj
 by_cases small:j<4
 .simp[Nat.choose_eq_zero_of_lt small]
 have low:4<=j:=by omega
 have high:j<=5:=by have k:=Finset.mem_range.mp hj;omega
 refine natDegree_mul_le.trans (Nat.add_le_add (ha j) natDegree_mul_le |>.trans ?_)
 rw[natDegree_pow,natDegree_natCast,add_zero]
 interval_cases j<;>norm_num<;>omega
private theorem M9 {Kc Kl:I->K} {q H:ℕ} (f:Model Kc Kl q)
  (height:UT q f.F<=H) (x:K):
  (yN (f.F.coeff 1) x).leadingCoeff.natDegree<=H:=by
 let g:=yN (f.F.coeff 1) x
 let b:=(f.F.coeff 1).coeff g.natDegree
 change g.leadingCoeff.natDegree<=H
 rw[<-coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
  unfold g at ⊢
  simp only[yN,coeff_map,Polynomial.coe_evalRingHom]
  rfl]
 rw[b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply natDegree_mul_le.trans
 have hp:((C x:K[X])^j).natDegree=0:=by rw[<-map_pow,natDegree_C]
 rw[hp,add_zero]
 by_cases n:b.coeff j=0
 .simp[n]
 exact ((ujW q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)
private theorem K8 {p:K[X][X]} {z:K}
  (AMp:p.leadingCoeff.eval z≠0):p.map (evalRingHom z)≠0:=by
 intro hz
 have h:=congrArg (fun a:K[X]=>a.coeff p.natDegree) hz
 rw[coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
 exact AMp h
private theorem L5 (p:I->K[X]) (q:ℕ)
  (h:∀ i,(p i).natDegree<=42*q):
  (Finset.univ.biUnion fun i=>(p i).roots.toFinset).card<=2097152*(42*q):=by
 classical
 calc
  _<=∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _<=∑ _i:I,42*q:=by
   apply Finset.sum_le_sum
   intro i _
   exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private theorem K9 (p:I->K[X]) (q:ℕ)
  (h:∀ i,(p i).natDegree<=q):
  (Finset.univ.biUnion fun i=>(p i).roots.toFinset).card<=2097152*(q):=by
 classical
 calc
  _<=∑ i:I,(p i).roots.toFinset.card:=Finset.card_biUnion_le
  _<=∑ _i:I,q:=by
   apply Finset.sum_le_sum
   intro i _
   exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
  _=_:=by simp[BinaryIRSProfile.card_index,nsmul_eq_mul]
private theorem Lw {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020)
  (z:K) (P:K[X]) (Az:Finset I)
  (pd:P.natDegree<=wY) (pa:A<=Az.card)
  (SP:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (van:ABm (ZG f.F z) P=0)
  (Ajo:(uep (f.F.coeff 1) z).natDegree=4)
  (res:resultant (uep (f.F.coeff 0) z) (uep (f.F.coeff 1) z) 5 4≠0)
  (i:I) (BVu BLa BUM:ℕ) (tot:BVu+BLa=f.k i) (LC:(pivot f i BVu BLa BUM).eval z≠0):
  let D:=(ujV.G4F f lo hi z P Az pd pa SP van Ajo res).val
  ¬AHM (∑ e,YS (D.WZ e)*udF
   (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1):=by
 let D:=(ujV.G4F f lo hi z P Az pd pa SP van Ajo res).val
 have kd:D.k i=f.k i:=rfl
 have Boz:
   Axa (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc) z=
    ∑ e,YS (D.WZ e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val:=by
  unfold localized
  rw[show (∑ e,YS (D.WZ e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)=
    ∑ e:UK wY f.WF 1,YS ((f.fc e).eval z)*
     udF (BinaryIRSProfile.domain i) (Kc i+z^q*Kl i) e.val from rfl]
  unfold Axa
  rw[Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change Axa (YS (f.fc e)*udF (C (BinaryIRSProfile.domain i)) (Tg Kc Kl q i) e.val) z=_
  rw[usr,uwo,
   uya,ubx.udz]
 have ep:=congrArg (fun Q:AHu K=>(AVm Q BVu BLa).coeff BUM) Boz
 have px:
   (pivot f i BVu BLa BUM).eval z=
    (AVm (∑ e,YS (D.WZ e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val)
     BVu BLa).coeff BUM:=by
  simpa only [Axa,AVm,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using ep
 change ¬AHM _ (D.k i+1)
 intro o
 apply LC
 rw[px,o BVu BLa (by rw[kd,<-tot];omega),coeff_zero]
private theorem K3 {F J:Type*} [Field F] [Fintype J] [DecidableEq F]
  (p:J->F[X]) (z:F) (out:z∉Finset.univ.biUnion (fun i=>(p i).roots.toFinset))
  (i:J) (pn:p i≠0):(p i).eval z≠0:=by
 classical
 intro e
 exact out (Finset.mem_biUnion.mpr
  ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr e)⟩)
private theorem L9 {F:Type*} [DecidableEq F] (z:F) (A B C D:Finset F)
  (h:z∉(A∪B)∪(C∪D)):z∉A/\z∉B/\z∉C/\z∉D:=by
 simpa [not_or] using h
theorem M4S {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (AAq:wYZ q f.F<=1902) (ht:UT q f.F<=42*q)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (pd:∀ z∈S,(P z).natDegree<=wY)
  (van:∀ z∈S,ABm (ZG f.F z) (P z)=0)
  (pa:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i):
  ∃ E:Finset K,E.card<=500000000*q/\∀ z∈S\E,Nonempty (yK f z (P z) (Az z)):=by
 classical
 obtain ⟨a,b,j,piv⟩:=IC9 f
 let α (i:I):=pivot f i (a i) (b i) (j i)
 let β (i:I):=if yY f i then leading f i
  else (yN (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
 have βne (i:I):β i≠0:=by
  unfold β
  split_ifs with h
  .exact B4r f i h
  .exact leadingCoeff_ne_zero.mpr h
 have βcap (i:I):(β i).natDegree<=42*q:=by
  unfold β
  split_ifs
  .exact usK f ht i
  .exact M9 f ht _
 let APc:=Finset.univ.biUnion fun i=>(α i).roots.toFinset
 let A1p:=Finset.univ.biUnion fun i=>(β i).roots.toFinset
 have AF5:APc.card<=2097152*(42*q):=L5 α q (fun i=>IC8 f ht i _ _ _)
 have c₁:A1p.card<=2097152*(42*q):=L5 β q βcap
 let BPi:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.BCh f.slope (by rw[f.Uu];decide)
 rw[f.Uu] at rel
 let R:=resultant BPi f₁ 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.Uu ne rel
 have h0:∀ j a,((BPi.coeff j).coeff a).natDegree<=1902:=fun j a=>unG AAq 0 j a
 have h1:∀ j a,((f₁.coeff j).coeff a).natDegree<=1902:=fun j a=>unG AAq 1 j a
 let Do2:=S.filter fun z=>(uep f₁ z).natDegree≠4
 let EJl:=S.filter fun z=>R.map (evalRingHom z)=0
 have c₂:Do2.card<=1902:=by
  simpa only [Do2,show f₁.natDegree=4 from f.Uu] using uxs f₁ ne h1 S
 have AtV:EJl.card<=9*1902:=uqg R Rn
  (uvk BPi f₁ 5 4 1902 h0 h1) S
 let test (j:ℕ) (i:I):=(yN BPi (BinaryIRSProfile.domain i)).coeff j
 let Dns (j:ℕ):=Finset.univ.biUnion fun i=>(test j i).roots.toFinset
 have size (j:ℕ):(Dns j).card<=2097152*(42*q-q*j):=
  K9 (test j) _ (fun i=>L6 f ht _ _)
 let AT3 (i:I):=(taylor (Tg Kc Kl q i) (yN BPi (BinaryIRSProfile.domain i))).coeff 4
 let K5:=Finset.univ.biUnion fun i=>(AT3 i).roots.toFinset
 have cm:K5.card<=2097152*(38*q):=K9 AT3 _ (Lx f ht)
 let main:=(APc∪A1p)∪(Do2∪EJl)
 let E:=main∪((Dns 3∪Dns 5)∪(Dns 4∪K5))
 refine ⟨E,?_,?_⟩
 .have e:=(Finset.card_union_le (APc∪A1p) (Do2∪EJl)).trans
   (Nat.add_le_add (Finset.card_union_le APc A1p) (Finset.card_union_le Do2 EJl))
  change main.card<=_ at e
  have e':E.card<=main.card+((2097152*(42*q-q*3)+2097152*(42*q-q*5))+
    (2097152*(42*q-q*4)+2097152*(38*q))):=by
   exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 3) (size 5)))
     ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 4) cm)))) _)
  omega
 intro z hz
 have mem:=(Finset.mem_sdiff.mp hz).1
 have AOM:z ∉ main∪((Dns 3∪Dns 5)∪(Dns 4∪K5)):=(Finset.mem_sdiff.mp hz).2
 simp only[Finset.mem_union,not_or] at AOM
 have out:=AOM.1
 have no (j:ℕ) (hj:j=3\/j=5):z ∉ Dns j:=by
  rcases hj with rfl|rfl
  .exact AOM.2.1.1
  .exact AOM.2.1.2
 obtain ⟨out₀,out₁,ImJ,ImK⟩:=L9 z APc A1p Do2 EJl out
 have live₀ (i:I):(α i).eval z≠0:=K3 α z out₀ i (piv i).2
 have live₁ (i:I):(β i).eval z≠0:=K3 β z out₁ i (βne i)
 have Ajo:(uep f₁ z).natDegree=4:=by
  by_contra h
  exact ImJ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=>ImK (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep BPi z) (uep f₁ z) 5 4≠0:=by
  have e:=resultant_map_map BPi f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant BPi f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[<-Polynomial.coe_mapRingHom,<-e] at hzR
  simpa only [uep] using hzR
 let SP:∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=
  fun i hi=>(agree z mem i).mp hi
 let d:=ujV.G4F f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) SP (van z mem) Ajo r
 let D:=d.val
 have L7:D.F=ZG f.F z:=by
  rw[f.eq,usp,Mt.F]
  rfl
 have EIw:D.f0=uep BPi z:=by
  rw[Mt.f0,L7]
  simp only[ZG,uep,coeff_map,Polynomial.coe_mapRingHom]
  rfl
 have HeS:D.f1=uep f₁ z:=d.property.2.2.1
 have slope (i:I):D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0↔yY f i:=by
  rw[HeS,<-K2]
  constructor
  .intro z0
   by_contra h
   have l:=live₁ i
   simp only[β,ite_eq_right h] at l
   exact (K8 l) z0
  .intro h
   change yN f₁ (BinaryIRSProfile.domain i)=0 at h
   rw[h,Polynomial.map_zero]
 refine ⟨{
  D:=D,weight:=d.property.1,orders:=d.property.2.1,
  Atw:=fun _=>rfl,AV0:=L7,coord:=fun _=>rfl,message:=d.property.2.2.2.1,ARs:=d.property.2.2.2.2,
  HSx:=fun i=>Lw f lo hi z (P z) (Az z)
   (pd z mem) (pa z mem) SP (van z mem) Ajo r i (a i) (b i) (j i) (piv i).1 (live₀ i),
  CiL:=slope,
  LFT:=by
    intro i reg
    rw[HeS,<-K2]
    apply natDegree_map_of_leadingCoeff_ne_zero
    simpa only [β,ite_eq_right reg,Polynomial.coe_evalRingHom] using live₁ i,
  Dmo:=?_,LEw:=?_,LHd:=?_,
  DO4:=?_,BO1:=?_,BR9:=fun i=>agree z mem i}⟩
 .intro i
  by_cases ex:yY f i
  .left
   rw[EIw,<-K2]
   exact K8 (by simpa only [β,ite_eq_left ex,leading,BPi] using live₁ i)
  .exact Or.inr (fun e=>ex ((slope i).mp e))
 .intro i j hj
  rw[EIw,<-K2,coeff_map,Polynomial.coe_evalRingHom]
  change (test j i).eval z=0↔test j i=0
  exact ⟨fun h=>by
   by_contra hn
   exact K3 (test j) z (no j hj) i hn h,fun h=>by rw[h,eval_zero]⟩
 .intro i
  rw[EIw,<-K2]
  have ey:D.y i=evalRingHom z (Tg Kc Kl q i):=by
   rw[Polynomial.coe_evalRingHom,ubx.udz]
   rfl
  rw[ey,<-Polynomial.map_taylor,coeff_map,Polynomial.coe_evalRingHom]
  change (AT3 i).eval z=0↔AT3 i=0
  exact ⟨fun h=>by
   by_contra hn
   exact K3 AT3 z AOM.2.2.2 i hn h,fun h=>by rw[h,eval_zero]⟩
 .intro i
  rw[EIw,<-K2,coeff_map,Polynomial.coe_evalRingHom]
  change (test 4 i).eval z=0↔test 4 i=0
  exact ⟨fun h=>by
   by_contra hn
   exact K3 (test 4) z AOM.2.2.1 i hn h,fun h=>by rw[h,eval_zero]⟩
 .intro i th
  have t:f.k i=3:=by rw[<-d.property.2.1];exact th
  have be:=uqz f i t
  have ADK:(leading f i).eval z≠0:=by simpa only [β,ite_eq_left be] using live₁ i
  exact (agree z mem i).mpr (ura f i t z ADK (P z) (van z mem))
end
section
open ubl (wY)
open ubi BCHKSSubstitutionVanish ucV
open udo ucT.Weighted
open ubx (A ufs Tg uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
inductive AaN (Kc Kl:I->K) (q:ℕ) (S:Finset K)
  (P:K->K[X]) (Az:K->Finset I) (budget:ℕ):Prop
 | BmN (Q:Nd (Polynomial K)) (degree height:ℕ)
   (nonzero:Q≠0) (deg:Q.natDegree<=degree)
   (AAq:∀ j x,((Q.coeff j).coeff x).natDegree<=height)
   (Bx1:∀ z∈S,triEval Q z (P z)=0)
   (RA:max (height:ℚ) (uhQ q degree height)<=budget)
 | lineOrder (Q:Nd (Polynomial K)) (m degree height weight O1:ℕ)
   (witness:AQc)
   (check:uhe.A1e m degree weight O1 q height budget witness=true)
   (nonzero:Q≠0) (deg:Q.natDegree<=degree)
   (AAq:∀ j x,((Q.coeff j).coeff x).natDegree<=height)
   (BfU:Vi Q wY<=weight)
   (Bx1:∀ z∈S,triEval Q z (P z)=0)
   (AsM:∀ z∈S,(Vi Q wY:ℤ)-
    (∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
    (2*(m:ℤ))*((Az z).card-(A:ℤ))<=(O1:ℤ))
theorem AaN.card_le {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {budget:ℕ}
  (t:AaN Kc Kl q S P Az budget)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):S.card<=budget:=by
 cases t with
 | BmN Q d T qn qd hs van RA=>
  have qp:1<=q:=by omega
  have h:=ubx.un4 Kc Kl q qp Q d T qn qd hs S P Az
   deg van many (fun z hz i hi=>(agree z hz i).mp hi) KG
  exact (Nat.cast_le (α:=ℚ)).mp (h.trans RA)
 | lineOrder Q m d T W g wit chk qn qd hs qw van dg=>
  exact (Nat.cast_le (α:=ℚ)).mp
   (uAQR.M2V Kc Kl m d T W g q budget wit hq chk Q qn qw qd hs
    S P Az deg van many agree KG dg)
def AFe (Kc Kl:I->K) (q:ℕ) (S:Finset K)
  (P:K->K[X]) (Az:K->Finset I) (budget:ℕ):Prop:=
 ∃ (E:Finset K) (n:ℕ) (parts:Fin n->Finset K) (cost:Fin n->ℕ),
  (∀ i,parts i⊆S)/\S⊆E∪Finset.univ.biUnion parts/\
   (∀ i,AaN Kc Kl q (parts i) P Az (cost i))/\E.card+(∑ i,cost i)<=budget
theorem RlD {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {budget:ℕ}
  (KX:AFe Kc Kl q S P Az budget)
  (deg:∀ z∈S,(P z).natDegree<=wY)
  (many:∀ z∈S,A<=(Az z).card)
  (agree:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (KG:∀ z∈S,ufs Kc Kl (Az z)):
  S.card<=budget:=by
 classical
 obtain ⟨E,n,parts,cost,sub,cover,ALi,total⟩:=KX
 have Mh:∀ i,(parts i).card<=cost i:=fun i=>
  (ALi i).card_le hq (fun z hz=>deg z (sub i hz)) (fun z hz=>many z (sub i hz))
   (fun z hz=>agree z (sub i hz)) (fun z hz=>KG z (sub i hz))
 calc
  _<=(E∪Finset.univ.biUnion parts).card:=Finset.card_le_card cover
  _<=E.card+(Finset.univ.biUnion parts).card:=Finset.card_union_le _ _
  _<=E.card+(∑ i,(parts i).card):=Nat.add_le_add_left Finset.card_biUnion_le _
  _<=E.card+(∑ i,cost i):=Nat.add_le_add_left (Finset.sum_le_sum (fun i _=>Mh i)) _
  _<=_:=total
end
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucZ ucK
open ubY ubY.Mt
open ubx (A ufs Tg)
open udD (VJ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
structure ANY {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop where
 lower:5242874<=f.WF
 upper:f.WF<5872020
 A2j:f.WF<=5671550
 AAq:wYZ q f.F<=1902
 height:UT q f.F<=42*q
 charge:uc1.charge f<289413
theorem FDu (D:Mt):
  VJ D.Mg D.k D.Az=(D.Mg:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ):=by
 unfold VJ
 simp only[Mt.a0,Mt.a1,Mt.a2,Mt.a3]
 rfl
private theorem M8 (D:Mt) (few:D.Az.card<=1483004)
  (O1:VJ D.Mg D.k D.Az<82995):
  D.Mg<=5580580+2*D.n3:=by
 have a:=D.u9z
 have b:=D.Foi.2.2.2
 rw[FDu] at O1
 push_cast at O1
 omega
private theorem M5 (D:Mt):0<=VJ D.Mg D.k D.Az:=by
 have a:=D.Jin
 have lo:=D.ARc
 have ww:wY<=D.Mg:=by norm_num[wY] at lo ⊢;omega
 have a':=Int.ofNat_le.mpr a
 push_cast [Nat.cast_sub ww] at a'
 rw[FDu]
 norm_num[wY] at a'
 push_cast
 omega
structure A0F {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):Prop where
 shell:d.D.Az.card<=1483004
 BJ1:0<=VJ d.D.Mg d.D.k d.D.Az
 BbC:VJ d.D.Mg d.D.k d.D.Az<=82994
 EXb:2*(d.D.Mg:ℤ)-6*wY+2<u3U.EXb d.D.k d.D.Az
 Ajd:∀ i,d.D.k i<=3
 Opr:d.D.Mg<=5580580+2*d.D.n3
 TGu:d.D.n3<=96471
 EqN:d.D.Mg<=5671550
theorem MrQ {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (Wv:ANY f) (d:yK f z P Az)
  (low:Az.card<1483005) (O1:VJ f.WF f.k Az<82995)
  (dense:2*(f.WF:ℤ)-6*wY+2<u3U.EXb f.k Az):
  A0F d:=by
 have DgM:d.D.Az.card<=1483004:=by rw[d.ARs];omega
 have gp:VJ d.D.Mg d.D.k d.D.Az<82995:=by rw[d.weight,d.orders,d.ARs];exact O1
 have LP:2*(d.D.Mg:ℤ)-6*wY+2<u3U.EXb d.D.k d.D.Az:=by
  rw[d.weight,d.orders,d.ARs]
  exact dense
 have US (i:I):d.D.k i<=3:=by
  rw[d.orders]
  exact BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have n3:d.D.n3=(uc1.ACC f).card:=by
  unfold Mt.n3 uc1.ACC
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,<-d.orders]
  have Kw:=US i
  omega
 have Lq:d.D.n3<=96471:=by
  have a:=Wv.charge
  unfold uc1.charge at a
  omega
 have hi:=M8 d.D DgM gp
 have Lo:d.D.Mg<=5671550:=d.weight.symm ▸ Wv.A2j
 exact ⟨DgM,M5 d.D,by omega,LP,US,hi,Lq,Lo⟩
theorem MsA (D:Mt)
  (GWL:3*D.Mg-8*wY+1<2*(∑ i:I,CWu (D.k i)))
  (FGi:2*D.Mg-6*wY+2<∑ i∈D.Az,2*D.k i):
  GSJ D\/Nonempty (Ra D):=by
 obtain ⟨p,c,b,ne,WU,rel⟩:=D.SCL (uzq.Ibv D GWL)
 have pn:p≠0:=by
  intro hz
  subst p
  exact uzq.Jsq D FGi
   (ne.resolve_left (not_not.mpr rfl)) (fun d=>WU d (dvd_zero _))
   (fun j=>by simpa using rel j)
 by_cases h:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
 .exact Or.inl ⟨p,c,b,pn,WU,rel,h⟩
 .exact Or.inr ⟨⟨p,c,b,pn,WU,rel,h⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ucZ
open utQ uwO
open BCHKSSubstitutionVanish ucV
open ubx (Tg udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open udD (VJ)
open ucZ ubY
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure LDy {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):Prop where
 BJ1:0<=VJ d.D.Mg d.D.k d.D.Az
 EqN:d.D.Mg<=5671550
 Ajd:∀ i,d.D.k i<=3
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.uD2R
open Polynomial ubl ubY
set_option maxHeartbeats 600000
