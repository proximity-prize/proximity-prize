import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.QuotRows67
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOriginalResultantSum6407
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucF ucK
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
theorem SlH {P:PP R} (r:F) (e T:ℕ) (le:e<=T)
  (support:∀ k j,k+j>T ->(P.coeff k).coeff j=0):
  shift r (baseChange (F:=F) (Bmo e P))=Bmo e (shift r (baseChange (F:=F) P)):=by
 conv_rhs=>rw[<-GTp P T support]
 rw[map_sum,map_sum,JqN]
 rw[Finset.sum_eq_single e]
 .exact (ICV (IBx
   (IBv (u2e e P)) r)).symm
 .intro d _ ne
  rw[ICU (IBx (IBv (u2e d P)) r),
   if_neg (Ne.symm ne)]
 .exact fun hn=>False.elim (hn (Finset.mem_range.mpr (by omega)))
theorem Sk7 {P:PP R} (r:F) (J e T:ℕ) (le:e<=T)
  (support:∀ k j,k+j>T ->(P.coeff k).coeff j=0)
  (Kw:∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree<=J):
  ∀ k,((shift r (baseChange (F:=F) (Bmo e P))).coeff k).natDegree<=J:=by
 rw[SlH r e T le support]
 intro k
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[uto,coeff_eq_zero_of_natDegree_lt ((Kw k).trans_lt hj)]
 simp
end General
section Native
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => Wa (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
theorem Sc0 (q:ℕ) (P:CP) (d:ℕ):UT q (Bmo d P)<=UT q P:=by
 apply (ujW _ _ _).mpr
 intro k j i ne
 rw[uto]
 rw[uto] at ne
 split_ifs at ne ⊢ with h
 .exact (ujW _ _ _).mp le_rfl k j i ne
 .simp at ne
theorem SKw {a:R} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {P:CP} (d J w W s q T:ℕ) (hw:1<=w) (H:Homogeneous d P)
  (ne:P≠0) (inv:ADM P=0) (wt:AAE w P<=W) (sl:P.natDegree<=s) (md:UT q P<=T)
  (Kw:∀ k,((shift (algebraMap R (FractionRing R) a.derivative/
   algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree<=J):
  ∃ Q:CP,Homogeneous (d-(d-J)) Q/\ADM Q=0/\
   Q.natDegree<=s-(d-J)/\AAE w Q<=W-(d-J)*(w-1+a.natDegree)/\
   (d-J)*(w-1+a.natDegree)<=W/\d-J<=s/\
   UT q Q<=T-(d-J)*(q+AND a)/\(d-J)*(q+AND a)<=T/\
   P=BAs a a.derivative^(d-J)*Q:=by
 obtain ⟨Q,hQ,e⟩:=SAR an ab d J H Kw
 have Ln:BAs a a.derivative≠0:=by
  intro z
  have h:=G2x (b:=a.derivative) an
  rw[z,natDegree_zero] at h
  contradiction
 have qn:Q≠0:=fun z=>ne (by rw[e,z,mul_zero])
 have L9:=pow_ne_zero (d-J) Ln
 have wi:AAE w (BAs a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree):=by
  have eq (n:ℕ):AAE w (BAs a a.derivative^n)=n*(w-1+a.natDegree):=by
   induction n with
   | zero=>
    simp only[pow_zero,zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply (ug4 _ _ _).mpr
    intro k j i h
    have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at h
    subst k
    have jz:j=0:=by by_contra nj;simp[coeff_one,nj] at h
    subst j
    have iz:i=0:=by by_contra ni;simp[coeff_one,ni] at h
    simp[iz]
   | succ n ih=>
    rw[pow_succ,CCt w (pow_ne_zero _ Ln) Ln,ih,Mp8 w hw an,Nat.succ_mul]
  exact eq _
 have seedPow (n:ℕ):UT q (BAs a a.derivative^n)=n*(q+AND a):=by
  induction n with
  | zero=>
   simp only[pow_zero,zero_mul]
   apply Nat.eq_zero_of_le_zero
   apply (ujW _ _ _).mpr
   intro k j i hz
   have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at hz
   subst k
   have jz:j=0:=by by_contra nj;simp[coeff_one,nj] at hz
   subst j
   have iz:i=0:=by by_contra ni;simp[coeff_one,ni] at hz
   subst i
   simp
  | succ n ih=>rw[pow_succ,Ep9 q (pow_ne_zero _ Ln) Ln,ih,Mp7 q an,Nat.succ_mul]
 rw[e,Ep9 q L9 qn,seedPow] at md
 rw[e,CCt w L9 qn,wi] at wt
 rw[e,natDegree_mul L9 qn,natDegree_pow,G2x an,mul_one] at sl
 have LI:ADM (BAs a a.derivative^(d-J))=0:=by
  exact F9V _ _ (Mp5 a)
 have qi:ADM Q=0:=by
  rw[e,urS,LI,zero_mul,zero_add] at inv
  exact (mul_eq_zero.mp inv).resolve_left L9
 exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
end Native
end
section
set_option maxHeartbeats 2000000
local notation "CP" K => Wa (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
theorem Sez (w W:ℕ) (hw:1<w) {P:CP K} (wt:AAE w P<=W):
  ∀ k j,k+j>W ->(P.coeff k).coeff j=0:=by
 intro k j gt
 apply Polynomial.ext
 intro i
 rw[coeff_zero]
 by_contra nz
 have deg:=(ug4 _ _ _).mp wt k j i nz
 have h1:=Nat.mul_le_mul_left k (show 1<=w-1 by omega)
 have h2:=Nat.mul_le_mul_left j (show 1<=w by omega)
 omega
theorem SKv {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1<w) {P:CP K} (inv:ADM P=0)
  (wt:AAE w P<=W) (sl:P.natDegree<=s) (md:UT q P<=T)
  (Kw:(BAr (A3Q a) P).natDegree<=J):
  ∃ Q:ℕ->CP K,
   (∀ d≤W,Homogeneous (d-MG J d) (Q d)/\ADM (Q d)=0/\
    (Q d).natDegree<=s-MG J d/\AAE w (Q d)<=W-tax w a.natDegree J d/\
    UT q (Q d)<=T-MG J d*(q+AND a)/\
    (Q d≠0 ->tax w a.natDegree J d<=W/\MG J d<=s/\MG J d*(q+AND a)<=T)/\
    Bmo d P=BAs a a.derivative^(MG J d)*Q d)/\
   (∑ d∈Finset.range (W+1),BAs a a.derivative^(MG J d)*Q d)=P:=by
 have support:=Sez w W hw wt
 have AwS (d:ℕ):∃ Q:CP K,d<=W ->
   Homogeneous (d-MG J d) Q/\ADM Q=0/\
    Q.natDegree<=s-MG J d/\AAE w Q<=W-tax w a.natDegree J d/\
    UT q Q<=T-MG J d*(q+AND a)/\
    (Q≠0 ->tax w a.natDegree J d<=W/\MG J d<=s/\MG J d*(q+AND a)<=T)/\
    Bmo d P=BAs a a.derivative^(MG J d)*Q:=by
  by_cases dh:d<=W
  .by_cases hz:Bmo d P=0
   .refine ⟨0,fun _=>⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
    .intro k j _
     simp
    .simp[ADM]
    .simp
    .simp[AAE]
    .apply (ujW _ _ _).mpr
     intro k j i n
     simp at n
    .simp
    .simp[hz]
   have pi:ADM (Bmo d P)=0:=by
    rw[Scz,inv]
    ext k j
    simp[uto]
   have oI:=(u97 _ _ _).mp Kw
   obtain ⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩:=
    SKw an ab d J w W s q T hw.le
     (u2e d P) hz pi ((Sc2 w P d).trans wt)
     ((Sc1 P d).trans sl) ((Sc0 q P d).trans md)
     (Sk7 (A3Q a) J d W dh support oI)
   exact ⟨Q,fun _=>⟨hQ,qi,qs,qw,qt,fun _=>⟨sw,ss,st⟩,e⟩⟩
  .exact ⟨0,fun h=>(dh h).elim⟩
 choose Q props using AwS
 refine ⟨Q,props,?_⟩
 rw[<-GTp P W support]
 apply Finset.sum_congr rfl
 intro d hd
 exact (props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.2.symm
end
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucg
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open ubY ucb
open utQ uwO
open BCHKSSubstitutionVanish ucV
open udD (VJ)
open ubx (A Tg udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def count (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
def HRn {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop:=
 3*f.WF-8*wY+1<2*(∑ i:I,Mt.CWu (f.k i))
def OZt {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop:=
 7*f.WF+2097152+8<8*(count f.k 2+2*count f.k 3)+23*wY
theorem Cib {AhU:Type*} [DecidableEq AhU] (s:Finset AhU) (k:AhU->ℕ)
  (Kw:∀ i,k i<=3) (p:ℕ->ℕ):
  (∑ i∈s,p (k i))=
   (s.filter fun i=>k i=0).card*p 0+(s.filter fun i=>k i=1).card*p 1+
   (s.filter fun i=>k i=2).card*p 2+(s.filter fun i=>k i=3).card*p 3:=by
 have split (i:AhU):p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
   (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0):=by
  have v:=Kw i
  have vv:k i=0\/k i=1\/k i=2\/k i=3:=by omega
  rcases vv with h|h|h|h<;>simp[h]
 simp only[split,Finset.sum_add_distrib]
 simp[Finset.sum_ite,nsmul_eq_mul]
private theorem K4 {AQ5:Type*} (s:Finset AQ5) (p q:AQ5->Prop)
  [DecidablePred p] [DecidablePred q] (h:∀ i,p i↔q i):
  (s.filter p).card=(s.filter q).card:=by
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,h i]
theorem ueQ {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (US:∀ i,f.k i<=3):
  d.D.n0=count f.k 0/\d.D.n1=count f.k 1/\d.D.n2=count f.k 2/\d.D.n3=count f.k 3:=by
 have fx (i:I):d.D.k i=f.k i:=congrFun d.orders i
 unfold Mt.n0 Mt.n1 Mt.n2 Mt.n3 count
 refine ⟨K4 _ _ _ (fun i=>by rw[fx i]),
  K4 _ _ _ (fun i=>by rw[fx i]),K4 _ _ _ (fun i=>by rw[fx i]),
  K4 _ _ _ (fun i=>by rw[fx i];have h:=US i;omega)⟩
theorem u7M {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (US:∀ i,f.k i<=3):
  d.D.a3=d.D.n3:=by
 have Kw (i:I):d.D.k i<=3:=by rw[d.orders];exact US i
 unfold Mt.a3 Mt.n3
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=>⟨d.BO1 i (by have e:=Kw i;omega),h⟩⟩
theorem JnF {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az) (US:∀ i,f.k i<=3)
  (m:ℕ->ℕ):
  (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3:=by
 have Kw (i:I):d.D.k i<=3:=by rw[d.orders];exact US i
 have z3:=u7M d US
 have eq3:(d.D.Az.filter (fun i=>d.D.k i=3)).card=d.D.a3:=by
  unfold Mt.a3
  exact K4 _ _ _ (fun i=>by have h:=Kw i;omega)
 have e:(∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i):=
  congrArg₂ (fun (S:Finset I) (k:I->ℕ)=>∑ i∈S,m (k i)) d.ARs.symm d.orders.symm
 have eq0:(d.D.Az.filter (fun i=>d.D.k i=0)).card=d.D.a0:=by
  unfold Mt.a0
  exact K4 _ _ _ (fun _=>Iff.rfl)
 have eq1:(d.D.Az.filter (fun i=>d.D.k i=1)).card=d.D.a1:=by
  unfold Mt.a1
  exact K4 _ _ _ (fun _=>Iff.rfl)
 have eq2:(d.D.Az.filter (fun i=>d.D.k i=2)).card=d.D.a2:=by
  unfold Mt.a2
  exact K4 _ _ _ (fun _=>Iff.rfl)
 rw[e,Cib d.D.Az d.D.k Kw m,eq0,eq1,eq2,eq3,z3]
theorem Mwy (k:I->ℕ) (Kw:∀ i,k i<=3):
  (∑ i:I,Mt.CWu (k i))=count k 2*2+count k 3*5:=by
 have h:=Cib (Finset.univ:Finset I) k Kw Mt.CWu
 have e0:Mt.CWu 0=0:=by decide
 have e1:Mt.CWu 1=0:=by decide
 have e2:Mt.CWu 2=2:=by decide
 have e3:Mt.CWu 3=5:=by decide
 simpa only [count,e0,e1,e2,e3,Nat.mul_zero,Nat.zero_add] using h
end ProximityPrize.SubmissionBinaryLower.ucg
namespace ProximityPrize.SubmissionBinaryLower.ujF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open ubY ucb
open utQ uwO
open udD (VJ)
open ubx (A uhQ)
open ucg (count Cib ueQ u7M JnF Mwy HRn OZt)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Geometry {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop where
 oA:HRn f
 mX:∀ {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az),
  (∀ i,d.D.k i<=3) ->ubQ.upf d.D ->ubQ.utS d.D
 Sk:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<531403
 BGz:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<531403
 C6K:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=334947000+1053*count f.k 3
 Ac6:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3
 AAk:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317876000+1210*count f.k 3
 AM3:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317986000+1200*count f.k 3
 Azd:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318919000+1170*count f.k 3
 AP7:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=318269000+1186*count f.k 3
 Rl:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3
 height:(f.WF-5242874)+(count f.k 0+count f.k 1)<524288
 AfW:10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3178092000+12117*count f.k 3
def CLg {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Prop:=
 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3
end ProximityPrize.SubmissionBinaryLower.ujF
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ucZ ucK
open ukA (uep)
open uzp ucD ucb
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def HXb (F:Wa (Polynomial K)) (x:K) (y:K[X]) (k j a:ℕ):
  K[X]:=((AaO (F.coeff k) x y).coeff j).coeff a
theorem Skt (F:Wa (Polynomial K)) (x:K) (y:K[X]) (q H k j a:ℕ)
  (hf:UT q F<=H) (hy:y.natDegree<=q):
  (HXb F x y k j a).natDegree<=H:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n nn
 by_contra nz
 have slice:ufW.At9 0 q 1 H (F.coeff k):=by
  intro a b l hc
  let p:=((F.coeff k).coeff b).coeff a
  have ne:p.coeff l≠0:=hc
  have low:=le_natDegree_of_ne_zero ne
  have hi:=(ujW q H F).mp hf k b a (fun e:p=0=>ne (by rw[e,coeff_zero]))
  change p.natDegree+q*(b+k)<=H at hi
  simp only[zero_mul,zero_add,one_mul]
  rw[Nat.mul_add] at hi
  omega
 have Kw:=ut7.uw4 (F.coeff k) x y q H slice hy a j n nz
 simp only[zero_mul,zero_add,one_mul] at Kw
 omega
end ProximityPrize.SubmissionBinaryLower.uqb
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.Mt ucB
open ucP udk ujA ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
def ufX (k:ℕ):ℤ:=if 2<=k then 3 else if 1<=k then 1 else 0
def uz6 (k:ℕ):ℕ:=if 2<=k then 4 else if 1<=k then 2 else 0
def uhx (k:ℕ):ℤ:=if 2<=k then 5 else if 1<=k then 1 else 0
def uqe (k:ℕ):ℤ:=if 2<=k then 0 else if 1<=k then 11 else 13
def u91 (u a b c:ℤ):Prop:=
 (u=a/\a<b/\a<c)\/(u=b/\b<a/\b<c)\/(u=c/\c<a/\c<b)
structure CGy (k:ℕ) (a H ρ τ ApF θ γ m:ℤ):Prop where
 CcT:0<=a
 Avg: -1<=H
 Fkp:2<=k ->0<=H
 FC5:0<=τ
 CWO:ApF=(if 0<τ then 1 else 0)
 OIw:0<=θ
 Bow:2*θ=a+H-ApF+8*τ
 DY5:γ=a+2*ρ
 OHw:1<=k ->0<=γ
 OKm: -1<=γ
 DPJ:0<=m ->m<=2*γ+2-ufX k
 TFc:min ((m+ufX k+1)/2) (θ-m)<=1+γ
 CWK:5*m+uhx k<=2*θ
 FDA:a-m<0 ->(a-m)%2=0
 LFR:1+H-m<0 ->(1+H-m)%2=0
 IZN:2<=k ->(1+H-m)%2=1 ->2<=H-m
 EpP:∀ u,
  u91 u (a-4*m) (1+H-2*m) (a+3+ApF+4*ρ-8*τ) ->
   ufX k<=u/\((u-m)%2=1 ->(uz6 k:ℤ)<=u-m-1)
 EpU:τ=0 ->ρ<0 ->20*(-ρ)<=7*a+uqe k
theorem CGy.zero_contact_truncate {a H ρ τ ApF θ γ m:ℤ}
  (B:CGy 0 a H ρ τ ApF θ γ m):CGy 0 a H ρ τ ApF θ γ (max 0 m):=by
 by_cases hm:0<=m
 .simpa only [max_eq_right hm] using B
 rw[max_eq_left (by omega:m<=0)]
 have a0:=B.CcT
 have h:=B.Avg
 have g:=B.OKm
 have th:=B.OIw
 have AYb:0<=a+3+ApF+4*ρ-8*τ:=by
  by_contra! neg
  have n:=(B.EpP _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at n
  omega
 refine ⟨a0,h,B.Fkp,B.FC5,B.CWO,th,B.Bow,B.DY5,
  B.OHw,g,?_,?_,?_,?_,?_,?_,?_,B.EpU⟩
 .norm_num[ufX]<;>omega
 .norm_num[ufX]<;>omega
 .norm_num[uhx]<;>omega
 .omega
 .omega
 .omega
 .intro u hu
  unfold u91 at hu
  simp[ufX,uz6] at hu ⊢
  omega
theorem CGy.zero_contact_root_shape_truncate {a H ρ τ ApF θ γ m:ℤ}
  (B:CGy 0 a H ρ τ ApF θ γ m) (positive:0<τ)
  (shape:Fj6 a H ρ τ m 0):Fj6 a H ρ τ (max 0 m) 0:=by
 by_cases hm:0<=m
 .simpa only [max_eq_right hm] using shape
 rw[max_eq_left (by omega:m<=0)]
 have a0:=B.CcT
 have H0:=B.Avg
 have y:=B.CWO
 rw[if_pos positive] at y
 have c:0<=a+4+4*ρ-8*τ:=by
  by_contra! neg
  have t:=(B.EpP _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at t
  omega
 rcases lt_trichotomy (-ρ) (1-2*τ) with lt | eq | gt
 .refine ⟨a,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨a0,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inr ⟨by omega,le_rfl,by omega⟩),Or.inl ⟨c,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inl ⟨by omega,rfl⟩),Or.inl ⟨c,by omega⟩⟩
theorem CGy.third_term_alternative {k:ℕ} {a H ρ τ ApF θ γ m:ℤ}
  (B:CGy k a H ρ τ ApF θ γ m):
  a-4*m<=a+3+ApF+4*ρ-8*τ\/1+H-2*m<=a+3+ApF+4*ρ-8*τ \/
   ufX k<=a+3+ApF+4*ρ-8*τ:=by
 by_contra! KG
 have h:=(B.EpP _ (Or.inr (Or.inr ⟨rfl,KG.1,KG.2.1⟩))).1
 omega
private theorem Mc (k:ℕ) (a H ρ τ ApF θ γ m p:ℤ)
  (an:0<=a) (Hn: -1<=H) (D2Y:2<=k ->0<=H) (τn:0<=τ)
  (yn:ApF=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (OtV:m+ufX k<=2*p)
  (OwT:5*m+uhx k<=2*θ)
  (tri:min (θ-m) p<=1+γ)
  (unique:a+3+ApF+4*ρ-8*τ<a-4*m ->a+3+ApF+4*ρ-8*τ<1+H-2*m ->
   ufX k<=a+3+ApF+4*ρ-8*τ):
  (1<=k ->0<=γ)/\ -1<=γ/\(0<=m ->m<=2*γ+2-ufX k):=by
 have e:ufX k<=uhx k:=by
  simp only[ufX,uhx]
  split_ifs<;>omega
 have nonneg_m (hm:0<=m):m<=2*γ+2-ufX k:=by omega
 have neg_m (hm:m<0):ufX k<=a+3+ApF+4*ρ-8*τ:=by
  have cA:ufX k<=a-4*m:=by
   unfold ufX
   split_ifs<;>omega
  have cB:ufX k<=1+H-2*m:=by
   unfold ufX
   split_ifs with hi pos
   .have:=D2Y hi
    omega
   .omega
   .omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_,?_,nonneg_m⟩
 .intro hk
  by_cases hm:0<=m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
 .by_cases hm:0<=m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
theorem SSJ {D:Mt} {S:Ra D}
  {p q r:K[X]} (B:A0x S p q r) (i:I) (small:D.k i<=4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ AKn:K[X],AKn.derivative=0/\(X-C x)^8∣AKn-C (D.y i)/\
   iV S+KT AKn≠0/\
   CGy (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (KT (D.gj 1)/KT LY))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
    (ord x B.AUp) (-ord x (iV S+KT AKn))/\
   (0<B.d.rootMultiplicity x ->
    Fj6 ((D.gj 2).rootMultiplicity x) (ord x (KT (D.gj 1)/KT LY))
     (ord x B.R) (B.d.rootMultiplicity x) (-ord x (iV S+KT AKn)) (ufX (D.k i))):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=LY
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:K[X]) (hn:P≠0):KT P≠0:=
  fun y=>hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have an:=D.ucc
 have md:=ue4.1
 have lc:=ue4.2.1
 have Gzj:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=>Gzj (by rw[y,derivative_zero])
 have GYv:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x Gzj
  rw[md,rootMultiplicity_C] at u
  change 0<M.rootMultiplicity x at h
  omega
 have Efw:ord x (KT M)=1:=by rw[AKm,GYv,Nat.cast_one]
 let v:=iV S
 obtain ⟨AKn,flat,Bkz,Ve,he,pne,rne⟩:=IBU x (D.y i)
  (KT a) (KT b) (KT c) (KT p) (KT q) (KT r) v (nz _ an) (nz _ qn)
 let V:=v+KT AKn
 change V≠0 at Ve
 let U:=S.R+δ*AKn
 let h:=D.f1.eval AKn
 let P:=p+q*AKn
 let rr:=r+q*AKn^2
 have hf:h=a*AKn^4+b*AKn^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y=>he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg KT y)
 have pn:P≠0:=fun y=>pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg KT y)
 have rn:rr≠0:=fun y=>rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg KT y)
 have dn:δ≠0:=fun y=>S.hp ((uhb _).mp y)
 have Vq:V=KT U/KT δ:=by
  have:=nz _ dn
  unfold V U v iV
  simp only[map_add,map_mul]
  change KT S.R/KT δ+KT AKn=_
  field_simp
 have un:U≠0:=fun y=>Ve (by change V=0;rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=Jpn S i small p q r AKn flat Bkz un p2 q2 r2 pn rn
 let m:= -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (KT b/KT M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let ApF:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.AUp
 have A3S:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[uo4 x bn mn,GYv,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (G3M i small AKn Bkz)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<=h.rootMultiplicity x at hC
 change 2*k-3<=b.rootMultiplicity x at hB
 have D2Y:2<= k -> 0<= H:=by rw[A3S]; clear * - hB; omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear * - hC; split_ifs<;>omega
 have GeX:KT rr=KT q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.BIi]
  dsimp only[v]
  ring
 have BSt:=congrArg (ord x) GeX
 rw[AKm,Tp _ (nz _ qn) (pow_ne_zero 2 Ve),Vj _ Ve,AKm] at BSt
 have IyI:(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[BSt]
  dsimp only[θ,m]
  ring
 have EXE:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m]
  unfold ufX
  clear * - cp hC; split_ifs<;>omega
 have Dm8:5*m+uhx k<=2*θ:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[IyI] at cr
  dsimp only[m] at cr ⊢
  unfold uhx
  clear * - cr hC hB; split_ifs<;>omega
 have GVO:(KT P)^2+KT q*KT rr=(KT M)^2*B.AUp^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.oA+CharTwo.two_eq_zero (R:=E)*(KT q)^2*(KT AKn)^2
 have Il9:KT q*V+KT P=KT M*B.AUp:=by
  rw[GeX] at GVO
  have eq:(KT q*V+KT P)^2=(KT M*B.AUp)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination GVO
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=>z.trans (CharTwo.neg_eq _))
 have tri:=(u44 x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.B40) Il9).1
 rw[Tp _ (nz _ qn) Ve,Tp _ (nz _ mn) B.B40,Efw,AKm,AKm] at tri
 have E1s:min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  exact OB tri
 obtain ⟨gc,gc4,rootForm⟩:=B.FEN
 have FRW:gc≠0:=fun z=>lc (by rw[<-gc4,z,zero_pow (by decide)])
 have GWP:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,Tp _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr FRW)) B.A3X)),
   Vj _ (mul_ne_zero (nz _ (C_ne_zero.mpr FRW)) B.A3X),
   Tp _ (nz _ (C_ne_zero.mpr FRW)) B.A3X,AKm,AKm,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have Eac:ApF=(if 0<τ then 1 else 0):=by
  have cl:=G1d M B.d B.e B.source (LY.coeff 1) lc B.coprime
   B.DD1 B.EpV x
  by_cases hd:B.d.eval x=0
  .have pos:=(rootMultiplicity_pos B.By2).mpr hd
   have v:=((cl.1 hd).2.2 (ujw i))
   have JgX:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have AQK:ApF=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[v,Nat.cast_one]
   rw[AQK,if_pos JgX]
  .have ev:B.source.eval x≠0:=by
    rw[B.DD1,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:ApF=0:=by change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[y₀,if_neg (OB t0)]
 have D3Y:B.source≠0:=by
  intro z
  have d:=B.EpV
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.Csv) d.symm
 let f₁:=ABB (udN D)/(KT B.e)^4
 have DQN:f₁≠0:=div_ne_zero B.FpF (pow_ne_zero 4 (nz _ B.Csv))
 have D1H:=congrArg (ord x) B.FkG
 change ord x (KT q)=ord x (f₁*(KT B.d)^4) at D1H
 rw[Tp _ DQN (pow_ne_zero 4 (nz _ B.By2)),Vj _ (nz _ B.By2),AKm,AKm] at D1H
 have fb:udN D=KT a*(KT b/KT M):=by
  unfold udN a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.GRR
 change ord x (KT (C (LY.coeff 1))*udN D)=ord x (f₁^2*KT B.source) at ff
 rw[fb,Tp _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  Tp _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),Tp _ (pow_ne_zero 2 DQN) (nz _ D3Y),
  Vj _ DQN,AKm,rootMultiplicity_C,AKm,AKm] at ff
 have Fl6:2*θ=aa+H-ApF+8*τ:=by
  norm_num only [Nat.cast_ofNat] at D1H ff
  change θ=ord x f₁+4*τ at D1H
  change 0+(aa+H)=2*ord x f₁+ApF at ff
  clear * - ff D1H; omega
 let BXT:=KT a*V^4
 let A8U:=KT b*V^2
 let CMy:=KT a*(KT M)^3*KT B.source*B.R^4/(KT B.d)^8
 have FIm:BXT≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have FIn:A8U≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have FIo:CMy≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an)
  (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y)) (pow_ne_zero 4 B.A3X)) (pow_ne_zero 8 (nz _ B.By2))
 have sum:KT h=BXT+A8U+CMy:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.FkS]
  unfold BXT A8U CMy
  rw[show V^4=v^4+(KT AKn)^4 from add_pow_char_pow v (KT AKn) 2 2,
   show V^2=v^2+(KT AKn)^2 from add_pow_char v (KT AKn) 2]
  dsimp only[a,b,M,v]
  ring
 have I6E:ord x BXT=aa-4*m:=by
  unfold BXT
  rw[Tp _ (nz _ an) (pow_ne_zero 4 Ve),Vj _ Ve,AKm]
  dsimp only[aa,m]
  ring
 have I6F:ord x A8U=1+H-2*m:=by
  unfold A8U
  rw[Tp _ (nz _ bn) (pow_ne_zero 2 Ve),Vj _ Ve,AKm,A3S]
  dsimp only[m]
  ring
 have Ikk:ord x CMy=aa+3+ApF+4*ρ-8*τ:=by
  unfold CMy
  rw[AOi _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
   (nz _ D3Y)) (pow_ne_zero 4 B.A3X)) (pow_ne_zero 8 (nz _ B.By2)),
   Tp _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y))
    (pow_ne_zero 4 B.A3X),Tp _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ D3Y),
   Tp _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),Vj _ (nz _ mn),Vj _ B.A3X,Vj _ (nz _ B.By2),
   Efw,AKm,AKm,AKm]
  dsimp only[aa,ApF,ρ,τ]
  ring
 have low (u:ℤ) (low:u91 u (aa-4*m) (1+H-2*m) (aa+3+ApF+4*ρ-8*τ)):
   ord x (KT h)=u:=by
  rw[<-I6E,<-I6F,<-Ikk] at low
  rcases low with ⟨rfl,AdM,Af5⟩|⟨rfl,AdM,Af5⟩|⟨rfl,AdM,Af5⟩
  .rw[sum,u2Z x FIm FIn FIo AdM Af5]
  .rw[sum,add_comm BXT A8U,u2Z x FIn FIm FIo AdM Af5]
  .rw[sum,show BXT+A8U+CMy=CMy+BXT+A8U by ring,u2Z x FIo FIm FIn AdM Af5]
 have deriv (P:K[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (KT P*V))%2=1):(n:ℤ)<=ord x (KT P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:KT P*V=KT (P*U)/KT δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z=>(der.1 z).elim) (fun le=>by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=u0q S i small AKn flat Bkz
 have unique (u:ℤ) (least:u91 u (aa-4*m) (1+H-2*m) (aa+3+ApF+4*ρ-8*τ)):
   ufX k<=u/\((u-m)%2=1 ->(uz6 k:ℤ)<=u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[AKm] at mu; clear * - mu c0; omega,?_⟩
  intro odd
  have prod:=Tp x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (KT h*V)=u-m:=by
   rw[prod]
   dsimp only[m]
   ring
  have nle:uz6 k<=2*k:=by unfold uz6;split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod'];exact odd)
  rw[prod'] at cb
  exact cb
 have GWC:ord x (KT a*V)=aa-m:=by
  rw[Tp x (nz _ an) Ve,AKm]
  dsimp only[aa,m]
  ring
 have EXY:ord x (KT b*V)=1+H-m:=by
  rw[Tp x (nz _ bn) Ve,AKm,A3S]
  dsimp only[m]
  ring
 have ap:aa-m<0 ->(aa-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(aa-m)%2=1:=OB contra
  have h:=deriv a an (2*k-4) da (by rw[GWC];exact odd)
  rw[GWC] at h
  clear * - h lt; omega
 have bp:1+H-m<0 ->(1+H-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(1+H-m)%2=1:=OB contra
  have h:=deriv b bn (2*k-2) db (by rw[EXY];exact odd)
  rw[EXY] at h
  clear * - h lt; omega
 have bh:2<=k ->(1+H-m)%2=1 ->2<=H-m:=by
  intro hi odd
  have h:=deriv b bn (2*k-2) db (by rw[EXY];exact odd)
  rw[EXY] at h
  clear * - h hi; omega
 have Dbd:0<=aa:=Int.natCast_nonneg _
 have Ea2:0<=τ:=Int.natCast_nonneg _
 have Izd:0<=θ:=Int.natCast_nonneg _
 have hlo: -1<=H:=by rw[A3S];omega
 have AoU:=Mc k aa H ρ τ ApF θ γ m (P.rootMultiplicity x)
  Dbd hlo D2Y Ea2 Eac GWP EXE Dm8 E1s
  (fun ACX AM1=>(unique _ (Or.inr (Or.inr ⟨rfl,ACX,AM1⟩))).1)
 have Imt:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=by clear * - E1s EXE; omega
 have source:KT B.source=KT M*(KT B.e)^8+(KT B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg KT B.DD1
 have full:KT h=KT a*V^4+KT b*V^2+
   KT a*(KT M)^3*(KT M*(KT B.e)^8+(KT B.d)^8)*B.R^4/(KT B.d)^8:=by
  simpa only [BXT,A8U,CMy,source] using sum
 have co:ufX k<=ord x (KT h):=by rw[AKm];exact c0
 have offRoot (HaY:τ=0) (Qw:ρ<0):20*(-ρ)<=7*aa+uqe k:=by
  have yo:ApF=0:=by simp[Eac,HaY]
  have wr:5*(-ord x V)+uhx k<=ord x (KT a)+ord x (KT b)-1:=by
   rw[AKm,AKm]
   change 5*m+uhx k<=aa+(b.rootMultiplicity x:ℤ)-1
   clear * - A3S yo Dm8 Fl6 HaY; omega
  have both:=JiW x (KT a) (KT b) (KT h) V
   (KT M) (KT B.d) (KT B.e) B.R (ufX k) (uhx k)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.By2) B.A3X Efw co full wr
  rw[AKm,AKm] at both
  change 4*(-ρ)+ufX k-3<=aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*uhx k at both
  rw[<-A3S] at both
  unfold ufX uhx at both
  unfold uqe
  split_ifs at both ⊢ with high one
  .have:=D2Y high
   clear * - this Dbd Qw both; omega
  .clear * - hlo Dbd Qw both; omega
  .clear * - hlo Dbd Qw both; omega
 have rootShape (positive:0<B.d.rootMultiplicity x):Fj6 aa H ρ τ m (ufX k):=by
  have root:=(rootMultiplicity_pos B.By2).mp positive
  have cl:=G1d M B.d B.e B.source (LY.coeff 1) lc B.coprime
   B.DD1 B.EpV x
  have Itm:ord x (KT B.e)=0:=by
   rw[AKm,rootMultiplicity_eq_zero (cl.1 root).1,Nat.cast_zero]
  have MT:0<ord x (KT B.d):=by rw[AKm];exact_mod_cast positive
  have e:=RjN x (KT a) (KT b) (KT h) V (KT M)
   (KT B.d) (KT B.e) B.R (ufX k) (nz _ an) (nz _ bn) Ve (nz _ mn)
   (nz _ B.By2) (nz _ B.Csv) B.A3X Efw Itm MT co full
  rw[AKm,AKm,AKm,<-A3S] at e
  exact e
 exact ⟨AKn,flat,Bkz,Ve,⟨Dbd,hlo,D2Y,Ea2,
  Eac,Izd,Fl6,GWP,AoU.1,AoU.2.1,AoU.2.2,Imt,Dm8,ap,bp,bh,unique,offRoot⟩,rootShape⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem M5 (x:F) (A B C u:E)
  (an:A≠0) (bn:B≠0) (cn:C≠0) (form:u=A+B+C) (low:ord x C<ord x u):
  ord x B<=ord x C\/ord x A=ord x C:=by
 by_cases h:ord x B<=ord x C
 .exact Or.inl h
 right
 by_contra! ne
 rcases lt_or_gt_of_ne ne with ACX|ACX
 .have e:=u2Z x an bn cn (by omega) ACX
  rw[<-form] at e
  omega
 .have e:=u2Z x cn an bn ACX (by omega)
  rw[show C+A+B=A+B+C by ring,<-form] at e
  omega
theorem Sf4 (x:F) (a b c v M R lam:E) (γ θ:ℤ)
  (an:a≠0) (bn:b≠0) (mn:M≠0) (rn:R≠0) (ln:lam≠0)
  (mu:ord x M=0) (lu:ord x lam=0) (md:Ou M=lam)
  (Lg:0<=ord x a) (MM:0<=ord x b) (Mx:0<=ord x c) (gn:0<=γ)
  (K8:γ=ord x a+2*ord x R) (L6:2*θ=ord x a+ord x b)
  (LC:v≠0 ->5*(-ord x v)<=2*θ)
  (form:c=a*v^4+b*v^2+a*M^3*R^4):3*ord x a<=10*γ:=by
 let P:=a*M^3*R^4
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have po:ord x P=2*γ-ord x a:=by
  unfold P
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   Tp _ an (pow_ne_zero 3 mn),Vj _ mn,Vj _ rn,mu]
  omega
 by_cases aSmall:ord x a<=2*γ
 .omega
 have low:ord x P<ord x c:=by rw[po];omega
 have vn:v≠0:=by
  intro z
  have e:c=P:=by rw[form,z];simp[P]
  rw[e] at low
  omega
 let A:=a*v^4
 let B:=b*v^2
 have LL:ord x A=ord x a+4*ord x v:=by
  unfold A
  rw[Tp _ an (pow_ne_zero 4 vn),Vj _ vn]
  ring
 have L7:ord x B=ord x b+2*ord x v:=by
  unfold B
  rw[Tp _ bn (pow_ne_zero 2 vn),Vj _ vn]
  ring
 have N1:=LC vn
 rcases M5 x A B P c (mul_ne_zero an (pow_ne_zero 4 vn))
  (mul_ne_zero bn (pow_ne_zero 2 vn)) pn form low with h|h
 .rw[L7,po] at h
  omega
 rw[LL,po] at h
 by_cases mSmall: -ord x v<=γ
 .omega
 have vr:ord x R=ord x v:=by omega
 let Xi:=(v/R)^4+M^3
 obtain ⟨zn,zo⟩:=Mx4 x (v/R) M lam mn ln mu lu md
 change Xi≠0 at zn
 change ord x Xi<=1 at zo
 have expr:c=a*R^4*Xi+B:=by
  rw[form]
  unfold Xi B
  field_simp
  ring
 have aa:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,Tp _ an (pow_ne_zero 4 rn),Vj _ rn]
  ring
 have lt:ord x (a*R^4*Xi)<ord x B:=by rw[aa,L7];omega
 have ee:=(uiJ x (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) lt).2
 rw[<-expr,aa] at ee
 omega
def usR (k:ℕ):ℤ:=if 2<=k then 0 else if 1<=k then 9 else 13
private theorem Mr (k:ℕ) (a H ρ γ θ m:ℤ)
  (an:0<=a) (Hn: -1<=H) (Hhi:2<=k->0<=H) (Lq: -1<=γ) (L8:1<=k->0<=γ)
  (K8:γ=a+2*ρ) (L6:2*θ=a+H)
  (wr:5*m+uhx k<=2*θ) (unit:H= -1 ->0<=m ->m%2=0)
  (AYb:3+2*γ-a<ufX k ->1+H-2*m<=3+2*γ-a):
  3*a<=10*γ+usR k:=by
 by_cases hi:2<=k
 .have h0:=Hhi hi
  have g0:=L8 (by omega)
  simp only[ufX,uhx,usR,if_pos hi] at wr AYb ⊢
  by_cases hc:a<=2*γ
  .omega
  have mid:=AYb (by omega)
  by_cases hm:0<=m<;>omega
 by_cases lo:1<=k
 .have g0:=L8 lo
  simp only[ufX,uhx,usR,if_neg hi,if_pos lo] at wr AYb ⊢
  by_cases hc:a<=2*γ+2
  .omega
  have mid:=AYb (by omega)
  have m0:0<=m:=by omega
  by_cases hu:H= -1
  .have hp:=unit hu m0
   omega
  .omega
 simp only[ufX,uhx,usR,if_neg hi,if_neg lo] at wr AYb ⊢
 by_cases hc:a<=2*γ+3
 .omega
 have mid:=AYb (by omega)
 omega
theorem Sf5 (x:F) (k:ℕ) (a b c V M R:E) (γ θ:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (mn:M≠0) (rn:R≠0)
  (mu:ord x M=1) (Lg:0<=ord x a) (MM:0<=ord x b)
  (MP:2<=k->1<=ord x b) (Lq: -1<=γ) (L8:1<=k->0<=γ)
  (K8:γ=ord x a+2*ord x R) (L6:2*θ=ord x a+ord x b-1)
  (AV0:ufX k<=ord x c)
  (wr:5*(-ord x V)+uhx k<=2*θ)
  (unit:ord x b=0 ->0<=-ord x V ->(-ord x V)%2=0)
  (form:c=a*V^4+b*V^2+a*M^3*R^4):3*ord x a<=10*γ+usR k:=by
 let A:=a*V^4
 let B:=b*V^2
 let C:=a*M^3*R^4
 have LL:ord x A=ord x a+4*ord x V:=by
  unfold A
  rw[Tp _ an (pow_ne_zero 4 vn),Vj _ vn]
  ring
 have L7:ord x B=ord x b+2*ord x V:=by
  unfold B
  rw[Tp _ bn (pow_ne_zero 2 vn),Vj _ vn]
  ring
 have LP:ord x C=3+2*γ-ord x a:=by
  unfold C
  rw[Tp _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   Tp _ an (pow_ne_zero 3 mn),Vj _ mn,Vj _ rn,mu]
  omega
 have AYb (h:3+2*γ-ord x a<ufX k):
   1+(ord x b-1)-2*(-ord x V)<=3+2*γ-ord x a:=by
  have low:ord x C<ord x c:=by rw[LP];omega
  rcases M5 x A B C c (mul_ne_zero an (pow_ne_zero 4 vn))
   (mul_ne_zero bn (pow_ne_zero 2 vn))
   (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)) form low with e|e
  .rw[L7,LP] at e
   omega
  .rw[LL,LP] at e
   omega
 exact Mr k (ord x a) (ord x b-1) (ord x R) γ θ (-ord x V)
  Lg (by omega) (fun h=>by have:=MP h;omega) Lq L8 K8 (by omega)
  wr (fun h=>unit (by omega)) AYb
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.Mt
open ucB ucP udk ujA ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "J" => (algebraMap L[X] Lx)
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X
private theorem LR:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem Mo (i:I):LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:LY.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero LY (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos LR).mpr (ujw i)
 omega
private theorem K2 (f:K[X]) (hn:f≠0):KT f≠0:=fun z=>
 hn ((IsFractionRing.injective K[X] E) (by simpa using z))
private theorem L5 {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (i:I) (small:D.k i<=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let x:=BinaryIRSProfile.domain i
  3*((D.gj 2).rootMultiplicity x:ℤ)<=
   10*ord x data.AUp+usR (D.k i)-(if D.k i=3 then 27 else 0):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let v:=iV S
 let γ:=ord x data.AUp
 let ρ:=ord x data.R
 let α:=(a.rootMultiplicity x:ℤ)
 have an:a≠0:=D.ucc
 have mn:=K2 _ LR
 have Ls:=K2 _ (C_ne_zero.mpr ue4.2.1)
 have M1:ord x (KT LY)=1:=by rw[AKm,Mo i,Nat.cast_one]
 obtain ⟨g,g4,D27⟩:=data.Fle
 have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have APy:=K2 _ (C_ne_zero.mpr gn)
 have gamma:γ=α+2*ρ:=by
  unfold γ
  rw[D27,Tp _ (K2 _ an) (pow_ne_zero 2 (mul_ne_zero APy data.A3X)),
   Vj _ (mul_ne_zero APy data.A3X),Tp _ APy data.A3X,AKm,AKm,
   rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 have res:=congrArg (ord x) data.Iax
 rw[Tp _ (mul_ne_zero (K2 _ D.CLi) (K2 _ an)) Ls,
  Tp _ (K2 _ D.CLi) (K2 _ an),Tp _
  (pow_ne_zero 11 mn) (pow_ne_zero 10 data.B40),Vj _ mn,Vj _ data.B40,M1,
  AKm,AKm,AKm,rootMultiplicity_C] at res
 norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one] at res
 change (D.APd.rootMultiplicity x:ℤ)+α=11+10*γ at res
 have K7:=(le_rootMultiplicity_iff D.CLi).mpr (D.Jqo i)
 change u05 (D.k i)<=D.APd.rootMultiplicity x at K7
 have M8: -1<=γ:=by unfold α at res;omega
 have gammaHigh (hi:1<=D.k i):0<=γ:=by
  unfold u05 at K7
  split_ifs at K7<;>(dsimp only[α] at res gamma;omega)
 by_cases three:D.k i=3
 .have a1:=(u2c i three ADn).2.2.2
  change a.rootMultiplicity x=1 at a1
  have a':α=1:=by unfold α;rw[a1,Nat.cast_one]
  rw[three] at K7
  change 29<=D.APd.rootMultiplicity x at K7
  change 3*α<=10*γ+usR (D.k i)-(if D.k i=3 then 27 else 0)
  rw[three]
  norm_num[usR]
  omega
 suffices h:3*α<=10*γ+usR (D.k i) by
  simpa only [if_neg three,sub_zero] using h
 obtain ⟨AKn,flat,Bkz,Vn,Cn,Pn,Rn⟩:=IBU x (D.y i)
  (KT a) (KT b) (KT c) (KT p) (KT q) (KT r) v
  (K2 _ an) (K2 _ qn)
 let V:=v+KT AKn
 change V≠0 at Vn
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*AKn
 let h:=D.f1.eval AKn
 let P:=p+q*AKn
 let R:=r+q*AKn^2
 have dh:h=a*AKn^4+b*AKn^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun z=>Cn (by simpa only [dh,map_add,map_mul,map_pow,map_zero] using congrArg KT z)
 have pn:P≠0:=fun z=>Pn (by simpa only [P,map_add,map_mul,map_zero] using congrArg KT z)
 have rn:R≠0:=fun z=>Rn (by simpa only [R,map_add,map_mul,map_pow,map_zero] using congrArg KT z)
 have δn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have Vq:V=KT U/KT δ:=by
  have:=K2 _ δn
  unfold V U v iV
  simp only[map_add,map_mul]
  change KT S.R/KT δ+KT AKn=_
  field_simp
 have un:U≠0:=fun z=>Vn (by rw[Vq,z,map_zero,zero_div])
 have sm:D.k i<=4:=by omega
 obtain ⟨_,cr⟩:=Jpn S i sm p q r AKn flat Bkz un p2 q2 r2 pn rn
 have Hgn:KT R=KT q*V^2:=by
  simp only[R,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[data.BIi]
  dsimp only[v]
  ring
 have Lw:=congrArg (ord x) Hgn
 rw[AKm,Tp _ (K2 _ qn) (pow_ne_zero 2 Vn),Vj _ Vn,AKm] at Lw
 have hC:=(le_rootMultiplicity_iff hn).mpr (G3M i sm AKn Bkz)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*D.k i-1<=h.rootMultiplicity x at hC
 change 2*D.k i-3<=b.rootMultiplicity x at hB
 have wr:5*(-ord x V)+uhx (D.k i)<=2*(q.rootMultiplicity x:ℤ):=by
  change min ((b.rootMultiplicity x:ℤ)+2*(D.k i:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(D.k i:ℤ)-2))<=2*(R.rootMultiplicity x:ℤ)+ord x V at cr
  rw[Lw] at cr
  unfold uhx
  split_ifs<;>omega
 have c0:ufX (D.k i)<=ord x (KT h):=by
  rw[AKm]
  unfold ufX
  split_ifs<;>omega
 have qF:=data.Hag
 unfold udN at qF
 rw[map_mul] at qF
 have qO:=congrArg (ord x) qF
 have FVx:ord x (KT (C (LY.coeff 1)))=0:=by
  rw[AKm,rootMultiplicity_C,Nat.cast_zero]
 rw[Vj _ (K2 _ qn),Tp _ Ls
  (div_ne_zero (mul_ne_zero (K2 _ an) (K2 _ bn)) mn),
  AOi _ (mul_ne_zero (K2 _ an) (K2 _ bn)) mn,
  Tp _ (K2 _ an) (K2 _ bn),M1,AKm,FVx] at qO
 norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add] at qO
 have qo:2*(q.rootMultiplicity x:ℤ)=ord x (KT a)+ord x (KT b)-1:=by
  exact qO
 have unit (b0:ord x (KT b)=0) (m0:0<=-ord x V):(-ord x V)%2=0:=by
  by_contra! neq
  have odd:(ord x V)%2=1:=by omega
  have vo:ord x (KT b*V)=ord x V:=by
   rw[Tp _ (K2 _ bn) Vn,b0,zero_add]
  have e:=uq2 x (mul_ne_zero (K2 _ bn) Vn) (by rw[vo];exact odd)
  have vF:KT b*V=KT (b*U)/KT δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[vo,vF] at e
  have dvd:=(u0q S i sm AKn flat Bkz).2.1
  have d0:(X-C x)^0*δ∣(b*U).derivative:=
   (mul_dvd_mul_right (pow_dvd_pow _ (Nat.zero_le _)) δ).trans dvd
  have reg:=u8Q x (b*U) δ δn (uif _) 0 d0
  have low:1<=ord x V:=reg.elim (fun z=>(e.1 z).elim) (fun h=>by rw[e.2] at h;omega)
  omega
 have form:KT h=KT a*V^4+KT b*V^2+KT a*(KT LY)^3*data.R^4:=by
  rw[dh,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.Uu]
  rw[show V^4=v^4+(KT AKn)^4 from add_pow_char_pow v (KT AKn) 2 2,
   show V^2=v^2+(KT AKn)^2 from add_pow_char v (KT AKn) 2]
  dsimp only[a,b,v]
  ring
 have e:=Sf5 x (D.k i) (KT a) (KT b) (KT h) V (KT LY)
  data.R γ (q.rootMultiplicity x) (K2 _ an) (K2 _ bn) Vn mn data.A3X M1
  (by rw[AKm];omega) (by rw[AKm];omega)
  (fun hi=>by rw[AKm];omega) M8 gammaHigh (by rw[AKm];exact gamma)
  qo c0 wr unit form
 rw[AKm] at e
 exact e
private theorem Mp (D:Mt) (small:∀ i,D.k i<=3):
  (∑ i:I,(usR (D.k i)-(if D.k i=3 then 27 else 0)))=
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 have spec (i:I):usR (D.k i)-(if D.k i=3 then 27 else 0)=
   (if D.k i=0 then (13:ℤ) else 0)+(if D.k i=1 then 9 else 0)-(if 3<=D.k i then 27 else 0):=by
  unfold usR
  have s:=small i
  split_ifs<;>omega
 simp only[spec,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
  add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
 unfold n0 n1 n3
 ring
private theorem Kj {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (AOM:∀ i:I,jK (BinaryIRSProfile.domain i)≠x):
  3*(((D.gj 2).map jK).rootMultiplicity x:ℤ)<=10*ord x (extend jK data.AUp):=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let XP:=(D.gj 0).map jK
 let Q:=q.map jK
 let AIv:=r.map jK
 let M:=LY.map jK
 let v:=extend jK (iV S)
 let R:=extend jK data.R
 let γ:=ord x (extend jK data.AUp)
 let lam:=J (C (jK (LY.coeff 1)))
 have un (f:L[X]) (hn:f≠0):J f≠0:=fun z=>hn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have mn (f:K[X]) (hn:f≠0):f.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:J A≠0:=un _ (mn _ D.ucc)
 have bn':J B≠0:=un _ (mn _ bn)
 have qn':J Q≠0:=un _ (mn _ qn)
 have Mn:J M≠0:=un _ (mn _ LR)
 have Rn:R≠0:=(_root_.map_ne_zero (extend jK)).mpr data.A3X
 have unit:=u0m x AOM
 have mo:M.rootMultiplicity x=0:=rootMultiplicity_eq_zero unit
 have mu:ord x (J M)=0:=by rw[AKm,mo,Nat.cast_zero]
 have ln:lam≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr ue4.2.1))
 have lu:ord x lam=0:=by unfold lam;rw[AKm,rootMultiplicity_C,Nat.cast_zero]
 have md:Ou (J M)=lam:=by
  unfold M lam
  rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
 have re:=data.resultant_orders x
 change (((D.APd.map jK).rootMultiplicity x):ℤ)+A.rootMultiplicity x=11*(M.rootMultiplicity x:ℤ)+10*γ at re
 rw[mo] at re
 have g0:0<=γ:=by omega
 obtain ⟨g,g4,kform⟩:=data.Fle
 have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have gne:J (C (jK g))≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gn))
 have MZ:extend jK data.AUp=J A*(J (C (jK g))*R)^2:=by
  simpa only [A,R,map_mul,map_pow,BJl,Polynomial.map_C] using congrArg (extend jK) kform
 have K8:γ=ord x (J A)+2*ord x R:=by
  unfold γ
  have v0:ord x (J (C (jK g)))=0:=by rw[AKm,rootMultiplicity_C,Nat.cast_zero]
  rw[MZ,Tp _ an (pow_ne_zero 2 (mul_ne_zero gne Rn)),Vj _ (mul_ne_zero gne Rn),
   Tp _ gne Rn,v0,zero_add,Nat.cast_ofNat]
 have EaY:(J Q)^2=lam*(J A*J B/J M):=by
  simpa only [udN,A,B,M,Q,lam,map_mul,map_pow,map_div₀,BJl,
   Polynomial.map_C,Polynomial.map_mul] using congrArg (extend jK) data.Hag
 have ee:=congrArg (ord x) EaY
 rw[Vj _ qn',Tp _ ln (div_ne_zero (mul_ne_zero an bn') Mn),
  AOi _ (mul_ne_zero an bn') Mn,Tp _ an bn',mu,lu,zero_add,sub_zero] at ee
 have L6:2*(Q.rootMultiplicity x:ℤ)=ord x (J A)+ord x (J B):=by
  simpa only [AKm,Nat.cast_ofNat] using ee
 have BIi:J AIv=J Q*v^2:=by
  simpa only [AIv,Q,v,map_mul,map_pow,BJl] using congrArg (extend jK) data.BIi
 have rr:=uy7 S 1 0
 rw[<-r2,map_pow] at rr
 have rr':(J AIv)^2*v=J (((D.gj 1)*((D.Pj 0).comp (X^2))+(D.gj 0)*((D.Pj 1).comp (X^2))).map jK):=by
  simpa only [AIv,v,map_mul,map_pow,BJl] using congrArg (extend jK) rr
 have EZd:J XP=J A*v^4+J B*v^2+J A*(J M)^3*R^4:=by
  simpa only [A,B,XP,v,M,R,map_add,map_mul,map_pow,BJl] using congrArg (extend jK) data.Uu
 have LC (vn:v≠0):5*(-ord x v)<=2*(Q.rootMultiplicity x:ℤ):=by
  have Lo:J AIv≠0:=BIi ▸ mul_ne_zero qn' (pow_ne_zero 2 vn)
  have er:=congrArg (ord x) rr'
  rw[Tp _ (pow_ne_zero 2 Lo) vn,Vj _ Lo,BIi,
   Tp _ qn' (pow_ne_zero 2 vn),Vj _ vn,AKm,AKm] at er
  omega
 have e:=Sf4 x (J A) (J B) (J XP) v (J M) R lam γ
  (Q.rootMultiplicity x) an bn' Mn Rn ln mu lu md
  (by rw[AKm];omega) (by rw[AKm];omega) (by rw[AKm];omega)
  g0 K8 L6 LC EZd
 rw[AKm] at e
 exact e
theorem CcS.finite_degree_bound {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)<=10*Mb data.AUp+
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let AS7:=extend jK data.AUp
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel AS7).num.roots.toFinset∪(ratModel AS7).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)-10*ord x AS7
 have original (i:I):cost (uh4 i)<=
   usR (D.k i)-(if D.k i=3 then 27 else 0):=by
  have e:=L5 data bn qn p2 q2 r2 i (small i) (ADn i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-10*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.AUp)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,Ccf jK _ _ data.B40]
  dsimp only at e
  omega
 have K6:(∑ x∈dom,cost x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map,<-Mp D small]
  exact Finset.sum_le_sum (fun i _=>original i)
 have K5:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=Kj data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x AS7 at ec
  dsimp only[cost]
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have CHa:(∑ x∈all,cost x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have K9:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have K3:=ujp AS7 all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x AS7)=Mb AS7 at K3
 have km:Mb AS7=Mb data.AUp:=uec jK _ data.B40
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[cost,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,K9,am,K3,km] at CHa
 omega
theorem CcS.uCDU {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)<=11*Mb data.AUp+
   6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let AS7:=extend jK data.AUp
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel AS7).num.roots.toFinset∪(ratModel AS7).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)-11*ord x AS7
 have original (i:I):cost (uh4 i)<=
   (if D.k i=0 then (14:ℤ) else 0)+(if D.k i=1 then 6 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=L5 data bn qn p2 q2 r2 i (small i) (ADn i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.AUp)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,Ccf jK _ _ data.B40]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,D27⟩:=data.Fle
  have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have APy:=K2 _ (C_ne_zero.mpr gn)
  have gamma:ord x data.AUp=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[D27,Tp _ (K2 _ D.ucc) (pow_ne_zero 2 (mul_ne_zero APy data.A3X)),
    Vj _ (mul_ne_zero APy data.A3X),Tp _ APy data.A3X,AKm,AKm,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  have si:=small i
  by_cases many:3<=ord (BinaryIRSProfile.domain i) data.AUp
  .split_ifs at e ⊢<;>omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.AUp:=by split_ifs at e<;>omega
  have hi:ord (BinaryIRSProfile.domain i) data.AUp<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.AUp<;>split_ifs at e ⊢<;>omega
 have K6:(∑ x∈dom,cost x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>original i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  exact le_of_eq (by ring)
 have K5:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=Kj data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x AS7 at ec
  dsimp only[cost]
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have CHa:(∑ x∈all,cost x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have K9:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have K3:=ujp AS7 all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x AS7)=Mb AS7 at K3
 have km:Mb AS7=Mb data.AUp:=uec jK _ data.B40
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[cost,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,K9,am,K3,km] at CHa
 omega
theorem CcS.uCDT {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)+2*((uby.Px (D.gj 2)).natDegree:ℤ)<=11*Mb data.AUp+
   8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let AS7:=extend jK data.AUp
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel AS7).num.roots.toFinset∪(ratModel AS7).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let odd (x:L):=(A.rootMultiplicity x:ℤ)%2
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)+2*odd x-11*ord x AS7
 have original (i:I):cost (uh4 i)<=
   (if D.k i=0 then (16:ℤ) else 0)+(if D.k i=1 then 8 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=L5 data bn qn p2 q2 r2 i (small i) (ADn i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+
   2*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)%2)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.AUp)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,Ccf jK _ _ data.B40]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,D27⟩:=data.Fle
  have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have APy:=K2 _ (C_ne_zero.mpr gn)
  have gamma:ord x data.AUp=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[D27,Tp _ (K2 _ D.ucc) (pow_ne_zero 2 (mul_ne_zero APy data.A3X)),
    Vj _ (mul_ne_zero APy data.A3X),Tp _ APy data.A3X,AKm,AKm,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  have si:=small i
  by_cases many:3<=ord (BinaryIRSProfile.domain i) data.AUp
  .split_ifs at e ⊢<;>omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.AUp:=by split_ifs at e<;>omega
  have hi:ord (BinaryIRSProfile.domain i) data.AUp<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.AUp<;>split_ifs at e ⊢<;>omega
 have K6:(∑ x∈dom,cost x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>original i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  exact le_of_eq (by ring)
 have K5:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=Kj data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x AS7 at ec
  dsimp only[cost,odd]
  by_cases norm:2<=ord x AS7
  .omega
  by_cases one:ord x AS7=1
  .omega
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have CHa:(∑ x∈all,cost x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have K9:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have K3:=ujp AS7 all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x AS7)=Mb AS7 at K3
 have km:Mb AS7=Mb data.AUp:=uec jK _ data.B40
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have Ar7:(∑ x∈all,odd x)=
   ((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,A]
  omega
 simp only[cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,K9,am,K3,km,Ar7] at CHa
 omega
theorem CcS.uDIL {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ((ujU D).card:ℤ)-(D.n0:ℤ)<=Mb data.AUp:=by
 let AS7:=extend jK data.AUp
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=(ratModel AS7).num.roots.toFinset∪(ratModel AS7).denom.roots.toFinset
 let all:=dom∪support
 have original (i:I):(if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)<=ord (uh4 i) AS7:=by
  have e:=L5 data bn qn p2 q2 r2 i (small i) (ADn i)
  change _<=ord (jK (BinaryIRSProfile.domain i)) (extend jK data.AUp)
  rw[Ccf jK _ _ data.B40]
  dsimp only at e
  unfold usR at e
  by_cases ht:D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
  . have two:=ht.1
    have pos:=(rootMultiplicity_pos D.ucc).mpr (show IsRoot (D.gj 2) (BinaryIRSProfile.domain i) from ht.2)
    rw[if_pos ht]
    split_ifs at e ⊢<;>omega
  rw[if_neg ht]
  split_ifs at e ⊢<;>omega
 have K6:((ujU D).card:ℤ)-(D.n0:ℤ)<=∑ x∈dom,ord x AS7:=by
  have Drv:(∑ i:I,((if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)))=((ujU D).card:ℤ)-(D.n0:ℤ):=by
   unfold n0 ujU
   rw[Finset.sum_sub_distrib]
   rw[<-Finset.sum_filter,<-Finset.sum_filter]
   simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold dom
  rw[Finset.sum_map,<-Drv]
  exact Finset.sum_le_sum (fun i _=>original i)
 have K5:0<=∑ x∈all\dom,ord x AS7:=by
  apply Finset.sum_nonneg
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=Kj data bn qn r2 x h
  unfold AS7
  omega
 have deg:=ujp AS7 all (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
 change (∑ x∈all,ord x AS7)=Mb AS7 at deg
 rw[<-uec jK _ data.B40,<-deg,
  <-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
 exact le_add_of_nonneg_of_le K5 K6
theorem CcS.uCcB {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:CcS S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ((uby.Px (D.gj 2)).natDegree:ℤ)<=
   Mb data.AUp+2*(D.n0:ℤ):=by
 let A:=(D.gj 2).map jK
 let AS7:=extend jK data.AUp
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset ∪ ((ratModel AS7).num.roots.toFinset ∪ (ratModel AS7).denom.roots.toFinset)
 let all:=dom ∪ support
 let odd (x:L):=(A.rootMultiplicity x:ℤ) % 2
 let cost (x:L):=odd x-ord x AS7
 let X7 (i:I):=(if D.k i=0 then (2:ℤ) else 0)
 have original (i:I):cost (uh4 i)<=X7 i:=by
  have e:=L5 data bn qn p2 q2 r2 i (small i) (ADn i)
  change (A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ) % 2 -
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.AUp)<=_
  unfold A X7
  rw[<-eq_rootMultiplicity_map (jK).injective,Ccf jK _ _ data.B40]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,D27⟩:=data.Fle
  have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have APy:=K2 _ (C_ne_zero.mpr gn)
  have gamma:ord x data.AUp=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[D27,Tp _ (K2 _ D.ucc) (pow_ne_zero 2 (mul_ne_zero APy data.A3X)),
    Vj _ (mul_ne_zero APy data.A3X),Tp _ APy data.A3X,AKm,AKm,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  split_ifs at e ⊢<;>omega
 have K6:(∑ x∈dom,cost x)<=2*(D.n0:ℤ):=by
  have Drv:(∑ i:I,X7 i)=2*(D.n0:ℤ):=by
   simp only[X7,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul]
   unfold n0
   ring
  unfold dom
  rw[Finset.sum_map,<-Drv]
  exact Finset.sum_le_sum (fun i _=>original i)
 have K5:(∑ x∈all\dom,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=Kj data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x AS7 at ec
  dsimp only[cost,odd]
  omega
 have CHa:(∑ x∈all,cost x)<=2*(D.n0:ℤ):=by
  rw[<-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
  omega
 have deg:=ujp AS7 all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 change (∑ x∈all,ord x AS7)=Mb AS7 at deg
 have Ar7:(∑ x∈all,odd x)=
   ((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,A]
  omega
 unfold cost at CHa
 rw[Finset.sum_sub_distrib,Ar7,deg] at CHa
 rw[<-uec jK _ data.B40]
 change _<=Mb AS7+_
 omega
end
section
open Polynomial ubY ubY.Mt
open ucb uea uby ucB
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
theorem G3O {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
  (low:LDy native) (CiX:ujF.Geometry f):
  (ubQ.upf native.D ->utS native.D)/\
   native.D.Mg+1-5*wY+2*(native.D.n0+native.D.n1)<531403:=by
 have Kw (i:I):f.k i<=3:=native.orders ▸ low.Ajd i
 have hs:=ucg.ueQ native Kw
 constructor
 .exact CiX.mX native low.Ajd
 .rw[native.weight,hs.1,hs.2.1]
  have pl:=CiX.Sk
  norm_num[wY]
  omega
theorem ICr {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az):
  uui native.D=
    Finset.univ.filter (fun i=>f.k i=1/\ueK.yY f i)/\
   ujU native.D=
    Finset.univ.filter (fun i=>f.k i=2/\ueK.yY f i):=by
 constructor
 .ext i
  simp only[uui,Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.CiL]
 .rw[urY]
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.CiL]
end
section
open Polynomial ubY ubY.Mt ubY.Ra
open uea uby ucP ucb
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem SPY {Kc Kl:I->K} {Ide:ℕ} {f:Model Kc Kl Ide}
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
  (low:A0F native) (CiX:ujF.Geometry f)
  (S:Ra native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
  (flat:Ou (udN native.D)=0) (AFX:ubQ.upf native.D):
  let D:=native.D
  ∃ p q r:K[X],∃ data:CcS S p q r,
   q≠0/\S.M21≠0/\p^2=(D.gj 2*D.gj 0).derivative/\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative/\
   2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152/\
   3*((D.gj 2).natDegree:ℤ)<=10*Mb data.AUp+
    9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 obtain ⟨hi,width⟩:=G3O native ⟨low.BJ1,low.EqN,low.Ajd⟩ CiX
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=GAH bn width
 obtain ⟨data⟩:=SSw S p0 (hi AFX) p q r qn p2 q2 r2 flat
 exact ⟨p,q,r,data,qn,Mry S bn width,p2,q2,r2,data.q_degree bn qn,
  data.finite_degree_bound bn qn p2 q2 r2 low.Ajd native.DO4⟩
theorem SSx {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (native:yK f z P Az)
  (low:LDy native) (gate:ujF.CLg f):
  1000*(native.D.Mg-5242874)+1360*(native.D.n0+native.D.n1)<334947001+1053*native.D.n3:=by
 obtain ⟨e0,e1,_,e3⟩:=ucg.ueQ native (native.orders ▸ low.Ajd)
 rw[native.weight,e0,e1,e3]
 exact gate
end
section
open Polynomial ubl ubY ubY.Mt
open ucB ucP ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem Md (t l a φ d k ε r b v:ℤ)
  (strict:1000*t+1360*l<334947001+1053*v) (finite:1048576+4*v+φ<=b+d+4*l)
  (Eca:a<=t) (N0:φ<=t) (C8x:d<=t+φ) (US:k+ε+5<=2*t) (N2:0<=ε)
  (degree:b<=φ+t-4\/b<=2*φ+2*ε-2)
  (polar:b<=k\/b<=2*a+4*r) (rd:2*r+d<=k-1)
  (Dnu:524288+4*v<=r+k+3*l) (l0:0<=l) (v0:0<=v)
  (Sk:t+2*l<=531402):False:=by
 rcases polar with p|p<;>rcases degree with e|e<;>linarith
theorem G3P {D:Mt} (S:Ra D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (I7T:(q.natDegree:ℤ)=1048576+Mb (ABB (udN D)))
  (Hpd:(r.natDegree:ℤ)<=(D.Mg:ℤ)-5242874+3*wY-1):
  let φ:=Mb (ABB (udN D))
  let t:=(D.Mg:ℤ)-5242874
  let ε:=max 0 (Mb (iV S)-wY)
  let AS6:=Mb (KT q*ud5 S q r)
  AS6<=φ+t-4\/AS6<=2*φ+2*ε-2:=by
 let v:=iV S
 let p:=KT r+KT q*v^2
 have pn:p≠0:=fun z=>un (by change p/(KT LY)^2=0;rw[z,zero_div])
 have de:Mb (KT q*ud5 S q r)=
   (q.natDegree:ℤ)+Mb p-4194304:=by
  rw[uc8 (nz _ qn) un,AAJ]
  change (q.natDegree:ℤ)+Mb (p/(KT LY)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,AAJ,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:Mb p<=r.natDegree \/
   Mb p<=q.natDegree+2*Mb v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,AAJ]
  .have h:=ukm pn
   change Mb p<=max (Mb (KT r)) (Mb (KT q*v^2)) at h
   rw[AAJ,uc8 (nz _ qn) (pow_ne_zero _ vn),
    AAJ,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .left;omega
 .right
  have h:=le_max_right (0:ℤ) (Mb v-wY)
  change (q.natDegree:ℤ)+Mb p-4194304<=
   2*Mb (ABB (udN D))+
    2*max 0 (Mb v-wY)-2
  linarith only[second,h,I7T,nn]
theorem H9Y {D:Mt} (S:Ra D)
  (r:K[X]) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (r.natDegree:ℤ)<=(D.Mg:ℤ)-5242874+3*wY-1:=by
 have w:(wY:ℤ)=1048575:=by decide
 have ht:=D.ARc
 change 5242875<=D.Mg+1 at ht
 by_cases rz:r=0
 .rw[rz,natDegree_zero,Nat.cast_zero]
  omega
 have h:=u2V S 1 0 r rz r2
 change 2*(r.natDegree:ℤ)+max 0 (Mb (iV S)-wY)<=
  2*(D.Mg:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
 have e:=le_max_left (0:ℤ) (Mb (iV S)-wY)
 omega
theorem SRd {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (gate:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (Tn:T≠0) (ds:umN D q≠0):False:=by
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let ε:=max 0 (Mb (iV S)-wY)
 let φ:=Mb (ABB (udN D))
 let d:=Mb (umN D q)
 let k:=udG p q r
 let U:=ud5 S q r
 let AS6:=KT q*U
 have On:ABB (udN D)≠0:=
  fun z=>ds (by unfold umN;rw[z,mul_zero,umm])
 have CE8:=utm bn q qn q2 width On
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have uN:U≠0:=ukT S p0 q r q2 r2
 have EN:AS6≠0:=mul_ne_zero (nz _ qn) uN
 have M9:1048576+4*(D.n3:ℤ)+φ<=Mb AS6+d+4*l:=
  SRg S p0 bn p q r qn p2 q2 r2 R T norm ds Kw width
 have C8x:d<=t+φ:=SRe bn q q2 ds
 have A:=D.uh3 2
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at A
 have wf:=D.ARc
 change 5242875<=D.Mg+1 at wf
 have Eca:a<=t:=by unfold a t;omega
 have t0:0<=t:=by unfold t;omega
 have AY6:=G3J bn
 have df:Ou (udN D)=(ABB (udN D))^2:=rfl
 have hΦ:=ujh _ (df.symm ▸ pow_ne_zero 2 On)
 rw[df,udA On] at hΦ
 change 2*φ<=Mb (udN D)-1 at hΦ
 change Mb (udN D)<=2*t-2 at AY6
 have MN:φ<=t:=by omega
 have US:Mb k+ε+5<=2*t:=by
  have h:=u4z S kN p2 q2 r2
  change Mb k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at h
  unfold t
  omega
 have CJh:(r.natDegree:ℤ)<=t+3*wY-1:=by
  have wg:(wY:ℤ)=1048575:=by decide
  by_cases rz:r=0
  .rw[rz,natDegree_zero,Nat.cast_zero]
   omega
  have h:=u2V S 1 0 r rz r2
  change 2*(r.natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  have e:0<=ε:=le_max_left _ _
  unfold t
  omega
 have Cjh:Mb AS6<=φ+t-4\/Mb AS6<=2*φ+2*ε-2:=
  G3P S q r qn uN CE8 CJh
 have relation:AS6=k+KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4:=
  utn S p q r p2 q2 r2 R T norm
 obtain ⟨Rn,Dnu⟩:=Jpd S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw gate
 have rd:=SRf S p q r p2 q2 r2 R T norm ds Rn
 have polar:Mb AS6<=Mb k \/Mb AS6<=2*a+4*Mb R:=by
  let lam:=KT (C (LY.coeff 1))
  have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:KT (D.gj 2)≠0:=nz _ D.ucc
  have b:=ukm (relation ▸ EN)
  rw[<-relation,uc8 (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)] at b
  rw[uc8 ln (pow_ne_zero _ an),udA an,udA Rn,
    AAJ,AAJ,natDegree_C,Nat.cast_zero,zero_add] at b
  exact le_max_iff.mp b
 exact Md t l a φ d (Mb k) ε (Mb R)
  (Mb AS6) (D.n3:ℤ) gate M9 Eca MN C8x US (le_max_left _ _) Cjh polar rd Dnu
  (by unfold l;positivity) (by positivity) (by unfold t l;clear * - width;unfold wY at width;omega)
end
section
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
theorem SEP (x:F) {q p M j v:E}
  (qn:q≠0) (Mn:M≠0) (jn:j≠0) (line:q*v+p=M*j)
  (e low:ℤ) (me:ord x M=e) (ec:(e=0/\low=0)\/e=1/\(low=0\/low=1))
  (q0:0<=ord x q) (Qw:ord x j<0)
  (p1:p=0\/e-low<=ord x p)
  (rows:v≠0 ->ord x v<=0 ->
   (e-low<=2*ord x q+ord x v)/\(p=0\/3*(e-low)<=2*ord x p+ord x v)):
  -ord x j<=ord x q+low/\
   (-ord x j>low ->p=0 \/ -ord x j+e-2*low<=ord x p):=by
 by_cases simple: -ord x j<=low
 .exact ⟨by omega,fun z=>(not_lt_of_ge simple z).elim⟩
 have d:p=0\/ord x M+ord x j<ord x p:=p1.imp_right (by rw[me];omega)
 obtain ⟨vn,vo⟩:=R9i x qn Mn jn line d
 rw[me] at vo
 have nonpos:ord x v<=0:=by
  rcases ec with z|⟨z,c⟩
  .omega
  .rcases c with z|z<;>omega
 obtain ⟨qv,pv⟩:=rows vn nonpos
 have Hah: -ord x j<=ord x q+low:=by omega
 exact ⟨Hah,fun _=>pv.imp_right (by omega)⟩
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
