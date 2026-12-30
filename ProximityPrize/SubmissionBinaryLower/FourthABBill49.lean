import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.ActiveShape68
import ProximityPrize.SubmissionBinaryLower.FourthCuts62
import ProximityPrize.SubmissionBinaryLower.FourthPrRate48
set_option Elab.async false
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem SfV (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (GX1:1000000000*t+2463076513*n+1231448193*m-1226500910*v-76273019*τ+94922*(tags-v)<296402771207657)
  (Lpy:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<296003000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291180000000)
  (pn:0<=n) (pm:0<=m) (pv:0<=v) (hb:0<=b) (hu:0<=u) (hz:0<=z) (hi:0<=i) (ha:0<=a)
  (jp:0<=J) (jt:J<=z) (ln:0<=l) (lm:l<=n) (gn:0<=limit) (hp:0<=hG)
  (ql:ℓ<=l+10) (qn:ℓ<=n)
  (Kw:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
  (Yw:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
  (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0≤ℓ) (tn:0<=tags) (jm:J<=m) (sh:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (Ctt:1000*t+1278*(2*n+m)<=317876000+1210*v)
  (du:u<=b) (jG:J<=hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295936000000)
  (dτ:τ+4*z+4*i+a<=t)
  (KG:820250000*n+1400000000*(z-hG)+5040000000000+12000000000*limit+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2401+l+J))
  (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
   31845568202041+120384304*v/\b<=36) \/
   (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
   31845568202041+120384304*v/\limit=b) \/
   (b+n<=32/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+10240*b-8192*limit)<=31845568202041+120384304*v+6555046127+660427630*b) \/
   (33<=b+n/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+8880*b-7104*limit)<=31845568202041+120384304*v+4872183446+555046127*b)) (Ex9:t<=264000):
  173000<=t/\t<=373600/\b<=10664/\z<=5071/\i<=4949/\b+z<=10664/\4*b+17*z+13*i+172000<=t/\
  4600919802+39550*v+5200*o+202775*i+277250*b+53881*u+
    318425*z+63481*hG+215861*ℓ+215861*J<19594*t+18189*m+391321*limit+21389*n/\
  21*(ℓ+J)+8*(u+z)+2*z+4<=129800/\
  21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=476200/\
  7098840+4*n+2*m+2*J+4*b+u+z<=7147780+t/\
  t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=663917:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
open ugW
local notation "L₀" => AlgebraicClosure K
theorem SAQ (ct:AYY D) (E:K[X])
  (div:∀B:K[X],E∣AV2 D B 1):IsUnit E:=by
 apply isCoprime_zero_right.mp
 apply (A19 _ _).mpr
 intro ξ
 left
 intro ex
 have Adi (B:K[X]):ALf ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
  obtain ⟨W,h⟩:=div B
  rw[D6D] at h
  rw[h,map_mul,ex,zero_mul]
 have van (B:K[X]):=Adi B
 simp only[map_add,map_mul,<-eval_map_apply] at van
 have fz:D.f0.map (ALf ξ)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
   (algebraMap K L₀).injective
  .intro a
   have c:=van (C a)
   rw[derivative_C,map_zero,zero_mul,add_zero] at c
   rwa [show ALf ξ (C a)=algebraMap K L₀ a by simp[BPA]] at c
  .exact lt_of_le_of_lt (natDegree_map_le.trans D.uj0)
    (by rw[BF64.card_ext3];decide)
 apply (IfG ct ξ).resolve_left (not_not.mpr fz)
 let f:K->L₀:=fun a=>ALf ξ X+algebraMap K L₀ a
 have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
 .intro a
  have c:=van (X+C a)
  rw[derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
   one_mul,zero_add,map_add,show ALf ξ (C a)=algebraMap K L₀ a by simp[BPA]] at c
  exact c
 .exact lt_of_le_of_lt (natDegree_map_le.trans D.uhq.le)
   (by rw[BF64.card_ext3];decide)
theorem u9C (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B)
  {y:K} (a:u.Asm B g y) {U V:K[X]} (hu:j.h u.z=U*V) {Lg:ℕ} (ur:U∣p.r u.z^Lg):
  U∣p.r u.z:=by
 obtain ⟨c,E,R,cn,hU,hR,cp⟩:=IDP U (p.r u.z) (.inr u.hz.rn)
 have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
  ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
 have im:IsUnit E:=by
  apply SAQ (x.AHN u.z u.hz.mem)
  intro P
  rw[<-x.CRr p u.z u.hz.mem]
  have eq:=u.pull y a.mem P 1
  rw[show p.xh u.z=j.h u.z*p.r u.z from rfl] at eq
  have div (h r l m t A W:K[X]) (hn:h≠0) (hh:h=U*V)
    (e:h^2*A=h*r*l*m^4*t^6*W):U∣l*m^4*t^6*(r*W):=by
   have e1:h*A=l*m^4*t^6*(r*W):=by
    apply mul_left_cancel₀ hn
    linear_combination e
   rw[<-e1,hh];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have d:U∣p.r u.z*p.con w u.z P 1:=pr.dvd_of_dvd_mul_left
   (div _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) hu eq)
  rw[hU,hR,mul_assoc] at d
  exact cp.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left cn).mp d)
 rw[hU,hR]
 exact mul_dvd_mul_left _ im.dvd
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
theorem Jrd {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (pa:udK.ueG S 84 f.a)
  (DQP:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (K4:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Asm B g y) (many:90000010000<(W.image u.ARB).card)
  (wh:g.WF<=5618604) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V/\A⊆W/\60000000000<=A.card/\(W.image u.ARB).card<=A.card+31000000/\Set.InjOn u.ARB A/\
   (∀n:ugW.Normal D v.t,u3g D v.t n.G)/\
   ugW D A u.ASr p.r (p.r u.z) v.t U (AKg v u.z) (2401+D.n0+YX D v.t)/\
   ugW D A u.ASr p.r (p.r u.z) v.t U (AKg v u.z) (2401+ℓ+YX D v.t)/\
   (∀i∈A,∀l∈A,i≠l->IsCoprime v.t (u.ASr i*p.r l+u.ASr l*p.r i))/\
   ((p.AE9*p.AIo).derivative≠0->∀y∈A,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)/\
   (∀y∈A,IsCoprime (p.r y) D.APd)/\
   (∀y∈A,4*1476660+cost D<=(∑i∈uff D (u.ASr y) (p.r y*v.t) v.t,ugI.uma D i)+
      4*(ℓ+YX D v.t)+(min (318675+D.n3) (cost D+4*D.n0+2*D.n1)))/\
   ∀y∈A,1476660<=(uff D (u.ASr y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+YX D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨L,sl,inj,eq,_⟩:=usj.select u.ARB W 0 (fun _=>0)
 simp[usj.AwU] at eq
 let dR:=(p.AE9*p.AIo).derivative
 let z:=if dR=0 then (1:K[X]) else dR
 have zn:z≠0:=by unfold z;split_ifs with h;exact one_ne_zero;exact h
 have zd:z.natDegree<=375730:=by unfold z;split;simp;exact udl.Jkw (p:=p)
 obtain ⟨A,sa,sz,cl0⟩:=p.clean hq L _ (mul_ne_zero d.D.CLi zn)
 have cl(y:K) (h:y∈A):IsCoprime (p.r y) d.D.APd:=(cl0 y h).of_mul_right_left
 have cz:=natDegree_mul_le (p:=d.D.APd) (q:=z)
 have ub:=d.D.GAD
 rw[d.weight] at ub
 norm_num[wY] at ub
 have Qm:60000000000<=A.card:=by omega
 have ok:∀y∈A,u.Asm B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.ARB A:=inj.mono (by intro a ha;exact sa ha)
 have six:6<=A.card:=by omega
 have ls (y:K) (hy:y∈A):
   (u.DJk x y).card<=udl.mass g Az y+YX d.D v.t:=by
  have:=u.LHY x hq ch ok six y hy
  rw[udl.LRx (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):udl.mass g Az y<=d.D.n0:=by
  have cp:=x.US u.z u.hz.mem
  have Kw:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact cp i
  exact (udl.DaG (g:=g) (y:=y) Az).trans (ucg.ueQ d Kw).1.ge
 have data:=u.HXO x hq ch ok six inj' hu ur hc (XC:=2401+d.D.n0+YX d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have AD1:=u.HXO x hq ch ok six inj' hu ur hc (XC:=2401+ℓ+YX d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=K4 y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l->IsCoprime v.t (u.ASr i*p.r l+u.ASr l*p.r i):=
  fun _ _ _ _ ne=>u.Haf hq ch ne
 obtain ⟨σ,_⟩:=x.kM u.z u.hz.mem
 refine ⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,Qm,by omega,inj',fun n=>uhr.JsB σ n (u.Dbs x hq ch.rt)
  (u.Dtd x hq ch) (x.AHN u.z u.hz.mem) (u.uw8 x hq ch.rt pa (u.Dtd x hq ch)),data,AD1,pair,?_,cl,?_,?_⟩
 .intro nz y hy
  have hyz:IsCoprime (p.r y) dR:=by simpa only[z,if_neg (show dR≠0 from nz)] using (cl0 y hy).of_mul_right_right
  exact (udl.Iet u x (ok y hy) hyz).ge
 .intro y hy
  have h:=(u.Mvn x hq ch ok six y hy).2 (DQP y (sl (sa hy)))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (K4 y (sl (sa hy))) _)) _) _)
 intro y hy
 have hh:=u.uxw x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw[e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (K4 y (sl (sa hy))) _) _)
end vP.AAA.Reduced.Equiv
end
end Wz
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
open ube uhr uez
variable {B:K->K[X]} {U V:K[X]} {W:Finset K}
set_option maxHeartbeats 2000000
def GBg {D:Mt} (s:Ra D) (t r U:K[X]) (i limit ℓ AB3:ℕ) (out:Prop):Prop:=
  ∀f:Yx s,f.C0.derivative=0->
    DPb s r t U i limit ℓ AB3 ->
    uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    G1L (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    out
def G4C {D:Mt} (s:Ra D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Yx s,f.C0.derivative=0->
    DPb s r t U i limit ℓ ->
    uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
   (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit limit ->
    False
def u8W {D:Mt} (s:Ra D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Yx s,f.C0.derivative=0->
    DPb s r t U i limit ℓ ->
    uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
   (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit (max limit (r.natDegree-r.natDegree/2)) ->
    False
theorem Rg0 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (K4:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Asm B g y) (many:90000010000<(W.image u.ARB).card)
  (K9:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (MG:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)
  (wh:g.WF<=5618604) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:Ra (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Yx s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (DQP:∀z∈W,udD.VJ g.WF g.k (Az z)<82995):
  G4C s v.t (p.r u.z) U (AKg v u.z) limit ℓ:=by
  intro t fc ok X7 db gate
  have NB:=ok.AUJ
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have K5:=u.Jrd x hq ch pa DQP K4 all many wh hu ur hc
  dsimp only at K5
  obtain ⟨ABn,sub,sw,sz,lsz,inj,DcG,pr,AD1,pair,full,clean,Eqc,AA0⟩:=K5
  have ct:=x.AHN u.z u.hz.mem
  have Kw:=x.US u.z u.hz.mem
  have H:=uez.FpN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.ICi u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=IDX ct Kw t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨ARw,sv,num,numKeep,A,a,Abh,ad,bd,sm,szmix,szbeta,sz76⟩:=u.G3w N NL (AB3:=0) x ch ABn sub sz inj U ct tp s Kw
   DcG AD1 pair clean limit (fun y hy=>MG y (sw hy)) X7 costs Eqc (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (AD1.many y hy))
        (Nat.mul_le_mul_left 8 (MG y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<ABn.card by omega)
  have Egf:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨BCK,sd,short⟩:=u.Jr9 N NL x K9 ABn sub inj U Egf limit (fun y hy=>MG y (sw hy))
    pr tp pair (NB.zlo.trans (by decide)) AA0 ARw sv num A a Abh hq ad bd ⟨sm,szmix⟩ NB.thi ct Kw t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact BCK.LLE NL sd (fun he=>AmD.IB8 BCK t Abh he) t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux NB X7.1 limit le_rfl db (fun _ i=>BCK.qd i) gate
theorem Rg2 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (K4:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Asm B g y) (many:90000010000<(W.image u.ARB).card)
  (K9:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (MG:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)
  (wh:g.WF<=5618604) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:Ra (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Yx s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (DQP:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (fl:(p.AE9*p.AIo).derivative=0) (wz:uwL p=0):
  u8W s v.t (p.r u.z) U (AKg v u.z) limit ℓ:=by
  intro t fc ok X7 db gate
  have NB:=ok.AUJ
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have K5:=u.Jrd x hq ch pa DQP K4 all many wh hu ur hc
  dsimp only at K5
  obtain ⟨ABn,sub,sw,sz,lsz,inj,DcG,pr,AD1,pair,full,clean,Eqc,AA0⟩:=K5
  have ct:=x.AHN u.z u.hz.mem
  have Kw:=x.US u.z u.hz.mem
  have H:=uez.FpN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.ICi u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=IDX ct Kw t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨ARw,sv,num,numKeep,A,a,Abh,ad,bd,sm,szmix,szbeta,sz76⟩:=u.G3w N NL (AB3:=0) x ch ABn sub sz inj U ct tp s Kw
   DcG AD1 pair clean limit (fun y hy=>MG y (sw hy)) X7 costs Eqc (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (AD1.many y hy))
        (Nat.mul_le_mul_left 8 (MG y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<ABn.card by omega)
  have Egf:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨BCK,sd,short⟩:=u.Jr9 N NL x K9 ABn sub inj U Egf limit (fun y hy=>MG y (sw hy))
    pr tp pair (NB.zlo.trans (by decide)) AA0 ARw sv num A a Abh hq ad bd ⟨sm,szmix⟩ NB.thi ct Kw t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact BCK.LLE NL sd (fun he=>AmD.IB8 BCK t Abh he) t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux NB X7.1 (max limit ((p.r u.z).natDegree-(p.r u.z).natDegree/2))
      (le_max_left _ _) (max_le db (Nat.sub_le _ _)) (by
       intro he i
       have h:=short (.inl (SfE fl wz)) he i
       have h':=BCK.qd i
       clear * - h h' db
       omega) gate
theorem Rg1 {ℓ AB3:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:A0K u g B)
  (K4:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Asm B g y) (many:90000010000<(W.image u.ARB).card)
  (K9:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (MG:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ASr y)).natDegree)
  (wh:g.WF<=5618604) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:Ra (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Yx s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (DQP:∀z∈W,udD.VJ g.WF g.k (Az z)<82995)
  (back:∀y∈W,8*(limit+AB3)+5*udl.mass g Az y<=8*(udl.O1 u y).natDegree+5*ℓ):
  (p.AE9*p.AIo).derivative=0 ->uwL p≠0 ->
  let D:=(x.d u.z u.hz.mem).D
  let i:=AKg v u.z
  let t:=v.t
  let r:=p.r u.z
  ∀f:Yx s,f.C0.derivative=0->
    DPb s r t U i limit ℓ AB3 ->
    uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    G1L (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    ∃V⊆W,W.card<=V.card+40000000/\udl.uuA u V:=by
  intro flat cw
  dsimp only
  intro t fc ok X7 db gate
  have NB:=ok.AUJ
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have K5:=u.Jrd x hq ch pa DQP K4 all many wh hu ur hc
  dsimp only at K5
  obtain ⟨ABn,sub,sw,sz,lsz,inj,DcG,pr,AD1,pair,full,clean,Eqc,AA0⟩:=K5
  have ct:=x.AHN u.z u.hz.mem
  have Kw:=x.US u.z u.hz.mem
  have H:=uez.FpN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.ICi u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=IDX ct Kw t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨ARw,sv,num,numKeep,A,a,Abh,ad,bd,sm,szmix,szbeta,sz76⟩:=u.G3w N NL (AB3:=AB3) x ch ABn sub sz inj U ct tp s Kw
   DcG AD1 pair clean limit (fun y hy=>MG y (sw hy)) X7 costs Eqc (by
      dsimp only
      intro y hy
      have Ln:6<=W.card:=by have:=Finset.card_image_le (s:=W) (f:=u.ARB);omega
      have hh:=u.uxw x hq ch all Ln y (sw hy)
      have zz:=back y (sw hy)
      have cnt:=Finset.card_le_card (Finset.sdiff_subset (s:=uff (x.d u.z u.hz.mem).D (u.ASr y) (u.denom y) v.t)
       (t:=Finset.univ.filter fun i=>g.k i=0))
      clear * - hh zz cnt
      unfold udl.O1 at zz
      unfold DE7
      unfold denom at hh cnt
      omega) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<ABn.card by omega)
  have Egf:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨BCK,sd,short⟩:=u.Jr9 N NL x K9 ABn sub inj U Egf limit (fun y hy=>MG y (sw hy))
    pr tp pair (NB.zlo.trans (by decide)) AA0 ARw sv num A a Abh hq ad bd ⟨sm,szmix⟩ NB.thi ct Kw t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  by_cases top:BCK.PI.e=15
  .exact (BCK.Sxo (Ahe:=0) NL top (.inl (by norm_num)) sd (fun he=>AmD.IB8 BCK t Abh he) t fc tp (u.Dbs x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux NB X7.1 db gate).elim
  have hi:=BCK.PI.high
  have hb:=BCK.PI.bd
  rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hb
  have ba:A.natDegree<=14:=by omega
  obtain ⟨m,n⟩:=udl.HTH flat
  obtain ⟨W₀,sw₀,AF5,pk⟩:=u.SVk N hq sub inj sv A a ad ba Abh sm (sz76 ba).2 (sz76 ba).1 NB.zlo NB.blo NB.ilo NB.thi ct m n cw
  obtain ⟨ALt,ss,cs,ps⟩:=u.SBx hq (W:=W) (fun y hy=>(all y hy).mem) (sw₀.trans sw) pk
  rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑ABn from sw₀))] at cs
  exact ⟨ALt,ss,by omega,ps⟩
end vP.AAA.Reduced.Equiv
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 950000
variable {s:Ra D} {t:K[X]}
open ucD.uc3 Wz.vP.AAA.Reduced.uez
open Yx.AUq.ATM.AeS ucH.uco.ufD
open ucl
open ucu (sK)
section
open ucH.Push (uu9 u8O)
open ucD.uc3.ugI
open Wz.vP.AAA.Reduced.Equiv
set_option maxHeartbeats 2000000
theorem STz (hc:cost D<=264000) (A9E:ui1 s) (tp:uh7 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree<=r.natDegree) (jG:YX D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i) (lm:l<=D.n0) (lim:c<=r.natDegree) (K2:ℓ<=D.n0) (K3:ℓ<=l+10)
  (Yw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:G4C s t r U i c ℓ)
  {AK2:ℕ->ℕ->Prop} (L5:∀c₂ AB3:ℕ,(u8W s t r U i c ℓ->False) ->
    GBg s t r U i c₂ D.n0 AB3 (AK2 c₂ AB3))
  (Kw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (K7:((¬ukC D t (6262*l) 0 0 i 0/\¬DUR D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬DUR D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\JsO D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c/\DPW D t r.natDegree l c)))
  (KG:¬udI.AOj.uij D r t U i (2401+l+YX D t) c 504):
  JiG D t r.natDegree i r U (decide (r.natDegree+D.n0<=32)) AK2 l c:=by
 have win:((¬ukC D t (6262*l) 0 0 i 0/\¬DUR D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬DUR D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\JsO D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c)):=by
  rcases K7 with p|p|⟨lb,pre,_⟩
  .exact .inl p
  .exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have l71:=A9E.Et7.2
 have C2Y:=A9E.C2Y
 obtain ⟨f,fc,_,high,short,_,Ctt,tail,D8z,D80,_,_,_,_,EqO,GX1⟩:=A9E
 have lo:=D.ARc
 norm_num[wY] at lo
 have n:cost D=D.Mg-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.Mg:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.Au5
 have ht:=Wz.vP.AAA.u7o (D:=D) (tP:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.Mg:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*YX D t+160568235*t.natDegree+176824320*i+81673*(6262*l)<=
   31845568202041+120384304*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.Mg:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   218679125*YX D t+148440476*t.natDegree+159122765*i+81673*(6262*l)<=
   31845568202041+120384304*(D.n3:ℤ)/\c=r.natDegree) \/
   (r.natDegree+D.n0<=32/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*YX D t+160568235*t.natDegree+176824320*i+81673*(6262*l+10240*r.natDegree-8192*c)<=
   31845568202041+120384304*(D.n3:ℤ)+6555046127+660427630*r.natDegree) \/
   (33<=r.natDegree+D.n0/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*YX D t+160568235*t.natDegree+176824320*i+81673*(6262*l+8880*r.natDegree-7104*c)<=
   31845568202041+120384304*(D.n3:ℤ)+4872183446+555046127*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,yL,alt⟩
  .apply Or.inl
   unfold ukC ueX.udl.ugR at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukC ueX.udl.ugR at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold ukC ueX.udl.ugR at yL
  by_cases PI:r.natDegree+D.n0<=32
  .apply Or.inr;apply Or.inr;apply Or.inl;refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at yL
   omega
  .apply Or.inr;apply Or.inr;apply Or.inr;refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at yL
   omega
 have tags:(AYU D).card<=ucu.sK D+D.n3:=by
  unfold ucu.sK n3
  rw[<-urY]
  have sub:AYU D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   .exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.Mg:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(YX D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+81673*(6262*(l:ℤ))<=
   31845568202041+120384304*(D.n3:ℤ)/\
   100000000*((D.Mg:ℤ)-5242874)+2298235*(((AYU D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(YX D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+81674*(6262*(l:ℤ))<=31847986621655+120384519*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.Mg:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+218679125*(YX D t:ℤ)+148440476*(t.natDegree:ℤ)+159122765*(i:ℤ)+81673*(6262*(l:ℤ))<=
   31845568202041+120384304*(D.n3:ℤ)/\
   100000000*((D.Mg:ℤ)-5242874)+2298235*(((AYU D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+217246502*(YX D t:ℤ)+148387888*(t.natDegree:ℤ)+159070331*(i:ℤ)+81674*(6262*(l:ℤ))<=31847986621655+120384519*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.Mg:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*(((AYU D).card:ℤ)-(D.n3:ℤ))-7659408*((Px (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))+107377547*(YX D t:ℤ)-561286423*(r.natDegree:ℤ)<=29502144536363/\ (
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<=(r.natDegree:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+2298235*(((AYU D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(YX D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+10240*(r.natDegree:ℤ)-8192*(c:ℤ))<=31847986621655+120384519*(D.n3:ℤ)+9362682251+660566222*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<=(r.natDegree:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+2298235*(((AYU D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(YX D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+8880*(r.natDegree:ℤ)-7104*(c:ℤ))<=31847986621655+120384519*(D.n3:ℤ)+8807519647+555162605*(r.natDegree:ℤ)) \/
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\681732*(D.n0:ℤ)+878625*(D.n3:ℤ)+227505235041<=723240*((D.Mg:ℤ)-5242874)+758268*(D.n1:ℤ)+2297025*(r.natDegree:ℤ)+675900*(t.natDegree:ℤ)+399870*(i:ℤ)+1575585*(YX D t:ℤ)+3617460*(D.n0:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(YX D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+11630*(r.natDegree:ℤ)-9582*(c:ℤ))<=31845568202041+120384304*(D.n3:ℤ)+6788141128+668842062*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\681732*(D.n0:ℤ)+878625*(D.n3:ℤ)+227505235041<=723240*((D.Mg:ℤ)-5242874)+758268*(D.n1:ℤ)+2297025*(r.natDegree:ℤ)+675900*(t.natDegree:ℤ)+399870*(i:ℤ)+1575585*(YX D t:ℤ)+3617460*(D.n0:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(YX D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+10270*(r.natDegree:ℤ)-8494*(c:ℤ))<=31845568202041+120384304*(D.n3:ℤ)+6226023222+562117906*(r.natDegree:ℤ)))):=by
  clear * - K7 lo lim tags
  rcases K7 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨yL,alt⟩,no77⟩
  .apply Or.inl
   unfold ukC ueX.udl.ugR at s
   unfold DUR ueX.udl.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukC ueX.udl.ugR at s
   unfold DUR ueX.udl.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  .unfold DPW at no77
   clear * - tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with alt|⟨AHd,alt⟩
  .clear yL
   unfold DUR ueX.udl.Exc73.ugR at alt
   by_cases PI:r.natDegree+D.n0<=32
   .apply Or.inl;refine ⟨by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at alt
    omega
   .apply Or.inr;apply Or.inl;refine ⟨by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at alt
    omega
  .clear yL
   unfold GXk at AHd
   unfold ukC ueX.udl.ugR at alt
   by_cases PI:r.natDegree+D.n0<=32
   .apply Or.inr;apply Or.inr;apply Or.inl;refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at alt
    omega
   .apply Or.inr;apply Or.inr;apply Or.inr;refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,PI] at alt
    omega
 have p:=SQb (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) C2Y (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by rw[nc];exact tail)
   (by rw[nc];exact D8z) (by rw[nc];exact D80)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];exact EqO) (by rw[nc];exact gx) (by exact_mod_cast hc)
 have vZ:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
   (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
  refine ⟨?_,.inl ?_,?_⟩
  .simp only[DzJ,mul_zero,add_zero]
   exact_mod_cast p.1
  .have mid:=p.2.1
   clear * - mid
   omega
  .exact_mod_cast p.2.2
 have O7:=SfV (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by rw[nc];exact GX1) l71 C2Y
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have AbA:=Rji (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,FpO,B1G,bound,time⟩:=O7
 have NB:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - FpO;omega⟩
 have rd:DPb s r t U i c ℓ:=
  ⟨K2,du,NB,by rw [Nat.mul_zero,Nat.add_zero];exact_mod_cast B1G,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have K6:uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,X7⟩:=u8O (cost D) (min (318675+(D.n3:ℤ)) ((cost D:ℤ)+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c AbA
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at X7 ⊢
  exact X7
 have GWF:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd K6 lim vZ
 by_cases ng:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
   (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 .exact (extra f fc rd K6 lim ng).elim
 have pair:=SVu (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) C2Y (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by rw[nc];exact tail)
   (by rw[nc];exact D8z) (by rw[nc];exact D80)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) l71 (by
    intro mid
    apply ng
    refine ⟨vZ.1,.inl ?_,vZ.2.2⟩
    exact_mod_cast mid)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have LI:GXk D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine ⟨vZ.1,.inl ?_,vZ.2.2⟩
  unfold GXk at bad73
  clear * - bad73 n K2
  omega
 refine ⟨⟨bd,LI⟩,by exact_mod_cast cp,?_,?_⟩
 .unfold ukC ueX.udl.ugR
  clear * - ok n bd lim
  by_cases PI:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true PI,if_true]
   split_ifs<;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false PI,Bool.false_eq_true,if_false]
  split_ifs<;>lia
 intro l₂ c₂ lm₂ lim₂ _ fail AF5 l₀ ord₀ fail₀
 have AZW:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=AZW (by
  unfold ukC ueX.udl.ugR at fail
  clear * - fail n bd lim₂
  by_cases PI:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true PI,if_true] at fail
   split_ifs at fail ⊢<;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false PI,Bool.false_eq_true,if_false] at fail
  split_ifs at fail ⊢<;>lia) AF5 (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have L9:=ord₀.trans lim₂
  unfold ukC ueX.udl.ugR at fail₀
  clear * - fail₀ n bd L9
  by_cases PI:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true PI,if_true] at fail₀
   split_ifs at fail₀ ⊢<;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false PI,Bool.false_eq_true,if_false] at fail₀
  split_ifs at fail₀ ⊢<;>lia)
 refine ⟨?_,?_⟩
 .obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have LC:4600919802+39550*D.n3+5200*(off s).card+202775*i+277250*r.natDegree+53881*U.natDegree+
     318425*t.natDegree+63481*(EuclideanDomain.gcd t (D.gj 0)).natDegree+215861*D.n0+215861*YX D t<
     19594*cost D+18189*D.n1+391321*AF5+21389*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-AF5))/8):=by
    clear * - reserve₂ lm₂ ord₀
    omega
  refine L5 AF5 _ GWF f fc ⟨le_rfl,du,NB,LC,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  .obtain ⟨j,X7⟩:=u8O (cost D) (min (318675+(D.n3:ℤ)) ((cost D:ℤ)+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree AF5 criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at X7 ⊢
   exact X7
  .unfold G1L
   exact_mod_cast gate₁₅
 .intro pos
  have hh:(1361000000+8416000*(r.natDegree:ℤ)+113525470*(c₂:ℤ)<=113525470*(r.natDegree:ℤ)):=by
   apply sep
   unfold ukC ueX.udl.ugR at pos
   clear * - pos n bd lim₂
   by_cases PI:r.natDegree+D.n0<=32
   .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true PI,if_true] at pos
    split_ifs at pos<;>lia
   simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false PI,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  exact_mod_cast hh
end
section
open ucH.Push (uu9 u8O)
open ucD.uc3.ugI
open Wz.vP.AAA.Reduced.Equiv
set_option maxHeartbeats 12500000
private theorem K8 (b n:ℕ):
 (if (b:ℤ)+2*(n:ℤ)<=4315 then 8731413192+580760416*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=4960 then 8070580260+572758863*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=5470 then 7791414576+569378646*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=6190 then 7602638847+567092896*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=7430 then 7381814706+564419094*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=9510 then 7044025182+560329042*(b:ℤ) else if (b:ℤ)+2*(n:ℤ)<=11310 then 6669499106+555794174*(b:ℤ) else 6268596917+550939937*(b:ℤ))=(ueX.uiv.DoD b n:ℤ)/\
 (if (b:ℤ)+2*(n:ℤ)<=4315 then 2854 else if (b:ℤ)+2*(n:ℤ)<=4960 then 2538 else if (b:ℤ)+2*(n:ℤ)<=5470 then 2392 else if (b:ℤ)+2*(n:ℤ)<=6190 then 2288 else if (b:ℤ)+2*(n:ℤ)<=7430 then 2160 else if (b:ℤ)+2*(n:ℤ)<=9510 then 1948 else if (b:ℤ)+2*(n:ℤ)<=11310 then 1682 else 1340)=((2*ub7.Graph.k76 (b+2*n):ℕ):ℤ):=by
 unfold ueX.uiv.DoD ub7.Graph.k76
 simp only [show ((b:ℤ)+2*(n:ℤ)<=4315)↔(b+2*n<=4315) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=4960)↔(b+2*n<=4960) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=5470)↔(b+2*n<=5470) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=6190)↔(b+2*n<=6190) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=7430)↔(b+2*n<=7430) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=9510)↔(b+2*n<=9510) by omega,
   show ((b:ℤ)+2*(n:ℤ)<=11310)↔(b+2*n<=11310) by omega]
 split_ifs<;>constructor<;>push_cast<;>omega
private theorem LL (b n c:ℕ) (cp:c<=b):
 ((8210+2*ub7.Graph.k76 (b+2*n))*b-(6568+2*ub7.Graph.k76 (b+2*n))*c:ℕ)=
  8210*b-6568*c+(2*ub7.Graph.k76 (b+2*n)*b-2*ub7.Graph.k76 (b+2*n)*c):=by
 rw[Nat.add_mul,Nat.add_mul]
 have h:=Nat.mul_le_mul_left (2*ub7.Graph.k76 (b+2*n)) cp
 omega
private theorem L6 (b n c:ℕ):
 (if (b:ℤ)+2*(n:ℤ)<=4315 then 2854 else if (b:ℤ)+2*(n:ℤ)<=4960 then 2538 else if (b:ℤ)+2*(n:ℤ)<=5470 then 2392 else if (b:ℤ)+2*(n:ℤ)<=6190 then 2288 else if (b:ℤ)+2*(n:ℤ)<=7430 then 2160 else if (b:ℤ)+2*(n:ℤ)<=9510 then 1948 else if (b:ℤ)+2*(n:ℤ)<=11310 then 1682 else 1340)*((b:ℤ)-c)=
  ((2*ub7.Graph.k76 (b+2*n)*b:ℕ):ℤ)-((2*ub7.Graph.k76 (b+2*n)*c:ℕ):ℤ):=by
 rw[(K8 b n).2,mul_sub]
 simp only[Nat.cast_mul]
theorem ST0 (hc:264000<=cost D) (A9E:ui1 s) (tp:uh7 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree<=r.natDegree) (jG:YX D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i) (lm:l<=D.n0) (lim:c<=r.natDegree) (K2:ℓ<=D.n0) (K3:ℓ<=l+10)
  (Yw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:G4C s t r U i c ℓ)
  {AK2:ℕ->ℕ->Prop} (L5:∀c₂ AB3:ℕ,(u8W s t r U i c ℓ->False) ->
    GBg s t r U i c₂ D.n0 AB3 (AK2 c₂ AB3))
  (CZz:ℕ->ℕ->Prop)
  (Dox:36<r.natDegree→c<r.natDegree->Ihr D t r.natDegree i r U (fun l c=>c<=r.natDegree/\CZz l c))
  (FDn:∀l limit ℓ:ℕ,CZz l limit→ℓ=min D.n0 (l+10)->
    ∀c AB3:ℕ,(Wz.vP.AAA.Reduced.Equiv.u8W s t r U i limit ℓ->False) ->
    Wz.vP.AAA.Reduced.Equiv.GBg s t r U i c D.n0 AB3 (AK2 c AB3))
  (Kw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (K7:((¬ukD D t (5580*l) 0 0 i 0/\¬DUS D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬DUS D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\JsP D t r.natDegree i false l c/\(false=false ->DPW D t r.natDegree l c))))
  (KG:¬udI.AOj.uij D r t U i (2401+l+YX D t) c 504):
  JiH D t r.natDegree i r U false AK2 l c:=by
 have win:((¬ukD D t (5580*l) 0 0 i 0/\¬DUS D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬DUS D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\JsP D t r.natDegree i false l c)):=by
  rcases K7 with p|p|⟨lb,pre,_⟩
  .exact .inl p
  .exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have C2Y:=A9E.C2Y
 obtain ⟨f,fc,_,high,short,_,Ctt,tail,D8z,D80,FV5,_,GVA,tagRow76,EqO,_⟩:=A9E
 have lo:=D.ARc
 norm_num[wY] at lo
 have n:cost D=D.Mg-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.Mg:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.Au5
 have ht:=Wz.vP.AAA.u7o (D:=D) (tP:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l)<=
   31804755540176+121346493*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   230849054*YX D t+190561562*t.natDegree+204273130*i+91946*(5580*l)<=
   31804755540176+121346493*(D.n3:ℤ)/\c=r.natDegree) \/
   (236000<=((D.Mg:ℤ)-5242874)/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31804755540176+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree) \/
   (((D.Mg:ℤ)-5242874)<=236000/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31804755540176+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,yL,alt⟩
  .apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   norm_num at s
   exact ⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold ukD ueX.uiv.ugR at yL
  by_cases PI:236000<=(D.Mg:ℤ)-5242874
  .apply Or.inr;apply Or.inr;apply Or.inl;refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at yL
   omega
  .apply Or.inr;apply Or.inr;apply Or.inr;refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at yL
   omega
 have tags:(AYU D).card<=ucu.sK D+D.n3:=by
  unfold ucu.sK n3
  rw[<-urY]
  have sub:AYU D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   .exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.Mg:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(YX D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31804755540176+121346493*(D.n3:ℤ)/\
   100000000*((D.Mg:ℤ)-5242874)+3650301*(((AYU D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(YX D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+93922*(5580*(l:ℤ))<=31931271261416+118866745*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.Mg:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+230849054*(YX D t:ℤ)+190561562*(t.natDegree:ℤ)+204273130*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31804755540176+121346493*(D.n3:ℤ)/\
   100000000*((D.Mg:ℤ)-5242874)+3650301*(((AYU D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+208910870*(YX D t:ℤ)+139072641*(t.natDegree:ℤ)+149096615*(i:ℤ)+93922*(5580*(l:ℤ))<=31931271261416+118866745*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.Mg:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*(((AYU D).card:ℤ)-(D.n3:ℤ))-7659408*((Px (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))+107377547*(YX D t:ℤ)-561286423*(r.natDegree:ℤ)<=29502144536363/\ (
   (36<=(r.natDegree:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+3650301*(((AYU D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(YX D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+
   93922*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))<=31931271261416+118866745*(D.n3:ℤ)+7915078255+607835086*(r.natDegree:ℤ)) \/
   (36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\681732*(D.n0:ℤ)+878625*(D.n3:ℤ)+227505235041<=723240*((D.Mg:ℤ)-5242874)+758268*(D.n1:ℤ)+2297025*(r.natDegree:ℤ)+675900*(t.natDegree:ℤ)+399870*(i:ℤ)+1575585*(YX D t:ℤ)+3617460*(D.n0:ℤ)/\100000000*((D.Mg:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(YX D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+
   91946*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ)+(if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4315 then 2854 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4960 then 2538 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=5470 then 2392 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=6190 then 2288 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=7430 then 2160 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=9510 then 1948 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=11310 then 1682 else 1340)*((r.natDegree:ℤ)-(c:ℤ)))<=31804755540176+121346493*(D.n3:ℤ)+(if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4315 then 8731413192+580760416*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4960 then 8070580260+572758863*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=5470 then 7791414576+569378646*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=6190 then 7602638847+567092896*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=7430 then 7381814706+564419094*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=9510 then 7044025182+560329042*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=11310 then 6669499106+555794174*(r.natDegree:ℤ) else 6268596917+550939937*(r.natDegree:ℤ))))):=by
  clear * - K7 lo lim tags
  rcases K7 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨yL,alt⟩,no77⟩
  .apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold DUS ueX.uiv.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold DUS ueX.uiv.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  .specialize no77 rfl
   unfold DPW at no77
   clear * - tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with ⟨alt,_⟩|⟨AHd,alt⟩
  .clear yL
   unfold DUS ueX.uiv.Exc73.ugR at alt
   apply Or.inl
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at alt
   exact ⟨by omega,by omega⟩
  .clear yL
   unfold GXl at AHd
   unfold ukD ueX.uiv.ugR at alt
   apply Or.inr
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at alt
   refine ⟨by omega,by omega,by omega,?_⟩
   clear * - alt lo lim
   rw[(K8 r.natDegree D.n0).1,L6]
   have ord:=Nat.mul_le_mul_left (2*ub7.Graph.k76 (r.natDegree+2*D.n0)) lim
   rw[LL _ _ _ lim] at alt
   omega
 have p:=SQc (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) C2Y (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by rw[nc];exact tail)
   (by rw[nc];exact GVA) (by rw[nc];exact D8z) (by rw[nc];exact D80)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];exact tagRow76) (by rw[nc];exact EqO)
   (by rw[nc];exact gx) (by exact_mod_cast hc)
 have O7:=M8X (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card C2Y
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have AbA:=M7P (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,FpO,B1G,bound,time⟩:=O7
 have NB:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - FpO;omega⟩
 have rd:DPb s r t U i c ℓ:=
  ⟨K2,du,NB,by rw [Nat.mul_zero,Nat.add_zero];exact_mod_cast B1G,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have K6:uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,X7⟩:=u8O (cost D) (min (318675+(D.n3:ℤ)) ((cost D:ℤ)+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c AbA
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at X7 ⊢
  exact X7
 by_cases ng:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
   (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 .exact (extra f fc rd K6 lim ng).elim
 have pair:=SVv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) C2Y (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by rw[nc];exact tail)
   (by rw[nc];exact D8z) (by rw[nc];exact D80)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact FV5) (by
    intro mid
    apply ng
    refine ⟨?_,.inr ?_,?_⟩
    .simp only [DzJ,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [FDJ,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    .exact_mod_cast p.2) (by
    intro mid
    apply ng
    refine ⟨?_,.inl ?_,?_⟩
    .simp only [DzJ,mul_zero,add_zero]
     exact_mod_cast p.1
    .exact_mod_cast mid
    .exact_mod_cast p.2)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have LP:ukD D t (5580*l+((5*ub7.ufN.ufI false+2*ub7.Graph.k76 (r.natDegree+2*D.n0))*r.natDegree-(4*ub7.ufN.ufI false+2*ub7.Graph.k76 (r.natDegree+2*D.n0))*c)) 4 (ub7.ufN.ue2 false r.natDegree) i 0:=by
  unfold ukD ueX.uiv.ugR
  clear * - ok n bd lim
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false]
  rw[(K8 r.natDegree D.n0).1,L6] at ok
  have ord:=Nat.mul_le_mul_left (2*ub7.Graph.k76 (r.natDegree+2*D.n0)) lim
  norm_num [if_neg (show r.natDegree≠0 by omega)]
  rw[LL _ _ _ lim]
  omega
 have zero:¬ukD D t 0 0 0 i 0:=by
  rcases win with ⟨_,h⟩|⟨_,h⟩|⟨_,_,⟨_,h⟩|⟨_,h⟩⟩
  .omega
  .omega
  .exact h
  exact (h LP).elim
 have L8:=O5V (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast K3) (by exact_mod_cast K2)
   Kw (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) C2Y (by exact_mod_cast short) (by exact_mod_cast Ctt)
   (by rw[nc];exact tail)
   (by rw[nc];exact D8z) (by rw[nc];exact D80)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at KG;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
       clear * - KG gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact FV5) (by
    unfold ukD ueX.uiv.ugR at zero
    norm_num at zero
    clear * - n zero
    omega) db cp (by
    intro mid
    apply ng
    refine ⟨?_,.inr ?_,?_⟩
    .simp only [DzJ,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [FDJ,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    .exact_mod_cast p.2)
 have LR:∀c₂ AB3:ℕ,GBg s t r U i c₂ D.n0 AB3 (AK2 c₂ AB3):=by
  intro c₂ AB3
  rcases L8 with L8|second
  .have vZ:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
     (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
    refine ⟨?_,.inr ?_,?_⟩
    .simp only[DzJ,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [FDJ,mul_zero,add_zero,if_true]
     clear * - L8
     omega
    .exact_mod_cast p.2
   have GWF:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd K6 lim vZ
   exact L5 c₂ AB3 GWF
  obtain ⟨l₁,c₁,lm₁,⟨lim₁,qual₁⟩,bad₁,cheap₁⟩:=Dox bd (by exact_mod_cast cp)
  let ℓ₁:=min D.n0 (l₁+10)
  have Kj:ℓ₁<=D.n0:=min_le_left _ _
  have L7:ℓ₁<=l₁+10:=min_le_right _ _
  obtain ⟨past77,gate13,gate15,mid77⟩:=second l₁ c₁ ℓ₁ (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (by exact_mod_cast Kj) (by exact_mod_cast L7) (by
     unfold ukD ueX.uiv.ugR at cheap₁
     norm_num at cheap₁
     clear * - cheap₁ n lim₁
     omega)
  have g:(100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
    272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l₁)<=
    31804755540176+121346493*(D.n3:ℤ)/\r.natDegree<=36) \/
    (100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
    230849054*YX D t+190561562*t.natDegree+204273130*i+91946*(5580*l₁)<=
    31804755540176+121346493*(D.n3:ℤ)/\c₁=r.natDegree) \/
    (236000<=((D.Mg:ℤ)-5242874)/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
    272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l₁+8210*r.natDegree-6568*c₁)<=
    31804755540176+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree) \/
    (((D.Mg:ℤ)-5242874)<=236000/\36<=r.natDegree/\100000000*((D.Mg:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
    272399808*YX D t+206130184*t.natDegree+226996932*i+91946*(5580*l₁+8210*r.natDegree-6568*c₁)<=
    31804755540176+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree):=by
   exact .inr (.inr (.inl ⟨by omega,bd.le,by rw[<-nc];exact past77⟩))
  have O7:=M8X (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card C2Y
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast L7) (by exact_mod_cast Kj)
    Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast Ctt)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail)
    (by rw[nc];clear * - ht rt;unfold uhK;lia)
    (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at bad₁;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
        clear * - bad₁ gT nb;lia)
    (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
  have AbA:=M7P (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (YX D t) (Px (D.gj 2)).natDegree (AYU D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast L7) (by exact_mod_cast Kj)
    Kw Yw (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail)
    (by rw[nc];clear * - ht rt;unfold uhK;lia)
    (by rw[nc];unfold udI.AOj.uij udI.AOj.Cx3 at bad₁;have nb:(0:ℤ)<=udI.AOj.BNY D r t U i D.n0 11:=by unfold udI.AOj.BNY;split;exact le_rfl;exact le_max_left _ _
        clear * - bad₁ gT nb;lia)
    (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
  obtain ⟨tlo,thi,blo,zlo,ilo,mix,FpO,B1G,bound,time⟩:=O7
  have NB:uol (cost D) r.natDegree t.natDegree i:=
   ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
    by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - FpO;omega⟩
  have rd:DPb s r t U i c₁ ℓ₁:=
   ⟨Kj,du,NB,by rw [Nat.mul_zero,Nat.add_zero];exact_mod_cast B1G,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
  have K6:uu9 (cost D) (min (318675+D.n3) (cost D+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ₁
       (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁:=by
   obtain ⟨j,X7⟩:=u8O (cost D) (min (318675+(D.n3:ℤ)) ((cost D:ℤ)+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) ℓ₁
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ AbA
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at X7 ⊢
   exact X7
  have vZ:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (YX D t)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ (max c₁ (r.natDegree-r.natDegree/2)):=by
   refine ⟨.inr ?_,.inr ?_,?_⟩
   .simp only[DzJ,mul_zero,add_zero]
    exact_mod_cast gate13
   .simp only [FDJ,mul_zero,add_zero,if_true]
    clear * - mid77
    omega
   .exact_mod_cast gate15
  exact FDn l₁ c₁ ℓ₁ qual₁ rfl c₂ AB3 (fun r0=>r0 f fc rd K6 lim₁ vZ)
 have LI:GXl D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine ⟨?_,.inl ?_,by exact_mod_cast p.2⟩
  .simp only[DzJ,mul_zero,add_zero]
   exact_mod_cast p.1
  unfold GXl at bad73
  clear * - bad73 n K2
  omega
 refine ⟨⟨bd,LI⟩,by exact_mod_cast cp,LP,?_⟩
 intro l₂ c₂ lm₂ lim₂ _ fail AF5 l₀ ord₀ fail₀
 have AZW:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=AZW (by
  unfold ukD ueX.uiv.ugR at fail
  clear * - fail n bd lim₂
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at fail
  rw[(K8 r.natDegree D.n0).1]
  norm_num [if_neg (show r.natDegree≠0 by omega)] at fail
  omega) AF5 (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have L9:=ord₀.trans lim₂
  unfold ukD ueX.uiv.ugR at fail₀
  clear * - fail₀ n bd L9
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at fail₀
  rw[(K8 r.natDegree D.n0).1]
  norm_num [if_neg (show r.natDegree≠0 by omega)] at fail₀
  omega)
 refine ⟨?_,?_⟩
 .obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have LC:4600919802+39550*D.n3+5200*(off s).card+202775*i+277250*r.natDegree+53881*U.natDegree+
     318425*t.natDegree+63481*(EuclideanDomain.gcd t (D.gj 0)).natDegree+215861*D.n0+215861*YX D t<
     19594*cost D+18189*D.n1+391321*AF5+21389*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-AF5))/8):=by
    clear * - reserve₂ lm₂ ord₀
    omega
  refine LR AF5 _ f fc ⟨le_rfl,du,NB,LC,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  .obtain ⟨j,X7⟩:=u8O (cost D) (min (318675+(D.n3:ℤ)) ((cost D:ℤ)+4*D.n0+2*D.n1)) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (YX D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree AF5 criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at X7 ⊢
   exact X7
  .unfold G1L
   exact_mod_cast gate₁₅
 .intro pos
  have hh:(if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4315 then 8731413192+580760416*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4960 then 8070580260+572758863*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=5470 then 7791414576+569378646*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=6190 then 7602638847+567092896*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=7430 then 7381814706+564419094*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=9510 then 7044025182+560329042*(r.natDegree:ℤ) else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=11310 then 6669499106+555794174*(r.natDegree:ℤ) else 6268596917+550939937*(r.natDegree:ℤ))<5571797544+542502890*(r.natDegree:ℤ)+91946*(if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4315 then 2854 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=4960 then 2538 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=5470 then 2392 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=6190 then 2288 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=7430 then 2160 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=9510 then 1948 else if (r.natDegree:ℤ)+2*(D.n0:ℤ)<=11310 then 1682 else 1340)*((r.natDegree:ℤ)-c₂):=by
   apply sep
   unfold ukD ueX.uiv.ugR at pos
   clear * - pos n bd lim₂
   simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  clear * - hh
  rw[(K8 r.natDegree D.n0).1,mul_assoc 91946 _ ((r.natDegree:ℤ)-(c₂:ℤ)),L6] at hh
  rw[mul_assoc 91946 _ c₂,mul_assoc 91946 _ r.natDegree]
  omega
end
section
theorem Rh6 (A9E:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (du:U.natDegree<=r.natDegree) (jG:YX D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (CZz:ℕ->ℕ->Prop) (H:uj3 D i)
  (extra:∀l limit ℓ:ℕ,CZz l limit→ℓ=min D.n0 (l+10)->
   Wz.vP.AAA.Reduced.Equiv.G4C s t r U i limit ℓ)
  (AK2:ℕ->ℕ->Prop)
  (FDn:∀l limit ℓ:ℕ,CZz l limit→ℓ=min D.n0 (l+10)->
    ∀c AB3:ℕ,(Wz.vP.AAA.Reduced.Equiv.u8W s t r U i limit ℓ->False) ->
    Wz.vP.AAA.Reduced.Equiv.GBg s t r U i c D.n0 AB3 (AK2 c AB3))
  (Yw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (Kw:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(YX D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=112051/\IZy D t r.natDegree U.natDegree i r U (fun l c=>c<=r.natDegree/\CZz l c) false AK2:=by
 obtain hc|hc:=le_total (cost D) 264000
 .obtain ⟨ct,rm,sm,few,active⟩:=uks hc A9E tp r U i jG H Kw
  refine ⟨ct,rm,sm,few,.inl ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+10)
  have K2:ℓ<=D.n0:=min_le_left _ _
  have K3:ℓ<=l+10:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro KG
  exact STz hc A9E tp r U i l c ℓ du jG H lm lim K2 K3 Yw (extra l c ℓ lc rfl) (FDn l c ℓ lc rfl) Kw win KG
 .obtain ⟨ct,rm,sm,few,active⟩:=Rg3 hc A9E tp r U i jG H Kw
  refine ⟨ct,rm,sm,few,.inr ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc Dox win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+10)
  have K2:ℓ<=D.n0:=min_le_left _ _
  have K3:ℓ<=l+10:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro KG
  exact ST0 hc A9E tp r U i l c ℓ du jG H lm lim K2 K3 Yw (extra l c ℓ lc rfl) (FDn l c ℓ lc rfl) CZz Dox FDn Kw win KG
