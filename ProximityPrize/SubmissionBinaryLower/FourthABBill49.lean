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
theorem mgr(t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<297683000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<292512000000)
  (pn:0<=n)(pm:0<=m)(pv:0<=v)(hb:0<=b)(hu:0<=u)(hz:0<=z)(hi:0<=i)(ha:0<=a)
  (jp:0<=J)(jt:J<=z)(ln:0<=l)(lm:l<=n)(gn:0<=limit)(hp:0<=hG)
  (ql:ℓ<=l+10)(qn:ℓ<=n)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
  (aIp:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
  (on0:0<=o)(hz0:hG<=z)(rl:limit<=b)(ml:0<=ℓ)(tn:0<=tags)(jm:J<=m)(sh:1000*t+1300*(2*n+m)<=320796000+1197*v)
  (sh41:1000*t+1278*(2*n+m)<=319555000+1210*v)
  (du:u<=b)(jG:J<=hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<297493000000)
  (dτ:τ+4*z+4*i+a<=t)
  (jR:820250000*n+1400000000*(z-hG)+5000000000000+12000000000*limit+2580250000*J<=
    331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2560+l+J) /\
    (105900<=n+m+v\/820250000*n+1400000000*(z-hG)+5040000000000+12000000000*limit+2580250000*J<=
    331056028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2560+l+J)))
  (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
   32023969065349+120384304*v/\b<=36) \/
   (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
   32023969065349+120384304*v/\limit=b) \/
   (b+n<=32/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+10240*b-8192*limit)<=32023969065349+120384304*v+6555046127+660427630*b) \/
   (33<=b+n/\36<=b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+8880*b-7104*limit)<=32023969065349+120384304*v+4872183446+555046127*b))(cold:t<=275000):
  160000<=t/\t<=380800/\b<=11650/\z<=5410/\i<=5300/\b+z<=11650/\4*b+17*z+13*i+159000<=t/\
  5087647629+1500*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG-10*v)+41100*v+5100*o+202775*i+277338*b+52022*u+
    354475*z+61622*hG+212144*ℓ+212144*J<21453*t+21906*m+383976*limit+25106*n/\
  21*(ℓ+J)+8*(u+z)+2*z+4<=141400/\
  21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=492100/\
  7063000+4*n+2*m+2*J+4*b+u+z<=7147142+t/\
  t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=662814:=by
  obtain⟨jR,dual78⟩:=jR
  have joinedGate78:100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+
    81673*(6262*l)+170210113*b-580204992*limit<=32023969065349+120384304*v+6127564068:=by
   rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
   ·linarith only[g,h,jp,hz,hi,gn]
   ·linarith only[g,h,hb]
   ·linarith only[ht,h,pn]
   ·linarith only[g,jp,hz,hi]
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ Ns
variable (u:v.Equiv w)
open ugW
local notation "L₀" => AlgebraicClosure K
theorem lK2(ct:adH D)(E:K[X])
  (div:∀B:K[X],E∣alz D B 1):IsUnit E:=by
 apply isCoprime_zero_right.mp
 apply(amh _ _).mpr
 intro ξ
 left
 intro ex
 have vanish (B:K[X]):VH ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
  obtain⟨W,h⟩:=div B
  rw[bUs] at h
  rw[h,map_mul,ex,zero_mul]
 have van (B:K[X]):=vanish B
 simp only[map_add,map_mul,<-eval_map_apply] at van
 have fz:D.f0.map (VH ξ)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
   (algebraMap K L₀).injective
  ·intro a
   have c:=van (C a)
   rw[derivative_C,map_zero,zero_mul,add_zero] at c
   rwa [show VH ξ (C a)=algebraMap K L₀ a by simp[aum]] at c
  ·exact lt_of_le_of_lt (natDegree_map_le.trans D.uj0)
    (by rw[BF64.card_ext3];decide)
 apply(esv ct ξ).resolve_left (not_not.mpr fz)
 let f:K->L₀:=fun a=>VH ξ X+algebraMap K L₀ a
 have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
 ·intro a
  have c:=van (X+C a)
  rw[derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
   one_mul,zero_add,map_add,show VH ξ (C a)=algebraMap K L₀ a by simp[aum]] at c
  exact c
 ·exact lt_of_le_of_lt (natDegree_map_le.trans D.uhq.le)
   (by rw[BF64.card_ext3];decide)
theorem u9C(x:Pin f w g P Az){B:K->K[X]}(ch:aly u g B)
  {y:K}(a:u.aiQ B g y){U V:K[X]}(hu:j.h u.z=U*V){expR:ℕ}(ur:U∣p.r u.z^expR):
  U∣p.r u.z:=by
 obtain⟨c,E,R,cn,hU,hR,cp⟩:=ehu U (p.r u.z) (.inr u.hz.rn)
 have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
  ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
 have im:IsUnit E:=by
  apply lK2 (x.RG u.z u.hz.mem)
  intro P
  rw[<-x.aRv p u.z u.hz.mem]
  have eq:=u.pull y a.mem P 1
  rw[show p.xh u.z=j.h u.z*p.r u.z from rfl] at eq
  have div (h r l m t A W:K[X])(hn:h≠0)(hh:h=U*V)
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
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
open unc uez jZ Ns
variable (u:v.Equiv w)
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
theorem fvF{ℓ:ℕ}(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
  (pa:TD.ueG S 84 f.a)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (lmass:∀y∈W,UG.mass g Az y<=ℓ)
  (all:∀y∈W,u.aiQ B g y)(many:90000010000<(W.image u.abB).card)
  (wh:g.WF<=5625471)(hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V/\A⊆W/\60000000000<=A.card/\(W.image u.abB).card<=A.card+31000000/\Set.InjOn u.abB A /\
   (∀n:ugW.Normal D v.t,u3g D v.t n.G) /\
   ugW D A u.ac3 p.r (p.r u.z) v.t U (SK v u.z) (2560+D.n0+Df D v.t) /\
   ugW D A u.ac3 p.r (p.r u.z) v.t U (SK v u.z) (2560+ℓ+Df D v.t) /\
   (∀i∈A,∀l∈A,i≠l->IsCoprime v.t (u.ac3 i*p.r l+u.ac3 l*p.r i)) /\
   ((p.r₀*p.r₁).derivative≠0->∀y∈A,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree) /\
   (∀y∈A,IsCoprime (p.r y) D.ResY) /\
   (∀y∈A,4*1476421+cost D<=(∑i∈uff D (u.ac3 y) (p.r y*v.t) v.t,ugI.uma D i)+
      4*(ℓ+Df D v.t)+(ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D)) /\
   ∀y∈A,1476421<=(uff D (u.ac3 y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Df D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain⟨L,sl,inj,eq,_⟩:=usj.select u.abB W 0 (fun _=>0)
 simp[usj.aJH] at eq
 let dR:=(p.r₀*p.r₁).derivative
 let z:=if dR=0 then (1:K[X]) else dR
 have zn:z≠0:=by unfold z;split_ifs with h;exact one_ne_zero;exact h
 have zd:z.natDegree<=382597:=by unfold z;split;simp;exact UG.foY (p:=p)
 obtain⟨A,sa,sz,cl0⟩:=p.clean hq L _ (mul_ne_zero d.D.aQX zn)
 have cl(y:K)(h:y∈A):IsCoprime (p.r y) d.D.ResY:=(cl0 y h).of_mul_right_left
 have cz:=natDegree_mul_le (p:=d.D.ResY) (q:=z)
 have ub:=d.D.cLK
 rw[d.weight] at ub
 norm_num[wY] at ub
 have EV:60000000000<=A.card:=by omega
 have ok:∀y∈A,u.aiQ B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.abB A:=inj.mono (by intro a ha;exact sa ha)
 have six:6<=A.card:=by omega
 have ls (y:K)(hy:y∈A):
   (u.bx1 x y).card<=UG.mass g Az y+Df d.D v.t:=by
  have:=u.fOi x hq ch ok six y hy
  rw[UG.f2q (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):UG.mass g Az y<=d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact cp i
  exact(UG.bmG (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge
 have data:=u.dDr x hq ch ok six inj' hu ur hc (Di:=2560+d.D.n0+Df d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have tight:=u.dDr x hq ch ok six inj' hu ur hc (Di:=2560+ℓ+Df d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lmass y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l->IsCoprime v.t (u.ac3 i*p.r l+u.ac3 l*p.r i):=
  fun _ _ _ _ ne=>u.dHz hq ch ne
 obtain⟨σ,_⟩:=x.FL u.z u.hz.mem
 refine⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,EV,by omega,inj',fun n=>uhr.fwl σ n (u.biY x hq ch.rt)
  (u.bxG x hq ch) (x.RG u.z u.hz.mem) (u.uw8 x hq ch.rt pa (u.bxG x hq ch)),data,tight,pair,?_,cl,?_,?_⟩
 ·intro nz y hy
  have fresh81_hyz:IsCoprime (p.r y) dR:=by simpa only[z,if_neg (show dR≠0 from nz)] using (cl0 y hy).of_mul_right_right
  exact(UG.esk u x (ok y hy) fresh81_hyz).ge
 ·intro y hy
  have h:=(u.hHf x hq ch ok six y hy).2 (gap65 y (sl (sa hy)))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lmass y (sl (sa hy))) _)) _) _)
 intro y hy
 have hh:=u.uxw x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw[e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (lmass y (sl (sa hy))) _) _)
end HE.Iu.NO.Equiv
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK}(N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])}(NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
open jZ uhr uez
variable {B:K->K[X]}{U V:K[X]}{W:Finset K}
set_option maxHeartbeats 2000000
def cNc{D:kA}(s:pX D)(t r U:K[X])(i limit ℓ bonus:ℕ)(out:Prop):Prop:=
 ∀f:DF s,f.C0.derivative=0->
  bdu s r t U i limit ℓ bonus ->
  uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
   (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
  limit<=r.natDegree ->
  dhb (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t)
  (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
  out
def djH{D:kA}(s:pX D)(t r U:K[X])(i limit ℓ:ℕ):Prop:=
 ∀f:DF s,f.C0.derivative=0->
   bdu s r t U i limit ℓ ->
   uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
   limit<=r.natDegree ->
   bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
  (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit limit ->
   False
def u8W{D:kA}(s:pX D)(t r U:K[X])(i limit ℓ:ℕ):Prop:=
 ∀f:DF s,f.C0.derivative=0->
   bdu s r t U i limit ℓ ->
   uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
   limit<=r.natDegree ->
   bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
  (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit (max limit (r.natDegree-r.natDegree/2)) ->
   False
theorem lga{ℓ:ℕ}(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
  (lmass:∀y∈W,UG.mass g Az y<=ℓ)
  (all:∀y∈W,u.aiQ B g y)(many:90000010000<(W.image u.abB).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0)(limit:ℕ)(jS:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (wh:g.WF<=5625471)(hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
  (pa:TD.ueG S 84 f.a)
  (s:pX (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0)(du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:DF s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<86001):
  djH s v.t (p.r u.z) U (SK v u.z) limit ℓ:=by
  intro t fc ok MS db gate
  have fund:=ok.ac8
  obtain⟨d,N⟩:=Gj.us7 K
  obtain⟨dL,NL⟩:=Gj.us7 L
  have selected65:=u.fvF x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,avK⟩:=selected65
  have ct:=x.RG u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.cxN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.egS u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=ehC ct cap t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.djC N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>jS y (sw hy)) MS costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (jS y (sw hy)))) ok
  obtain⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain⟨t₀,sd,short⟩:=u.fwj N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>jS y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) avK Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.fUx NL sd (fun he=>ah3.egf t₀ t recov he) t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund MS.1 limit le_rfl db (fun _ i=>t₀.qd i) gate
theorem lgc{ℓ:ℕ}(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
  (lmass:∀y∈W,UG.mass g Az y<=ℓ)
  (all:∀y∈W,u.aiQ B g y)(many:90000010000<(W.image u.abB).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0)(limit:ℕ)(jS:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (wh:g.WF<=5625471)(hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
  (pa:TD.ueG S 84 f.a)
  (s:pX (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0)(du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:DF s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (fl:(p.r₀*p.r₁).derivative=0)(wz:uwL p=0):
  u8W s v.t (p.r u.z) U (SK v u.z) limit ℓ:=by
  intro t fc ok MS db gate
  have fund:=ok.ac8
  obtain⟨d,N⟩:=Gj.us7 K
  obtain⟨dL,NL⟩:=Gj.us7 L
  have selected65:=u.fvF x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,avK⟩:=selected65
  have ct:=x.RG u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.cxN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.egS u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=ehC ct cap t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.djC N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>jS y (sw hy)) MS costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (jS y (sw hy)))) ok
  obtain⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain⟨t₀,sd,short⟩:=u.fwj N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>jS y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) avK Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.fUx NL sd (fun he=>ah3.egf t₀ t recov he) t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund MS.1 (max limit ((p.r u.z).natDegree-(p.r u.z).natDegree/2))
      (le_max_left _ _) (max_le db (Nat.sub_le _ _)) (by
       intro he i
       have h:=short (.inl (mf8 fl wz)) he i
       have h':=t₀.qd i
       clear*-h h' db
       omega) gate
theorem lgb{ℓ bonus:ℕ}(x:Pin f w g P Az)(hq:q=1\/q=2)(ch:aly u g B)
  (lmass:∀y∈W,UG.mass g Az y<=ℓ)
  (all:∀y∈W,u.aiQ B g y)(many:90000010000<(W.image u.abB).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0)(limit:ℕ)(jS:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.ac3 y)).natDegree)
  (wh:g.WF<=5625471)(hu:j.h u.z=U*V)(ur:U∣p.r u.z^98000)(hc:IsCoprime (p.r u.z) V)
  (pa:TD.ueG S 84 f.a)
  (s:pX (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0)(du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:DF s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<86001)
  (back:∀y∈W,8*(limit+bonus)+5*UG.mass g Az y<=8*(UG.gap u y).natDegree+5*ℓ):
  (p.r₀*p.r₁).derivative=0->uwL p≠0 ->
  let D:=(x.d u.z u.hz.mem).D
  let i:=SK v u.z
  let t:=v.t
  let r:=p.r u.z
  ∀f:DF s,f.C0.derivative=0->
    bdu s r t U i limit ℓ bonus ->
    uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    dhb (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    ∃V⊆W,W.card<=V.card+40000000/\UG.uuA u V:=by
  intro flat cw
  dsimp only
  intro t fc ok MS db gate
  have fund:=ok.ac8
  obtain⟨d,N⟩:=Gj.us7 K
  obtain⟨dL,NL⟩:=Gj.us7 L
  have selected65:=u.fvF x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,avK⟩:=selected65
  have ct:=x.RG u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.cxN u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.egS u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=ehC ct cap t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.djC N NL (bonus:=bonus) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>jS y (sw hy)) MS costs weighted (by
      dsimp only
      intro y hy
      have sz6:6<=W.card:=by have:=Finset.card_image_le (s:=W) (f:=u.abB);omega
      have hh:=u.uxw x hq ch all sz6 y (sw hy)
      have zz:=back y (sw hy)
      have cnt:=Finset.card_le_card (Finset.sdiff_subset (s:=uff (x.d u.z u.hz.mem).D (u.ac3 y) (u.denom y) v.t)
       (t:=Finset.univ.filter fun i=>g.k i=0))
      clear*-hh zz cnt
      unfold UG.gap at zz
      unfold bdW
      unfold denom at hh cnt
      omega) ok
  obtain⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain⟨t₀,sd,short⟩:=u.fwj N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>jS y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) avK Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  by_cases top:t₀.tier.e=15
  ·exact(t₀.mGh (gift:=0) NL top (.inl (by norm_num)) sd (fun he=>ah3.egf t₀ t recov he) t fc tp (u.biY x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund MS.1 db gate).elim
  have hi:=t₀.tier.high
  have hb:=t₀.tier.bd
  rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hb
  have ba:A.natDegree<=14:=by omega
  obtain⟨m,n⟩:=UG.dx3 flat
  obtain⟨W₀,sw₀,c₀,pk⟩:=u.l9r N hq sub inj sv A a ad ba recov sm (sz76 ba).2 (sz76 ba).1 fund.zlo fund.blo fund.mix fund.ilo fund.thi ct m n cw
  obtain⟨V₀,ss,cs,ps⟩:=u.lMW hq (W:=W) (fun y hy=>(all y hy).mem) (sw₀.trans sw) pk
  rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑Z₀ from sw₀))] at cs
  exact⟨V₀,ss,by omega,ps⟩
end HE.Iu.NO.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 950000
variable {s:pX D}{t:K[X]}
open Ew.Ns ubr.HE.Iu.NO.uez
open DF.acG.acd.afC Gy.Od.ufD
open ucl
open Ef (HV)
section
open Gy.Push (uu9 u8O)
open Ew.Ns.ugI
open ubr.HE.Iu.NO.Equiv
set_option maxHeartbeats 2000000
private theorem byF{D:kA}{r t U:K[X]}{i l c:ℕ}
 (jR:¬ME.UM.uij D r t U i (2560+l+Df D t) c (ME.UM.aCC D))
 (gT:(EuclideanDomain.gcd t (D.gj 0)).natDegree<=t.natDegree):
 820250000*(D.n0:ℤ)+1400000000*((t.natDegree:ℤ)-((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ))+5000000000000+12000000000*(c:ℤ)+2580250000*(Df D t:ℤ)<=
  331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(i:ℤ)+1100000000*(U.natDegree:ℤ)+
  8100000000*(2560+(l:ℤ)+(Df D t:ℤ)) /\
  (105900<=(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ)\/820250000*(D.n0:ℤ)+1400000000*((t.natDegree:ℤ)-((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ))+5040000000000+12000000000*(c:ℤ)+2580250000*(Df D t:ℤ)<=
  331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(i:ℤ)+1100000000*(U.natDegree:ℤ)+
  8100000000*(2560+(l:ℤ)+(Df D t:ℤ))):=by
 unfold ME.UM.uij ME.UM.ce6 at jR
 have nb:(0:ℤ)<=ME.UM.aOK D r t U i:=by unfold ME.UM.aOK;split;exact le_rfl;exact le_max_left _ _
 unfold ME.UM.aCC at jR
 split at jR<;>lia
theorem l7m(hc:cost D<=275000)(piece81:cost D<=272500\/10000<=D.n3)(unpaid:ui1 s)(tp:uh7 D t)(r U:K[X])(i l c ℓ:ℕ)(fine79:121*ℓ<=121*l+D.n0)
  (du:U.natDegree<=r.natDegree)(jG:Df D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)(lm:l<=D.n0)(lim:c<=r.natDegree)(fresh81_elm:ℓ<=D.n0)(fresh81_elp:ℓ<=l+10)
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(Df D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(ME.aO7 D).card+10*(D.n3:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (aIp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:djH s t r U i c ℓ)
  {abu:ℕ→ℕ->Prop}(liftPacket:∀c₂ bonus:ℕ,(u8W s t r U i c ℓ->False) ->
    cNc s t r U i c₂ D.n0 bonus (abu c₂ bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win77:((¬ukC D t (6262*l) 0 0 i 0/\¬blz D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬blz D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\fwC D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c/\bh1 D t r.natDegree l c)))
  (jR:¬ME.UM.uij D r t U i (2560+l+Df D t) c (ME.UM.aCC D)):
  flV D t r.natDegree i r U (decide (r.natDegree+D.n0<=32)) abu l c:=by
 have win:((¬ukC D t (6262*l) 0 0 i 0/\¬blz D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬blz D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\fwC D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c)):=by
  rcases win77 with p|p|⟨lb,pre,_⟩
  ·exact .inl p
  ·exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have fresh81_l71:=unpaid.che.2
 have a4H:=unpaid.a4H
 obtain⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,_,_,hotCold78,_,direct76,c80⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain⟨_,_,a0,_,e0,_⟩:=tp.att
 have ht:=ubr.HE.Iu.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Df D t+160568235*t.natDegree+176824320*i+81673*(6262*l)<=
   32023969065349+120384304*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   218679125*Df D t+148440476*t.natDegree+159122765*i+81673*(6262*l)<=
   32023969065349+120384304*(D.n3:ℤ)/\c=r.natDegree) \/
   (r.natDegree+D.n0<=32/\36<=r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Df D t+160568235*t.natDegree+176824320*i+81673*(6262*l+10240*r.natDegree-8192*c)<=
   32023969065349+120384304*(D.n3:ℤ)+6555046127+660427630*r.natDegree) \/
   (33<=r.natDegree+D.n0/\36<=r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*Df D t+160568235*t.natDegree+176824320*i+81673*(6262*l+8880*r.natDegree-7104*c)<=
   32023969065349+120384304*(D.n3:ℤ)+4872183446+555046127*r.natDegree):=by
  clear*-win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,QZ,alt⟩
  ·apply Or.inl
   unfold ukC ueX.UG.ugR at s
   norm_num at s
   exact⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold ukC ueX.UG.ugR at s
   norm_num at s
   exact⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold ukC ueX.UG.ugR at QZ
  by_cases tier:r.natDegree+D.n0<=32
  ·apply Or.inr;apply Or.inr;apply Or.inl;refine⟨by omega,by omega,?_⟩
   norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at QZ
   omega
  ·apply Or.inr;apply Or.inr;apply Or.inr;refine⟨by omega,by omega,?_⟩
   norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at QZ
   omega
 have tags:(ac7 D).card<=Ef.HV D+D.n3:=by
  unfold Ef.HV n3
  rw[<-urY]
  have sub:ac7 D⊆ujU D∪Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact(Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Df D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+81673*(6262*(l:ℤ))<=
   32023969065349+120384304*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+2298235*(((ac7 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(Df D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+81674*(6262*(l:ℤ))<=32026389668945+120384519*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+218679125*(Df D t:ℤ)+148440476*(t.natDegree:ℤ)+159122765*(i:ℤ)+81673*(6262*(l:ℤ))<=
   32023969065349+120384304*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+2298235*(((ac7 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+217246502*(Df D t:ℤ)+148387888*(t.natDegree:ℤ)+159070331*(i:ℤ)+81674*(6262*(l:ℤ))<=32026389668945+120384519*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.W_F:ℤ)-5242874)+188713985*(D.n0:ℤ)+121484758*(D.n1:ℤ)-107153680*(D.n3:ℤ)+4750906*(((ac7 D).card:ℤ)-(D.n3:ℤ))-6613253*((denominator (D.gj 2)).natDegree:ℤ)+
   92028*(2800*(l:ℤ)-1400*(D.n0:ℤ)+min (4105*(r.natDegree:ℤ)) 43687500-3284*(c:ℤ))+59898830*(Df D t:ℤ)-279541590*(r.natDegree:ℤ)<=30220384503303/\(
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<=(r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+2298235*(((ac7 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(Df D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+10240*(r.natDegree:ℤ)-8192*(c:ℤ))<=32026389668945+120384519*(D.n3:ℤ)+9362682251+660566222*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<=(r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+2298235*(((ac7 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(Df D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+8880*(r.natDegree:ℤ)-7104*(c:ℤ))<=32026389668945+120384519*(D.n3:ℤ)+8807519647+555162605*(r.natDegree:ℤ)) \/
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+223678764711<=712170*((D.W_F:ℤ)-5242874)+720783*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(Df D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Df D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+12004*(r.natDegree:ℤ)-9956*(c:ℤ))<=32023969065349+120384304*(D.n3:ℤ)+7618741934+673977617*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+223678764711<=712170*((D.W_F:ℤ)-5242874)+720783*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(Df D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(Df D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+10644*(r.natDegree:ℤ)-8868*(c:ℤ))<=32023969065349+120384304*(D.n3:ℤ)+7052307931+566434003*(r.natDegree:ℤ)))):=by
  clear*-win77 lo lim tags
  rcases win77 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨QZ,alt⟩,no77⟩
  ·apply Or.inl
   unfold ukC ueX.UG.ugR at s
   unfold blz ueX.UG.aA3.ugR at ea
   norm_num at s ea
   exact⟨by omega,by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold ukC ueX.UG.ugR at s
   unfold blz ueX.UG.aA3.ugR at ea
   norm_num at s ea
   exact⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  ·unfold bh1 at no77
   clear*-tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with alt|⟨aeE,alt⟩
  ·clear QZ
   unfold blz ueX.UG.aA3.ugR at alt
   by_cases tier:r.natDegree+D.n0<=32
   ·apply Or.inl;refine⟨by omega,by omega,?_⟩
    norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at alt
    omega
   ·apply Or.inr;apply Or.inl;refine⟨by omega,by omega,?_⟩
    norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at alt
    omega
  ·clear QZ
   unfold cUS at aeE
   unfold ukC ueX.UG.ugR at alt
   by_cases tier:r.natDegree+D.n0<=32
   ·apply Or.inr;apply Or.inr;apply Or.inl;refine⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at alt
    omega
   ·apply Or.inr;apply Or.inr;apply Or.inr;refine⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [DC.adz.ufI,DC.adz.ue2,rn,tier] at alt
    omega
 have p:=l3t (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (by rw[nc];exact c80) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) a4H (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact hotCold78) (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];exact direct76) (by rw[nc];exact gx) (by exact_mod_cast hc)
 have GO:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
   (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
  refine⟨?_,.inl ?_,?_⟩
  ·simp only[bEV,mul_zero,add_zero]
   exact_mod_cast p.1
  ·have mid:=p.2.1
   clear*-mid
   omega
  ·exact_mod_cast p.2.2
 have cash:=mgr (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card fresh81_l71 a4H
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT))
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
 have cuts:=ljk (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.cRG D)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
 obtain⟨tlo,thi,blo,zlo,ilo,mix,room65,a2o,bound,time⟩:=cash
 have fund:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear*-room65;omega⟩
 have rd:bdu s r t U i c ℓ:=
  ⟨fresh81_elm,du,fund,by clear*-a2o debit;omega,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain⟨j,MS⟩:=u8O (cost D) ((ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):ℤ) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine⟨by exact_mod_cast j,?_⟩
  push_cast at MS ⊢
  exact MS
 have blocked:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd price₀ lim GO
 by_cases ng:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
   (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 ·exact(extra f fc rd price₀ lim ng).elim
 have pair:=l9C (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by exact_mod_cast fine79) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.cRG D)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) a4H (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc) (by clear*-piece81;omega)
   aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) fresh81_l71 (by
    intro mid
    apply ng
    refine⟨GO.1,.inr ?_,GO.2.2⟩
    simp only[bOa,mul_zero,add_zero,if_true]
    exact_mod_cast mid) (by
    intro mid
    apply ng
    refine⟨GO.1,.inl ?_,GO.2.2⟩
    exact_mod_cast mid)
 obtain⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have wk73:cUS D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine⟨GO.1,.inl ?_,GO.2.2⟩
  unfold cUS at bad73
  clear*-bad73 n fresh81_elm
  omega
 refine⟨⟨bd,wk73⟩,by exact_mod_cast cp,?_,?_⟩
 ·unfold ukC ueX.UG.ugR
  clear*-ok n bd lim
  by_cases tier:r.natDegree+D.n0<=32
  ·simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_true tier,if_true]
   split_ifs<;>lia
  simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_false tier,Bool.false_eq_true,if_false]
  split_ifs<;>lia
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  unfold ukC ueX.UG.ugR at fail
  clear*-fail n bd lim₂
  by_cases tier:r.natDegree+D.n0<=32
  ·simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_true tier,if_true] at fail
   split_ifs at fail ⊢<;>lia
  simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at fail
  split_ifs at fail ⊢<;>lia) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have lim₀:=ord₀.trans lim₂
  unfold ukC ueX.UG.ugR at fail₀
  clear*-fail₀ n bd lim₀
  by_cases tier:r.natDegree+D.n0<=32
  ·simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_true tier,if_true] at fail₀
   split_ifs at fail₀ ⊢<;>lia
  simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at fail₀
  split_ifs at fail₀ ⊢<;>lia)
 refine⟨?_,?_⟩
 ·obtain⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:5087647629+41100*D.n3+5100*(off s).card+202775*i+277338*r.natDegree+52022*U.natDegree+
     354475*t.natDegree+61622*(EuclideanDomain.gcd t (D.gj 0)).natDegree+212144*D.n0+212144*Df D t+1500*(ME.aO7 D).card <
     21453*cost D+21906*D.n1+383976*c₀+25106*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-c₀))/8):=by
    clear*-reserve₂ debit lm₂ ord₀ bd
    omega
  refine liftPacket c₀ _ blocked f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  ·obtain⟨j,MS⟩:=u8O (cost D) ((ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):ℤ) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine⟨by exact_mod_cast j,?_⟩
   push_cast at MS ⊢
   exact MS
  ·unfold dhb
   exact_mod_cast gate₁₅
 ·intro pos
  have hh:(2192129485+13554987*(r.natDegree:ℤ)+144071172*(c₂:ℤ)<=144071172*(r.natDegree:ℤ)):=by
   apply sep
   unfold ukC ueX.UG.ugR at pos
   clear*-pos n bd lim₂
   by_cases tier:r.natDegree+D.n0<=32
   ·simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_true tier,if_true] at pos
    split_ifs at pos<;>lia
   simp only[DC.adz.ufI,DC.adz.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  exact_mod_cast hh
end
section
open Gy.Push (uu9 u8O)
open Ew.Ns.ugI
open ubr.HE.Iu.NO.Equiv
set_option maxHeartbeats 12500000
private theorem fQX(w l b c:ℕ)(le:c<=b):
 Jet80.DJ w l c b=(↑(5580*l+bAB w b c:ℕ):ℤ):=by
 unfold Jet80.DJ bAB
 have h:4*Jet80.PI w*c<=5*Jet80.PI w*b:=Nat.mul_le_mul (by omega) le
 rw[Nat.cast_add,Nat.cast_sub h]
 push_cast
 ring
private theorem fTk(w l b c:ℕ)(le:c<=b):
 Jet80.lift w l c b=(↑(5580*l+aZB w b c:ℕ):ℤ):=by
 unfold Jet80.lift Jet80.DJ aZB
 have h:(4*Jet80.PI w+2*Jet80.rate w)*c<=(5*Jet80.PI w+2*Jet80.rate w)*b:=Nat.mul_le_mul (by omega) le
 rw[Nat.cast_add,Nat.cast_sub h]
 push_cast
 ring
private theorem bFF(n l:ℕ):
 min n (l+min 10 (n/121))<=l+10 /\
 121*min n (l+min 10 (n/121))<=121*l+n:=by omega
theorem l7n(hc:272500<=cost D)(unpaid:ui1 s)(tp:uh7 D t)(r U:K[X])(i l c ℓ:ℕ)(fine79:121*ℓ<=121*l+D.n0)
  (du:U.natDegree<=r.natDegree)(jG:Df D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)(lm:l<=D.n0)(lim:c<=r.natDegree)(fresh81_elm:ℓ<=D.n0)(fresh81_elp:ℓ<=l+10)
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(Df D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(ME.aO7 D).card+10*(D.n3:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (aIp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:djH s t r U i c ℓ)
  {abu:ℕ→ℕ->Prop}(liftPacket:∀c₂ bonus:ℕ,(u8W s t r U i c ℓ->False) ->
    cNc s t r U i c₂ D.n0 bonus (abu c₂ bonus))
  (qual:ℕ→ℕ->Prop)
  (dNZ:36<r.natDegree->c<r.natDegree->dCA D t r.natDegree i r U (fun l c=>c<=r.natDegree/\qual l c))
  (packetProof:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+min 10 (D.n0/121))->
    ∀c bonus:ℕ,(ubr.HE.Iu.NO.Equiv.u8W s t r U i limit ℓ->False) ->
    ubr.HE.Iu.NO.Equiv.cNc s t r U i c D.n0 bonus (abu c bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win77:((¬ukD D t (5580*l) 0 0 i 0/\¬bgI D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬bgI D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\fwD D t r.natDegree i false l c/\(false=false->bh1 D t r.natDegree l c))))
  (jR:¬ME.UM.uij D r t U i (2560+l+Df D t) c (ME.UM.aCC D)):
  flW D t r.natDegree i r U false abu l c:=by
 have win:((¬ukD D t (5580*l) 0 0 i 0/\¬bgI D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬bgI D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\fwD D t r.natDegree i false l c)):=by
  rcases win77 with p|p|⟨lb,pre,_⟩
  ·exact .inl p
  ·exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have a4H:=unpaid.a4H
 obtain⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,mu74,_,hotRow75,tagRow76,direct76,_⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain⟨_,_,a0,_,e0,_⟩:=tp.att
 have ht:=ubr.HE.Iu.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*Df D t+206130184*t.natDegree+226996932*i+91946*(5580*l)<=
   31962990000000+121346493*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   240849054*Df D t+190561562*t.natDegree+204273130*i+91946*(5580*l)<=
   31962990000000+121346493*(D.n3:ℤ)/\c=r.natDegree) \/
   (236000<=((D.W_F:ℤ)-5242874)/\36<=r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*Df D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31962990000000+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree) \/
   (((D.W_F:ℤ)-5242874)<=236000/\36<=r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*Df D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31962990000000+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree):=by
  clear*-win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,QZ,alt⟩
  ·apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   norm_num at s
   exact⟨by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   norm_num at s
   exact⟨by omega,by omega⟩
  have rn:r.natDegree≠0:=by omega
  clear alt
  unfold ukD ueX.uiv.ugR at QZ
  by_cases tier:236000<=(D.W_F:ℤ)-5242874
  ·apply Or.inr;apply Or.inr;apply Or.inl;refine⟨by omega,by omega,?_⟩
   norm_num [DC.ufN.ufI,DC.ufN.ue2,rn] at QZ
   omega
  ·apply Or.inr;apply Or.inr;apply Or.inr;refine⟨by omega,by omega,?_⟩
   norm_num [DC.ufN.ufI,DC.ufN.ue2,rn] at QZ
   omega
 have tags:(ac7 D).card<=Ef.HV D+D.n3:=by
  unfold Ef.HV n3
  rw[<-urY]
  have sub:ac7 D⊆ujU D∪Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact(Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(Df D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31962990000000+121346493*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+3650301*(((ac7 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(Df D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+93922*(5580*(l:ℤ))<=32114126238144+118866745*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+230849054*(Df D t:ℤ)+190561562*(t.natDegree:ℤ)+204273130*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31962990000000+121346493*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+3650301*(((ac7 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+208910870*(Df D t:ℤ)+139072641*(t.natDegree:ℤ)+149096615*(i:ℤ)+93922*(5580*(l:ℤ))<=32114126238144+118866745*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.W_F:ℤ)-5242874)+188713985*(D.n0:ℤ)+121484758*(D.n1:ℤ)-107153680*(D.n3:ℤ)+4750906*(((ac7 D).card:ℤ)-(D.n3:ℤ))-6613253*((denominator (D.gj 2)).natDegree:ℤ)+
   92028*(2800*(l:ℤ)-1400*(D.n0:ℤ)+min (4105*(r.natDegree:ℤ)) 43687500-3284*(c:ℤ))+59898830*(Df D t:ℤ)-279541590*(r.natDegree:ℤ)<=30220384503303/\(
   (36<=(r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+3650301*(((ac7 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(Df D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+
   93922*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))<=32114126238144+118866745*(D.n3:ℤ)+7915078255+607835086*(r.natDegree:ℤ)) \/
   (36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+223678764711<=712170*((D.W_F:ℤ)-5242874)+720783*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(Df D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(Df D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+
   91946*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))<=31962990000000+121346493*(D.n3:ℤ)+5571797544+542502890*(r.natDegree:ℤ)))):=by
  clear*-win77 lo lim tags
  rcases win77 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨QZ,alt⟩,no77⟩
  ·apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold bgI ueX.uiv.aA3.ugR at ea
   norm_num at s ea
   exact⟨by omega,by omega,by omega⟩
  ·apply Or.inr;apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold bgI ueX.uiv.aA3.ugR at ea
   norm_num at s ea
   exact⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  ·specialize no77 rfl
   unfold bh1 at no77
   clear*-tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with ⟨alt,_⟩|⟨aeE,alt⟩
  ·clear QZ
   unfold bgI ueX.uiv.aA3.ugR at alt
   apply Or.inl
   norm_num [DC.ufN.ufI,DC.ufN.ue2,rn] at alt
   exact⟨by omega,by omega⟩
  ·clear alt
   unfold cUT at aeE
   unfold ukD ueX.uiv.ugR at QZ
   apply Or.inr
   norm_num [DC.ufN.ufI,DC.ufN.ue2,rn] at QZ
   exact⟨by omega,by omega,by omega,by omega⟩
 have p:=l3u (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) a4H (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact hotRow75) (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];exact tagRow76) (by rw[nc];exact direct76)
   (by rw[nc];exact gx) (by exact_mod_cast hc)
 have cash:=mgs (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by exact_mod_cast fine79) a4H
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail) (by rw[nc];exact mu74)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT))
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
 have cuts:=ljl (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.cRG D)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
 obtain⟨tlo,thi,blo,zlo,ilo,mix,room65,a2o,bound,time⟩:=cash
 have fund:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear*-room65;omega⟩
 have rd:bdu s r t U i c ℓ:=
  ⟨fresh81_elm,du,fund,by clear*-a2o debit;omega,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain⟨j,MS⟩:=u8O (cost D) ((ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):ℤ) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine⟨by exact_mod_cast j,?_⟩
  push_cast at MS ⊢
  exact MS
 by_cases ng:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
   (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 ·exact(extra f fc rd price₀ lim ng).elim
 have pair:=l9D (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by exact_mod_cast fine79) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.cRG D)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) a4H (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
   aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact mu74) (by
    intro mid
    apply ng
    refine⟨?_,.inr ?_,?_⟩
    ·simp only[bEV,mul_zero,add_zero]
     exact_mod_cast p.1
    ·simp only[bOa,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    ·exact_mod_cast p.2) (by
    intro mid
    apply ng
    refine⟨?_,.inl ?_,?_⟩
    ·simp only[bEV,mul_zero,add_zero]
     exact_mod_cast p.1
    ·exact_mod_cast mid
    ·exact_mod_cast p.2)
 dsimp only at pair
 obtain⟨db,cp,bHH,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have ok':aXh D t r.natDegree i (5580*l+aZB (aXc D t r.natDegree i) r.natDegree c):=by
  clear*-ok n lim
  rw[fTk _ _ _ _ lim,n] at ok
  exact ok
 have cover':ery D t r.natDegree i:=by rw[n] at bHH;exact bHH
 have zero:¬ukD D t 0 0 0 i 0:=by
  rcases win with ⟨_,h⟩|⟨_,h⟩|⟨_,_,⟨_,h⟩|⟨_,h⟩⟩
  ·omega
  ·omega
  ·exact h
  exact(h ok').elim
 have half76:=jdP (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by exact_mod_cast fine79)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast fresh81_elp) (by exact_mod_cast fresh81_elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) a4H (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear*-ht rt;unfold uhK;lia)
   (by rw[nc];exact(byF jR gT).1)
   (by rw[nc];clear*-g;lia) (by exact_mod_cast hc)
   aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact mu74) (by
    unfold ukD ueX.uiv.ugR at zero
    norm_num at zero
    clear*-n zero
    omega) db cp (by
    clear*-gx nc db cp ok' win77 tags
    rw [<-nc] at gx
    rcases gx with ⟨_,_,sm⟩|⟨_,_,full⟩|⟨_,⟨_,pay79⟩|⟨_,_,_,low79⟩⟩
    ·exact(not_lt_of_ge sm db).elim
    ·exact(ne_of_lt cp full).elim
    ·exact pay79
    ·rcases win77 with ⟨_,sm⟩|⟨_,full⟩|⟨_,⟨_,⟨no,_⟩|⟨_,np⟩⟩,_⟩
     ·omega
     ·omega
     ·unfold bgI ueX.uiv.aA3.ugR at no
      have rn:r.natDegree≠0:=by omega
      norm_num [DC.ufN.ufI,DC.ufN.ue2,rn] at no
      clear*-no nc cp tags
      have lo:=D.hWF_lo
      norm_num[wY] at lo
      omega
     ·exact(np ok').elim) (by
    intro mid
    apply ng
    refine⟨?_,.inr ?_,?_⟩
    ·simp only[bEV,mul_zero,add_zero]
     exact_mod_cast p.1
    ·simp only[bOa,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    ·exact_mod_cast p.2)
 have auxPkt77:∀c₂ bonus:ℕ,cNc s t r U i c₂ D.n0 bonus (abu c₂ bonus):=by
  intro c₂ bonus
  rcases half76 with half76|second
  ·have GO:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
     (denominator (D.gj 2)).natDegree (ac7 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
    refine⟨?_,.inr ?_,?_⟩
    ·simp only[bEV,mul_zero,add_zero]
     exact_mod_cast p.1
    ·simp only[bOa,mul_zero,add_zero,if_true]
     clear*-half76
     omega
    ·exact_mod_cast p.2
   have blocked:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd price₀ lim GO
   exact liftPacket c₂ bonus blocked
  have choose80:∃l₁ c₁:ℕ,l₁<=D.n0/\(c₁<=r.natDegree/\qual l₁ c₁)/\
    ¬ME.UM.uij D r t U i (2560+l₁+Df D t) c₁ (ME.UM.aCC D) /\
    dtg (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ((min D.n0 (l₁+min 10 (D.n0/121)):ℕ):ℤ)
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card:=by
   obtain⟨l₁,c₁,lm₁,⟨lim₁,qual₁⟩,bad₁,cheap₁⟩:=dNZ bd (by exact_mod_cast cp) none
   let ℓ₁:=min D.n0 (l₁+min 10 (D.n0/121))
   have elm₁:ℓ₁<=D.n0:=min_le_left _ _
   have elp₁:ℓ₁<=l₁+10:=(bFF D.n0 l₁).1
   have fsp₁:121*ℓ₁<=121*l₁+D.n0:=(bFF D.n0 l₁).2
   obtain⟨l₂,c₂,lm₂,⟨lim₂,qual₂⟩,bad₂,cheap₂⟩:=dNZ bd (by exact_mod_cast cp) (some false)
   let ℓ₂:=min D.n0 (l₂+min 10 (D.n0/121))
   have elm₂:ℓ₂<=D.n0:=min_le_left _ _
   have elp₂:ℓ₂<=l₂+10:=(bFF D.n0 l₂).1
   have fsp₂:121*ℓ₂<=121*l₂+D.n0:=(bFF D.n0 l₂).2
   obtain⟨l₃,c₃,lm₃,⟨lim₃,qual₃⟩,bad₃,cheap₃⟩:=dNZ bd (by exact_mod_cast cp) (some true)
   let ℓ₃:=min D.n0 (l₃+min 10 (D.n0/121))
   have elm₃:ℓ₃<=D.n0:=min_le_left _ _
   have elp₃:ℓ₃<=l₃+10:=(bFF D.n0 l₃).1
   have fsp₃:121*ℓ₃<=121*l₃+D.n0:=(bFF D.n0 l₃).2
   have ch:=second l₁ c₁ ℓ₁ (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
     (Int.natCast_nonneg _) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
     (by exact_mod_cast elm₁) (by exact_mod_cast elp₁) (by exact_mod_cast fsp₁) (by
      unfold ukD ueX.uiv.ugR at cheap₁
      norm_num [DC.ufN.brq,DC.ufN.bAE] at cheap₁
      clear*-cheap₁ n lim₁ bd
      omega)
     l₂ c₂ ℓ₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂)
     (Int.natCast_nonneg _) (by exact_mod_cast lim₂) (Int.natCast_nonneg _)
     (by exact_mod_cast elm₂) (by exact_mod_cast elp₂) (by exact_mod_cast fsp₂) (by
      unfold ukD ueX.uiv.ugR at cheap₂
      norm_num [DC.ufN.brq,DC.ufN.bAE] at cheap₂
      clear*-cheap₂ n lim₂ bd
      omega)
     l₃ c₃ ℓ₃ (Int.natCast_nonneg _) (by exact_mod_cast lm₃)
     (Int.natCast_nonneg _) (by exact_mod_cast lim₃) (Int.natCast_nonneg _)
     (by exact_mod_cast elm₃) (by exact_mod_cast elp₃) (by exact_mod_cast fsp₃) (by
      unfold ukD ueX.uiv.ugR at cheap₃
      norm_num [DC.ufN.brq,DC.ufN.bAE] at cheap₃
      clear*-cheap₃ n lim₃ bd
      omega)
   rcases ch with paid|paid|paid
   ·exact⟨l₁,c₁,lm₁,⟨lim₁,qual₁⟩,bad₁,paid⟩
   ·exact⟨l₂,c₂,lm₂,⟨lim₂,qual₂⟩,bad₂,paid⟩
   ·exact⟨l₃,c₃,lm₃,⟨lim₃,qual₃⟩,bad₃,paid⟩
  obtain⟨l₁,c₁,lm₁,⟨lim₁,qual₁⟩,bad₁,aW8⟩:=choose80
  let ℓ₁:=min D.n0 (l₁+min 10 (D.n0/121))
  have elm₁:ℓ₁<=D.n0:=min_le_left _ _
  have elp₁:ℓ₁<=l₁+10:=(bFF D.n0 l₁).1
  change dtg (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card at aW8
  obtain⟨past77,reserve80,gate13,gate15,mid77⟩:=aW8
  have cash:=iul (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card a4H
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp₁) (by exact_mod_cast elm₁)
    cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail) (by rw[nc];exact mu74)
    (by rw[nc];clear*-ht rt;unfold uhK;lia)
    (by rw[nc];exact(byF bad₁ gT))
    thi past77 (by exact_mod_cast hc) reserve80
  have cuts:=iuj (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (Df D t) (denominator (D.gj 2)).natDegree (ac7 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.cRG D)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp₁) (by exact_mod_cast elm₁)
    cap aIp (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail)
    (by rw[nc];clear*-ht rt;unfold uhK;lia)
    (by rw[nc];exact(byF bad₁ gT).1)
    thi past77 (by exact_mod_cast hc)
  obtain⟨tlo,thi,blo,zlo,ilo,mix,room65,a2o,bound,time⟩:=cash
  have fund:uol (cost D) r.natDegree t.natDegree i:=
   ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
    by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear*-room65;omega⟩
  have rd:bdu s r t U i c₁ ℓ₁:=
   ⟨elm₁,du,fund,by clear_value ℓ₁;clear*-a2o debit;omega,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
  have price₀:uu9 (cost D) (ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ₁
       (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁:=by
   obtain⟨j,MS⟩:=u8O (cost D) ((ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):ℤ) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) ℓ₁
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ cuts
   refine⟨by exact_mod_cast j,?_⟩
   push_cast at MS ⊢
   exact MS
  have GO:bY6 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (Df D t)
    (denominator (D.gj 2)).natDegree (ac7 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ (max c₁ (r.natDegree-r.natDegree/2)):=by
   refine⟨?_,.inr ?_,?_⟩
   ·simp only[bEV,mul_zero,add_zero]
    exact_mod_cast gate13
   ·simp only[bOa,mul_zero,add_zero,if_true]
    clear_value ℓ₁;clear*-mid77
    omega
   ·exact_mod_cast gate15
  exact packetProof l₁ c₁ ℓ₁ qual₁ rfl c₂ bonus (fun r0=>r0 f fc rd price₀ lim₁ GO)
 have wk73:cUT D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine⟨?_,.inl ?_,by exact_mod_cast p.2⟩
  ·simp only[bEV,mul_zero,add_zero]
   exact_mod_cast p.1
  unfold cUT at bad73
  clear*-bad73 n fresh81_elm
  omega
 refine⟨⟨bd,wk73,rfl,cover'⟩,by exact_mod_cast cp,ok',?_⟩
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (by
  unfold ukD ueX.uiv.ugR at zero
  norm_num at zero
  clear*-n zero
  omega) (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  clear*-fail lim₂ n
  rw[fQX _ _ _ _ lim₂,n]
  exact fail) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  clear*-fail₀ n lim₂ ord₀
  have he:=fQX (aXc D t r.natDegree i) 0 _ _ (ord₀.trans lim₂)
  rw[Nat.cast_zero] at he
  unfold aXc at he
  rw[n,he]
  intro yes
  exact fail₀ (aXh.mono (by simp only[mul_zero,zero_add];exact Nat.le_add_left _ _) yes))
 refine⟨?_,?_⟩
 ·obtain⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:5087647629+41100*D.n3+5100*(off s).card+202775*i+277338*r.natDegree+52022*U.natDegree+
     354475*t.natDegree+61622*(EuclideanDomain.gcd t (D.gj 0)).natDegree+212144*D.n0+212144*Df D t+1500*(ME.aO7 D).card <
     21453*cost D+21906*D.n1+383976*c₀+25106*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-c₀))/8):=by
    clear*-reserve₂ debit lm₂ ord₀ bd
    omega
  refine auxPkt77 c₀ _ f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  ·obtain⟨j,MS⟩:=u8O (cost D) ((ProximityPrize.SubmissionBinaryLower.Ew.Ns.ugI.aDB D):ℤ) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (Df D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine⟨by exact_mod_cast j,?_⟩
   push_cast at MS ⊢
   exact MS
  ·unfold dhb
   exact_mod_cast gate₁₅
 ·intro pos
  clear*-sep n pos bd lim₂
  rw[fTk _ _ _ _ lim₂,n] at sep
  apply sep
  unfold ukD ueX.uiv.ugR at pos
  norm_num [DC.ufN.ufI,DC.ufN.ue2,show r.natDegree≠0 by omega] at pos
  omega
end
section
theorem lhi(unpaid:ui1 s)(tp:uh7 D t)
  (r U:K[X])(i:ℕ)(du:U.natDegree<=r.natDegree)(jG:Df D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (qual:ℕ→ℕ->Prop)(H:uj3 D i)
  (extra:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+min 10 (D.n0/121))->
   ubr.HE.Iu.NO.Equiv.djH s t r U i limit ℓ)
  (abu:ℕ→ℕ->Prop)
  (packetProof:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+min 10 (D.n0/121))->
    ∀c bonus:ℕ,(ubr.HE.Iu.NO.Equiv.u8W s t r U i limit ℓ->False) ->
    ubr.HE.Iu.NO.Equiv.cNc s t r U i c D.n0 bonus (abu c bonus))
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(Df D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(ME.aO7 D).card+10*(D.n3:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (aIp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(Df D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=122083/\emn D t r.natDegree U.natDegree i r U (fun l c=>c<=r.natDegree/\qual l c) false abu:=by
 have split81:(cost D<=275000/\(cost D<=272500\/10000<=D.n3))\/(272500<=cost D/\(275000<=cost D\/D.n3<=10000)):=by clear * - D;omega
 rcases split81 with ⟨hc,pc81⟩|⟨hc,pc81⟩
 ·obtain⟨ct,rm,sm,few,active⟩:=uks hc pc81 unpaid tp r U i jG H cap
  refine⟨ct,rm.trans (by decide),sm,few,.inl ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc win
  obtain⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+min 10 (D.n0/121))
  have fresh81_elm:ℓ<=D.n0:=min_le_left _ _
  have fresh81_elp:ℓ<=l+10:=(bFF D.n0 l).1
  apply or_iff_not_imp_left.mpr
  intro jR
  exact l7m hc pc81 unpaid tp r U i l c ℓ (bFF D.n0 l).2 du jG H lm lim fresh81_elm fresh81_elp debit aIp (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) cap win jR
 ·obtain⟨ct,rm,sm,few,active⟩:=lgd hc pc81 unpaid tp r U i jG H cap
  refine⟨ct,rm,sm,few,.inr ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc dNZ win
  obtain⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+min 10 (D.n0/121))
  have fresh81_elm:ℓ<=D.n0:=min_le_left _ _
  have fresh81_elp:ℓ<=l+10:=(bFF D.n0 l).1
  apply or_iff_not_imp_left.mpr
  intro jR
  exact l7n hc unpaid tp r U i l c ℓ (bFF D.n0 l).2 du jG H lm lim fresh81_elm fresh81_elp debit aIp (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) qual dNZ packetProof cap win jR
