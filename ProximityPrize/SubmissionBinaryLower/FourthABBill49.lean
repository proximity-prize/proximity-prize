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
set_option maxRecDepth 16000
theorem uDA4 (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (low71:1000000*t+2446384*n+1223102*m-1143624*v-74742*τ<296088000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291205000000)
  (pn:0<= n) (pm:0<= m) (pv:0<= v) (hb:0<= b) (hu:0<= u) (hz:0<= z) (hi:0<= i) (ha:0<= a) (ai:a<=i)
  (jp:0<= J) (jt:J<= z) (ln:0<= l) (lm:l<= n) (gn:0<= limit) (hp:0<= hG)
  (ql:ℓ<=l+10) (qn:ℓ<= n)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG<=7*t-2097166+8*(n+m))
  (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG<=7*t-2097166+8*(n+m))
  (on0:0<=o) (hz0:hG<=z) (rl:limit<=b) (ml:0≤ℓ) (tn:0<=tags) (jm:J<=m) (sh:1000*t+1300*(2*n+m)<=318958000+1197*v)
  (sh41:1000*t+1278*(2*n+m)<=317877000+1210*v)
  (du:u<= b) (jG:J<= hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295979000000)
  (dτ:τ+4*z+4*i+a<= t)
  (bad:820250000*n+1400000000*(z-hG)+5000000000000+12000000000*limit+2580250000*J<=
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2401+l+J))
  (gate:(100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+81673*(6262*l)<=
   31845600000000+120384304*v/\b<=36) \/
   (100000000*t+138298658*n+129266102*m+218679125*J+148440476*z+159122765*i+81673*(6262*l)<=
   31845600000000+120384304*v/\limit=b) \/
   (b+n<=32/\36<= b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+10240*b-8192*limit)<= 31845600000000+120384304*v+6555046127+660427630*b) \/
   (33<=b+n/\36<= b/\100000000*t+138298658*n+129266102*m+251046638*J+160568235*z+176824320*i+
   81673*(6262*l+8880*b-7104*limit)<= 31845600000000+120384304*v+4872183446+555046127*b)) (cold:t<=261600):
  171000<=t/\t<=374000/\b<=10665/\z<=4965/\i<=4845/\b+z<=10665/\4*b+17*z+13*i+165000<=t/\
  4579650000+39400*v+5050*o+202775*i+285418*b+54042*u+
    354475*z+63642*hG+216184*ℓ+216184*J<19433*t+17866*m+400136*limit+21066*n/\
  21*(ℓ+J)+8*(u+z)+2*z+4<=142300/\
  21*(ℓ+J)+8*(u+z)+2*z+4+t+4*n+2*m+2*J+4*b+u+z<=480737/\
  7085000+4*n+2*m+2*J+4*b+u+z<=7147740+t/\
  t+2*(4*n+2*m+2*J+4*b+u+z)+4*b+17*z+i<=663917:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith
private theorem uDA5base (t n m v b u z i a J τ tags ℓ hG limit l o:ℤ)
  (mu74:1000000*t+2297518*n+1148640*m-1098530*v-95867*τ<287460*1000000)
  (mu:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291205000000)
  (P:ℤ) (P0:0≤P)
  (bonus:1021*(t-235681-4*b-u-hG+3*(n+m+J)-(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG))≤2042*P)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a) (ai:a≤ i)
  (jp:0≤ J) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ limit) (hp:0≤ hG)
  (ql:ℓ≤l+10) (qn:ℓ≤ n)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
  (wide:12*b+7*u+18*z+18*i+2*a+10*v+o+5*J+5*hG≤7*t-2097166+8*(n+m))
  (on0:0≤o) (hz0:hG≤z) (rl:limit≤b) (ml:0≤ℓ) (tn:0≤tags) (jm:J≤m) (sh:1000*t+1300*(2*n+m)≤318958000+1197*v)
  (sh41:1000*t+1278*(2*n+m)≤317877000+1210*v)
  (du:u≤ b) (jG:J≤ hG)
  (tl:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(tags-v)<295979000000)
  (dτ:τ+4*z+4*i+a≤ t)
  (bad:820250000*n+1400000000*(z-hG)+5000000000000+12000000000*limit+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+
    8100000000*(2401+l+J))
  (gate:(100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*(5580*l)≤
   31804760000000+121346493*v∧b≤36) ∨
   (100000000*t+130003752*n+125922976*m+230849054*J+190561562*z+204273130*i+91946*(5580*l)≤
   31804760000000+121346493*v∧limit=b) ∨
   (236000≤t∧36≤ b∧100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
   91946*(5580*l+8210*b-6568*limit)≤ 31804760000000+121346493*v+5571797544+542502890*b) ∨
   (t≤236000∧36≤ b∧100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+
   91946*(5580*l+8210*b-6568*limit)≤ 31804760000000+121346493*v+5571797544+542502890*b)) (hot:261600≤t):
  t≤374000∧z≤4965∧i≤4845:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨ht,h,g⟩|⟨ht,h,g⟩
  all_goals refine ⟨?_,?_,?_⟩<;>linarith

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 1200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
open ugW
local notation "L₀" => AlgebraicClosure K
theorem uC97 (ct:ChartNative47 D) (E:K[X])
  (div:∀B:K[X],E∣liftC D B 1):IsUnit E:=by
 apply isCoprime_zero_right.mp
 apply (zcop _ _).mpr
 intro ξ
 left
 intro ex
 have vanish (B:K[X]):zmap ξ (D.f0.eval B+B.derivative*D.f1.eval B)=0:=by
  obtain ⟨W,h⟩:=div B
  rw[cOne] at h
  rw[h,map_mul,ex,zero_mul]
 have van (B:K[X]):=vanish B
 simp only[map_add,map_mul,<-eval_map_apply] at van
 have fz:D.f0.map (zmap ξ)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
   (algebraMap K L₀).injective
  .intro a
   have c:=van (C a)
   rw[derivative_C,map_zero,zero_mul,add_zero] at c
   rwa [show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  .exact lt_of_le_of_lt (natDegree_map_le.trans D.uj0)
    (by rw[BF64.card_ext3];decide)
 apply (nat_prim ct ξ).resolve_left (not_not.mpr fz)
 let f:K-> L₀:=fun a=> zmap ξ X+algebraMap K L₀ a
 have inj:Function.Injective f:=fun a b e=>(algebraMap K L₀).injective (add_left_cancel e)
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
 .intro a
  have c:=van (X+C a)
  rw[derivative_add,derivative_X,derivative_C,add_zero,map_one,fz,eval_zero,
   one_mul,zero_add,map_add,show zmap ξ (C a)=algebraMap K L₀ a by simp[zapply]] at c
  exact c
 .exact lt_of_le_of_lt (natDegree_map_le.trans D.uhq.le)
   (by rw[BF64.card_ext3];decide)
theorem u9C (x:Pin f w g P Az) {B:K-> K[X]} (ch:Chosen u g B)
  {y:K} (a:u.Admit B g y) {U V:K[X]} (hu:j.h u.z=U*V) {expR:ℕ} (ur:U∣p.r u.z^expR):
  U∣p.r u.z:=by
 obtain ⟨c,E,R,cn,hU,hR,cp⟩:=uAWh U (p.r u.z) (.inr u.hz.rn)
 have pr:IsCoprime U (p.xh y*p.r y^4*v.t^6):=
  ((a.rx.mul_right a.sr.symm.pow_right).mul_right ch.rt.pow_right).pow_left.of_isCoprime_of_dvd_left ur
 have im:IsUnit E:=by
  apply uC97 (x.chart u.z u.hz.mem)
  intro P
  rw[<-x.cform p u.z u.hz.mem]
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
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open unc uez ube uc3
variable (u:v.Equiv w)
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
theorem uAle {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (pa:udK.ueG S 84 f.a)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<83301)
  (lmass:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (wh:g.WF<=5618605) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V):
  let D:=(x.d u.z u.hz.mem).D
  ∃A:Finset K,A⊆u.V/\A⊆W/\60000000000<= A.card/\(W.image u.tag47).card<=A.card+31000000/\Set.InjOn u.tag47 A /\
   (∀n:ugW.Normal D v.t,u3g D v.t n.G) /\
   ugW D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (2401+D.n0+ucL D v.t) /\
   ugW D A u.numer p.r (p.r u.z) v.t U (excess v u.z) (2401+ℓ+ucL D v.t) /\
   (∀i∈A,∀l∈A,i≠l-> IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i)) /\
   ((p.r₀*p.r₁).derivative≠0->∀y∈A,(p.r u.z).natDegree<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree) /\
   (∀y∈A,IsCoprime (p.r y) D.ResY) /\
   (∀y∈A,4*1476660+cost D<=(∑i∈uff D (u.numer y) (p.r y*v.t) v.t,ugI.uma D i)+
      4*(ℓ+ucL D v.t)+(ucD.uc3.ugI.fee78 D)) /\
   ∀y∈A,1476660<=(uff D (u.numer y) (p.r y*v.t) v.t \
     (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+ucL D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨L,sl,inj,eq,_⟩:=usj.select u.tag47 W 0 (fun _=>0)
 simp[usj.hits] at eq
 let dR:=(p.r₀*p.r₁).derivative
 let z:=if dR=0 then (1:K[X]) else dR
 have zn:z≠0:=by unfold z;split_ifs with h;exact one_ne_zero;exact h
 have zd:z.natDegree<=375731:=by unfold z;split; simp; exact udl.uAc1 (p:=p)
 obtain ⟨A,sa,sz,cl0⟩:=p.clean hq L _ (mul_ne_zero d.D.ResY_ne_zero zn)
 have cl(y:K) (h:y∈A):IsCoprime (p.r y) d.D.ResY:=(cl0 y h).of_mul_right_left
 have cz:=natDegree_mul_le (p:=d.D.ResY) (q:=z)
 have ub:=d.D.uABI
 rw[d.weight] at ub
 norm_num[wY] at ub
 have big:60000000000<= A.card:=by omega
 have ok:∀y∈A,u.Admit B g y:=fun y hy=>all y (sl (sa hy))
 have inj':Set.InjOn u.tag47 A:=inj.mono (by intro a ha;exact sa ha)
 have six:6<= A.card:=by omega
 have ls (y:K) (hy:y∈A):
   (u.lost x y).card<= udl.mass g Az y+ucL d.D v.t:=by
  have:=u.lost_sharp x hq ch ok six y hy
  rw[udl.mass_eq (P:=P) (Az:=Az) (x.d y (ok y hy).good.mem)] at this
  exact this
 have lm (y:K):udl.mass g Az y<= d.D.n0:=by
  have cp:=x.kcap u.z u.hz.mem
  have cap:∀i,g.k i<=3:=fun i=>by rw[<-d.orders];exact cp i
  exact (udl.mass_low (g:=g) (y:=y) Az).trans (ucg.ueQ d cap).1.ge
 have data:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=2401+d.D.n0+ucL d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lm y;lia)
 have tight:=u.pr_data x hq ch ok six inj' hu ur hc (loss:=2401+ℓ+ucL d.D v.t)
  (fun y hy=>by have:=ls y hy;have:=lmass y (sl (sa hy));lia)
 have pair:∀i∈A,∀l∈A,i≠l-> IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i):=
  fun _ _ _ _ ne=>u.pr_cop hq ch ne
 obtain ⟨σ,_⟩:=x.route u.z u.hz.mem
 refine ⟨A,fun _ hy=>(ok _ hy).mem,sa.trans sl,big,by omega,inj',fun n=>uhr.uAmf σ n (u.jet50 x hq ch.rt)
  (u.pr_t x hq ch) (x.chart u.z u.hz.mem) (u.uw8 x hq ch.rt pa (u.pr_t x hq ch)),data,tight,pair,?_,cl,?_,?_⟩
 .intro nz y hy
  have hyz:IsCoprime (p.r y) dR:=by simpa only[z,if_neg (show dR≠0 from nz)] using (cl0 y hy).of_mul_right_right
  exact (udl.full_gap u x (ok y hy) hyz).ge
 .intro y hy
  have h:=(u.uArq x hq ch ok six y hy).2 (gap65 y (sl (sa hy)))
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lmass y (sl (sa hy))) _)) _) _)
 intro y hy
 have hh:=u.uxw x hq ch ok six y hy
 have e:=(x.d u.z u.hz.mem).orders
 rw[e]
 exact le_trans hh (Nat.add_le_add_right (Nat.add_le_add_left (lmass y (sl (sa hy))) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open ugi
open ube uhr uez
variable {B:K-> K[X]} {U V:K[X]} {W:Finset K}
set_option maxHeartbeats 2000000
def uAWy {D:ubN} (s:ubh D) (t r U:K[X]) (i limit ℓ bonus:ℕ) (out:Prop):Prop:=
  ∀f:Twin s,f.C0.derivative=0->
    Ready44 s r t U i limit ℓ bonus ->
    uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    uADJ (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    out
def uAHi {D:ubN} (s:ubh D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0->
    Ready44 s r t U i limit ℓ ->
    uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit limit ->
    False
def u8W {D:ubN} (s:ubh D) (t r U:K[X]) (i limit ℓ:ℕ):Prop:=
  ∀f:Twin s,f.C0.derivative=0->
    Ready44 s r t U i limit ℓ ->
    uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit (max limit (r.natDegree-r.natDegree/2)) ->
    False
theorem uBS4 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF<=5618605) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:ubh (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<83301):
  uAHi s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have selected65:=u.uAle x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.uAVW u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=uAWs ct cap t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.uAHb N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (cut y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.uAmd N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.uMixed76 NL sd (fun he=>Survey.uAUd t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 limit le_rfl db (fun _ i=>t₀.qd i) gate
theorem uBS6 {ℓ:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF<=5618605) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:ubh (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<83301)
  (fl:(p.r₀*p.r₁).derivative=0) (wz:uwL p=0):
  u8W s v.t (p.r u.z) U (excess v u.z) limit ℓ:=by
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have selected65:=u.uAle x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.uAVW u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=uAWs ct cap t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.uAHb N NL (bonus:=0) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      exact Nat.add_le_add (Nat.mul_le_mul_left 5 (tight.many y hy))
        (Nat.mul_le_mul_left 8 (cut y (sw hy)))) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.uAmd N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  exact t₀.uMixed76 NL sd (fun he=>Survey.uAUd t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 (max limit ((p.r u.z).natDegree-(p.r u.z).natDegree/2))
      (le_max_left _ _) (max_le db (Nat.sub_le _ _)) (by
       intro he i
       have h:=short (.inl (uD2B fl wz)) he i
       have h' := t₀.qd i
       clear * - h h' db
       omega) gate
theorem uBS5 {ℓ bonus:ℕ} (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
  (lmass:∀y∈W,udl.mass g Az y≤ℓ)
  (all:∀y∈W,u.Admit B g y) (many:90000010000<(W.image u.tag47).card)
  (ltop:ℓ<=(x.d u.z u.hz.mem).D.n0) (limit:ℕ) (cut:∀y∈W,limit<=(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (wh:g.WF<=5618605) (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000) (hc:IsCoprime (p.r u.z) V)
  (pa:udK.ueG S 84 f.a)
  (s:ubh (x.d u.z u.hz.mem).D)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)
  (un:U≠0) (du:U.natDegree<=(p.r u.z).natDegree)
  (cp:IsCoprime (p.r u.z) (loc (ugY (x.d u.z u.hz.mem).D)))
  (dsp:∀t:Twin s,p.r u.z^12*U^7∣t.E*t.C0^2)
  (gap65:∀z∈W,udD.G_val g.WF g.k (Az z)<83301)
  (back:∀y∈W,8*(limit+bonus)+5*udl.mass g Az y<=8*(udl.gap u y).natDegree+5*ℓ):
  (p.r₀*p.r₁).derivative=0 -> uwL p≠0 ->
  let D:=(x.d u.z u.hz.mem).D
  let i:=excess v u.z
  let t:=v.t
  let r:=p.r u.z
  ∀f:Twin s,f.C0.derivative=0->
    Ready44 s r t U i limit ℓ bonus ->
    uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    limit<=r.natDegree ->
    uADJ (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit ->
    ∃V⊆W,W.card<=V.card+40000000/\udl.uuA u V:=by
  intro flat cw
  dsimp only
  intro t fc ok price db gate
  have fund:=ok.funds
  obtain ⟨d,N⟩:=FifthJet.us7 K
  obtain ⟨dL,NL⟩:=FifthJet.us7 L
  have selected65:=u.uAle x hq ch pa gap65 lmass all many wh hu ur hc
  dsimp only at selected65
  obtain ⟨Z₀,sub,sw,sz,lsz,inj,res50,pr,tight,pair,full,clean,weighted,strong⟩:=selected65
  have ct:=x.chart u.z u.hz.mem
  have cap:=x.kcap u.z u.hz.mem
  have H:=uez.roof48 u x hq pa u.hz.mem (.inl rfl) ch.safe rfl
  have mir:=uez.uAVW u x hq pa u.hz.mem (.inl rfl) ch.safe rfl H
  have costs:=uAWs ct cap t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
    u.hz.rn un ur ch.rt cp (dsp t) H mir
  obtain ⟨Y₁,sv,num,numKeep,A,a,recov,ad,bd,sm,szmix,szbeta,sz76⟩:=u.uAHb N NL (bonus:=bonus) x ch Z₀ sub sz inj U ct tp s cap
   res50 tight pair clean limit (fun y hy=>cut y (sw hy)) price costs weighted (by
      dsimp only
      intro y hy
      have sz6:6<=W.card:=by have:=Finset.card_image_le (s:=W) (f:=u.tag47);omega
      have hh:=u.uxw x hq ch all sz6 y (sw hy)
      have zz:=back y (sw hy)
      have cnt:=Finset.card_le_card (Finset.sdiff_subset (s:=uff (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t)
       (t:=Finset.univ.filter fun i=>g.k i=0))
      clear * - hh zz cnt
      unfold udl.gap at zz
      unfold loss44
      unfold denom at hh cnt
      omega) ok
  obtain ⟨y68,hy68⟩:=Finset.card_pos.mp (show 0<Z₀.card by omega)
  have ur68:=u.u9C x ch (all y68 (sw hy68)) hu ur
  obtain ⟨t₀,sd,short⟩:=u.uAmd N NL x ltop Z₀ sub inj U ur68 limit (fun y hy=>cut y (sw hy))
    pr tp pair (fund.zlo.trans (by decide)) strong Y₁ sv num A a recov hq ad bd ⟨sm,szmix⟩ fund.thi ct cap t
  have aux:∃V':K[X],(x.d u.z u.hz.mem).D.gj 2=U*V'/\IsCoprime (p.r u.z) V':=by
   refine ⟨V*j.A,?_,hc.mul_right ch.ra⟩
   rw[<-x.a _ u.hz.mem,j.ea _ u.hz.mem,hu];ring
  by_cases top:t₀.tier.e=15
  .exact (t₀.uDbR (gift:=0) NL top (.inl (by norm_num)) sd (fun he=>Survey.uAUd t₀ t recov he) t fc tp (u.jet50 x hq ch.rt) (u.uw8 x hq ch.rt pa tp)
      u.hz.rn un ur ch.rt cp (dsp t) H mir aux fund price.1 db gate).elim
  have hi:=t₀.tier.high
  have hb:=t₀.tier.bd
  rw[natDegree_map_eq_of_injective (Polynomial.map_injective ι (ι).injective)] at hb
  have ba:A.natDegree<=14:=by omega
  obtain ⟨m,n⟩:=udl.split_flat flat
  obtain ⟨W₀,sw₀,c₀,pk⟩:=u.uCea N hq sub inj sv A a ad ba recov sm (sz76 ba).2 (sz76 ba).1 fund.zlo fund.mix fund.ilo fund.thi ct m n cw
  obtain ⟨V₀,ss,cs,ps⟩:=u.uCB8 hq (W:=W) (fun y hy=>(all y hy).mem) (sw₀.trans sw) pk
  rw[Finset.card_image_of_injOn (inj.mono (show (↑W₀:Set K)⊆↑Z₀ from sw₀))] at cs
  exact ⟨V₀,ss,by omega,ps⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 950000
variable {s:ubh D} {t:K[X]}
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open Twin.Cool.Link.Root ucH.uco.ufD
open ucl
open ucu (nativeExceptional)
section
open ucH.Push (uu9 u8O)
open ucD.uc3.ugI
open ubr.LinearJet.Pencil.Reduced.Equiv
set_option maxHeartbeats 2000000
theorem uCcJ (hc:cost D<=261600) (unpaid:ui1 s) (tp:uh7 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree<=r.natDegree) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i) (lm:l<=D.n0) (lim:c<=r.natDegree) (elm:ℓ<=D.n0) (elp:ℓ<=l+10)
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(ucL D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(udI.debit78 D).card<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:uAHi s t r U i c ℓ)
  {packet:ℕ->ℕ->Prop} (liftPacket:∀c₂ bonus:ℕ,(u8W s t r U i c ℓ->False) ->
    uAWy s t r U i c₂ D.n0 bonus (packet c₂ bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win77:((¬ukC D t (6262*l) 0 0 i 0/\¬uADZ D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬uADZ D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\uAn0 D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c/\Guard77 D t r.natDegree l c)))
  (bad:¬udI.Ledger.uij D r t U i (2401+l+ucL D t) c 500):
  uAYF D t r.natDegree i r U (decide (r.natDegree+D.n0<=32)) packet l c:=by
 have win:((¬ukC D t (6262*l) 0 0 i 0/\¬uADZ D t (6262*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukC D t (6262*l) 0 0 i 1/\¬uADZ D t (6262*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\uAn0 D t r.natDegree i (decide (r.natDegree+D.n0<=32)) l c)):=by
  rcases win77 with p|p|⟨lb,pre,_⟩
  .exact .inl p
  .exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have l71:=unpaid.low65.2
 have mu63:=unpaid.mu63
 obtain ⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,_,_,hotRow75,_,direct76⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*ucL D t+160568235*t.natDegree+176824320*i+81673*(6262*l)<=
   31845600000000+120384304*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   218679125*ucL D t+148440476*t.natDegree+159122765*i+81673*(6262*l)<=
   31845600000000+120384304*(D.n3:ℤ)/\c=r.natDegree) \/
   (r.natDegree+D.n0<=32/\36<= r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*ucL D t+160568235*t.natDegree+176824320*i+81673*(6262*l+10240*r.natDegree-8192*c)<=
   31845600000000+120384304*(D.n3:ℤ)+6555046127+660427630*r.natDegree) \/
   (33<=r.natDegree+D.n0/\36<= r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+138298658*D.n0+129266102*D.n1+
   251046638*ucL D t+160568235*t.natDegree+176824320*i+81673*(6262*l+8880*r.natDegree-7104*c)<=
   31845600000000+120384304*(D.n3:ℤ)+4872183446+555046127*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,old,alt⟩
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
  unfold ukC ueX.udl.ugR at old
  by_cases tier:r.natDegree+D.n0<=32
  .apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at old
   omega
  .apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at old
   omega
 have tags:(tags47 D).card<=ucu.nativeExceptional D+D.n3:=by
  unfold ucu.nativeExceptional n3
  rw[<-urY]
  have sub:tags47 D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   .exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(ucL D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+81673*(6262*(l:ℤ))<=
   31845600000000+120384304*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(ucL D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+81674*(6262*(l:ℤ))<=31848000000000+120384519*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+218679125*(ucL D t:ℤ)+148440476*(t.natDegree:ℤ)+159122765*(i:ℤ)+81673*(6262*(l:ℤ))<=
   31845600000000+120384304*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+217246502*(ucL D t:ℤ)+148387888*(t.natDegree:ℤ)+159070331*(i:ℤ)+81674*(6262*(l:ℤ))<=31848000000000+120384519*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.W_F:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*(((tags47 D).card:ℤ)-(D.n3:ℤ))-7659408*((denominator (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))+107377547*(ucL D t:ℤ)-561286423*(r.natDegree:ℤ)<=29502144536363 /\ (
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<= (r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(ucL D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+10240*(r.natDegree:ℤ)-8192*(c:ℤ))<= 31848000000000+120384519*(D.n3:ℤ)+9362682251+660566222*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<= (r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+2298235*(((tags47 D).card:ℤ)-(D.n3:ℤ))+138041932*(D.n0:ℤ)+129266907*(D.n1:ℤ)+249619562*(ucL D t:ℤ)+160517726*(t.natDegree:ℤ)+176774920*(i:ℤ)+
   81673*(6262*(l:ℤ)+8880*(r.natDegree:ℤ)-7104*(c:ℤ))<= 31848000000000+120384519*(D.n3:ℤ)+8807519647+555162605*(r.natDegree:ℤ)) \/
   ((r.natDegree:ℤ)+(D.n0:ℤ)<=32/\36<= (r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+224603415081 <=712170*((D.W_F:ℤ)-5242874)+754533*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(ucL D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(ucL D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+11630*(r.natDegree:ℤ)-9582*(c:ℤ))<= 31845600000000+120384304*(D.n3:ℤ)+6788141128+668842062*(r.natDegree:ℤ)) \/
   (33<=(r.natDegree:ℤ)+(D.n0:ℤ)/\36<= (r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+224603415081 <=712170*((D.W_F:ℤ)-5242874)+754533*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(ucL D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+138298658*(D.n0:ℤ)+129266102*(D.n1:ℤ)+251046638*(ucL D t:ℤ)+160568235*(t.natDegree:ℤ)+176824320*(i:ℤ)+
   81673*(6262*(l:ℤ)+10270*(r.natDegree:ℤ)-8494*(c:ℤ))<= 31845600000000+120384304*(D.n3:ℤ)+6226023222+562117906*(r.natDegree:ℤ)))):=by
  clear * - win77 lo lim tags n nc
  rcases win77 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨old,alt⟩,no77⟩
  .apply Or.inl
   unfold ukC ueX.udl.ugR at s
   unfold uADZ ueX.udl.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukC ueX.udl.ugR at s
   unfold uADZ ueX.udl.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  .unfold Guard77 at no77
   clear * - tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with alt|⟨weak,alt⟩
  .clear old
   unfold uADZ ueX.udl.Exc73.ugR at alt
   by_cases tier:r.natDegree+D.n0<=32
   .apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at alt
    omega
   .apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at alt
    omega
  .clear old
   unfold Weak51 at weak
   unfold ukC ueX.udl.ugR at alt
   by_cases tier:r.natDegree+D.n0<=32
   .apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at alt
    omega
   .apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,by omega,by omega,?_⟩
    norm_num [ub7.Count.ufI,ub7.Count.ue2,rn,tier] at alt
    omega
 have ai:(uhK D i:ℤ)≤ i:=by unfold uhK;exact_mod_cast min_le_left _ _
 have f₁:(ucD.uc3.ugI.fee78 D:ℤ)≤318981+2*(D.n3:ℤ):=by unfold ucD.uc3.ugI.fee78;exact_mod_cast min_le_left _ _
 have f₂:(ucD.uc3.ugI.fee78 D:ℤ)≤(cost D:ℤ)+4*D.n0+2*D.n1:=by unfold ucD.uc3.ugI.fee78;exact_mod_cast min_le_right _ _
 have f₃:(cost D:ℤ)≤(ucD.uc3.ugI.fee78 D:ℤ):=by
  unfold ucD.uc3.ugI.fee78
  clear * - short n
  omega
 have p:=uCXu (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];exact hotRow75) (by rw[nc];exact direct76) (by rw[nc];exact gx) (by exact_mod_cast hc)
 have due:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
  refine ⟨?_,.inl ?_,?_⟩
  .simp only[Gate13Unit76,mul_zero,add_zero]
   exact_mod_cast p.1
  .have mid:=p.2.1
   clear * - mid
   omega
  .exact_mod_cast p.2.2
 have cash:=uDA4 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card l71 mu63
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have cuts:=uBVf (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ucD.uc3.ugI.fee78 D) f₁ f₂ f₃
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,room65,reserve,bound,time⟩:=cash
 have fund:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - room65;omega⟩
 have rd:Ready44 s r t U i c ℓ:=
  ⟨elm,du,fund,by rw [Nat.mul_zero,Nat.add_zero];clear * - reserve;omega,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,price⟩:=u8O (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at price ⊢
  exact price
 have blocked:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd price₀ lim due
 by_cases ng:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 .exact (extra f fc rd price₀ lim ng).elim
 have pair:=uCem (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ucD.uc3.ugI.fee78 D) f₁ f₂ f₃
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) l71 (by
    intro mid
    apply ng
    refine ⟨due.1,.inl ?_,due.2.2⟩
    exact_mod_cast mid)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have wk73:Weak51 D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine ⟨due.1,.inl ?_,due.2.2⟩
  unfold Weak51 at bad73
  clear * - bad73 n elm
  omega
 refine ⟨⟨bd,wk73⟩,by exact_mod_cast cp,?_,?_⟩
 .unfold ukC ueX.udl.ugR
  clear * - ok n bd lim
  by_cases tier:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true tier,if_true]
   split_ifs <;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false tier,Bool.false_eq_true,if_false]
  split_ifs <;>lia
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  unfold ukC ueX.udl.ugR at fail
  clear * - fail n bd lim₂
  by_cases tier:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true tier,if_true] at fail
   split_ifs at fail ⊢<;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at fail
  split_ifs at fail ⊢<;>lia) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have lim₀:=ord₀.trans lim₂
  unfold ukC ueX.udl.ugR at fail₀
  clear * - fail₀ n bd lim₀
  by_cases tier:r.natDegree+D.n0<=32
  .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true tier,if_true] at fail₀
   split_ifs at fail₀ ⊢<;>lia
  simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at fail₀
  split_ifs at fail₀ ⊢<;>lia)
 refine ⟨?_,?_⟩
 .obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:4579650000+39400*D.n3+5050*(off s).card+202775*i+285418*r.natDegree+54042*U.natDegree+
     354475*t.natDegree+63642*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216184*D.n0+216184*ucL D t <
     19433*cost D+17866*D.n1+400136*c₀+21066*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-c₀))/8)+2042*relief78 D r t U c₀:=by
    unfold relief78
    clear * - reserve₂ lm₂ ord₀ lim₂ debit
    omega
  refine liftPacket c₀ _ blocked f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  .obtain ⟨j,price⟩:=u8O (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at price ⊢
   exact price
  .unfold uADJ
   exact_mod_cast gate₁₅
 .intro pos
  have hh:(1361000000+8416000*(r.natDegree:ℤ)+113525470*(c₂:ℤ)<=113525470*(r.natDegree:ℤ)):=by
   apply sep
   unfold ukC ueX.udl.ugR at pos
   clear * - pos n bd lim₂
   by_cases tier:r.natDegree+D.n0<=32
   .simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_true tier,if_true] at pos
    split_ifs at pos<;>lia
   simp only[ub7.Count.ufI,ub7.Count.ue2,decide_eq_false tier,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  exact_mod_cast hh
end
section
open ucH.Push (uu9 u8O)
open ucD.uc3.ugI
open ubr.LinearJet.Pencil.Reduced.Equiv
set_option maxHeartbeats 12500000
private theorem align77 (t n m v b:ℕ):
 tollHot78 t n m v b=(ueX.uiv.toll76 b (ub7.Graph.sel78 t n m v b):ℤ) ∧
 kHot78 t n m v b=((2*ub7.Graph.k76 (ub7.Graph.sel78 t n m v b):ℕ):ℤ):=by
 unfold kHot78 tollHot78
 rw[Int.toNat_natCast]
 exact ⟨rfl,rfl⟩
private theorem aligned77 (b d c:ℕ) (cp:c<=b):
 ((8210+2*ub7.Graph.k76 d)*b-(6568+2*ub7.Graph.k76 d)*c:ℕ)=
  8210*b-6568*c+(2*ub7.Graph.k76 d*b-2*ub7.Graph.k76 d*c):=by
 rw[Nat.add_mul,Nat.add_mul]
 have h:=Nat.mul_le_mul_left (2*ub7.Graph.k76 d) cp
 omega
private theorem casts77 (t n m v b c:ℕ):
 kHot78 t n m v b*((b:ℤ)-c)=
  ((2*ub7.Graph.k76 (ub7.Graph.sel78 t n m v b)*b:ℕ):ℤ)-((2*ub7.Graph.k76 (ub7.Graph.sel78 t n m v b)*c:ℕ):ℤ):=by
 rw[(align77 t n m v b).2,mul_sub]
 simp only[Nat.cast_mul]
theorem uCcK (hc:261600<=cost D) (unpaid:ui1 s) (tp:uh7 D t) (r U:K[X]) (i l c ℓ:ℕ)
  (du:U.natDegree<=r.natDegree) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i) (lm:l<=D.n0) (lim:c<=r.natDegree) (elm:ℓ<=D.n0) (elp:ℓ<=l+10)
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(ucL D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(udI.debit78 D).card<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (extra:uAHi s t r U i c ℓ)
  {packet:ℕ->ℕ->Prop} (liftPacket:∀c₂ bonus:ℕ,(u8W s t r U i c ℓ->False) ->
    uAWy s t r U i c₂ D.n0 bonus (packet c₂ bonus))
  (qual:ℕ->ℕ->Prop)
  (spare:36<r.natDegree→c<r.natDegree->Spare77 D t r.natDegree i r U (fun l c=>c<=r.natDegree/\qual l c))
  (packetProof:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+10)->
    ∀c bonus:ℕ,(ubr.LinearJet.Pencil.Reduced.Equiv.u8W s t r U i limit ℓ->False) ->
    ubr.LinearJet.Pencil.Reduced.Equiv.uAWy s t r U i c D.n0 bonus (packet c bonus))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
    5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (win77:((¬ukD D t (5580*l) 0 0 i 0/\¬uADa D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬uADa D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\uAn1 D t r.natDegree i false l c/\(false=false -> Guard77 D t r.natDegree l c))))
  (bad:¬udI.Ledger.uij D r t U i (2401+l+ucL D t) c 500):
  uAYG D t r.natDegree i r U false packet l c:=by
 have win:((¬ukD D t (5580*l) 0 0 i 0/\¬uADa D t (5580*l) 0 0 i 0)/\r.natDegree<=36 \/
   (¬ukD D t (5580*l) 0 0 i 1/\¬uADa D t (5580*l) 0 0 i 1)/\c=r.natDegree \/
   (36<=r.natDegree/\uAn1 D t r.natDegree i false l c)):=by
  rcases win77 with p|p|⟨lb,pre,_⟩
  .exact .inl p
  .exact .inr (.inl p)
  exact .inr (.inr ⟨lb,pre⟩)
 have mu63:=unpaid.mu63
 obtain ⟨f,fc,_,high,short,_,sh41,tail,r71a,r71b,mu74,_,hotRow75,tagRow76,direct76⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 have n:cost D=D.W_F-5242874:=by unfold cost;rw[show wY=1048575 from rfl];omega
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by omega
 have gT:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) tp.tn
 have jt:=ulf D tp.tn
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 have g:(100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*ucL D t+206130184*t.natDegree+226996932*i+91946*(5580*l)<=
   31804760000000+121346493*(D.n3:ℤ)/\r.natDegree<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   230849054*ucL D t+190561562*t.natDegree+204273130*i+91946*(5580*l)<=
   31804760000000+121346493*(D.n3:ℤ)/\c=r.natDegree) \/
   (236000<=((D.W_F:ℤ)-5242874)/\36<= r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*ucL D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31804760000000+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree) \/
   (((D.W_F:ℤ)-5242874)<=236000/\36<= r.natDegree/\100000000*((D.W_F:ℤ)-5242874)+130003752*D.n0+125922976*D.n1+
   272399808*ucL D t+206130184*t.natDegree+226996932*i+91946*(5580*l+8210*r.natDegree-6568*c)<=
   31804760000000+121346493*(D.n3:ℤ)+5571797544+542502890*r.natDegree):=by
  clear * - win lo lim
  rcases win with ⟨⟨s,_⟩,h⟩|⟨⟨s,_⟩,h⟩|⟨lb,old,alt⟩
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
  unfold ukD ueX.uiv.ugR at old
  by_cases tier:236000<=(D.W_F:ℤ)-5242874
  .apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at old
   omega
  .apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨by omega,by omega,?_⟩
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at old
   omega
 have tags:(tags47 D).card<=ucu.nativeExceptional D+D.n3:=by
  unfold ucu.nativeExceptional n3
  rw[<-urY]
  have sub:tags47 D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3<=D.k i):=by
   intro i hi
   obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
   apply Finset.mem_union.mpr
   by_cases h:3<=D.k i
   .exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3<=D.k i)))
 have gx:(100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(ucL D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31804760000000+121346493*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+3650301*(((tags47 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(ucL D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+93922*(5580*(l:ℤ))<=31931300000000+118866745*(D.n3:ℤ)/\(r.natDegree:ℤ)<=36) \/
   (100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+230849054*(ucL D t:ℤ)+190561562*(t.natDegree:ℤ)+204273130*(i:ℤ)+91946*(5580*(l:ℤ))<=
   31804760000000+121346493*(D.n3:ℤ) /\
   100000000*((D.W_F:ℤ)-5242874)+3650301*(((tags47 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+208910870*(ucL D t:ℤ)+139072641*(t.natDegree:ℤ)+149096615*(i:ℤ)+93922*(5580*(l:ℤ))<=31931300000000+118866745*(D.n3:ℤ)/\(c:ℤ)=(r.natDegree:ℤ)) \/
   (100000000*((D.W_F:ℤ)-5242874)+134113685*(D.n0:ℤ)+118760653*(D.n1:ℤ)-108538470*(D.n3:ℤ)+3383363*(((tags47 D).card:ℤ)-(D.n3:ℤ))-7659408*((denominator (D.gj 2)).natDegree:ℤ)+
   86729*(5800*(l:ℤ)-2800*(D.n0:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))+107377547*(ucL D t:ℤ)-561286423*(r.natDegree:ℤ)<=29502144536363 /\ (
   (36<=(r.natDegree:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+3650301*(((tags47 D).card:ℤ)-(D.n3:ℤ))+133911500*(D.n0:ℤ)+128611622*(D.n1:ℤ)+239245507*(ucL D t:ℤ)+150394213*(t.natDegree:ℤ)+165690299*(i:ℤ)+
   93922*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ))<=31931300000000+118866745*(D.n3:ℤ)+7915078255+607835086*(r.natDegree:ℤ)) \/
   (36<=(r.natDegree:ℤ)/\(c:ℤ)<=(r.natDegree:ℤ)/\797967*(D.n0:ℤ)+878625*(D.n3:ℤ)+224603415081 <=712170*((D.W_F:ℤ)-5242874)+754533*(D.n1:ℤ)+2554875*(r.natDegree:ℤ)+901350*(t.natDegree:ℤ)+524160*(i:ℤ)+1748205*(ucL D t:ℤ)+3868830*(D.n0:ℤ)/\100000000*((D.W_F:ℤ)-5242874)+130003752*(D.n0:ℤ)+125922976*(D.n1:ℤ)+272399808*(ucL D t:ℤ)+206130184*(t.natDegree:ℤ)+226996932*(i:ℤ)+
   91946*(5580*(l:ℤ)+8210*(r.natDegree:ℤ)-6568*(c:ℤ)+(kHot78 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree)*((r.natDegree:ℤ)-(c:ℤ)))<= 31804760000000+121346493*(D.n3:ℤ)+(tollHot78 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree)))):=by
  clear * - win77 lo lim tags n nc
  rcases win77 with ⟨⟨s,ea⟩,h⟩|⟨⟨s,ea⟩,h⟩|⟨lb,⟨old,alt⟩,no77⟩
  .apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold uADa ueX.uiv.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  .apply Or.inr;apply Or.inl
   unfold ukD ueX.uiv.ugR at s
   unfold uADa ueX.uiv.Exc73.ugR at ea
   norm_num at s ea
   exact ⟨by omega,by omega,by omega⟩
  refine .inr (.inr ⟨?_,?_⟩)
  .specialize no77 rfl
   unfold Guard77 at no77
   clear * - tags no77
   omega
  have rn:r.natDegree≠0:=by omega
  rcases alt with ⟨alt,_⟩|⟨weak,alt⟩
  .clear old
   unfold uADa ueX.uiv.Exc73.ugR at alt
   apply Or.inl
   norm_num [ub7.ufN.ufI,ub7.ufN.ue2,rn] at alt
   exact ⟨by omega,by omega⟩
  .clear old
   unfold Weak68 at weak
   unfold ukD ueX.uiv.ugR at alt
   apply Or.inr
   simp only [ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false,if_neg rn,if_pos (show (2:ℕ)≤4 by decide),if_pos rfl,if_true,Nat.reduceMul] at alt
   refine ⟨by omega,by omega,by omega,?_⟩
   clear * - alt lo lim n nc
   rw[←nc]
   rw[(align77 (cost D) D.n0 D.n1 D.n3 r.natDegree).1,casts77]
   rw[n]
   have ord:=Nat.mul_le_mul_left (2*ub7.Graph.k76 (ub7.Graph.sel78 (D.W_F-5242874:ℕ) D.n0 D.n1 D.n3 r.natDegree)) lim
   rw[aligned77 _ _ _ lim] at alt
   omega
 have tags3:(D.n3:ℤ)≤(tags47 D).card:=by
  apply Int.ofNat_le.mpr
  unfold ubN.n3 tags47
  apply Finset.card_le_card
  intro j hj
  have h:3≤D.k j:=(Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,?_⟩
  apply (dvd_iff_isRoot).mp
  simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have relief:1021*((cost D:ℤ)-235681-4*r.natDegree-U.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree+
    3*((D.n0:ℤ)+D.n1+ucL D t)-(7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)-12*r.natDegree-
    7*U.natDegree-18*t.natDegree-18*i-5*ucL D t-5*(EuclideanDomain.gcd t (D.gj 0)).natDegree))≤2042*(bump78 D r t U:ℤ):=by
  unfold bump78
  clear * - debit
  omega
 have ai:(uhK D i:ℤ)≤ i:=by unfold uhK;exact_mod_cast min_le_left _ _
 have f₁:(ucD.uc3.ugI.fee78 D:ℤ)≤318981+2*(D.n3:ℤ):=by unfold ucD.uc3.ugI.fee78;exact_mod_cast min_le_left _ _
 have f₂:(ucD.uc3.ugI.fee78 D:ℤ)≤(cost D:ℤ)+4*D.n0+2*D.n1:=by unfold ucD.uc3.ugI.fee78;exact_mod_cast min_le_right _ _
 have f₃:(cost D:ℤ)≤(ucD.uc3.ugI.fee78 D:ℤ):=by
  unfold ucD.uc3.ugI.fee78
  clear * - short n
  omega
 have p:=uCXv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact hotRow75) (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];exact tagRow76) (by rw[nc];exact direct76)
   (by rw[nc];exact gx) (by exact_mod_cast hc)
 have base:=uDA5base (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by rw[nc];exact mu74) mu63 (bump78 D r t U) (Int.natCast_nonneg _) relief
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
 have cash:=uDA5 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (by rw[nc];exact mu74) mu63 (bump78 D r t U) (Int.natCast_nonneg _) relief
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc]; clear * - g base nc;rcases g with h|h|h|h <;> omega) (by exact_mod_cast hc)
 have cuts:=uBVg (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ucD.uc3.ugI.fee78 D) f₁ f₂ f₃
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
   (by exact_mod_cast du) (by exact_mod_cast jG)
   (by rw[nc];exact tail)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   tags3 (by rw[nc];rcases gx with h|h|h;exact .inl h;exact .inr (.inl h);exact .inr (.inr (.inl h))) (by exact_mod_cast hc)
 obtain ⟨tlo,thi,blo,zlo,ilo,mix,room65,reserve,bound,time⟩:=cash
 have fund:uol (cost D) r.natDegree t.natDegree i:=
  ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
   by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - room65;omega⟩
 have rd:Ready44 s r t U i c ℓ:=
  ⟨elm,du,fund,by rw [Nat.mul_zero,Nat.add_zero];have rb:=relief_ge78 D r t U c;clear * - reserve rb;omega,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
 have price₀:uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
      (EuclideanDomain.gcd t (D.gj 0)).natDegree c:=by
  obtain ⟨j,price⟩:=u8O (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ
    (EuclideanDomain.gcd t (D.gj 0)).natDegree c cuts
  refine ⟨by exact_mod_cast j,?_⟩
  push_cast at price ⊢
  exact price
 by_cases ng:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
   (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c c
 .exact (extra f fc rd price₀ lim ng).elim
 have pair:=uCen (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card (ucD.uc3.ugI.fee78 D) f₁ f₂ f₃
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact mu74) (by
    intro mid
    apply ng
    refine ⟨?_,.inr ?_,?_⟩
    .simp only [Gate13Unit76,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [Gate14Unit76,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    .exact_mod_cast p.2) (by
    intro mid
    apply ng
    refine ⟨?_,.inl ?_,?_⟩
    .simp only [Gate13Unit76,mul_zero,add_zero]
     exact_mod_cast p.1
    .exact_mod_cast mid
    .exact_mod_cast p.2)
 obtain ⟨db,cp,ok,go⟩:=pair
 have bd:36<r.natDegree:=by exact_mod_cast db
 have ok':ukD D t (5580*l+((5*ub7.ufN.ufI false+2*ub7.Graph.k76 (ub7.Graph.sel78 (D.W_F-5242874:ℕ) D.n0 D.n1 D.n3 r.natDegree))*r.natDegree-(4*ub7.ufN.ufI false+2*ub7.Graph.k76 (ub7.Graph.sel78 (D.W_F-5242874:ℕ) D.n0 D.n1 D.n3 r.natDegree))*c)) 4 (ub7.ufN.ue2 false r.natDegree) i 0:=by
  unfold ukD ueX.uiv.ugR
  clear * - ok n bd lim
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false]
  rw[(align77 (cost D) D.n0 D.n1 D.n3 r.natDegree).1,casts77] at ok
  rw[n] at ok
  have ord:=Nat.mul_le_mul_left (2*ub7.Graph.k76 (ub7.Graph.sel78 (D.W_F-5242874:ℕ) D.n0 D.n1 D.n3 r.natDegree)) lim
  simp only [if_neg (show r.natDegree≠0 by omega),if_pos (show (2:ℕ)≤4 by decide),if_pos rfl,if_true,Nat.reduceMul]
  rw[aligned77 _ _ _ lim]
  omega
 have zero:¬ukD D t 0 0 0 i 0:=by
  rcases win with ⟨_,h⟩|⟨_,h⟩|⟨_,_,⟨_,h⟩|⟨_,h⟩⟩
  .omega
  .omega
  .exact h
  exact (h ok').elim
 have half76:=uCXv14 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
   (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c l (off s).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
   (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp) (by exact_mod_cast elm)
   cap (by exact_mod_cast du) (by exact_mod_cast jG)
   (by exact_mod_cast unK D t) (Int.natCast_nonneg _) mu63 (by exact_mod_cast short) (by exact_mod_cast sh41)
   (by rw[nc];exact tail)
   (by rw[nc];exact r71a) (by rw[nc];exact r71b)
   (by rw[nc];clear * - ht rt;unfold uhK;lia)
   (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
       clear * - bad gT nb;lia)
   (by rw[nc];clear * - g;lia) (by exact_mod_cast hc)
   wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim) (Int.natCast_nonneg _) (by rw[nc];exact mu74) (by
    unfold ukD ueX.uiv.ugR at zero
    norm_num at zero
    clear * - n zero
    omega) db cp (by
    intro mid
    apply ng
    refine ⟨?_,.inr ?_,?_⟩
    .simp only [Gate13Unit76,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [Gate14Unit76,mul_zero,add_zero,if_true]
     exact_mod_cast mid
    .exact_mod_cast p.2)
 have auxPkt77:∀c₂ bonus:ℕ,uAWy s t r U i c₂ D.n0 bonus (packet c₂ bonus):=by
  intro c₂ bonus
  rcases half76 with half76|second
  .have due:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
     (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree c (max c (r.natDegree-r.natDegree/2)):=by
    refine ⟨?_,.inr ?_,?_⟩
    .simp only[Gate13Unit76,mul_zero,add_zero]
     exact_mod_cast p.1
    .simp only [Gate14Unit76,mul_zero,add_zero,if_true]
     clear * - half76
     omega
    .exact_mod_cast p.2
   have blocked:u8W s t r U i c ℓ->False:=fun r0=>r0 f fc rd price₀ lim due
   exact liftPacket c₂ bonus blocked
  obtain ⟨l₁,c₁,lm₁,⟨lim₁,qual₁⟩,bad₁,cheap₁⟩:=spare bd (by exact_mod_cast cp)
  let ℓ₁:=min D.n0 (l₁+10)
  have elm₁:ℓ₁<=D.n0:=min_le_left _ _
  have elp₁:ℓ₁<=l₁+10:=min_le_right _ _
  obtain ⟨past77,gate13,gate15,mid77⟩:=second.2 l₁ c₁ ℓ₁ (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (by exact_mod_cast elm₁) (by exact_mod_cast elp₁) (by
     unfold ukD ueX.uiv.ugR at cheap₁
     norm_num at cheap₁
     clear * - cheap₁ n lim₁
     omega)
  obtain ⟨vc,top,zmax,imax⟩:=second.1
  have cash:=uDA5 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card (by rw[nc];exact mu74) mu63 (bump78 D r t U) (Int.natCast_nonneg _) relief
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp₁) (by exact_mod_cast elm₁)
    cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short) (by exact_mod_cast sh41)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail)
    (by rw[nc];clear * - ht rt;unfold uhK;lia)
    (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad₁;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
        clear * - bad₁ gT nb;lia)
    (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,top,zmax,imax,past77⟩))) (by exact_mod_cast hc)
  have cuts:=uBVg (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i)
    (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ l₁ (off s).card (ucD.uc3.ugI.fee78 D) f₁ f₂ f₃
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ai
    (Int.natCast_nonneg _) (by exact_mod_cast jt) (Int.natCast_nonneg _) (by exact_mod_cast lm₁)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast elp₁) (by exact_mod_cast elm₁)
    cap wide (Int.natCast_nonneg _) (by exact_mod_cast gT) (by exact_mod_cast lim₁) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by exact_mod_cast unK D t) (by exact_mod_cast short)
    (by exact_mod_cast du) (by exact_mod_cast jG)
    (by rw[nc];exact tail)
    (by rw[nc];clear * - ht rt;unfold uhK;lia)
    (by rw[nc];unfold udI.Ledger.uij udI.Ledger.tCut50 at bad₁;have nb:(0:ℤ)<=udI.Ledger.boost76 D r t U i D.n0 11:=by unfold udI.Ledger.boost76;split;exact le_rfl;exact le_max_left _ _
        clear * - bad₁ gT nb;lia)
    tags3 (Or.inr (Or.inr (Or.inr ⟨vc,by omega,past77⟩))) (by exact_mod_cast hc)
  obtain ⟨tlo,thi,blo,zlo,ilo,mix,room65,reserve,bound,time⟩:=cash
  have fund:uol (cost D) r.natDegree t.natDegree i:=
   ⟨by exact_mod_cast tlo,by exact_mod_cast thi,by exact_mod_cast blo,
    by exact_mod_cast zlo,by exact_mod_cast ilo,by exact_mod_cast mix,by clear * - room65;omega⟩
  have rd:Ready44 s r t U i c₁ ℓ₁:=
   ⟨elm₁,du,fund,by rw [Nat.mul_zero,Nat.add_zero];refine lt_of_lt_of_le ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 2042 (relief_ge78 D r t U c₁)) _);exact_mod_cast reserve,by exact_mod_cast bound,by exact_mod_cast time,Or.inr H⟩
  have price₀:uu9 (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ₁
       (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁:=by
   obtain ⟨j,price⟩:=u8O (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) ℓ₁
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ cuts
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at price ⊢
   exact price
  have due:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ₁ (EuclideanDomain.gcd t (D.gj 0)).natDegree c₁ (max c₁ (r.natDegree-r.natDegree/2)):=by
   refine ⟨.inr ?_,.inr ?_,?_⟩
   .simp only[Gate13Unit76,mul_zero,add_zero]
    exact_mod_cast gate13
   .simp only [Gate14Unit76,mul_zero,add_zero,if_true]
    clear * - mid77
    omega
   .exact_mod_cast gate15
  exact packetProof l₁ c₁ ℓ₁ qual₁ rfl c₂ bonus (fun r0=>r0 f fc rd price₀ lim₁ due)
 have wk73:Weak68 D t r.natDegree i:=by
  by_contra bad73
  apply ng
  refine ⟨?_,.inl ?_,by exact_mod_cast p.2⟩
  .simp only[Gate13Unit76,mul_zero,add_zero]
   exact_mod_cast p.1
  unfold Weak68 at bad73
  clear * - bad73 n elm
  omega
 refine ⟨⟨bd,wk73⟩,by exact_mod_cast cp,ok',?_⟩
 intro l₂ c₂ lm₂ lim₂ _ fail c₀ l₀ ord₀ fail₀
 have gates:=go l₂ c₂ (Int.natCast_nonneg _) (by exact_mod_cast lm₂) (Int.natCast_nonneg _) (by exact_mod_cast lim₂)
 obtain ⟨payments,criteria,gate₁₅,sep⟩:=gates (by
  unfold ukD ueX.uiv.ugR at fail
  clear * - fail n bd lim₂
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at fail
  rw[(align77 (cost D) D.n0 D.n1 D.n3 r.natDegree).1]
  rw[n]
  simp only [if_neg (show r.natDegree≠0 by omega),if_pos (show (2:ℕ)≤4 by decide),if_pos rfl,if_true,Nat.reduceMul] at fail
  omega) c₀ (Int.natCast_nonneg _) (by exact_mod_cast ord₀) (by
  have lim₀:=ord₀.trans lim₂
  unfold ukD ueX.uiv.ugR at fail₀
  clear * - fail₀ n bd lim₀
  simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at fail₀
  rw[(align77 (cost D) D.n0 D.n1 D.n3 r.natDegree).1]
  rw[n]
  simp only [if_neg (show r.natDegree≠0 by omega),if_pos (show (2:ℕ)≤4 by decide),if_pos rfl,if_true,Nat.reduceMul] at fail₀
  omega)
 refine ⟨?_,?_⟩
 .obtain ⟨_,_,_,_,_,_,_,reserve₂,bound₂,time₂⟩:=payments
  have res73:4579650000+39400*D.n3+5050*(off s).card+202775*i+285418*r.natDegree+54042*U.natDegree+
     354475*t.natDegree+63642*(EuclideanDomain.gcd t (D.gj 0)).natDegree+216184*D.n0+216184*ucL D t <
     19433*cost D+17866*D.n1+400136*c₀+21066*D.n0+305600*((5*(D.n0-l₂)+8*(c₂-c₀))/8)+2042*relief78 D r t U c₀:=by
    unfold relief78
    clear * - reserve₂ lm₂ ord₀ lim₂ debit
    omega
  refine auxPkt77 c₀ _ f fc ⟨le_rfl,du,fund,res73,by exact_mod_cast bound₂,by exact_mod_cast time₂,Or.inr H⟩ ?_ (ord₀.trans lim₂) ?_
  .obtain ⟨j,price⟩:=u8O (cost D) (ucD.uc3.ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree t.natDegree i (ucL D t) D.n0
     (EuclideanDomain.gcd t (D.gj 0)).natDegree c₀ criteria
   refine ⟨by exact_mod_cast j,?_⟩
   push_cast at price ⊢
   exact price
  .unfold uADJ
   exact_mod_cast gate₁₅
 .intro pos
  have hh:(tollHot78 (cost D) D.n0 D.n1 D.n3 r.natDegree)<5571797544+542502890*(r.natDegree:ℤ)+91946*(kHot78 (cost D) D.n0 D.n1 D.n3 r.natDegree)*((r.natDegree:ℤ)-c₂):=by
   apply sep
   unfold ukD ueX.uiv.ugR at pos
   clear * - pos n bd lim₂
   simp only[ub7.ufN.ufI,ub7.ufN.ue2,Bool.false_eq_true,if_false] at pos
   split_ifs at pos<;>lia
  clear * - hh n
  rw[(align77 (cost D) D.n0 D.n1 D.n3 r.natDegree).1,mul_assoc 91946 _ ((r.natDegree:ℤ)-(c₂:ℤ)),casts77] at hh
  rw[n] at hh
  rw[mul_assoc 91946 _ c₂,mul_assoc 91946 _ r.natDegree]
  omega
end
section
theorem uBTP (unpaid:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (du:U.natDegree<= r.natDegree) (jG:ucL D t<=(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (qual:ℕ->ℕ->Prop) (H:uj3 D i)
  (extra:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+10)->
   ubr.LinearJet.Pencil.Reduced.Equiv.uAHi s t r U i limit ℓ)
  (packet:ℕ->ℕ->Prop)
  (packetProof:∀l limit ℓ:ℕ,qual l limit→ℓ=min D.n0 (l+10)->
    ∀c bonus:ℕ,(ubr.LinearJet.Pencil.Reduced.Equiv.u8W s t r U i limit ℓ->False) ->
    ubr.LinearJet.Pencil.Reduced.Equiv.uAWy s t r U i c D.n0 bonus (packet c bonus))
  (debit:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+5*(ucL D t:ℤ)+
   5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)+(udI.debit78 D).card<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (wide:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+10*D.n3+(off s).card+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1))
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)<=7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3<=112229/\JoinedLedger68 D t r.natDegree U.natDegree i r U (fun l c=>c<=r.natDegree/\qual l c) false packet:=by
 obtain hc|hc:=le_total (cost D) 261600
 .obtain ⟨ct,rm,sm,few,active⟩:=uks (hc.trans (by decide)) unpaid tp r U i jG H cap
  refine ⟨ct,rm,sm,few,.inl ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+10)
  have elm:ℓ<=D.n0:=min_le_left _ _
  have elp:ℓ<=l+10:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro bad
  exact uCcJ hc unpaid tp r U i l c ℓ du jG H lm lim elm elp debit wide (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) cap win bad
 .obtain ⟨ct,rm,sm,few,active⟩:=uBS7 hc unpaid tp r U i jG H cap
  refine ⟨ct,rm,sm,few,.inr ⟨rm,sm,few,active,?_⟩⟩
  intro l c lm lc spare win
  obtain ⟨lim,lc⟩:=lc
  let ℓ:=min D.n0 (l+10)
  have elm:ℓ<=D.n0:=min_le_left _ _
  have elp:ℓ<=l+10:=min_le_right _ _
  apply or_iff_not_imp_left.mpr
  intro bad
  exact uCcK hc unpaid tp r U i l c ℓ du jG H lm lim elm elp debit wide (extra l c ℓ lc rfl) (packetProof l c ℓ lc rfl) qual spare packetProof cap win bad
