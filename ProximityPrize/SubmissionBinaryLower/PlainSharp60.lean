import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirrorGauge51
set_option Elab.async false
set_option linter.all false
section UnitFourthNatPass48
section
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
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
open udl
theorem Mwi (A:Finset I) (y:I->K):
  ∃Yu:K[X],Yu.derivative=0/\∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
 have sq:Function.Surjective (fun z:K=>z^2):=by
  apply Finite.surjective_of_injective
  intro x z eq
  change x^2=z^2 at eq
  apply sub_eq_zero.mp
  refine eq_zero_of_pow_eq_zero (n:=2) ?_
  linear_combination eq+(z^2-x*z)*CharTwo.two_eq_zero (R:=K)
 choose h he using fun i=>sq (y i)
 let Yu:=Lagrange.interpolate A BinaryIRSProfile.domain h
 refine ⟨Yu^2,uc9 _,?_⟩
 intro i hi
 have v:Yu.eval (BinaryIRSProfile.domain i)=h i:=
  Lagrange.eval_interpolate_at_node h BinaryIRSProfile.domain.injective.injOn hi
 rw[eval_pow,v];exact he i
theorem Rd8 (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1\/q=2)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t) (sz:7<=V.card)
  (XY:K):
  let M:=loc (ON g (normalize v.t))
  ∃Yu W:K[X],Yu.derivative=0/\IsCoprime v.t W/\
  ∀z∈V,∃G:K[X],u.umv XY z=(C (XY^q)+C (z^q))*W+v.t*(p.r z*Yu+M*G):=by
 let A:=ON g (normalize v.t)
 obtain ⟨Yu₀,APg,h₀⟩:=Mwi A Kc
 obtain ⟨Yu₁,AHl,ACX⟩:=Mwi A Kl
 let Yu:=Yu₀+C (XY^q)*Yu₁
 let W:=v.V+v.t*(p.r XY*Yu₁+p.AIo*Yu)
 refine ⟨Yu,W,by simp only[Yu,map_add,derivative_mul,derivative_C,APg,AHl,mul_zero,zero_mul,zero_add],v.WU.add_mul_left_right _,?_⟩
 intro z hz
 let d:=x.d z (u.good z (sub hz)).mem
 have SP:loc A∣w.P z-(Yu₀+C (z^q)*Yu₁):=by
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  have H:=(GT8 d (Au5 u x hq (sub hz) (rt z hz)) i hi V (by omega)).1
  rw[<-d.ARs,d.BR9] at H
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,h₀ _ hi,ACX _ hi,x.msg _ (u.good z (sub hz)).mem]
  exact sub_eq_zero.mpr (H.trans (d.Atw i))
 obtain ⟨Q,eq⟩:=SP
 refine ⟨p.r XY*Q,?_⟩
 change u.umv XY z=_+v.t*(p.r z*Yu+loc A*(p.r XY*Q))
 rw[vP.AAA.Reduced.Equiv.umv,sub_eq_iff_eq_add.mp eq]
 have r:p.r z=p.r XY+(C (XY^q)+C (z^q))*p.AIo:=by
  unfold vP.AAA.r vP.x
  linear_combination -C (XY^q)*p.AIo*CharTwo.two_eq_zero (R:=K[X])
 rw[r]
 unfold W Yu vP.AAA.Reduced.Equiv.denom vP.AAA.Reduced.u vP.x
 linear_combination -(C (XY^q)+C (z^q))*p.AIo*v.t*(Yu₀+C (XY^q)*Yu₁)*CharTwo.two_eq_zero (R:=K[X]) -
  C (XY^q)*p.r XY*v.t*Yu₁*CharTwo.two_eq_zero (R:=K[X])
end T47
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open udl uhr
theorem Rd7 (x:Pin f w g P Az) {XY:K} (h₀:XY∈u.V) (hq:q=1\/q=2) (rt:IsCoprime (p.r XY) v.t)
  {V:Finset K} (sub:V⊆u.V) (K7:∀z∈V,IsCoprime (p.r z) v.t) (sz:7<=V.card)
  (th:loc (ON g (normalize v.t))∣v.t)
  (xc:loc (ON g (normalize v.t))∣(x.d XY (u.good XY h₀).mem).D.gj 0)
  (CE5:p.AE9.derivative=0) (m₁:p.AIo.derivative=0):
  ∃ node:Brj (x.d XY (u.good XY h₀).mem).D v.t (loc (ON g (normalize v.t))),node.L0=0:=by
 let d:=x.d XY (u.good XY h₀).mem
 let h:=loc (ON g (normalize v.t))
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.Mpi x h₀ hq rt
 have gg:=(Au5 u x hq h₀ rt).LHp (th.trans (normalize_associated _).symm.dvd) xc
 have div (a:K[X]) (da:v.t^2∣(v.t*H*a).derivative):h∣a:=by
  have d:=th.trans (uw3 v.tn cH da dc)
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right xc a.derivative)).mp d)
 have xa:=div A da
 have xb:=div B db
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 have tr₀ (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t∣v.t.derivative*Q:=by
  have dr:=(dvd_mul_right v.t h).trans (tr Q k q)
  rw[derivative_mul] at dr
  exact (dvd_add_left (dvd_mul_right _ _)).mp dr
 obtain ⟨yu,W,APg,cW,lab⟩:=T47.Rd8 u x hq sub K7 sz XY
 let a:Fin 7 ↪ ↥V:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.umv XY (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have WU (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.Jo9 XY hq rt (a:=z l) (b:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r XY
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right cW
 have graph (k:Fin 7):v.t^6*h∣AV2 d.D (m k) (n k*v.t):=by
  rw[<-x.CRr p XY (u.good XY h₀).mem (m k) (n k*v.t)]
  unfold m n z
  change v.t^6*h∣p.con w XY (u.umv XY (a k).val) (u.denom (a k).val)
  rw[u.Jrk x h₀ (sub (a k).property)]
  exact dvd_zero _
 have ok (k:Fin 7):=T47.SO6 d.D v.t R W p.AIo A B M E yu h m n k ea eb pm pe v.tn
  (graph k) xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (tr₀ _ xc dc) (tr₀ _ xa da) (tr₀ _ xb db)
  (lab _ (a k).property).choose (C (XY^q)+C ((z k)^q))
  (by simp only[map_add,derivative_C,zero_add]) (lab _ (a k).property).choose_spec
  (by unfold n R AAA.r vP.x;linear_combination -C (XY^q)*p.AIo*CharTwo.two_eq_zero (R:=K[X]))
 have BV8:=T47.solve m n _ _ WU ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact BV8 0
 have ld:(R*p.AIo.derivative+R.derivative*p.AIo).derivative=0:=by
  rw[<-add_comm (R.derivative*p.AIo),<-derivative_mul,ukK]
 refine ⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,APg,
  BV8 5,BV8 3,BV8 1,zero,one _ (BV8 2),one _ (BV8 4),one _ (BV8 6)⟩,?_⟩
 change R*p.AIo.derivative+R.derivative*p.AIo=0
 simp only[R,AAA.r,vP.x,map_add,derivative_mul,CE5,m₁,derivative_C,zero_mul,mul_zero,zero_add]
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7 ub7.Fixed
namespace udl
noncomputable section
section
set_option maxHeartbeats 1100000
variable {t:K[X]}
theorem ReC {W:Finset I} {P:K[X]} (fl:P.derivative=0) (dv:loc W∣P):
  loc W^2∣P:=by
 apply umV
 intro i hi
 obtain ⟨Q,hq⟩:=(BYm i W hi).trans dv
 rw[hq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at fl
 rw[hq,pow_two]
 exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left fl⟩
theorem Mwj {W:Finset I} {P ZZ:K[X]} (fl:P.derivative=0) (zd:ZZ.derivative=0) (nz:ZZ≠0)
  (dv:ZZ*loc W∣P):ZZ*loc W^2∣P:=by
 obtain ⟨Q,hq⟩:=(dvd_mul_right _ _).trans dv
 rw[hq,derivative_mul,zd,zero_mul,zero_add] at fl
 rw[hq] at dv ⊢
 exact mul_dvd_mul (dvd_refl _) (ReC ((mul_eq_zero.mp fl).resolve_left nz)
  ((mul_dvd_mul_iff_left nz).mp dv))
structure LFW (D:Mt) (t E:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 XP:K[X]
 ρ:K[X]
 y:K[X]
 WU:IsCoprime t XP
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*XP
 l:E^2∣Mi D 0-ρ*y*XP
 m:t^2*E^2∣Mi D 1-t^2*(ρ*y*B)
 n:t^4*E^2∣Mi D 2-t^4*(ρ*y*A)
 da:t*E^2∣(g*A).derivative-ρ*A
 db:t*E^2∣(g*B).derivative-ρ*B
 dc:t*E^2∣(g*XP).derivative-ρ*XP
theorem ReB {U:Finset I} (tn:t≠0) (oI:Brj D t (loc U)) (ln:oI.L0=0) (et:loc U∣t)
  (simple:∀x:L₀,ALf x t=0->ALf x (D.gj 0)=0->ALf x (D.gj 0).derivative≠0):
  Nonempty (LFW D t (loc U)):=by
 obtain ⟨A,B,m,n,H,W,y,ha,hb,hm,hn,cp,_,yd,da,db,dc,pl,pm,pn,pk⟩:=oI
 change W=0 at ln
 have WU:=cp.mul_left (cp.of_isCoprime_of_dvd_left et)
 rw[ln,zero_mul,add_zero] at pm pn
 replace pm:=WU.dvd_of_dvd_mul_left pm
 replace pn:=WU.dvd_of_dvd_mul_left pn
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply (A19 _ _).mpr
  intro x
  by_cases h:ALf x g=0
  .have van {p:K[X]} (d:g∣p):ALf x p=0:=by obtain ⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (simple x (van gt) (van gc))
  exact .inl h
 have div (a:K[X]) (da:t^2*loc U∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (uhr.uw3 tn cp ((dvd_mul_right _ _).trans da) ((dvd_mul_right _ _).trans dc))
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right gc a.derivative)).mp d)
 obtain ⟨a,rfl⟩:=div A da
 obtain ⟨b,rfl⟩:=div B db
 obtain ⟨c,hc⟩:=gc
 have cg:IsCoprime t c:=by
  apply (A19 _ _).mpr
  intro x
  by_contra! h
  have cn:ALf x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have gn:ALf x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,cn]
   ring
  apply simple x h.1 cn
  rw[hc,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
  ring
 rw[hc] at dc pl
 have dh:t∣(t*H).derivative*g:=by
  apply cg.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans ((dvd_mul_right _ _).trans dc))
 obtain ⟨L,hl⟩:=dh
 obtain ⟨C8A,V,uv⟩:=cp.mul_left (show IsCoprime (loc U^2) H from (cp.of_isCoprime_of_dvd_left et).pow_left)
 have inv (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(C8A*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 let ρ:=-V*L
 have der (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
  replace dp:=Mwj (ukK _) (uc9 _) (pow_ne_zero _ tn) dp
  rw[derivative_mul,<-mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,<-mul_add,mul_assoc t t] at dp
  unfold ρ;rw[mul_assoc (-V) L]
  exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
 have gen (i:Fin 3) (ZZ p:K[X]) (zd:ZZ.derivative=0) (nz:ZZ≠0)
   (hp:t*loc U^2∣(g*p).derivative-ρ*p)
   (di:ZZ*loc U∣Mi D i+ZZ*((g*p).derivative*y)):
   ZZ*loc U^2∣Mi D i-ZZ*(ρ*y*p):=by
  have d:derivative (Mi D i+ZZ*((g*p).derivative*y))=0:=by
   have m0:derivative (Mi D i)=0:=uif _
   have fd:derivative ((g*p).derivative*y)=0:=by rw[derivative_mul,ukK,yd];ring
   rw[map_add,m0,derivative_mul,zd,fd]
   ring
  have e:=Mwj d zd nz di
  have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
  convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
  linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨⟨g,a,b,c,ρ,y,cg,ha,hb,hc,?_,?_,?_,der _ da,der _ db,der _ dc⟩⟩
 .simpa only [one_mul] using gen 0 1 c derivative_one one_ne_zero (der _ dc)
   (by simpa only [one_mul] using pl)
 .apply gen 1 (t^2) b (uc9 _) (pow_ne_zero _ tn) (der _ db)
  rw[hm,pow_two,mul_assoc t t,mul_assoc t t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pm)
 .apply gen 2 (t^4) a (ufG _) (pow_ne_zero _ tn) (der _ da)
  rw[hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pn)
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem ReA {E:K[X]} (p:LFW D t E):
  ∃H,EYv t E D.f0 D.f1 H:=by
 obtain ⟨α₀,hα₀⟩:=p.l
 obtain ⟨α₂,hα₂⟩:=p.m
 obtain ⟨α₄,hα₄⟩:=p.n
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:Nd K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.XP
 let A:Nd K:=C α₀+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5
 let W:Nd K:=C p.ρ*X^1+C (p.ρ*p.y)
 refine ⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 .unfold H
  exact utF (utF (u83 (dvd_mul_right _ _)) (u83 (dvd_mul_right _ _))) (IEA _ _)
 .unfold H
  exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))) (by simp))
 .simpa [H,coeff_add,coeff_C_mul_X_pow] using p.WU
 .rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 .rw[ugW.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp hα₀,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,uc9,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,ufG,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  ring
 .exact utF (utF (utF (utF (utF (IEA α₀ t) (uzb t 1 α₁)) (uzb t 2 α₂)) (uzb t 3 α₃)) (uzb t 4 α₄)) (uzb t 5 α₅)
 .have plus {u v:Nd K}:u.natDegree<=5->v.natDegree<=5->(u+v).natDegree<=5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (show (C α₀:Nd K).natDegree<=5 by simp) (uqp 5 (t^1*α₁) (i:=1) (by decide))) (uqp 5 (t^2*α₂) (i:=2) (by decide))) (uqp 5 (t^3*α₃) (i:=3) (by decide))) (uqp 5 (t^4*α₄) (i:=4) (by decide))) (uqp 5 (t^5*α₅) (i:=5) (by decide))
 .apply A6a.small
  unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
 .unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
theorem Rd9 {E:K[X]} {F G H:Nd K} (h:EYv t E F G H) {u:K[X]} (ut:u∣t):EYv u E F G H:=by
 have act {q:ℕ} {A:Nd K} (v:A6a t A q):A6a u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,ABn,hm,fm,DFd,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.WU.of_isCoprime_of_dvd_left ut,⟨g,A,ABn,hm,fm,act DFd,ad,act zt,zd⟩⟩
end
end
end udl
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
open Wz.vP.AAA.Reduced.Equiv
section
theorem data {V:Finset K} (sz:6<=V.card) (t:K[X]) (tm:t.Monic)
  (d:∀z∈V,yK g z (P z) (Az z))
  (ch:∀z h,DPU (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
  (AD1:Bool) (Ww:AD1=true->∀z hz,loc (ON g t)∣t->loc (ON g t)∣(d z hz).D.gj 0 ->
    Fixed.G1H t (loc (ON g t)) (d z hz).D.F):
  ∃p:ueX.udl.Data g (ON g t) V P t,
   p.E.natDegree=(ON g t).card/\p.D.natDegree+p.E.natDegree<=t.natDegree/\p.AD1=AD1:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<V.card by omega)
 obtain ⟨R,eq,rm,WU⟩:=et (d z hz) (ch z hz) (ga z hz) am V sz
 let E:=loc (ON g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=⟨R,eq.trans (mul_comm _ _)⟩
 have ra:R∣A:=⟨E,eq⟩
 have CjF:A∣t:=(ga z hz).1
 have ce (B:K[X]) (ba:B∣A) (y:K) (hy:y∈V):
   Mandatory.Center B (ca g.F) (cb g.F) g.F y (P y):=by
  obtain ⟨e0,e1⟩:=coords (d y hy)
  rw[<-(d y hy).message]
  exact (ch y hy).center e0 e1 (d y hy).AV0.symm (ba.trans CjF) (ba.trans (ga y hy).2.1)
 have bd:R.natDegree+E.natDegree<=t.natDegree:=by
  have:=natDegree_le_of_dvd CjF tm.ne_zero
  rwa [eq,natDegree_mul rm.ne_zero em.ne_zero] at this
 refine ⟨⟨R,E,ca g.F,cb g.F,rm,em,tm,ea.trans CjF,WU,LIN g.F q 0,LIN g.F q 1,
  ?_,ce R ra,ce E ea,?_,?_,fun i hi=>BYm i (ON g t) hi,?_,AD1,?_,
  fun i hk hi=>OeS (d z hz) (ch z hz) i hk hi V sz⟩,?_,?_,rfl⟩
 .intro y hy
  rw[<-(d y hy).AV0]
  exact (ch y hy).shape
 .intro y hy
  let D:=(d y hy).D
  have gd:GCD t (D.f1.eval D.P) A:=(ga y hy).dual
   ((dvd_pow_self _ (by decide:2≠0)).trans ((ch y hy).Hrs D.P))
  rw[<-(d y hy).message,<-(d y hy).AV0,<-Mt.f1]
  change ∃L:K[X],D.f1.eval D.P=R*E*L/\IsCoprime t L
  rw[show R*E=A from eq.symm]
  exact gd.split ((ch y hy).LKv CjF (ga y hy).2.1 _)
 .intro y hy
  rw[<-(d y hy).message,<-(d y hy).AV0,<-Mt.f1]
  exact (d y hy).D.u0K
 .intro i hi y hy
  have h:=(GT8 (d y hy) (ch y hy) i hi V sz).1
  rw[<-(d y hy).ARs,(d y hy).BR9] at h
  rw[<-(d y hy).message,ubx.udz]
  exact h.trans ((d y hy).Atw i)
 .intro tr y hy
  rw[<-(d y hy).AV0]
  exact Ww tr y hy (ea.trans CjF) (ea.trans (ga y hy).2.1)
 .dsimp only
  exact AXZ (ON g t)
 .dsimp only
  exact bd
end
section
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1\/q=2) (win:ANY g)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
  (td:v.t.natDegree<=6388) (ZU:100001000000<=V.card):
  ∃U⊆V,V.card<=U.card+536592/\
   ∀W⊆U,6<=W.card ->∃z:ueX.udl.Data g (ON g (normalize v.t)) W P (normalize v.t),
   z.E.natDegree=(ON g (normalize v.t)).card/\z.D.natDegree+z.E.natDegree<=(normalize v.t).natDegree/\
    (p.AE9.derivative=0→p.AIo.derivative=0->z.AD1=true):=by
 let t:=normalize v.t
 have tm:t.Monic:=monic_normalize v.tn
 have tn:t.natDegree<=6388:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
 have K2:V⊆S:=fun z h=>(u.good z (sub h)).mem
 obtain ⟨U,us,b,A,am,gc⟩:=HZn x hq win K2 t tm.ne_zero (by omega)
 refine ⟨U,us,by omega,?_⟩
 intro W ws sz
 let AD1:=decide (p.AE9.derivative=0/\p.AIo.derivative=0)
 have gd (z:K) (hz:z∈W):GCD t ((x.d z (K2 (us (ws hz)))).D.gj 0) A:=by
  rw[<-x.c z (K2 (us (ws hz)))]
  exact gc z (ws hz)
 have Ww (tr:AD1=true) (y:K) (hy:y∈W)
   (th:loc (ON g t)∣t) (ec:loc (ON g t)∣(x.d y (K2 (us (ws hy)))).D.gj 0):
   Fixed.G1H t (loc (ON g t)) (x.d y (K2 (us (ws hy)))).D.F:=by
  obtain ⟨APg,AHl⟩:=of_decide_eq_true tr
  have dt:=(normalize_associated v.t).dvd
  have e:=th.trans dt
  have ht:=us (ws hy)
  obtain ⟨N,ln⟩:=u.Rd7 x (sub ht) hq (rt y ht) sub rt (by omega) e ec APg AHl
  have c:=(Au5 u x hq (sub ht) (rt y ht)).simple
  have sp:∀a:L₀,ALf a v.t=0->ALf a ((x.d y (K2 ht)).D.gj 0)=0 ->
    ALf a ((x.d y (K2 ht)).D.gj 0).derivative≠0:=by
   intro a ha
   exact c a (DEr ha (normalize_associated v.t).symm.dvd)
  obtain ⟨r⟩:=ReB v.tn N ln e sp
  obtain ⟨H,jh⟩:=ReA r
  rw[Mt.f0,Mt.f1] at jh
  exact ⟨H,Rd9 jh dt⟩
 obtain ⟨z,a,b,zt⟩:=data sz t tm (fun y h=>x.d y (K2 (us (ws h))))
  (fun z hz=>Au5 u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am gd AD1 Ww
 exact ⟨z,a,b,fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
section
open Wz.vP.AAA.Reduced.Equiv Wz.S47
structure Shift (D R:Mt) (r t c b J j:K[X]):Prop where
 rn:r≠0
 dr:r.derivative=0
 tn:t≠0
 cn:c≠0
 rt:IsCoprime r t
 rc:IsCoprime r c
 rJ:IsCoprime r J
 rz:IsCoprime r R.APd
 ra:IsCoprime r (R.gj 2)
 ct:AYY D
 h:∀W:K[X],J*ATn D (W+b) c=j*ATn R W (r*t)
 f:∀W:K[X],J*(r*t*c)*liftF D (W+b) c=j*(r*t*c)*liftF R W (r*t)+
   j*ATn R W (r*t)*(u7F (r*t) b c).eval W
namespace Shift
variable {R:Mt} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
def eps (t c b:K[X]) (ARw:K[X][X]):=
 C (t.derivative*c-t*c.derivative)*ARw-C (t*(b.derivative*c+b*c.derivative))
def FsA (R:Mt) (t:K[X]) (B:K[X][X]):=(sc R.f1 t 4).comp B
def HeV (R:Mt) (t:K[X]) (B:K[X][X]):=(sc R.f0 t 5).comp B
theorem C6p (D:Mt) (r B t:K[X]):
  ATn D (r*B) (r*t)=r^4*ATn D B t:=by unfold ATn;ring
theorem IlG (D:Mt) (r B t:K[X]):
  liftF D (r*B) (r*t)=r^5*liftF D B t:=by unfold liftF;ring
theorem HS0 (R:Mt) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (FsA R t B).eval x=ATn R (B.eval x) t:=by rw[FsA,eval_comp,AeF _ tn]
theorem LHN (R:Mt) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (HeV R t B).eval x=liftF R (B.eval x) t:=by rw[HeV,eval_comp,D68 _ tn]
include s
theorem Hry (w:K[X]):J*c^4*D.f1.eval w=j*ATn R (c*w-b) (r*t):=by
 have E:=s.h (c*w-b)
 rw[sub_add_cancel,show ATn D (c*w) c=c^4*D.f1.eval w by
  rw[<-EMs,<-C6p,mul_one],<-mul_assoc] at E
 exact E
theorem MDn (w:K[X]):
  J*t*c^6*D.f0.eval w=j*(t*c*liftF R (c*w-b) (r*t)+ATn R (c*w-b) (r*t)*
  ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))):=by
 have E:=s.f (c*w-b)
 rw[sub_add_cancel,show liftF D (c*w) c=c^5*D.f0.eval w by
  rw[<-F1g,<-IlG,mul_one]] at E
 have et (W:K[X]):(u7F (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
   t*(b.derivative*c+b*c.derivative)):=by
  simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
  ring
 rw[et] at E
 apply mul_left_cancel₀ s.rn
 linear_combination E
theorem ATm:C (J*c^4)*D.f1=C j*FsA R (r*t) (C c*X-C b):=by
 apply Polynomial.funext
 intro W
 rw[eval_mul,eval_C,eval_mul,eval_C,HS0 _ (mul_ne_zero s.rn s.tn),eval_sub,
  eval_mul,eval_C,eval_X,eval_C,s.Hry]
theorem O89:C (J*t*c^6)*D.f0=C j*(C (t*c)*HeV R (r*t) (C c*X-C b)+
  FsA R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)):=by
 apply Polynomial.funext
 intro W
 simp only[eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
  HS0 _ (mul_ne_zero s.rn s.tn),LHN _ (mul_ne_zero s.rn s.tn)]
 exact s.MDn W
end Shift
end
namespace Shift
variable {R:Mt} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
section
include s
theorem H82:IsCoprime r j:=by
 apply (A19 _ _).mpr
 intro x
 by_contra! h
 have u {V:K[X]} (a:IsCoprime r V):=((A19 _ _).mp a x).resolve_left (not_not.mpr h.1)
 have he:=congrArg (fun p:K[X][X]=>p.map (ALf x)) s.ATm
 have fe:=congrArg (fun p:K[X][X]=>p.map (ALf x)) s.O89
 have uz {L:K[X]} (n:IsCoprime r L):(C (ALf x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
 simp only[Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at fe he
 exact (ugW.IfG s.ct x).elim
  (fun p=>p ((mul_eq_zero.mp fe).resolve_left (uz ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
  (fun p=>p ((mul_eq_zero.mp he).resolve_left (uz (s.rJ.mul_right s.rc.pow_right))))
theorem IlA:∃μ V:K[X],c*μ-b=r*V:=by
 obtain ⟨a,k,h⟩:=s.rc
 exact ⟨k*b,-a*b,by linear_combination b*h⟩
theorem OsU:∃L W:K[X],-(b.derivative*c+b*c.derivative)-c^2*L=r*W:=by
 obtain ⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
 let e:=b.derivative*c+b*c.derivative
 refine ⟨-k*e,-a*e,?_⟩
 change -e-c^2*(-k*e)=r*(-a*e)
 linear_combination e*h
end
section
include s
theorem Or0 {μ V:K[X]} (vm:c*μ-b=r*V):
  C (J*c^4)*pull μ r D.f1=C (r^4)*(C j*FsA R t (C c*X+C V)):=by
 apply Polynomial.funext
 intro W
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
 rw[s.Hry,HS0 _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
  show c*(r*W+μ)-b=r*(c*W+V) by linear_combination vm,C6p]
 ring
theorem Orz {μ V L M:K[X]} (vm:c*μ-b=r*V)
  (lm:-(b.derivative*c+b*c.derivative)-c^2*L=r*M):
  C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
  C (r^5)*(C j*(C (t*c)*HeV R t (C c*X+C V)+
  FsA R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))):=by
 apply Polynomial.funext
 intro W
 let B:=c*W+V
 let ARw:=r*W+μ
 have E:c*ARw-b=r*B:=by unfold ARw B;linear_combination vm
 have fe:=s.MDn ARw
 have he:=s.Hry ARw
 rw[E,C6p,IlG] at fe
 rw[E,C6p] at he
 have ce:(t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
   r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*lm
 rw[ce] at fe
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
  HS0 _ s.tn,LHN _ s.tn,eval_sub]
 change J*t*c^6*(D.f0.eval ARw-L*D.f1.eval ARw)=
   r^5*(j*(t*c*liftF R B t+ATn R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
 linear_combination fe-(L*t*c^2)*he
end
section
include s
theorem carry {μ V:K[X]} (vm:c*μ-b=r*V):
  ∃H AS7 L:K[X][X],pull μ r D.f1=C r^4*H/\pull μ r D.f0=C r^4*(C r*AS7+H*L):=by
 obtain ⟨A,M,lm⟩:=s.OsU
 have req (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
   (eq:C u*P=C (r^l)*Q):C r^l∣P:=
  ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw[eq,map_pow];exact dvd_mul_right _ _)
 obtain ⟨H,he⟩:=req 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.Or0 vm)
 obtain ⟨AS7,ke⟩:=req 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
  _ _ (s.Orz vm lm)
 refine ⟨H,AS7,C A,he,?_⟩
 rw[he] at ke
 linear_combination ke
theorem leading {μ:K[X]} {H:K[X][X]} (he:pull μ r D.f1=C r^4*H):
  H.natDegree=4/\H.leadingCoeff=D.gj 2:=by
 have nd:(C r*(X:K[X][X])).natDegree=1:=natDegree_C_mul_X _ s.rn
 have hd:(pull μ r D.f1).natDegree=4:=by
  rw[pull,natDegree_comp,nd,natDegree_taylor,D.uhq,mul_one]
 have rn:C r^4≠(0:K[X][X]):=pow_ne_zero _ (C_ne_zero.mpr s.rn)
 have hn:H≠0:=by
  intro h
  rw[he,h,mul_zero,natDegree_zero] at hd
  contradiction
 have lt:=congrArg (@Polynomial.leadingCoeff K[X] _) he
 rw[pull,leadingCoeff_comp (show (C r*(X:K[X][X])).natDegree≠0 by rw[nd];decide),leadingCoeff_C_mul_X,
  leadingCoeff_taylor,natDegree_taylor,D.uhq,leadingCoeff_mul,
  leadingCoeff_pow,leadingCoeff_C] at lt
 rw[he,natDegree_mul rn hn,<-map_pow,natDegree_C,zero_add] at hd
 refine ⟨hd,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
 have cc:D.f1.leadingCoeff=D.gj 2:=by
  unfold Polynomial.leadingCoeff
  rw[D.uhq]
  exact D.ukh 2
 rw[<-lt,cc,mul_comm]
set_option maxHeartbeats 90000 in
theorem frame {A μ V:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime r (D.gj 2))
  (flat:(D.gj 2*A).derivative=0):
  Nonempty (ub7.Frame r A μ D.F):=by
 obtain ⟨H,AS7,L,he,fe⟩:=s.carry vm
 obtain ⟨hd,hl⟩:=s.leading he
 have e1:D.F.coeff 1=D.f1:=by rw[Mt.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[Mt.f0]
 have a:(D.F.coeff 1).coeff 4=D.gj 2:=by rw[e1];exact D.ukh 2
 refine ⟨⟨H,AS7,L,s.rn,s.dr,by rw[e1];exact D.uhq.le,
  by rw[e0];exact D.uj0,by rw[a];exact cp,by rw[a];exact flat,?_,by rw[hl];exact cp.symm,
  hd,?_,?_⟩⟩
 .rw[a,e0,ulj]
  exact D.uqE 2
 .rw[e1]
  exact he
 .rw[e0]
  exact fe
end
end Shift
section
open Wz.S47
theorem OgP (R:Mt) {N T:K[X]} (x:L₀)
  (an:ALf x (R.gj 2)≠0) (rn:ALf x R.APd≠0)
  (nt:ALf x N≠0\/ALf x T≠0) (ct:AV2 R N T=0):
  ALf x (ATn R N T)≠0:=by
 intro zero
 by_cases tx:ALf x T=0
 .have ne:=nt.resolve_right (not_not.mpr tx)
  apply mul_ne_zero an (pow_ne_zero 4 ne)
  simpa [ATn,tx] using zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:ALf x (liftF R N T)=0:=by
  unfold AV2 at ct
  have e:=congrArg (ALf x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[<-D68 _ t0,<-eval_map_apply] at fz
 rw[<-AeF _ t0,<-eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=CML R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
namespace Shift
variable {R:Mt} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s
omit s in
theorem LWX (R:Mt) (d n t:K[X]):
  AV2 R (d*n) (d*t)=d^6*AV2 R n t:=by
 rw[AV2,AV2,C6p,IlG,derivative_mul,derivative_mul]
 linear_combination d^5*n*t*ATn R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))
theorem A4y {N T:K[X]} (nt:IsCoprime N T) (ct:AV2 R N (T*t)=0):
  IsCoprime r (ATn R N (T*t)):=by
 apply (A19 _ _).mpr
 intro x
 by_cases h:ALf x r=0
 .have u {V:K[X]} (a:IsCoprime r V):=((A19 _ _).mp a x).resolve_left (not_not.mpr h)
  refine Or.inr (OgP R x (u s.ra) (u s.rz) ?_ ct)
  refine ((A19 _ _).mp nt x).imp_right ?_
  intro z
  rw[map_mul]
  exact mul_ne_zero z (u s.rt)
 exact Or.inl h
theorem Iih {μ V n e d:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime n e)
  (re:r=d*e) (de:c*D.P-b=d*n) (ce:AV2 R (c*D.P-b) (r*t)=0):
  d∣D.P-μ/\∃h:K[X],IsCoprime r h/\D.f1.eval D.P=d^4*h:=by
 have dn:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw[<-re];exact s.rn)
 have strip {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw[re] at cq;exact cq.of_mul_left_left
 have WU:=strip s.rc
 refine ⟨WU.dvd_of_dvd_mul_left ?_,?_⟩
 .exact ⟨n-e*V,by linear_combination de-vm-V*re⟩
 rw[de,re,mul_assoc,LWX] at ce
 have cn:AV2 R n (e*t)=0:=(mul_eq_zero.mp ce).resolve_left (pow_ne_zero _ dn)
 have E:=s.Hry D.P
 rw[de,re,mul_assoc d e t,C6p] at E
 have dp:IsCoprime (d^4) (J*c^4):=strip (s.rJ.mul_right s.rc.pow_right) |>.pow_left
 obtain ⟨h,hh⟩:=dp.dvd_of_dvd_mul_left (by rw[E,mul_left_comm];exact dvd_mul_right _ _)
 rw[hh,mul_left_comm,mul_left_comm j] at E
 have val:=mul_left_cancel₀ (pow_ne_zero 4 dn) E
 have uv:=s.H82.mul_right (s.A4y cp cn)
 rw[<-val] at uv
 exact ⟨h,uv.of_mul_right_right,hh⟩
end Shift
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthNatPass48
section UnitBlockDarbouxReflectSky51
section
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
section
include N in
theorem Sib (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  (φ b)^2*d.d1 y=φ (a.derivative*b+a*b.derivative)/\
  (φ b)^3*d.d2 y=φ (hasseDeriv 2 a*b^2+a.derivative*b*b.derivative+
    a*b.derivative^2+a*b*hasseDeriv 2 b):=by
 have d1:=congrArg d.d1 eq
 have d2:=congrArg d.d2 eq
 rw[d.m1,N.ApW,N.ApW,hasseDeriv_one] at d1
 rw[d.m2,N.map2,N.map2,N.ApW,hasseDeriv_one] at d2
 simp only[map_add,map_mul,map_pow,eq]
 constructor
 .linear_combination -φ b*d1-(φ b*y*φ b.derivative)*CharTwo.two_eq_zero (R:=RatK)
 .linear_combination -(φ b)^2*d2+φ b*φ b.derivative*d1-
   ((φ b)^2*y*φ (hasseDeriv 2 b)+φ b*φ a.derivative*φ b.derivative)*
    CharTwo.two_eq_zero (R:=RatK)
theorem Et2 (D:Mt) (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  φ (ATn D a b)=φ b^4*E(y) D.f1/\φ (liftF D a b)=φ b^5*E(y) D.f0:=by
 rw[Jpc,u7q,GTC]
 simp only[ucH.Uu,ATn,liftF,map_add,map_mul,map_pow,evC,evX,eq]
 constructor<;>ring
include N in
theorem SK0 (D:Mt) {a b:K[X]} (bn:b≠0) (y:RatK)
  (eq:φ a=φ b*y) (z:AV2 D a b=0):
  E(y) D.f0=E(y) D.f1*d.d1 y:=by
 obtain ⟨eh,ef⟩:=Et2 D a b y eq
 have hn:φ b≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr bn
 apply mul_left_cancel₀ (pow_ne_zero 6 hn)
 have f:=congrArg φ z
 rw[AV2,map_add,map_mul,map_mul,eh,ef,<-(Sib N a b y eq).1,map_zero] at f
 linear_combination f-(φ b^6*E(y) D.f1*d.d1 y)*CharTwo.two_eq_zero (R:=RatK)
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
theorem ID7 {y:K} (hy:y∈u.V):φ (u.ASr y)=φ (u.denom y)*u.ARB y:=by
 have hn:φ (u.denom y)≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr (u.dn hy)
 rw[ARB,mul_div_cancel₀ _ hn]
include N in
theorem FpU (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  E(u.ARB y) D.f0=E(u.ARB y) D.f1*d.d1 (u.ARB y):=by
 have e:=u.D0U x hy
 rw[x.CRr p u.z u.hz.mem] at e
 exact SK0 N _ (u.dn hy) (u.ARB y) (u.ID7 hy) e
end vP.AAA.Reduced.Equiv
end
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
end vP.AAA.Reduced.Equiv
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open Wz ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
open Wz.S47
theorem Rto (R:Mt) {N T:K[X]} (x:L₀)
  (tx:ALf x T≠0) (rn:ALf x R.APd≠0)
  (ct:AV2 R N T=0):
  ALf x (ATn R N T)≠0:=by
 intro zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:ALf x (liftF R N T)=0:=by
  unfold AV2 at ct
  have e:=congrArg (ALf x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[<-D68 _ t0,<-eval_map_apply] at fz
 rw[<-AeF _ t0,<-eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=CML R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix XC)
section
def unJ (D:Mt) (r t:K[X]):=
  (Finset.univ.image x ∪ (D.APd.map ι).roots.toFinset).filter (Er6 r t)
theorem JkB (σ:L≃ₐ[K]L) (v:L) (p:K[X]):
  ALf (σ v) p=σ (ALf v p):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | monomial n a=>
   simp only[BPA,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]
   rw[show σ (ι a)=ι a from σ.commutes _]
theorem S1Q (D:Mt) (r t:K[X]) (σ:L≃ₐ[K]L) (v:L)
  (hv:v∈unJ D r t):σ v∈unJ D r t:=by
  obtain ⟨e,hr,ht⟩:=Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
  .apply Finset.mem_union.mpr
   rcases Finset.mem_union.mp e with k|k
   .obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
    exact Or.inl (Finset.mem_image.mpr ⟨i,hi,(σ.commutes _).symm⟩)
   .right
    rw[Multiset.mem_toFinset,mem_roots (mapped D.CLi),IsRoot,<-BPA] at k ⊢
    rw[JkB,k,map_zero]
  .rw[JkB]
   exact (_root_.map_ne_zero _).mpr hr
  .rw[JkB]
   exact (_root_.map_ne_zero _).mpr ht
theorem MtW {p:K[X]} (c:IsCoprime p LY) (i:I):ALf (x i) p≠0:=by
  change (p.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
  rw[eval_map_apply]
  exact (_root_.map_ne_zero _).mpr (usH c i)
include a in
theorem M5y (clean:∀j∈U,IsCoprime (S j) D.APd)
  {v:L} (hv:v∈unJ D r t) (j:K) (hj:j∈U):ALf v (S j*t)≠0:=by
  obtain ⟨e,_,ht⟩:=Finset.mem_filter.mp hv
  rw[map_mul]
  refine mul_ne_zero ?_ ht
  rcases Finset.mem_union.mp e with k|k
  .obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
   exact MtW (a.base _ hj).2.2.1 i
  .rw[Multiset.mem_toFinset,mem_roots (mapped D.CLi),IsRoot,<-BPA] at k
   exact ((A19 _ _).mp (clean j hj) v).resolve_right (not_not.mpr k)
end
section
theorem CMA.uBOa {M:Finset L} (d:CMA M U D P S r t u g):
  unJ D r t⊆M:=by
  intro i hi
  exact (Finset.union_subset d.oD d.O7) (Finset.mem_filter.mp hi).1
include a
theorem M5z:
  (∑v∈unJ D r t,rootMultiplicity v (uho D))+
    (20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<=D.APd.natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,CMA M U D P S r t u g)
  have s:=d.uBOa
  have e:uho D=D.APd.map ι:=by
   unfold uho h f
   rw[resultant_map_map]
   rfl
  rw[<-d.CMp,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply le_trans _ (GVY M D.APd)
  apply Finset.sum_le_sum
  intro v _
  split
  .next hv=>
   rw[(a.empty v (Finset.mem_filter.mp hv).2).1,add_zero,e]
   exact le_rfl
  .rw[zero_add]
   by_cases op:Er6 r t v
   .rw[(a.empty v op).1];exact Nat.zero_le _
   .have h:=(a.covered v op).1
    rw[e] at h;exact h
theorem M5x {j:K} (hj:j∈U):
  (∑v∈unJ D r t,ord v (AeF D P S t j))+
    (4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=(AeF D P S t j).natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,CMA M U D P S r t u g)
  have s:=d.uBOa
  rw[<-d.EIt,<-d.AOH j hj,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split
  .next hv=>rw[(a.empty v (Finset.mem_filter.mp hv).2).2.1,add_zero]
  .next hv=>
   rw[zero_add]
   by_cases op:Er6 r t v
   .rw[(a.empty v op).2.1]
    symm
    by_cases ex:ALf v (S j*t)=0
    .exact a.Qw v op.2 j hj ex
    .have re:ALf v D.APd≠0:=by
      intro e
      apply hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr ?_),op⟩
      rw[Multiset.mem_toFinset,mem_roots (mapped D.CLi),IsRoot,<-BPA]
      exact e
     exact ord_zero (udl.Rto D v ex re (a.graph j hj).1)
   .exact ((a.covered v op).2 j hj).symm
end
section
open ugI
open ucH.uco.Grove
theorem S1M (s:Ra D) (r t:K[X]):
  (∑v∈unJ D r t,u1j s v)+503*D.n0+439*D.n1<=
    1755*2097152+791*D.n3+104*(off s).card:=by
  let M:=Finset.univ.image x ∪ (D.APd.map ι).roots.toFinset
  have e:unJ D r t⊆M:=Finset.filter_subset _ _
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset e) _) _).trans
  rw[EWR M Finset.subset_union_left]
  have p0 (v:L) (hv:v∈away M):u1j s v=0:=by
   have no:¬∃i:I,x i=v:=by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
   unfold u1j;split
   .contradiction
   .rfl
  rw[Finset.sum_eq_zero p0,add_zero]
  have p (i:I):u1j s (x i)+503*zero D i+439*one D i<=1755+791*three D i+104*flag (i∈off s):=by
   rw[MtM]
   unfold EYC zero one three flag
   split_ifs<;>omega
  have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Fte,Ftf,Ftg,GUs,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
   Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
  exact c
include a in
theorem u8u {j:K} (hj:j∈U) {i:I}
  (hi:i∈uff D (P j) (S j*t) t):
  x i∈unJ D r t/\CdE D (P j) (S j*t) (x i)=true:=by
  obtain ⟨_,ht,e⟩:=Finset.mem_filter.mp hi
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
   (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),MtW a.rc i,?_⟩,?_⟩
  .change (t.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero _).mpr ht
  .rw[LKB]
   exact decide_eq_true e
include a in
theorem S1P {j:K} (hj:j∈U):
  (uff D (P j) (S j*t) t).card<=(∑v∈unJ D r t,(if CdE D (P j) (S j*t) v then 1 else 0)):=by
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image AaR.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if CdE D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
include a in
theorem S1O {j:K} (hj:j∈U):
  1479061<=(∑v∈unJ D r t,(if CdE D (P j) (S j*t) v then 1 else 0))+XC:=by
  apply (a.many j hj).trans
  apply Nat.add_le_add_right
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image AaR.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if CdE D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
end
section
open ugI
open ucH.uco.Grove
include a in
theorem S1R {j:K} (hj:j∈U) {B:ℕ}
  (work:∀v∈unJ D r t,IBP D (P j) (S j*t) B v):
  let V:=unJ D r t
  let R:=∑v∈V,r51 D (P j) (S j*t) v
  let T:=∑v∈V,usW D (P j) (S j*t) B v
  T<=2*R/\R+2*1479061<=T+2*(XC+D.n0+D.n1):=by
  intro V R T
  let A:=r51 D (P j) (S j*t)
  let M:=usW D (P j) (S j*t) B
  let F:=uff D (P j) (S j*t) t
  have p (v:L) (hv:v∈V):A v<=M v/\M v<=2*A v:=by
   obtain ⟨x,y,_⟩:=work v hv
   exact ⟨by unfold A M;omega,y⟩
  constructor
  .unfold R T
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun v hv=>(p v hv).2
  have e:((F\low D).image x)⊆V:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj (Finset.mem_sdiff.mp hi).1).1
  have xh (i:I) (hi:i∈F\low D):2<=M (x i)-A (x i):=by
   obtain ⟨UZ,n⟩:=Finset.mem_sdiff.mp hi
   have k:2<=D.k i:=by
    by_contra! h
    exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   obtain ⟨xo,xe⟩:=a.u8u hj UZ
   obtain ⟨l,_,g⟩:=work _ xo
   have:=g i rfl k xe
   unfold A M
   omega
  have APy:2*(F\low D).card<=∑v∈V,(M v-A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset e)
   rw[Finset.sum_image AaR.injOn]
   have h:=Finset.sum_le_sum xh
   rw[Finset.sum_const,smul_eq_mul,mul_comm] at h
   exact h
  have total:R+(∑v∈V,(M v-A v))=T:=by
   change (∑v∈V,A v)+(∑v∈V,(M v-A v))=∑v∈V,M v
   rw[<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v hv=>Nat.add_sub_of_le (p v hv).1
  have co:=a.many j hj
  have l:F.card<=(F\low D).card+(low D).card:=Finset.card_le_card_sdiff_add_card
  rw[Bjm] at l
  change 1479061<=F.card+XC at co
  omega
end
end
end udI
end
section
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.Wz
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:Mt}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Yx.AUq.ATM.AeS
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
variable (a:udI D U P S r t u g ix XC)
theorem S2u (D:Mt) (P Q:K[X]) (B:ℕ) (W:Finset L) (AHA:Bool):
  (∑v∈W,utK D P Q B v AHA)=
   (if AHA then 21 else 20)*(∑v∈W,if CdE D P Q v then 1 else 0)+
   (if AHA then 6 else 8)*(∑v∈W,r51 D P Q v)+
    (if AHA then (∑v∈W,usW D P Q B v) else 0):=by
  cases AHA
  .simp only[utK,Grove.BXI,Bool.false_eq_true,ite_false,add_zero,Finset.mul_sum,
    <-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;>simp
  .simp only[utK,Grove.BXI,ite_true,Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;>simp
def Ijd (D:Mt) (U:Finset K) (P S:K->K[X]) (r t u g:K[X])
  (XC:ℕ) (F:Bool->u9q) (dL:AEP EL) (y:K->EK) (T:K->ℕ):=
  ∀j∈U,∃A R:ℕ,1479061<=A+XC/\ (uff D (P j) (S j*t) t).card<=A/\
   R+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=
      (ATn D (P j) (S j*t)).natDegree/\
   T j<=2*R/\R+2*1479061<=T j+2*(XC+D.n0+D.n1)/\
   ∀AHA:Bool,(F AHA).GVL D.f1 D.f0 (r*t) dL (y j)
      ((if AHA then 21 else 20)*A+(if AHA then 6 else 8)*R+(if AHA then T j else 0)) (T j)
include a N NL in
theorem MyB (ct:AYY D) (s:Ra D) (k:∀i,D.k i<=3)
  (clean:∀j∈U,IsCoprime (S j) D.APd)
  (y:K->EK) (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (F:Bool->u9q) (T:K->ℕ),
   149*(F false).cost+101*(F true).cost+250*(503*D.n0+439*D.n1)+
      250*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<=
    250*(1755*2097152+791*D.n3+104*(off s).card+64*D.APd.natDegree)/\
    Ijd D U P S r t u g XC F dL y T:=by
  let W:=udI.unJ D r t
  let Q:=fun j=>S j*t
  let B:=U.sup (fun j=>(ATn D (P j) (Q j)).natDegree)
  have Kw (v:L) (_:v∈W) (j:K) (hj:j∈U):r51 D (P j) (Q j) v<=B:=by
   have p:=udI.GVY {v} (ATn D (P j) (Q j))
   rw[Finset.sum_singleton] at p
   exact p.trans (Finset.le_sup (f:=fun i=>(ATn D (P i) (Q i)).natDegree) hj)
  have ev (j:K) (hj:j∈U):φ (P j)/φ (Q j)=y j:=by
   have bn:φ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] EK)).mpr (a.qn hj)
   rw[eq j hj]
   exact mul_div_cancel_left₀ _ bn
  obtain ⟨F,cost,work,RA⟩:=fill NL N ct s k B U P Q (r*t) W
   (udI.S1Q D r t) (fun v hv=>by
    obtain ⟨Bk9,BeN⟩:=(Finset.mem_filter.mp hv).2
    rw[Polynomial.map_mul,eval_mul]
    exact mul_ne_zero Bk9 BeN)
   (fun _ hv j hj=>a.M5y clean hv j hj) a.graph Kw
   (fun j hj=>by rw[ev j hj];exact dy j hj) (BJz.load NL)
  refine ⟨F,(fun j=>∑v∈W,usW D (P j) (Q j) B v),?_,?_⟩
  .rw[Finset.sum_add_distrib,<-Finset.mul_sum] at cost
   have b:=udI.S1M s r t
   have p:=a.M5z
   unfold W at cost
   omega
  intro j hj
  have b:=a.S1R hj (work j hj)
  refine ⟨_,_,a.S1O hj,a.S1P hj,a.M5x hj,b.1,b.2,?_⟩
  intro AHA
  have p:=RA j hj AHA
  rw[ev j hj,S2u] at p
  exact p
end ugI
namespace ug1
variable {W T:ℕ}
theorem RjA (s:At D W T) (j:ℕ):(bot D W T j).derivative=0:=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  .rw[n,reflect_zero,map_zero]
  have b:=s.2.2 j n
  have e:=s.1
  apply mul_left_cancel₀ (X_ne_zero (R:=L))
  rw[mul_zero,flip _ _ 0 (by rw[mul_assoc] at b ⊢;omega) (by omega),(native D j).2.1]
  simp
theorem M1f (ct:AYY D) (s:At D W T):
  A9x (CXG D W T).h (CXG D W T).f:=by
  constructor
  .apply ucH.uco.ug1.IeW
   intro i hi
   rw[show i=2*(i/2)+1 by omega,HUL]
  .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[ATa,coeff_zero]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   .rw[<-two_mul] at e
    rw[e,(FGd ct k).1,RjA s]
   .rw[e,(FGd ct k).2]
    ext i
    rw[coeff_derivative,coeff_derivative,coeff_zero,<-Nat.cast_succ,<-Nat.cast_succ]
    rcases (show (i+1)%2=0\/(i+1+1)%2=0 by omega) with u|u
    .rw[CharTwo.natCast_eq_mod (i+1),u,Nat.cast_zero,mul_zero]
    .rw[CharTwo.natCast_eq_mod (i+1+1),u,Nat.cast_zero,mul_zero,zero_mul]
  .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[coeff_derivative,<-Nat.cast_succ,CharTwo.natCast_eq_mod,ATa]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   .rw[<-two_mul] at e
    rw[e,show (2*k).succ%2=1 by omega,Nat.cast_one,mul_one,(FGd ct k).2,HW0 ct]
   .rw[e,show (2*k+1).succ%2=0 by omega,Nat.cast_zero,mul_zero,HUL,map_zero]
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
include NL in
theorem S1Z (v:Curve L) (pl:A9x v.h v.f) (prim:v.Prim) (an:v.a≠0)
  (rn:resultant v.f v.h 5 4≠0)
  (U:Finset K) (ne:U.Nonempty) (y:K->EL) (r:K->ℕ)
  (reg:∀ j∈U,high 0 (y j))
  (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
  (hr:∀j∈U,high (r j) (V(y j) v.h))
  (he:∀j∈U,¬high (r j+1) (V(y j) v.h)):
  ∃ (R:Bool->_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (T:K->ℕ),
   149*(R false).cost+101*(R true).cost<=250*64*(resultant v.f v.h 5 4).rootMultiplicity 0/\
   ∀j∈U,r j<=T j/\T j<=2*r j/\
    ∀AHA:Bool,FpG (R AHA) v.h v.f dL (y j)
      ((if AHA then 6 else 8)*r j+(if AHA then T j else 0)) (T j):=by
  let B:=U.sup r
  obtain ⟨g,ga,gp,gn,m,f,h,q⟩:=M3N NL v prim an rn U y r B reg graph hr he
   (fun j hj=>Finset.le_sup (f:=r) hj)
  let a:BJz g B v.h v.f:=⟨0,pl,EsE,by simpa using f,by simpa using h⟩
  obtain ⟨i,hi⟩:=ne
  letI:Nonempty (g.AAw B):=⟨(q i hi).choose⟩
  have q':=q
  choose! s eq using q'
  obtain ⟨R,c,w⟩:=BJz.load NL a false 0 false (U.image s)
   ⟨ga,gp,gn,by intro h;contradiction⟩
  rw[m,DPu] at c
  let T (j:K):=EYf false (s j).M (s j).r B
  refine ⟨R,T,by simpa only [Bool.false_eq_true,ite_false,zero_add,mul_assoc] using c,?_⟩
  intro j hj
  have b:=M3H false (s j) gp
  have e:=(eq j hj).1
  change 3*(s j).r<=2*T j/\T j<=2*(s j).r at b
  refine ⟨by omega,by omega,?_⟩
  intro AHA
  by_cases pos:0<(s j).r
  .left
   have g0:high (8*B+100) (y j-ψ (a.jJ (s j))):=by
    simpa [a,BJz.jJ] using (eq _ hj).2
   have k:=w _ (Finset.mem_image_of_mem s hj) (y j) (graph j hj) g0 (Or.inr pos) AHA
   rw[<-e]
   cases AHA<;>simpa [Grove.BXI,Av8,T] using k
  .exact Or.inr ⟨by split_ifs<;>omega,reg j hj⟩
end ugI
namespace ug1
open ucH.uco.ug1
theorem SQH (D:Mt) (ct:AYY D) (ix:ℕ):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=4*ix+2/\v.a≠0/\v.Prim/\
   resultant v.f v.h 5 4≠0/\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.APd.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ/\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<=D.Mg+1:=D.ARc
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear * - wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.Mg=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.APd.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=least ct ix
  obtain ⟨n,d⟩:=LHZ ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:A9x (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   .rw[h,derivative_map,native.hy,Polynomial.map_zero]
   .rw[f,<-Et8,native.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,native.fy,Et8]
  refine ⟨δ,_,by omega,LKL ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.Aa9.1,k.Aa9.2,HUo ct _ _,IfD ct k,pl,M1f ct k⟩⟩
  unfold R N47.H at*
  omega
theorem SeA (ct:AYY D) (ix:ℕ)
  (AAS:ix=0 \/vP.AAA.Reduced.uez.uj3 D ix):
  ∃T:ℕ,At D (1048575+ix) T/\T<=H D+2:=by
 rcases AAS with rfl|AAS
 .simpa using upper ct 0
 let T:=H D+1+(H D+1+(1048575+ix))%2
 have q:H D+1<=T/\T<=H D+2:=by unfold T;omega
 have wt:5242875<=D.Mg+1:=D.ARc
 refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
 .intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=ct.hc
  let i:Fin 3:=⟨j,by omega⟩
  have s:=(u07 AAS i).1
  have hz:D.f1.coeff (2*j)=D.gj i:=D.ukh i
  rw[h,coeff_map,hz,coe_mapRingHom,natDegree_map]
  rw[Nat.mul_add]
  change (D.gj i).natDegree+(2*j*wY+wY)+2*j*ix<=D.Mg+1 at s
  clear * - q s wt; unfold N47.H at q; unfold wY at s
  omega
 intro j n
 have d:=le_natDegree_of_ne_zero n
 have:=ct.fc
 let i:Fin 3:=⟨j,by omega⟩
 have s:=(u07 AAS i).2
 have hz:D.f0.coeff (2*j)=Mi D i:=D.uvp i
 rw[f,coeff_map,hz,coe_mapRingHom,natDegree_map]
 rw[Nat.mul_add]
 change (Mi D i).natDegree+2*j*wY+2*j*ix<=D.Mg+ix at s
 rw [<-Nat.add_assoc (Mi D i).natDegree]
 refine le_trans (Nat.add_le_add_right s 2) ?_
 clear * - q wt
 unfold N47.H at q
 omega
theorem SN4 (ct:AYY D) (ix:ℕ) (AAS:ix=0 \/vP.AAA.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃T:ℕ,At D W T/\T<=H D+2/\(CXG D W T).Prim:=by
  intro W
  obtain ⟨m,e,k⟩:=SeA ct ix AAS
  have ex:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec ex
  refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' ex (IeO ct u (by unfold W;omega) x)
  have b:=u.ZU ct
  unfold W at b
  omega
theorem SQI (D:Mt) (ct:AYY D) (ix:ℕ) (AAS:ix=0 \/vP.AAA.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=2/\v.a≠0/\v.Prim/\
   resultant v.f v.h 5 4≠0/\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.APd.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ/\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<=D.Mg+1:=D.ARc
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear * - wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.Mg=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.APd.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=SN4 ct ix AAS
  obtain ⟨n,d⟩:=LHZ ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:A9x (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   .rw[h,derivative_map,native.hy,Polynomial.map_zero]
   .rw[f,<-Et8,native.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,native.fy,Et8]
  refine ⟨δ,_,by omega,LKL ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.Aa9.1,k.Aa9.2,HUo ct _ _,IfD ct k,pl,M1f ct k⟩⟩
  unfold R N47.H at*
  omega
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
local notation "σ" => BU8 K L
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
variable (a:udI D U P S r t u g ix XC)
def ItP (D:Mt) (U:Finset K) (P S:K->K[X]) (t:K[X]) (ix δ:ℕ) (h' f':Nd L)
  (F:Bool->_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (dL:AEP EL) (y:K->EK) (T:K->ℕ):=
  ∀j∈U,∃R:ℕ,
   R+(ATn D (P j) (S j*t)).natDegree=4*1048575+cost D+δ+4*(S j*t).natDegree/\
   R<=T j/\T j<=2*R/\
   ∀AHA:Bool,FpG (F AHA) h' f' dL (BO8 (1048575+ix) (σ (y j)))
      ((if AHA then 6 else 8)*R+(if AHA then T j else 0)) (T j)
include a N NL in
theorem LqR (AAS:ix=0 \/vP.AAA.Reduced.uez.uj3 D ix) (ct:AYY D) (ne:U.Nonempty) (y:K->EK)
  (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (δ:ℕ) (h' f':Nd L) (F:Bool->_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (T:K->ℕ),
   δ<=2/\
   149*(F false).cost+101*(F true).cost+250*64*(D.APd.natDegree+16*ix+4)<=
    250*64*((20*1048575+9*cost D-4)+9*δ)/\
   View (1048575+ix) (4*1048575+cost D+δ) (N47.h D) (N47.f D) h' f'/\
   ItP D U P S t ix δ h' f' F dL y T:=by
  obtain ⟨δ,v,de,an,prim,rn,res,b⟩:=ug1.SQI D ct ix AAS
  let zeta:=fun j=>BO8 (1048575+ix) (σ (y j))
  let Q:=fun j=>S j*t
  let A:=fun j=>ATn D (P j) (Q j)
  let M:=4*1048575+cost D+δ
  let H:=fun j=>M+4*(Q j).natDegree
  let s:=fun j=>H j-(A j).natDegree
  have reg (j:K) (hj:j∈U):high 0 (zeta j):=by
   have e:ψ ((P j).map ι)=ψ ((Q j).map ι)*σ (y j):=by
    simpa only [map_mul,unS,coe_mapRingHom,Q,Polynomial.map_mul] using congrArg (σ) (eq j hj)
   apply M6m e (udI.mapped (a.qn hj))
   unfold Q
   rw[natDegree_map,natDegree_map,natDegree_mul (a.base j hj).1 a.tn]
   have:=a.deg j hj
   omega
  have graph (j:K) (hj:j∈U):V(zeta j) v.f=V(zeta j) v.h*dL.d1 (zeta j):=by
   apply b.dir NL
   have e:=congrArg (σ) (dy j hj)
   rw[map_mul,urU,urU,(F9N N NL _).1] at e
   exact e
  have p (j:K) (hj:j∈U):(A j).natDegree<=H j/\
    high (s j) (V(zeta j) v.h)/\¬high (s j+1) (V(zeta j) v.h):=by
   have e:ψ ((A j).map ι)=ψ ((Q j).map ι)^4*V(σ (y j)) (N47.h D):=by
    simpa only [map_mul,map_pow,unS,urU,coe_mapRingHom,A,Q,Polynomial.map_mul]
     using congrArg (σ) (Et2 D _ _ _ (eq j hj)).1
   have z:=Mxr e (udI.mapped (a.qn hj)) (udI.mapped (a.graph j hj).2)
    (b.hEq _) ((reg j hj).ev v.h)
   rw[natDegree_map,natDegree_map] at z
   exact z
  obtain ⟨F,T,c,KX⟩:=S1Z NL v b.pl' prim an rn U ne zeta s reg graph
   (fun j hj=>(p j hj).2.1) (fun j hj=>(p j hj).2.2)
  refine ⟨δ,v.h,v.f,F,T,de,by omega,b,?_⟩
  intro j hj
  exact ⟨s j,Nat.sub_add_cancel (p j hj).1,KX j hj⟩
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlockDarbouxReflectSky51
section UnitBlockDarbouxReflectPlans51
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet A6Z Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:AEP (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:Nd K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem BmL.uBjN (z:BmL d h f B g 1300 s) (Qm:12000<s.card)
  (Q:Block K) (q:Q.LW h d s) (bc:Q.Kw 124):
  Q.top*B^8+Q.mid*B^4*(g^2)^4=Q.e*(g^2)^8:=by
 obtain ⟨t,tn,td,eq⟩:=z.LqW
 have y:=z.bn
 have x:(g^2).natDegree<=1300:=by rw[natDegree_pow];exact z.gn
 have x4:((g^2)^4).natDegree<=5200:=by rw[natDegree_pow];omega
 have x8:((g^2)^8).natDegree<=10400:=by rw[natDegree_pow];omega
 have y4:(B^4).natDegree<=5200:=by rw[natDegree_pow];omega
 have y8:(B^8).natDegree<=10400:=by rw[natDegree_pow];omega
 have j0:=dm bc.2.2 y8
 have j1:=dm (dm bc.1 y4) x4
 have cp:=ds (da j0 j1) (dm bc.2.1 x8)
 apply sub_eq_zero.mp
 apply (mul_eq_zero.mp (sep (c:=s) ((dm td cp).trans_lt (by omega)) ?_)).resolve_left tn
 intro u hu
 rw[map_mul]
 by_cases n:V(u) t=0
 .rw[n,zero_mul]
 have xb:V(u) B=V(u) (g^2)*«Z» h d u:=by
  rw[map_pow]
  exact mul_left_cancel₀ n (by rw[<-mul_assoc];exact eq u hu)
 simp only[map_sub,map_add,map_mul,xb,map_pow,q u hu]
 ring
omit [CharP K 2] in
theorem LWi {A B C P Q:Nd K} (cp:IsRelPrime P Q) (qn:Q≠0)
 (e:A*P^2+B*P*Q=C*Q^2):
  Q∣A/\(A=0->Q∣B):=by
 refine ⟨?_,?_⟩
 .apply (cp.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact ⟨C*Q-B*P,by linear_combination e⟩
 .intro a
  apply cp.symm.dvd_of_dvd_mul_right
  refine ⟨C,?_⟩
  apply mul_right_cancel₀ qn
  rw[a,zero_mul,zero_add] at e
  linear_combination e
theorem BmL.uAp7 (z:BmL d h f B g 1300 s) (Qm:12000<s.card)
  (Q:Block K) (q:Q.LW h d s) (bc:Q.Kw 124)
  (m:Q.mid.natDegree<=69) (t:Q.top.natDegree<=14)
  (nz:Q.mid=0->Q.e=0->Q.top=0->False):
  g.natDegree<=8/\B.natDegree<=31:=by
 have e:=z.uBjN Qm Q q bc
 have gn:=pow_ne_zero 2 z.oI.gn
 have K5:=pow_ne_zero 4 gn
 have K3:IsRelPrime (B^4) ((g^2)^4):=z.rel.pow_left.pow_right
 have e':Q.top*(B^4)^2+Q.mid*(B^4)*((g^2)^4)=Q.e*((g^2)^4)^2:=by
  linear_combination e
 constructor
 .obtain ⟨w,x⟩:=LWi K3 K5 e'
  have bound (U:Nd K) (small:U.natDegree<=69) (dv:(g^2)^4∣U) (un:U≠0):g.natDegree<=8:=by
   have h:=natDegree_le_of_dvd dv un
   rw[natDegree_pow,natDegree_pow] at h;omega
  by_cases ht:Q.top=0
  case neg=>exact bound _ (t.trans (by decide)) w ht
  apply bound _ m (x ht)
  intro hm
  rw[ht,hm,zero_mul,zero_mul,zero_mul,zero_add] at e'
  exact nz hm ((mul_eq_zero.mp e'.symm).resolve_right (pow_ne_zero _ K5)) ht
 by_cases bn:B=0
 .simp[bn]
 have K4:=pow_ne_zero 4 bn
 have rev:Q.e*((g^2)^4)^2+Q.mid*((g^2)^4)*(B^4)=Q.top*(B^4)^2:=by
  rw[<-e']
  linear_combination (Q.mid*(B^4)*((g^2)^4))*CharTwo.two_eq_zero (R:=Nd K)
 obtain ⟨w,x⟩:=LWi K3.symm K4 rev
 by_cases ee:Q.e=0
 case neg=>
  have h:=natDegree_le_of_dvd w ee
  rw[natDegree_pow] at h
  have:=bc.2.1;omega
 have hm:Q.mid≠0:=by
  intro em
  simp only[em,ee,zero_mul,add_zero] at rev
  exact nz em ee ((mul_eq_zero.mp rev.symm).resolve_right (pow_ne_zero _ K4))
 have h:=natDegree_le_of_dvd (x ee) hm
 rw[natDegree_pow] at h
 omega
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.AkP
open Polynomial Module ubi FifthJet A6Z
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
private theorem K6 {Drn:ℕ} {F A:Type} [Field F] (s:Finset F) (f:F→A->F)
  (S:Finset (A->F)) (cnt:S.card<=Drn) (inc:∀y∈s,f y∈Submodule.span F (↑S:Set (A->F))):
  ∃t⊆s,t.card<=Drn/\∀u:A,(∀y∈t,f y u=0)->∀y∈s,f y u=0:=by
 let v:s→A->F:=fun y=>f y
 obtain ⟨κ,a,ha,hsp,hli⟩:=exists_linearIndependent' F v
 let _:Fintype κ:=Fintype.ofInjective a ha
 have AeP:=finrank_span_eq_card hli
 rw[hsp] at AeP
 have sub:Submodule.span F (Set.range v)<=Submodule.span F (↑S:Set (A->F)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact inc y y.prop
 have le:Fintype.card κ<=Drn:=by
  rw[<-AeP]
  apply le_trans (Submodule.finrank_mono sub)
  exact (finrank_span_le_card _).trans (by simpa using cnt)
 refine ⟨Finset.univ.image (fun i=>(a i).val),?_,Finset.card_image_le.trans (by simpa using le),?_⟩
 .intro y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
  exact (a i).prop
 intro u test y hy
 let L:(A->F)→ₗ[F] F:=LinearMap.proj u
 have kill:Submodule.span F (Set.range v)<=LinearMap.ker L:=by
  rw[<-hsp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (test _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 have m:v ⟨y,hy⟩∈Submodule.span F (Set.range v):=Submodule.subset_span ⟨_,rfl⟩
 exact LinearMap.mem_ker.mp (kill m)
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("y")" => eval₂RingHom φ y
variable (b:AkP) (h f:Nd K) (r μ:K[X])
omit [CharP K 2] in
theorem Mvj (pc:b.col 2<=12) (s:Finset E):
  ∃t⊆s,t.card<=11/\∀u:b.space K,(∀y∈t,V(y) ((b.family h f r μ).top u)=0)->
   ∀y∈s,V(y) ((b.family h f r μ).top u)=0:=by
 let a (j:Fin 3) (k:Fin 2) (l:ℕ) (u:b.space K):=φ ((b.base j k u).coeff (2*l))
 let marks (j:Fin 3) (k:Fin 2):=(Finset.range (b.n j k+1)).image (a j k)
 let S:=marks 2 0∪marks 2 1
 have bound (j:Fin 3) (k:Fin 2):(marks j k).card<=b.n j k+1:=
  Finset.card_image_le.trans (Finset.card_range _).le
 have count:S.card<=11:=by
  have v:=Finset.card_union_le (marks 2 0) (marks 2 1)
  have t:=bound 2 0
  have w:=bound 2 1
  unfold col at pc
  unfold S
  omega
 refine K6 s (fun y u=>V(y) ((b.family h f r μ).top u)) S count ?_
 intro y _
 let U:=Submodule.span E (↑S:Set (b.space K->E))
 have KX (j:Fin 3) (k:Fin 2) (inc:marks j k⊆S):
   (fun u=>V(y) (b.OJ r μ j k u))∈U:=by
  let term (l:ℕ):=φ (r^(2*(b.M-24*j.val-2*k.val-l)))*(y+φ μ)^(2*l)
  have eq:(fun u=>V(y) (b.OJ r μ j k u))=
    ∑l∈Finset.range (b.n j k+1),term l • a j k l:=by
   funext u
   simp only[OJ,LinearMap.comp_apply,CUM,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,map_pow,map_add,evX,evC,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term,a]
   apply Finset.sum_congr rfl
   intro l _
   ring
  rw[eq]
  exact U.sum_mem fun l hl=>U.smul_mem _ (Submodule.subset_span (inc (Finset.mem_image_of_mem _ hl)))
 have colM (j:Fin 3) (AF5:marks j 0⊆S) (c₁:marks j 1⊆S):
   (fun u=>V(y) (b.DEF h f r μ j u))∈U:=by
  have e:=U.add_mem (KX j 0 AF5) (U.smul_mem (V(y) (R51 h f)) (KX j 1 c₁))
  change (fun u=>V(y) (b.OJ r μ j 0 u+R51 h f*b.OJ r μ j 1 u))∈U
  simp only[map_add,map_mul]
  exact e
 exact colM 2 Finset.subset_union_left Finset.subset_union_right
end
end ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.AkP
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
section
open Module unc
theorem LYh (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  E(u.ARB y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
 let D:=(x.d u.z u.hz.mem).D
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[IdB p w (u.good y hy).mem] at n
 have h:ATn D (u.ASr y) (u.denom y)≠0:=by
  rw[u.Iib x hy]
  exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
   (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
 have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
 rw[(Et2 D _ _ _ (u.ID7 hy)).1] at k
 exact right_ne_zero_of_mul k
end
section
open Module
include N in
theorem S10 (x:Pin f w g P Az)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.ARB).card)
  (ALt:Finset K) (ss:ALt⊆U) (nm:140<=(ALt.image u.ARB).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
  (tc:let D:=(x.d u.z u.hz.mem).D
    ∀a,(F.shift (S51 D.f1 D.f0) a).Kw 124)
  (mc:∀a,(F.mid a).natDegree<=69)
  (pc:∀a,(F.top a).natDegree<=14)
  (kp:0<k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    ∀y∈U,let r:=u.ARB y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\(y∈ALt->RA k (F.four r)))
  (FG6:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (vK:11*k<finrank K M):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.ARB/\(U.image u.ARB).card<=T.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image u.ARB,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have Abh:∃ A g:Nd K,BmL d D.f1 D.f0 A g 1300 (U.image u.ARB):=by
  refine Mx6 N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp (ALt.image u.ARB) (Finset.image_mono _ ss) nm ?_ FG6 vK
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.FpU N x (sub hz)
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.LYh x (sub hz)
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z (ss hz)).2 hz
 obtain ⟨A,a,Abh⟩:=Abh
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0<finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.LW D.f1 d (U.image u.ARB):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,Abh,Abh.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.Ifb _ inj v zm ze zt))⟩
end
section
open ufD
theorem S7U (rt:IsCoprime (p.r u.z) v.t):
  ∃μ:K[X],μ.natDegree<=(p.r u.z).natDegree/\
    ∀ y:K,p.r u.z∣u.ASr y+μ*u.denom y:=by
  have h:IsCoprime (p.r u.z) p.AIo:=p.WU.add_mul_right_left _
  obtain ⟨μ,md,hd⟩:=Oot (p.r u.z) (p.AIo*v.t) v.V u.hz.rn (h.mul_right rt)
  refine ⟨μ,md,fun y=>?_⟩
  have z:u.ASr y+μ*u.denom y=
    p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.AIo*v.t)):=by
   change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
   unfold vP.AAA.r vP.x
   linear_combination -(C (u.z^q)*μ*p.AIo*v.t)*CharTwo.two_eq_zero (R:=K[X])
  rw[z]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
theorem M1l {y:K} (hy:y∈u.V):
  (u.ASr y).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree+uez.AKg v u.z:=by
 have ud:(v.u u.z y).natDegree<=v.V.natDegree:=by
  change ((C (u.z^q)+C (y^q))*v.V).natDegree<=_
  rw[<-map_add]
  exact natDegree_C_mul_le _ _
 have pd:=w.pd y (u.good y hy).mem
 have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
  (le_refl (w.P y).natDegree))
 unfold ASr uez.AKg
 rw[show wY=1048575 from rfl]
 exact (natDegree_add_le _ _).trans (by omega)
theorem SN7 (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  (ATn D (u.ASr y) (u.denom y)).natDegree<=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
 intro D
 obtain ⟨a,b⟩:=safe
 rw[x.a _ u.hz.mem] at a
 rw[x.b _ u.hz.mem] at b
 have t:g.WF-5242874=cost D:=by
  rw[<-(x.d u.z u.hz.mem).weight]
  change D.Mg-5242874=D.Mg+1-5242875
  omega
 rw[t] at a b
 have c:=(Aiy D).2.2
 have nd:=u.M1l hy
 have bd:=u.u2I hy
 have ea:(D.gj 2).natDegree+4*uez.AKg v u.z<=cost D:=a
 have eb:(D.gj 1).natDegree+2*uez.AKg v u.z<=cost D+2*1048575:=b
 have ec:(D.gj 0).natDegree<=cost D+4*1048575:=c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=u.ASr y^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=u.ASr y^2)
 have m3:=natDegree_mul_le (p:=D.gj 1*u.ASr y^2) (q:=u.denom y^2)
 have m4:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
 rw[natDegree_pow] at m1 m2 m3 m4
 unfold ATn
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end
section
open ufD Module
include N in
theorem S1y (x:Pin f w g P Az)
  (b:AkP) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.ARB).card)
  (ALt:Finset K) (ss:ALt⊆U) (nm:140<=(ALt.image u.ARB).card)
  (kp:0<k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    let F:=b.family D.f1 D.f0 (p.r u.z) μ
    ∀y∈U,let r:=u.ARB y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\(y∈ALt->RA k (fun a:V=>F.four r a.val)))
  (vK:11*k<finrank K V) (nc:b.B43<=124) (mc:b.col 1<=69) (pc:b.col 2<=12):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.ARB/\(U.image u.ARB).card<=T.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (p.r u.z) μ
 let Fv:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have hd:=D.uhq.le
 have fd:=D.uj0
 refine u.S10 N x U sub many ALt ss nm Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ vK
 .intro a hm he ht
  exact Subtype.ext (b.faithful (p.r u.z) μ n hn u.hz.rn a.val hm he ht)
 .exact fun a=>b.flat (p.r u.z) μ n a.val
 .intro _ a
  have m:=b.tc (p.r u.z) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 .exact fun a=>(b.FHc (p.r u.z) μ a.val hd fd 1).trans mc
 .exact fun a=>(b.FHc (p.r u.z) μ a.val hd fd 2).trans (pc.trans (by decide))
 .intro s
  obtain ⟨T,sub,size,rows⟩:=b.Mvj D.f1 D.f0 (p.r u.z) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end
section
open ufD
def u6P (y:K) (A B:K[X]):=
  ∃ c:K[X],c≠0/\IsCoprime (p.r u.z) c/\u.ASr y=c*A/\u.denom y=c*B
theorem u93 {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B):
  φ A=φ B*u.ARB y/\B≠0/\A.natDegree<=1048575+uez.AKg v u.z+B.natDegree:=by
 obtain ⟨c,cn,_,AdM,Af5⟩:=a
 have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr cn
 have e:=u.ID7 hy
 rw[AdM,Af5,map_mul,map_mul,mul_assoc] at e
 have bn:=u.dn hy
 rw[Af5] at bn
 refine ⟨mul_left_cancel₀ n e,right_ne_zero_of_mul bn,?_⟩
 have h:=u.u2I hy
 rw[Af5,natDegree_mul cn (right_ne_zero_of_mul bn)] at h
 by_cases an:A=0
 .simp[an]
 have z:=u.M1l hy
 rw[AdM,natDegree_mul cn an] at z
 omega
theorem Skb (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B)
  (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t) (rt:IsCoprime (p.r u.z) v.t) (tb:v.t∣B):
  let D:=(x.d u.z u.hz.mem).D
  ∃ H:K[X],H.natDegree<=4*1048575+cost D+4*v.t.natDegree/\
    φ (p.r u.z)^4*φ H=φ B^4*E(u.ARB y) D.f1∧v.t^4∣H:=by
  intro D
  have b:=u.u93 hy a
  obtain ⟨c,cn,cp,AdM,Af5⟩:=a
  have e:ATn D (u.ASr y) (u.denom y)=c^4*ATn D A B:=by
   rw[AdM,Af5];unfold ATn;ring
  have dv:(p.r u.z)^4∣ATn D A B:=by
   apply (show IsCoprime ((p.r u.z)^4) (c^4) from cp.pow).dvd_of_dvd_mul_left
   rw[<-e,u.Iib x hy]
   exact ⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
  obtain ⟨H,he⟩:=dv
  refine ⟨H,?_,?_,?_⟩
  .by_cases hn:H=0
   .simp[hn]
   have t:(ATn D (u.ASr y) (u.denom y)).natDegree<=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.SN7 x safe hy
   rw[e,he,natDegree_mul (pow_ne_zero _ cn) (mul_ne_zero (pow_ne_zero _ u.hz.rn) hn),
    natDegree_mul (pow_ne_zero _ u.hz.rn) hn] at t
   simp only[natDegree_pow] at t
   omega
  .rw[<-map_pow,<-map_mul,<-he]
   exact (Et2 D _ _ _ b.1).1
  .obtain ⟨_,_,jS,AZK,ea,eb,_⟩:=tp.Au5
   apply (show IsCoprime (v.t^4) ((p.r u.z)^4) from rt.symm.pow).dvd_of_dvd_mul_left
   rw[←he]
   obtain ⟨AVr,hb⟩:=tb
   unfold ATn
   dsimp only[D]
   rw[ea,eb,hb]
   exact ⟨jS*A^4+AZK*A^2*AVr^2+(x.d u.z u.hz.mem).D.gj 0*AVr^4,by ring⟩
include N in
theorem S27 (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B) (U:Finset K) (sub:U⊆u.V)
  (A AS6:K->K[X]) (C9c:∀y∈U,u.u6P y (A y) (AS6 y))
  (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t) (tb:∀y∈U,v.t∣AS6 y):
  let D:=(x.d u.z u.hz.mem).D
  let b:=(p.r u.z).natDegree
  let t:=v.t.natDegree
  let ws:=1048575+b+2*t+uez.AKg v u.z
  let H:=4*1048575+cost D+4*t
  ∃ μ:K[X],μ.natDegree<=b/\∀ y∈U,∃tr:ufD.B4x d D.f1 D.f0 (p.r u.z) μ
    (AS6 y) (u.ARB y) (b+t) ws (ws+H) (ws+3*H-2),v.t^4∣tr.e∧v.t^12∣tr.g:=by
 intro D b t ws H
 obtain ⟨μ,md,hd⟩:=u.S7U ch.rt
 refine ⟨μ,md,fun y yo=>?_⟩
 have hy:=sub yo
 obtain ⟨G,gd,ge,vt⟩:=u.Skb x ch.safe hy (C9c y yo) tp ch.rt (tb y yo)
 have e:=u.u93 hy (C9c y yo)
 obtain ⟨c,cn,cp,ea,eb⟩:=C9c y yo
 have n:=e.2.2
 have APg:=u.u2I hy
 rw[eb,natDegree_mul cn e.2.1] at APg
 have dv:p.r u.z∣A y+μ*AS6 y:=by
  apply cp.dvd_of_dvd_mul_left
  rw[mul_add,mul_left_comm c μ,<-ea,<-eb]
  exact hd y
 have l:=u.hz.rg
 exact OpQ N (u2T D) _ _ _ _ _ _ (u.FpU N x hy) e.1 ge
  u.hz.rn dv (b+t) ws H (by unfold b t;omega) (by unfold ws b t;omega)
  (by unfold ws b t;omega) (by unfold ws b t;omega) gd v.t vt (tb y yo)
end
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
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:AEP (FractionRing L[X])}
variable (N':Native (F:=L) dL)
variable {AhU DcX AQ5 J₁:Type}
section
include N N' in
theorem M5a {MG AB3:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B) (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.ARB).card)
  (ALt:Finset K) (ss:ALt⊆U) (nm:140<=(ALt.image u.ARB).card)
  (A E':K->K[X]) (C9c:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+MG<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (h' f':Nd L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.AKg v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree<=1048575+uez.AKg v u.z)
  (F:CRJ L AhU AQ5) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (AOG T:ℕ) (st:48000000<=AOG)
  (CdF:G1N (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
   v.t.natDegree (uez.AKg v u.z) δ AOG T (F.cost+R.cost) (MG+AB3))
  (ok:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈ALt->T'=T)/\T'<=12000000/\G2I (MG+AB3) F R D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.ARB y)
       (1048575+uez.AKg v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree AOG T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.ARB/\(U.image u.ARB).card<=V.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  intro D
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,AlY,rk⟩:=CdF
  have tb (y:K) (hy:y∈U):v.t∣E' y:=by
   obtain ⟨_,_,_,_,_,_,_,_,_,dvb,_⟩:=ok y hy
   exact dvb
  obtain ⟨m,md,tt⟩:=u.S27 N x ch U sub A E' C9c tp tb
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+uez.AKg v u.z) (4*1048575+cost D)
     (p.r u.z).natDegree v.t.natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a v.t≠0:=Polynomial.map_ne_zero v.tn
  obtain ⟨W,wd,valid⟩:=(M4L N' span view F R (p.r u.z) m).add (AkP.Lp8 Q tn mm ce mc (pc.trans (by decide)))
  have td:(a v.t).natDegree=v.t.natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.EXm W
  have le:finrank L W<=finrank K V:=Q.M2Z W
  rw[AkP.dim] at wd
  have rank:11*k<finrank K V:=by omega
  refine u.S1y N x Q m V U sub many ALt ss nm kp ?_ rank ce mc pc
  intro _ _ y hy
  obtain ⟨tr,tec,tgc⟩:=tt y hy
  let H9N:B4x d D.f1 D.f0 (p.r u.z) m (E' y) (u.ARB y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (u.ARB y) dL:=by
   unfold u7E
   rw[<-urU,<-urU,<-(F9N N N' _).1,<-map_mul]
   exact congrArg (BU8 K L) (u.FpU N x (sub hy))
  have hd:=u.u93 (sub hy) (C9c y hy)
  obtain ⟨T',oY,tu,AHA⟩:=ok y hy
  rw[<-dd] at AHA
  by_cases z:y∈ALt
  .have eq:=oY z
   subst T'
   have h:=DcE N N' span view F R kp v.tn rfl H9N tec tgc (md.trans bw) u.hz.rn hd.2.1 rfl dy (by omega:4*T<=AOG)
    p₀ AlY AHA W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
   exact ⟨h.1,fun _=>h.2⟩
  have h:=DcE N N' span view F R (show 0<k+4*T' by omega) v.tn rfl H9N tec tgc (md.trans bw) u.hz.rn hd.2.1 rfl dy
   (by omega:4*T'<=AOG) p₀ (by omega) AHA W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
  exact ⟨h.1,fun e=>False.elim (z e)⟩
end
section
include N N' in
theorem S1z {MG AB3:ℕ} (x:Pin f w g P Az) {B:K->K[X]} (ch:A0K u g B) (tp:ube.uh7 (x.d u.z u.hz.mem).D v.t)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.ARB).card)
  (ALt:Finset K) (ss:ALt⊆U) (nm:140<=(ALt.image u.ARB).card)
  (A E':K->K[X]) (C9c:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+MG<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (de:δ<=4*uez.AKg v u.z+2) (h' f':Nd L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.AKg v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree<=1048575+uez.AKg v u.z)
  (lN:CRJ L AhU AQ5) (P₁:CRJ L DcX J₁) (AIv R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (AS6 AOG T D3i:ℕ)
  (AUJ:uol (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (uez.AKg v u.z))
  (e:AS6+3*1476660=4*1048575+cost (x.d u.z u.hz.mem).D+62680)
  (s:64471600+8*AS6<=AOG+D3i) (sd:D3i<=133500)
  (tr:7257940+2*AS6+D3i<=T+255000) (RTY:T<=12000000)
  (AD1:13631475+4*(p.r u.z).natDegree+17*v.t.natDegree+uez.AKg v u.z+3*cost (x.d u.z u.hz.mem).D+3*δ<=2*T)
  (tax:uol.GAc (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree
   (uez.AKg v u.z) δ AOG T AS6 MG (lN.cost+AIv.cost) (P₁.cost+R₁.cost) AB3)
  (ImO:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈ALt->T'=T)/\T'<=12000000/\G2I (MG+AB3) lN AIv D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.ARB y)
       (1048575+uez.AKg v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree AOG T')
  (ImP:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈ALt->T'=T)/\T'<=12000000/\G2I (MG+AB3) P₁ R₁ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.ARB y)
       (1048575+uez.AKg v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree (AOG+T+8*MG-(7257940+2*AS6)) T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.ARB/\(U.image u.ARB).card<=V.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  rcases AUJ.LXq de e s sd tr AD1 tax with a|b
  .exact u.M5a N N' x ch tp U sub many ALt ss nm A E' C9c red δ h' f' view bw lN AIv _ _ (by omega) a ImO
  .exact u.M5a N N' x ch tp U sub many ALt ss nm A E' C9c red δ h' f' view bw P₁ R₁ _ _ (by omega) b ImP
end
end vP.AAA.Reduced.Equiv
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxReflectPlans51
section UnitPlainSharp60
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
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3
open vP.AAA.Reduced.Equiv
local notation "ι" => algebraMap K L
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
include N in
theorem SkP (D:Mt) (tag:K->RatK)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (tc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).Kw 124)
  (mc:∀a,(F.mid a).natDegree<=69)
  (pc:∀a,(F.top a).natDegree<=14)
  (kp:0<k)
  (ok:
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\RA k (F.four r))
  (FG6:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (vK:11*k<finrank K M):
  ∃ T:Finset RatK,T⊆U.image tag/\(U.image tag).card<=T.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image tag,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have Abh:∃ A g:Nd K,BmL d D.f1 D.f0 A g 1300 (U.image tag):=by
  refine Mx6 N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp _ (Finset.Subset.refl _) (by omega) ?_ FG6 vK
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).1
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).2
  .intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2
 obtain ⟨A,a,Abh⟩:=Abh
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0<finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.LW D.f1 d (U.image tag):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,Abh,Abh.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.Ifb _ inj v zm ze zt))⟩
include N in
theorem SNz (D:Mt) (tag:K->RatK)
  (b:AkP) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (kp:0<k)
  (ok:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\RA k (fun a:V=>F.four r a.val))
  (vK:11*k<finrank K V) (nc:b.B43<=124) (mc:b.col 1<=69) (pc:b.col 2<=12):
  ∃ T:Finset RatK,T⊆U.image tag/\(U.image tag).card<=T.card/\
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (1:K[X]) μ
 let Fv:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have hd:=D.uhq.le
 have fd:=D.uj0
 refine SkP N D tag U dy many Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ vK
 .intro a hm he ht
  exact Subtype.ext (b.faithful (1:K[X]) μ n hn (one_ne_zero:(1:K[X])≠0) a.val hm he ht)
 .exact fun a=>b.flat (1:K[X]) μ n a.val
 .intro a
  have m:=b.tc (1:K[X]) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 .exact fun a=>(b.FHc (1:K[X]) μ a.val hd fd 1).trans mc
 .exact fun a=>(b.FHc (1:K[X]) μ a.val hd fd 2).trans (pc.trans (by decide))
 .intro s
  obtain ⟨T,sub,size,rows⟩:=b.Mvj D.f1 D.f0 (1:K[X]) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainSharp60
