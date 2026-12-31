import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirrorGauge51
set_option Elab.async false
set_option linter.all false
section UnitFourthNatPass48
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
open udl
theorem uAt7 (A:Finset I) (y:I→ K):
  ∃Yu:K[X],Yu.derivative=0∧∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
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
theorem uB7i (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t) (sz:7≤ V.card)
  (a₀:K):
  let M:=loc (sites g (normalize v.t))
  ∃Yu W:K[X],Yu.derivative=0∧IsCoprime v.t W ∧
  ∀z∈V,∃G:K[X],u.umv a₀ z=(C (a₀^q)+C (z^q))*W+v.t*(p.r z*Yu+M*G):=by
 let A:=sites g (normalize v.t)
 obtain ⟨Yu₀,d₀,h₀⟩:=uAt7 A u₀
 obtain ⟨Yu₁,d₁,h₁⟩:=uAt7 A u₁
 let Yu:=Yu₀+C (a₀^q)*Yu₁
 let W:=v.V+v.t*(p.r a₀*Yu₁+p.r₁*Yu)
 refine ⟨Yu,W,by simp only[Yu,map_add,derivative_mul,derivative_C,d₀,d₁,mul_zero,zero_mul,zero_add],v.cop.add_mul_left_right _,?_⟩
 intro z hz
 let d:=x.d z (u.good z (sub hz)).mem
 have fit:loc A∣w.P z-(Yu₀+C (z^q)*Yu₁):=by
  rw[←pow_one (loc A)]
  apply umV
  intro i hi
  have H:=(at_sites d (charges u x hq (sub hz) (rt z hz)) i hi V (by omega)).1
  rw[←d.fitSet,d.fullFits] at H
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,h₀ _ hi,h₁ _ hi,x.msg _ (u.good z (sub hz)).mem]
  exact sub_eq_zero.mpr (H.trans (d.received i))
 obtain ⟨Q,eq⟩:=fit
 refine ⟨p.r a₀*Q,?_⟩
 change u.umv a₀ z=_+v.t*(p.r z*Yu+loc A*(p.r a₀*Q))
 rw[LinearJet.Pencil.Reduced.Equiv.umv,sub_eq_iff_eq_add.mp eq]
 have r:p.r z=p.r a₀+(C (a₀^q)+C (z^q))*p.r₁:=by
  unfold LinearJet.Pencil.r LinearJet.x
  linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X])
 rw[r]
 unfold W Yu LinearJet.Pencil.Reduced.Equiv.denom LinearJet.Pencil.Reduced.u LinearJet.x
 linear_combination -(C (a₀^q)+C (z^q))*p.r₁*v.t*(Yu₀+C (a₀^q)*Yu₁)*CharTwo.two_eq_zero (R:=K[X]) -
  C (a₀^q)*p.r a₀*v.t*Yu₁*CharTwo.two_eq_zero (R:=K[X])
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open udl uhr
theorem uB7h (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t)
  {V:Finset K} (sub:V⊆u.V) (rtV:∀z∈V,IsCoprime (p.r z) v.t) (sz:7≤ V.card)
  (th:loc (sites g (normalize v.t))∣v.t)
  (xc:loc (sites g (normalize v.t))∣(x.d a₀ (u.good a₀ h₀).mem).D.gj 0)
  (m₀:p.r₀.derivative=0) (m₁:p.r₁.derivative=0):
  ∃ node:Node50 (x.d a₀ (u.good a₀ h₀).mem).D v.t (loc (sites g (normalize v.t))),node.L0=0:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 let h:=loc (sites g (normalize v.t))
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.uA2j x h₀ hq rt
 have gg:=(charges u x hq h₀ rt).simple_cop (th.trans (normalize_associated _).symm.dvd) xc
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
 obtain ⟨yu,W,d₀,cW,lab⟩:=T47.uB7i u x hq sub rtV sz a₀
 let a:Fin 7 ↪ ↥V:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.umv a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.uAhh a₀ hq rt (a:=z l) (b:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r a₀
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right cW
 have graph (k:Fin 7):v.t^6*h∣liftC d.D (m k) (n k*v.t):=by
  rw[←x.cform p a₀ (u.good a₀ h₀).mem (m k) (n k*v.t)]
  unfold m n z
  change v.t^6*h∣p.con w a₀ (u.umv a₀ (a k).val) (u.denom (a k).val)
  rw[u.uAlq x h₀ (sub (a k).property)]
  exact dvd_zero _
 have ok (k:Fin 7):=T47.uCV2 d.D v.t R W p.r₁ A B M E yu h m n k ea eb pm pe v.tn
  (graph k) xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (tr₀ _ xc dc) (tr₀ _ xa da) (tr₀ _ xb db)
  (lab _ (a k).property).choose (C (a₀^q)+C ((z k)^q))
  (by simp only[map_add,derivative_C,zero_add]) (lab _ (a k).property).choose_spec
  (by unfold n R Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [←mul_assoc,←pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[←mul_assoc];exact sols 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[←add_comm (R.derivative*p.r₁),←derivative_mul,ukK]
 refine ⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,d₀,
  sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩,?_⟩
 change R*p.r₁.derivative+R.derivative*p.r₁=0
 simp only[R,Pencil.r,LinearJet.x,map_add,derivative_mul,m₀,m₁,derivative_C,zero_mul,mul_zero,zero_add]
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7 ub7.Fixed
namespace udl
noncomputable section
section
set_option maxHeartbeats 1100000
variable {t:K[X]}
theorem uB7m {W:Finset I} {P:K[X]} (fl:P.derivative=0) (dv:loc W∣P):
  loc W^2∣P:=by
 apply umV
 intro i hi
 obtain ⟨Q,hq⟩:=(loc_factor i W hi).trans dv
 rw[hq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at fl
 rw[hq,pow_two]
 exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left fl⟩
theorem uAt8 {W:Finset I} {P ZZ:K[X]} (fl:P.derivative=0) (zd:ZZ.derivative=0) (nz:ZZ≠0)
  (dv:ZZ*loc W∣P):ZZ*loc W^2∣P:=by
 obtain ⟨Q,hq⟩:=(dvd_mul_right _ _).trans dv
 rw[hq,derivative_mul,zd,zero_mul,zero_add] at fl
 rw[hq] at dv ⊢
 exact mul_dvd_mul (dvd_refl _) (uB7m ((mul_eq_zero.mp fl).resolve_left nz)
  ((mul_dvd_mul_iff_left nz).mp dv))
structure DuoPoleJet50 (D:ubN) (t E:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 y:K[X]
 cop:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 l:E^2∣Mi D 0-ρ*y*C₀
 m:t^2*E^2∣Mi D 1-t^2*(ρ*y*B)
 n:t^4*E^2∣Mi D 2-t^4*(ρ*y*A)
 da:t*E^2∣(g*A).derivative-ρ*A
 db:t*E^2∣(g*B).derivative-ρ*B
 dc:t*E^2∣(g*C₀).derivative-ρ*C₀
theorem uB7l {U:Finset I} (tn:t≠0) (jet:Node50 D t (loc U)) (ln:jet.L0=0) (et:loc U∣t)
  (simple:∀x:L₀,zmap x t=0→zmap x (D.gj 0)=0→zmap x (D.gj 0).derivative≠0):
  Nonempty (DuoPoleJet50 D t (loc U)):=by
 obtain ⟨A,B,m,n,H,W,y,ha,hb,hm,hn,cp,_,yd,da,db,dc,pl,pm,pn,pk⟩:=jet
 change W=0 at ln
 have cop:=cp.mul_left (cp.of_isCoprime_of_dvd_left et)
 rw[ln,zero_mul,add_zero] at pm pn
 replace pm:=cop.dvd_of_dvd_mul_left pm
 replace pn:=cop.dvd_of_dvd_mul_left pn
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x g=0
  ·have van {p:K[X]} (d:g∣p):zmap x p=0:=by obtain ⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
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
  apply (zcop _ _).mpr
  intro x
  by_contra! h
  have cn:zmap x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have gn:zmap x g=0:=by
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
 obtain ⟨U₁,V,uv⟩:=cp.mul_left (show IsCoprime (loc U^2) H from (cp.of_isCoprime_of_dvd_left et).pow_left)
 have inv (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(U₁*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 let ρ:=-V*L
 have der (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
  replace dp:=uAt8 (ukK _) (uc9 _) (pow_ne_zero _ tn) dp
  rw[derivative_mul,←mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,←mul_add,mul_assoc t t] at dp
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
  have e:=uAt8 d zd nz di
  have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
  convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
  linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨⟨g,a,b,c,ρ,y,cg,ha,hb,hc,?_,?_,?_,der _ da,der _ db,der _ dc⟩⟩
 ·simpa only [one_mul] using gen 0 1 c derivative_one one_ne_zero (der _ dc)
   (by simpa only [one_mul] using pl)
 ·apply gen 1 (t^2) b (uc9 _) (pow_ne_zero _ tn) (der _ db)
  rw[hm,pow_two,mul_assoc t t,mul_assoc t t,←mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pm)
 ·apply gen 2 (t^4) a (ufG _) (pow_ne_zero _ tn) (der _ da)
  rw[hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,←mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pn)
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem uB7k {E:K[X]} (p:DuoPoleJet50 D t E):
  ∃H,Duo50 t E D.f0 D.f1 H:=by
 obtain ⟨α₀,hα₀⟩:=p.l
 obtain ⟨α₂,hα₂⟩:=p.m
 obtain ⟨α₄,hα₄⟩:=p.n
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C α₀+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5
 let W:BiPoly K:=C p.ρ*X^1+C (p.ρ*p.y)
 refine ⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact utF (utF (u83 (dvd_mul_right _ _)) (u83 (dvd_mul_right _ _))) (uAXk _ _)
 ·unfold H
  exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.cop
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[ugW.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp hα₀,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,uc9,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,ufG,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  ring
 ·exact utF (utF (utF (utF (utF (uAXk α₀ t) (uzb t 1 α₁)) (uzb t 2 α₂)) (uzb t 3 α₃)) (uzb t 4 α₄)) (uzb t 5 α₅)
 ·have plus {u v:BiPoly K}:u.natDegree≤5→v.natDegree≤5→(u+v).natDegree≤5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (show (C α₀:BiPoly K).natDegree≤5 by simp) (uqp 5 (t^1*α₁) (i:=1) (by decide))) (uqp 5 (t^2*α₂) (i:=2) (by decide))) (uqp 5 (t^3*α₃) (i:=3) (by decide))) (uqp 5 (t^4*α₄) (i:=4) (by decide))) (uqp 5 (t^5*α₅) (i:=5) (by decide))
 ·apply Taper.small
  unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
 ·unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
theorem uB7j {E:K[X]} {F G H:BiPoly K} (h:Duo50 t E F G H) {u:K[X]} (ut:u∣t):Duo50 u E F G H:=by
 have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end udl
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
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.LinearJet.Pencil.Reduced.Equiv
section
theorem data {V:Finset K} (sz:6≤ V.card) (t:K[X]) (tm:t.Monic)
  (d:∀z∈V,NativeAt g z (P z) (Az z))
  (ch:∀z h,Charges (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
  (tight:Bool) (duo:tight=true→∀z hz,loc (sites g t)∣t→loc (sites g t)∣(d z hz).D.gj 0 →
    Fixed.uADA t (loc (sites g t)) (d z hz).D.F):
  ∃p:ueX.udl.Data g (sites g t) V P t,
   p.E.natDegree=(sites g t).card∧p.D.natDegree+p.E.natDegree≤ t.natDegree∧p.tight=tight:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain ⟨R,eq,rm,cop⟩:=et (d z hz) (ch z hz) (ga z hz) am V sz
 let E:=loc (sites g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=⟨R,eq.trans (mul_comm _ _)⟩
 have ra:R∣A:=⟨E,eq⟩
 have at₁:A∣t:=(ga z hz).1
 have ce (B:K[X]) (ba:B∣A) (y:K) (hy:y∈V):
   Mandatory.Center B (ca g.F) (cb g.F) g.F y (P y):=by
  obtain ⟨e0,e1⟩:=coords (d y hy)
  rw[←(d y hy).message]
  exact (ch y hy).center e0 e1 (d y hy).contact.symm (ba.trans at₁) (ba.trans (ga y hy).2.1)
 have bd:R.natDegree+E.natDegree≤ t.natDegree:=by
  have:=natDegree_le_of_dvd at₁ tm.ne_zero
  rwa [eq,natDegree_mul rm.ne_zero em.ne_zero] at this
 refine ⟨⟨R,E,ca g.F,cb g.F,rm,em,tm,ea.trans at₁,cop,coeff_cap g.F q 0,coeff_cap g.F q 1,
  ?_,ce R ra,ce E ea,?_,?_,fun i hi=>loc_factor i (sites g t) hi,?_,tight,?_,
  fun i hk hi=>free_sites (d z hz) (ch z hz) i hk hi V sz⟩,?_,?_,rfl⟩
 ·intro y hy
  rw[←(d y hy).contact]
  exact (ch y hy).shape
 ·intro y hy
  let D:=(d y hy).D
  have gd:GCD t (D.f1.eval D.P) A:=(ga y hy).dual
   ((dvd_pow_self _ (by decide:2≠0)).trans ((ch y hy).germ D.P))
  rw[←(d y hy).message,←(d y hy).contact,←ubN.f1]
  change ∃L:K[X],D.f1.eval D.P=R*E*L∧IsCoprime t L
  rw[show R*E=A from eq.symm]
  exact gd.split ((ch y hy).simple_h at₁ (ga y hy).2.1 _)
 ·intro y hy
  rw[←(d y hy).message,←(d y hy).contact,←ubN.f1]
  exact (d y hy).D.u0K
 ·intro i hi y hy
  have h:=(at_sites (d y hy) (ch y hy) i hi V sz).1
  rw[←(d y hy).fitSet,(d y hy).fullFits] at h
  rw[←(d y hy).message,ubx.udz]
  exact h.trans ((d y hy).received i)
 ·intro tr y hy
  rw[←(d y hy).contact]
  exact duo tr y hy (ea.trans at₁) (ea.trans (ga y hy).2.1)
 ·dsimp only
  exact loc_deg (sites g t)
 ·dsimp only
  exact bd
end
section
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
  (td:v.t.natDegree≤6565) (large:100001000000≤ V.card):
  ∃U⊆V,V.card≤ U.card+551460 ∧
   ∀W⊆U,6≤ W.card → ∃z:ueX.udl.Data g (sites g (normalize v.t)) W P (normalize v.t),
   z.E.natDegree=(sites g (normalize v.t)).card∧z.D.natDegree+z.E.natDegree≤(normalize v.t).natDegree ∧
    (p.r₀.derivative=0→p.r₁.derivative=0→z.tight=true):=by
 let t:=normalize v.t
 have tm:t.Monic:=monic_normalize v.tn
 have tn:t.natDegree≤6565:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
 have subS:V⊆S:=fun z h=>(u.good z (sub h)).mem
 obtain ⟨U,us,b,A,am,gc⟩:=cohort x hq win subS t tm.ne_zero (by omega)
 refine ⟨U,us,by omega,?_⟩
 intro W ws sz
 let tight:=decide (p.r₀.derivative=0∧p.r₁.derivative=0)
 have gd (z:K) (hz:z∈W):GCD t ((x.d z (subS (us (ws hz)))).D.gj 0) A:=by
  rw[←x.c z (subS (us (ws hz)))]
  exact gc z (ws hz)
 have duo (tr:tight=true) (y:K) (hy:y∈W)
   (th:loc (sites g t)∣t) (ec:loc (sites g t)∣(x.d y (subS (us (ws hy)))).D.gj 0):
   Fixed.uADA t (loc (sites g t)) (x.d y (subS (us (ws hy)))).D.F:=by
  obtain ⟨d₀,d₁⟩:=of_decide_eq_true tr
  have dt:=(normalize_associated v.t).dvd
  have e:=th.trans dt
  have ht:=us (ws hy)
  obtain ⟨N,ln⟩:=u.uB7h x (sub ht) hq (rt y ht) sub rt (by omega) e ec d₀ d₁
  have c:=(charges u x hq (sub ht) (rt y ht)).simple
  have sp:∀a:L₀,zmap a v.t=0→zmap a ((x.d y (subS ht)).D.gj 0)=0 →
    zmap a ((x.d y (subS ht)).D.gj 0).derivative≠0:=by
   intro a ha
   exact c a (van_dvd ha (normalize_associated v.t).symm.dvd)
  obtain ⟨r⟩:=uB7l v.tn N ln e sp
  obtain ⟨H,jh⟩:=uB7k r
  rw[ubN.f0,ubN.f1] at jh
  exact ⟨H,uB7j jh dt⟩
 obtain ⟨z,a,b,zt⟩:=data sz t tm (fun y h=>x.d y (subS (us (ws h))))
  (fun z hz=>charges u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am gd tight duo
 exact ⟨z,a,b,fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
section
open ubr.LinearJet.Pencil.Reduced.Equiv ubr.S47
structure Shift (D R:ubN) (r t c b J j:K[X]):Prop where
 rn:r≠0
 dr:r.derivative=0
 tn:t≠0
 cn:c≠0
 rt:IsCoprime r t
 rc:IsCoprime r c
 rJ:IsCoprime r J
 rz:IsCoprime r R.ResY
 ra:IsCoprime r (R.gj 2)
 ct:ChartNative47 D
 h: ∀W:K[X],J*liftH D (W+b) c=j*liftH R W (r*t)
 f: ∀W:K[X],J*(r*t*c)*liftF D (W+b) c=j*(r*t*c)*liftF R W (r*t)+
   j*liftH R W (r*t)*(u7F (r*t) b c).eval W
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
def eps (t c b:K[X]) (Y₁:K[X][X]):=
 C (t.derivative*c-t*c.derivative)*Y₁-C (t*(b.derivative*c+b*c.derivative))
def hstar (R:ubN) (t:K[X]) (B:K[X][X]):=(sc R.f1 t 4).comp B
def fstar (R:ubN) (t:K[X]) (B:K[X][X]):=(sc R.f0 t 5).comp B
theorem hscale (D:ubN) (r B t:K[X]):
  liftH D (r*B) (r*t)=r^4*liftH D B t:=by unfold liftH;ring
theorem fscale (D:ubN) (r B t:K[X]):
  liftF D (r*B) (r*t)=r^5*liftF D B t:=by unfold liftF;ring
theorem hstar_eval (R:ubN) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (hstar R t B).eval x=liftH R (B.eval x) t:=by rw[hstar,eval_comp,hval _ tn]
theorem fstar_eval (R:ubN) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (fstar R t B).eval x=liftF R (B.eval x) t:=by rw[fstar,eval_comp,fval _ tn]
include s
theorem herr (w:K[X]):J*c^4*D.f1.eval w=j*liftH R (c*w-b) (r*t):=by
 have E:=s.h (c*w-b)
 rw[sub_add_cancel,show liftH D (c*w) c=c^4*D.f1.eval w by
  rw[←hOne,←hscale,mul_one],←mul_assoc] at E
 exact E
theorem ferr (w:K[X]):
  J*t*c^6*D.f0.eval w=j*(t*c*liftF R (c*w-b) (r*t)+liftH R (c*w-b) (r*t)*
  ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))):=by
 have E:=s.f (c*w-b)
 rw[sub_add_cancel,show liftF D (c*w) c=c^5*D.f0.eval w by
  rw[←fOne,←fscale,mul_one]] at E
 have et (W:K[X]):(u7F (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
   t*(b.derivative*c+b*c.derivative)):=by
  simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
  ring
 rw[et] at E
 apply mul_left_cancel₀ s.rn
 linear_combination E
theorem hbase:C (J*c^4)*D.f1=C j*hstar R (r*t) (C c*X-C b):=by
 apply Polynomial.funext
 intro W
 rw[eval_mul,eval_C,eval_mul,eval_C,hstar_eval _ (mul_ne_zero s.rn s.tn),eval_sub,
  eval_mul,eval_C,eval_X,eval_C,s.herr]
theorem fbase:C (J*t*c^6)*D.f0=C j*(C (t*c)*fstar R (r*t) (C c*X-C b)+
  hstar R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)):=by
 apply Polynomial.funext
 intro W
 simp only[eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
  hstar_eval _ (mul_ne_zero s.rn s.tn),fstar_eval _ (mul_ne_zero s.rn s.tn)]
 exact s.ferr W
end Shift
end
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
section
include s
theorem jcop:IsCoprime r j:=by
 apply (zcop _ _).mpr
 intro x
 by_contra! h
 have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h.1)
 have he:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.hbase
 have fe:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.fbase
 have uz {L:K[X]} (n:IsCoprime r L):(C (zmap x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
 simp only[Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at fe he
 exact (ugW.nat_prim s.ct x).elim
  (fun p=>p ((mul_eq_zero.mp fe).resolve_left (uz ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
  (fun p=>p ((mul_eq_zero.mp he).resolve_left (uz (s.rJ.mul_right s.rc.pow_right))))
theorem fit_mu: ∃μ V:K[X],c*μ-b=r*V:=by
 obtain ⟨a,k,h⟩:=s.rc
 exact ⟨k*b,-a*b,by linear_combination b*h⟩
theorem fit_eps: ∃L W:K[X],-(b.derivative*c+b*c.derivative)-c^2*L=r*W:=by
 obtain ⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
 let e:=b.derivative*c+b*c.derivative
 refine ⟨-k*e,-a*e,?_⟩
 change -e-c^2*(-k*e)=r*(-a*e)
 linear_combination e*h
end
section
include s
theorem carry_h {μ V:K[X]} (vm:c*μ-b=r*V):
  C (J*c^4)*pull μ r D.f1=C (r^4)*(C j*hstar R t (C c*X+C V)):=by
 apply Polynomial.funext
 intro W
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
 rw[s.herr,hstar_eval _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
  show c*(r*W+μ)-b=r*(c*W+V) by linear_combination vm,hscale]
 ring
theorem carry_f {μ V L M:K[X]} (vm:c*μ-b=r*V)
  (lm:-(b.derivative*c+b*c.derivative)-c^2*L=r*M):
  C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
  C (r^5)*(C j*(C (t*c)*fstar R t (C c*X+C V)+
  hstar R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))):=by
 apply Polynomial.funext
 intro W
 let B:=c*W+V
 let Y₁:=r*W+μ
 have E:c*Y₁-b=r*B:=by unfold Y₁ B;linear_combination vm
 have fe:=s.ferr Y₁
 have he:=s.herr Y₁
 rw[E,hscale,fscale] at fe
 rw[E,hscale] at he
 have ce:(t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
   r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*lm
 rw[ce] at fe
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
  hstar_eval _ s.tn,fstar_eval _ s.tn,eval_sub]
 change J*t*c^6*(D.f0.eval Y₁-L*D.f1.eval Y₁)=
   r^5*(j*(t*c*liftF R B t+liftH R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
 linear_combination fe-(L*t*c^2)*he
end
section
include s
theorem carry {μ V:K[X]} (vm:c*μ-b=r*V):
  ∃H K₀ L:K[X][X],pull μ r D.f1=C r^4*H∧pull μ r D.f0=C r^4*(C r*K₀+H*L):=by
 obtain ⟨A,M,lm⟩:=s.fit_eps
 have req (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
   (eq:C u*P=C (r^l)*Q):C r^l∣P:=
  ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw[eq,map_pow];exact dvd_mul_right _ _)
 obtain ⟨H,he⟩:=req 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.carry_h vm)
 obtain ⟨K₀,ke⟩:=req 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
  _ _ (s.carry_f vm lm)
 refine ⟨H,K₀,C A,he,?_⟩
 rw[he] at ke
 linear_combination ke
theorem leading {μ:K[X]} {H:K[X][X]} (he:pull μ r D.f1=C r^4*H):
  H.natDegree=4∧H.leadingCoeff=D.gj 2:=by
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
 rw[he,natDegree_mul rn hn,←map_pow,natDegree_C,zero_add] at hd
 refine ⟨hd,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
 have cc:D.f1.leadingCoeff=D.gj 2:=by
  unfold Polynomial.leadingCoeff
  rw[D.uhq]
  exact D.ukh 2
 rw[←lt,cc,mul_comm]
set_option maxHeartbeats 90000 in
theorem frame {A μ V:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime r (D.gj 2))
  (flat:(D.gj 2*A).derivative=0):
  Nonempty (ub7.Frame r A μ D.F):=by
 obtain ⟨H,K₀,L,he,fe⟩:=s.carry vm
 obtain ⟨hd,hl⟩:=s.leading he
 have e1:D.F.coeff 1=D.f1:=by rw[ubN.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[ubN.f0]
 have a:(D.F.coeff 1).coeff 4=D.gj 2:=by rw[e1];exact D.ukh 2
 refine ⟨⟨H,K₀,L,s.rn,s.dr,by rw[e1];exact D.uhq.le,
  by rw[e0];exact D.uj0,by rw[a];exact cp,by rw[a];exact flat,?_,by rw[hl];exact cp.symm,
  hd,?_,?_⟩⟩
 ·rw[a,e0,ulj]
  exact D.uqE 2
 ·rw[e1]
  exact he
 ·rw[e0]
  exact fe
end
end Shift
section
open ubr.S47
theorem unramified (R:ubN) {N T:K[X]} (x:L₀)
  (an:zmap x (R.gj 2)≠0) (rn:zmap x R.ResY≠0)
  (nt:zmap x N≠0∨zmap x T≠0) (ct:liftC R N T=0):
  zmap x (liftH R N T)≠0:=by
 intro zero
 by_cases tx:zmap x T=0
 ·have ne:=nt.resolve_right (not_not.mpr tx)
  apply mul_ne_zero an (pow_ne_zero 4 ne)
  simpa [liftH,tx] using zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:zmap x (liftF R N T)=0:=by
  unfold liftC at ct
  have e:=congrArg (zmap x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[←fval _ t0,←eval_map_apply] at fz
 rw[←hval _ t0,←eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree≤5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree≤4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=scaled R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s
omit s in
theorem cscale (R:ubN) (d n t:K[X]):
  liftC R (d*n) (d*t)=d^6*liftC R n t:=by
 rw[liftC,liftC,hscale,fscale,derivative_mul,derivative_mul]
 linear_combination d^5*n*t*liftH R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))
theorem hpass {N T:K[X]} (nt:IsCoprime N T) (ct:liftC R N (T*t)=0):
  IsCoprime r (liftH R N (T*t)):=by
 apply (zcop _ _).mpr
 intro x
 by_cases h:zmap x r=0
 ·have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h)
  refine Or.inr (unramified R x (u s.ra) (u s.rz) ?_ ct)
  refine ((zcop _ _).mp nt x).imp_right ?_
  intro z
  rw[map_mul]
  exact mul_ne_zero z (u s.rt)
 exact Or.inl h
theorem journey {μ V n e d:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime n e)
  (re:r=d*e) (de:c*D.P-b=d*n) (ce:liftC R (c*D.P-b) (r*t)=0):
  d∣D.P-μ∧∃h:K[X],IsCoprime r h∧D.f1.eval D.P=d^4*h:=by
 have dn:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw[←re];exact s.rn)
 have strip {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw[re] at cq;exact cq.of_mul_left_left
 have cop:=strip s.rc
 refine ⟨cop.dvd_of_dvd_mul_left ?_,?_⟩
 ·exact ⟨n-e*V,by linear_combination de-vm-V*re⟩
 rw[de,re,mul_assoc,cscale] at ce
 have cn:liftC R n (e*t)=0:=(mul_eq_zero.mp ce).resolve_left (pow_ne_zero _ dn)
 have E:=s.herr D.P
 rw[de,re,mul_assoc d e t,hscale] at E
 have dp:IsCoprime (d^4) (J*c^4):=strip (s.rJ.mul_right s.rc.pow_right) |>.pow_left
 obtain ⟨h,hh⟩:=dp.dvd_of_dvd_mul_left (by rw[E,mul_left_comm];exact dvd_mul_right _ _)
 rw[hh,mul_left_comm,mul_left_comm j] at E
 have val:=mul_left_cancel₀ (pow_ne_zero 4 dn) E
 have uv:=s.jcop.mul_right (s.hpass cp cn)
 rw[←val] at uv
 exact ⟨h,uv.of_mul_right_right,hh⟩
end Shift
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthNatPass48

section UnitBlockDarbouxReflectSky51
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
section
include N in
theorem uDFt (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  (φ b)^2*d.d1 y=φ (a.derivative*b+a*b.derivative) ∧
  (φ b)^3*d.d2 y=φ (hasseDeriv 2 a*b^2+a.derivative*b*b.derivative +
    a*b.derivative^2+a*b*hasseDeriv 2 b):=by
 have d1:=congrArg d.d1 eq
 have d2:=congrArg d.d2 eq
 rw[d.m1,N.map1,N.map1,hasseDeriv_one] at d1
 rw[d.m2,N.map2,N.map2,N.map1,hasseDeriv_one] at d2
 simp only[map_add,map_mul,map_pow,eq]
 constructor
 ·linear_combination -φ b*d1-(φ b*y*φ b.derivative)*CharTwo.two_eq_zero (R:=RatK)
 ·linear_combination -(φ b)^2*d2+φ b*φ b.derivative*d1-
   ((φ b)^2*y*φ (hasseDeriv 2 b)+φ b*φ a.derivative*φ b.derivative)*
    CharTwo.two_eq_zero (R:=RatK)
theorem hom51 (D:ubN) (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  φ (liftH D a b)=φ b^4*E(y) D.f1∧φ (liftF D a b)=φ b^5*E(y) D.f0:=by
 rw[uAih,u7q,quartic_dx]
 simp only[ucH.quartic,liftH,liftF,map_add,map_mul,map_pow,evC,evX,eq]
 constructor<;>ring
include N in
theorem uCN2 (D:ubN) {a b:K[X]} (bn:b≠0) (y:RatK)
  (eq:φ a=φ b*y) (z:liftC D a b=0):
  E(y) D.f0=E(y) D.f1*d.d1 y:=by
 obtain ⟨eh,ef⟩:=hom51 D a b y eq
 have hn:φ b≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr bn
 apply mul_left_cancel₀ (pow_ne_zero 6 hn)
 have f:=congrArg φ z
 rw[liftC,map_add,map_mul,map_mul,eh,ef,←(uDFt N a b y eq).1,map_zero] at f
 linear_combination f-(φ b^6*E(y) D.f1*d.d1 y)*CharTwo.two_eq_zero (R:=RatK)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem uAXh {y:K} (hy:y∈u.V):φ (u.numer y)=φ (u.denom y)*u.tag47 y:=by
 have hn:φ (u.denom y)≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr (u.dn hy)
 rw[tag47,mul_div_cancel₀ _ hn]
include N in
theorem tagD51 (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  E(u.tag47 y) D.f0=E(u.tag47 y) D.f1*d.d1 (u.tag47 y):=by
 have e:=u.imagecon x hy
 rw[x.cform p u.z u.hz.mem] at e
 exact uCN2 N _ (u.dn hy) (u.tag47 y) (u.uAXh hy) e
end LinearJet.Pencil.Reduced.Equiv
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.S47
theorem uBlj (R:ubN) {N T:K[X]} (x:L₀)
  (tx:zmap x T≠0) (rn:zmap x R.ResY≠0)
  (ct:liftC R N T=0):
  zmap x (liftH R N T)≠0:=by
 intro zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:zmap x (liftF R N T)=0:=by
  unfold liftC at ct
  have e:=congrArg (zmap x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[←fval _ t0,←eval_map_apply] at fz
 rw[←hval _ t0,←eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree≤5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree≤4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=scaled R T 0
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
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
section
def unJ (D:ubN) (r t:K[X]):=
  (Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset).filter (openAt r t)
theorem uAbF (σ:L≃ₐ[K]L) (v:L) (p:K[X]):
  zmap (σ v) p=σ (zmap v p):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | monomial n a=>
   simp only[zapply,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]
   rw[show σ (ι a)=ι a from σ.commutes _]
theorem uDgr (D:ubN) (r t:K[X]) (σ:L≃ₐ[K]L) (v:L)
  (hv:v∈unJ D r t):σ v∈unJ D r t:=by
  obtain ⟨e,hr,ht⟩:=Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
  ·apply Finset.mem_union.mpr
   rcases Finset.mem_union.mp e with k|k
   ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
    exact Or.inl (Finset.mem_image.mpr ⟨i,hi,(σ.commutes _).symm⟩)
   ·right
    rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply] at k ⊢
    rw[uAbF,k,map_zero]
  ·rw[uAbF]
   exact (_root_.map_ne_zero _).mpr hr
  ·rw[uAbF]
   exact (_root_.map_ne_zero _).mpr ht
theorem uApL {p:K[X]} (c:IsCoprime p Ndom) (i:I):zmap (x i) p≠0:=by
  change (p.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
  rw[eval_map_apply]
  exact (_root_.map_ne_zero _).mpr (usH c i)
include a in
theorem uBOc (clean:∀j∈U,IsCoprime (S j) D.ResY)
  {v:L} (hv:v∈unJ D r t) (j:K) (hj:j∈U):zmap v (S j*t)≠0:=by
  obtain ⟨e,_,ht⟩:=Finset.mem_filter.mp hv
  rw[map_mul]
  refine mul_ne_zero ?_ ht
  rcases Finset.mem_union.mp e with k|k
  ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
   exact uApL (a.base _ hj).2.2.1 i
  ·rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply] at k
   exact ((zcop _ _).mp (clean j hj) v).resolve_right (not_not.mpr k)
end
section
theorem Ground.uBOa {M:Finset L} (d:Ground M U D P S r t u g):
  unJ D r t⊆M:=by
  intro i hi
  exact (Finset.union_subset d.grid d.cash) (Finset.mem_filter.mp hi).1
include a
theorem uBOd:
  (∑v∈unJ D r t,rootMultiplicity v (uho D))+
    (20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)≤ D.ResY.natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
  have s:=d.uBOa
  have e:uho D=D.ResY.map ι:=by
   unfold uho h f
   rw[resultant_map_map]
   rfl
  rw[←d.spend,←show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,←Finset.sum_add_distrib]
  apply le_trans _ (upto_ord M D.ResY)
  apply Finset.sum_le_sum
  intro v _
  split
  ·next hv=>
   rw[(a.empty v (Finset.mem_filter.mp hv).2).1,add_zero,e]
   exact le_rfl
  ·rw[zero_add]
   by_cases op:openAt r t v
   ·rw[(a.empty v op).1];exact Nat.zero_le _
   ·have h:=(a.covered v op).1
    rw[e] at h;exact h
theorem uBOb {j:K} (hj:j∈U):
  (∑v∈unJ D r t,ord v (hval D P S t j))+
    (4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=(hval D P S t j).natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
  have s:=d.uBOa
  rw[←d.debit,←d.hdeg j hj,←show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split
  ·next hv=>rw[(a.empty v (Finset.mem_filter.mp hv).2).2.1,add_zero]
  ·next hv=>
   rw[zero_add]
   by_cases op:openAt r t v
   ·rw[(a.empty v op).2.1]
    symm
    by_cases ex:zmap v (S j*t)=0
    ·exact a.pole v op.2 j hj ex
    ·have re:zmap v D.ResY≠0:=by
      intro e
      apply hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr ?_),op⟩
      rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,←zapply]
      exact e
     exact ord_zero (udl.uBlj D v ex re (a.graph j hj).1)
   ·exact ((a.covered v op).2 j hj).symm
end
section
open ugI
open ucH.uco.Grove
def debit78 (D:ubN):Finset I:=
 Finset.univ.filter fun i=>2<=D.k i ∧ OrdinaryOrder (sh D i) 4
theorem uDgn (s:ubh D) (r t:K[X]):
  (∑v∈unJ D r t,u1j s v)+503*D.n0+439*D.n1 <=
    1755*2097152+822*D.n3+30*(udI.debit78 D).card+102*(off s).card:=by
  let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
  have e:unJ D r t⊆M:=Finset.filter_subset _ _
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset e) _) _).trans
  rw[split_fin M Finset.subset_union_left]
  have p0 (v:L) (hv:v∈away M):u1j s v=0:=by
   have no:¬∃i:I,x i=v:=by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
   unfold u1j;split
   .contradiction
   .rfl
  rw[Finset.sum_eq_zero p0,add_zero]
  have p (i:I):u1j s (x i)+503*zero D i+439*one D i<=1755+822*three D i+30*flag (2<=D.k i ∧ OrdinaryOrder (sh D i) 4)+102*flag (i∈off s):=by
   rw[uAp8]
   unfold area51 zero one three flag
   split_ifs<;>omega
  have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,sums0,sums1,sums3,flag_sum,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
   Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
  simpa only[udI.debit78] using c
include a in
theorem u8u {j:K} (hj:j∈U) {i:I}
  (hi:i∈uff D (P j) (S j*t) t):
  x i∈unJ D r t/\hit51 D (P j) (S j*t) (x i)=true:=by
  obtain ⟨_,ht,e⟩:=Finset.mem_filter.mp hi
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
   (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),uApL a.rc i,?_⟩,?_⟩
  .change (t.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero _).mpr ht
  .rw[hit_grid]
   exact decide_eq_true e
include a in
theorem uDgq {j:K} (hj:j∈U):
  (uff D (P j) (S j*t) t).card<=(∑v∈unJ D r t,(if hit51 D (P j) (S j*t) v then 1 else 0)):=by
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image x_inj.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if hit51 D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
include a in
theorem uDgp {j:K} (hj:j∈U):
  1479061<=(∑v∈unJ D r t,(if hit51 D (P j) (S j*t) v then 1 else 0))+loss:=by
  apply (a.many j hj).trans
  apply Nat.add_le_add_right
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image x_inj.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if hit51 D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
end
section
open ugI
open ucH.uco.Grove
include a in
theorem uDgs {j:K} (hj:j∈U) {B:ℕ}
  (work:∀v∈unJ D r t,uATC D (P j) (S j*t) B v):
  let V:=unJ D r t
  let R:=∑v∈V,r51 D (P j) (S j*t) v
  let T:=∑v∈V,usW D (P j) (S j*t) B v
  T<=2*R/\(R+2*1479061<= T+2*(loss+D.n0+D.n1) /\
    3*R+1479061<=2*T+loss+D.n0+D.n1+(debit78 D).card):=by
  intro V R T
  let A:=r51 D (P j) (S j*t)
  let M:=usW D (P j) (S j*t) B
  let F:=uff D (P j) (S j*t) t
  have p (v:L) (hv:v∈V):A v<= M v/\M v<=2*A v:=by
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
  have xh (i:I) (hi:i∈F\low D):2<= M (x i)-A (x i):=by
   obtain ⟨hit,n⟩:=Finset.mem_sdiff.mp hi
   have k:2<= D.k i:=by
    by_contra! h
    exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   obtain ⟨xo,xe⟩:=a.u8u hj hit
   obtain ⟨l,_,g⟩:=work _ xo
   have:=(g i rfl k xe).1
   unfold A M
   omega
  have gain:2*(F\low D).card<=∑v∈V,(M v-A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset e)
   rw[Finset.sum_image x_inj.injOn]
   have h:=Finset.sum_le_sum xh
   rw[Finset.sum_const,smul_eq_mul,mul_comm] at h
   exact h
  have total:R+(∑v∈V,(M v-A v))=T:=by
   change (∑v∈V,A v)+(∑v∈V,(M v-A v))=∑v∈V,M v
   rw[<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v hv=>Nat.add_sub_of_le (p v hv).1
  have co:=a.many j hj
  have l:F.card<=(F\low D).card+(low D).card:=Finset.card_le_card_sdiff_add_card
  rw[low_card] at l
  change 1479061<= F.card+loss at co
  refine ⟨by omega,?_⟩
  let G:=(F\low D)\debit78 D
  have sub:G.image x⊆V:=Finset.Subset.trans (Finset.image_mono x Finset.sdiff_subset) e
  have gain78 (i:I) (h:i∈G):1<=2*M (x i)-3*A (x i):=by
   obtain ⟨hl,hn⟩:=Finset.mem_sdiff.mp h
   obtain ⟨hit,mo⟩:=Finset.mem_sdiff.mp hl
   have k:2<=D.k i:=by
    by_contra! h
    exact mo (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   have no:¬OrdinaryOrder (sh D i) 4:=fun w=>hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,w⟩)
   obtain ⟨xo,xe⟩:=a.u8u hj hit
   have z:=((work _ xo).2.2 i rfl k xe).2 no
   exact Nat.le_sub_of_add_le (by rw[add_comm];exact z)
  have count:G.card<=∑v∈V,(2*M v-3*A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset sub)
   rw[Finset.sum_image x_inj.injOn]
   simpa using Finset.sum_le_sum gain78
  have tot:3*R+(∑v∈V,(2*M v-3*A v))=2*T:=by
   change 3*(∑v∈V,A v)+(∑v∈V,(2*M v-3*A v))=2*(∑v∈V,M v)
   rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v hv=>Nat.add_sub_of_le (work _ hv).1
  have d:(F\low D).card<=G.card+(debit78 D).card:=Finset.card_le_card_sdiff_add_card
  omega
end
end
end udI
end
section
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:udI D U P S r t u g ix loss)
theorem uDjI (D:ubN) (P Q:K[X]) (B:ℕ) (W:Finset L) (plan:Bool):
  (∑v∈W,utK D P Q B v plan)=
   (if plan then 21 else 20)*(∑v∈W,if hit51 D P Q v then 1 else 0)+
   (if plan then 6 else 8)*(∑v∈W,r51 D P Q v)+
    (if plan then (∑v∈W,usW D P Q B v) else 0):=by
  cases plan
  .simp only[utK,Grove.earned,Bool.false_eq_true,ite_false,add_zero,Finset.mul_sum,
    <-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;> simp
  .simp only[utK,Grove.earned,ite_true,Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;> simp
def Base44 (D:ubN) (U:Finset K) (P S:K-> K[X]) (r t u g:K[X])
  (loss:ℕ) (F:Bool-> u9q) (dL:Hasse EL) (y:K-> EK) (T:K->ℕ):=
  ∀j∈U,∃A R:ℕ,1479061<= A+loss /\ (uff D (P j) (S j*t) t).card<=A /\
   R+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree) =
      (liftH D (P j) (S j*t)).natDegree /\
   T j<=2*R/\(R+2*1479061<= T j+2*(loss+D.n0+D.n1) /\
     3*R+1479061<=2*T j+loss+D.n0+D.n1+(udI.debit78 D).card) /\
   ∀plan:Bool,(F plan).provided D.f1 D.f0 (r*t) dL (y j)
      ((if plan then 21 else 20)*A+(if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
theorem uAuy (ct:ChartNative47 D) (s:ubh D) (k:∀i,D.k i<=3)
  (clean:∀j∈U,IsCoprime (S j) D.ResY)
  (y:K-> EK) (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (F:Bool-> u9q) (T:K->ℕ),
   39*(F false).cost+11*(F true).cost+50*(503*D.n0+439*D.n1)+
      50*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) <=
    50*(1755*2097152+822*D.n3+30*(udI.debit78 D).card+102*(off s).card+64*D.ResY.natDegree) /\
    Base44 D U P S r t u g loss F dL y T:=by
  let W:=udI.unJ D r t
  let Q:=fun j=>S j*t
  let B:=U.sup (fun j=>(liftH D (P j) (Q j)).natDegree)
  have cap (v:L) (_:v∈W) (j:K) (hj:j∈U):r51 D (P j) (Q j) v<= B:=by
   have p:=udI.upto_ord {v} (liftH D (P j) (Q j))
   rw[Finset.sum_singleton] at p
   exact p.trans (Finset.le_sup (f:=fun i=>(liftH D (P i) (Q i)).natDegree) hj)
  have ev (j:K) (hj:j∈U):φ (P j)/φ (Q j)=y j:=by
   have bn:φ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] EK)).mpr (a.qn hj)
   rw[eq j hj]
   exact mul_div_cancel_left₀ _ bn
  obtain ⟨F,cost,work,paid⟩:=fill NL N ct s k B U P Q (r*t) W
   (udI.uDgr D r t) (fun v hv=>by
    obtain ⟨v₁,v₂⟩:=(Finset.mem_filter.mp hv).2
    rw[Polynomial.map_mul,eval_mul]
    exact mul_ne_zero v₁ v₂)
   (fun _ hv j hj=>a.uBOc clean hv j hj) a.graph cap
   (fun j hj=>by rw[ev j hj];exact dy j hj) (Scene.load NL)
  refine ⟨F,(fun j=>∑v∈W,usW D (P j) (Q j) B v),?_,?_⟩
  .rw[Finset.sum_add_distrib,<-Finset.mul_sum] at cost
   have b:=udI.uDgn s r t
   have p:=a.uBOd
   unfold W at cost
   omega
  intro j hj
  have b:=a.uDgs hj (work j hj)
  refine ⟨_,_,a.uDgp hj,a.uDgq hj,a.uBOb hj,b.1,b.2,?_⟩
  intro plan
  have p:=paid j hj plan
  rw[ev j hj,uDjI] at p
  exact p
end ugI
namespace ug1
variable {W T:ℕ}
theorem uBV0 (s:At D W T) (j:ℕ):(bot D W T j).derivative=0:=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  .rw[n,reflect_zero,map_zero]
  have b:=s.2.2 j n
  have e:=s.1
  apply mul_left_cancel₀ (X_ne_zero (R:=L))
  rw[mul_zero,flip _ _ 0 (by rw[mul_assoc] at b ⊢;omega) (by omega),(native D j).2.1]
  simp
theorem uBA9 (ct:ChartNative47 D) (s:At D W T):
  Plane51 (curve D W T).h (curve D W T).f:=by
  constructor
  .apply ucH.uco.ug1.evenFlat
   intro i hi
   rw[show i=2*(i/2)+1 by omega,coeff_hz]
  .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[coeff_dXBi,coeff_zero]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   .rw[<-two_mul] at e
    rw[e,(coeff_f ct k).1,uBV0 s]
   .rw[e,(coeff_f ct k).2]
    ext i
    rw[coeff_derivative,coeff_derivative,coeff_zero,<-Nat.cast_succ,<-Nat.cast_succ]
    rcases (show (i+1)%2=0\/(i+1+1)%2=0 by omega) with u|u
    .rw[CharTwo.natCast_eq_mod (i+1),u,Nat.cast_zero,mul_zero]
    .rw[CharTwo.natCast_eq_mod (i+1+1),u,Nat.cast_zero,mul_zero,zero_mul]
  .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[coeff_derivative,<-Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_dXBi]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   .rw[<-two_mul] at e
    rw[e,show (2*k).succ%2=1 by omega,Nat.cast_one,mul_one,(coeff_f ct k).2,coeff_h ct]
   .rw[e,show (2*k+1).succ%2=0 by omega,Nat.cast_zero,mul_zero,coeff_hz,map_zero]
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
include NL in
theorem uDh6 (v:Curve L) (pl:Plane51 v.h v.f) (prim:v.Prim) (an:v.a≠0)
  (rn:resultant v.f v.h 5 4≠0)
  (U:Finset K) (ne:U.Nonempty) (y:K-> EL) (r:K->ℕ)
  (reg:∀ j∈U,high 0 (y j))
  (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
  (hr:∀j∈U,high (r j) (V(y j) v.h))
  (he:∀j∈U,¬high (r j+1) (V(y j) v.h)):
  ∃ (R:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (T:K->ℕ),
   39*(R false).cost+11*(R true).cost<=50*64*(resultant v.f v.h 5 4).rootMultiplicity 0 /\
   ∀j∈U,3*r j<= 2*T j/\T j<=2*r j /\
    ∀plan:Bool,paidUp (R plan) v.h v.f dL (y j)
      ((if plan then 6 else 8)*r j+(if plan then T j else 0)) (T j):=by
  let B:=U.sup r
  obtain ⟨g,ga,gp,gn,m,f,h,q⟩:=uBDh NL v prim an rn U y r B reg graph hr he
   (fun j hj=>Finset.le_sup (f:=r) hj)
  let a:Scene g B v.h v.f:=⟨0,pl,root51,by simpa using f,by simpa using h⟩
  obtain ⟨i,hi⟩:=ne
  letI:Nonempty (g.Sect B):=⟨(q i hi).choose⟩
  have q':=q
  choose! s eq using q'
  obtain ⟨R,c,w⟩:=Scene.load NL a false 0 false (U.image s)
   ⟨ga,gp,gn,by intro h;contradiction⟩
  rw[m,bounty] at c
  let T (j:K):=rate51 false (s j).M (s j).r B
  refine ⟨R,T,by simpa only [Bool.false_eq_true,ite_false,zero_add,mul_assoc] using c,?_⟩
  intro j hj
  have b:=uBDa false (s j) gp
  have e:=(eq j hj).1
  change 3*(s j).r<=2*T j/\T j<=2*(s j).r at b
  refine ⟨by omega,by omega,?_⟩
  intro plan
  by_cases pos:0<(s j).r
  .left
   have g0:high (8*B+100) (y j-ψ (a.point (s j))):=by
    simpa [a,Scene.point] using (eq _ hj).2
   have k:=w _ (Finset.mem_image_of_mem s hj) (y j) (graph j hj) g0 (Or.inr pos) plan
   rw[<-e]
   cases plan<;> simpa [Grove.earned,fit51,T] using k
  .exact Or.inr ⟨by split_ifs<;> omega,reg j hj⟩
end ugI
namespace ug1
open ucH.uco.ug1
theorem uCXX (D:ubN) (ct:ChartNative47 D) (ix:ℕ):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=4*ix+2/\v.a≠0/\v.Prim /\
   resultant v.f v.h 5 4≠0 /\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ /\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<= D.W_F+1:=D.hWF_lo
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear * - wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=least ct ix
  obtain ⟨n,d⟩:=mirror_res ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:Plane51 (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   .rw[h,derivative_map,native.hy,Polynomial.map_zero]
   .rw[f,<-mapDx,native.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,native.fy,mapDx]
  refine ⟨δ,_,by omega,mirror_a ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.caps.1,k.caps.2,mirror_h ct _ _,mirror_f ct k,pl,uBA9 ct k⟩⟩
  unfold R N47.H at *
  omega
theorem uD0M (ct:ChartNative47 D) (ix:ℕ)
  (roof:ix=0 \/ LinearJet.Pencil.Reduced.uez.uj3 D ix):
  ∃T:ℕ,At D (1048575+ix) T/\T<= H D+2:=by
 rcases roof with rfl|roof
 .simpa using upper ct 0
 let T:=H D+1+(H D+1+(1048575+ix))%2
 have q:H D+1<= T/\T<= H D+2:=by unfold T;omega
 have wt:5242875<= D.W_F+1:=D.hWF_lo
 refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
 .intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=ct.hc
  let i:Fin 3:=⟨j,by omega⟩
  have s:=(u07 roof i).1
  have hz:D.f1.coeff (2*j)=D.gj i:=D.ukh i
  rw[h,coeff_map,hz,coe_mapRingHom,natDegree_map]
  rw[Nat.mul_add]
  change (D.gj i).natDegree+(2*j*wY+wY)+2*j*ix<=D.W_F+1 at s
  clear * - q s wt; unfold N47.H at q; unfold wY at s
  omega
 intro j n
 have d:=le_natDegree_of_ne_zero n
 have:=ct.fc
 let i:Fin 3:=⟨j,by omega⟩
 have s:=(u07 roof i).2
 have hz:D.f0.coeff (2*j)=Mi D i:=D.uvp i
 rw[f,coeff_map,hz,coe_mapRingHom,natDegree_map]
 rw[Nat.mul_add]
 change (Mi D i).natDegree+2*j*wY+2*j*ix<=D.W_F+ix at s
 rw [<-Nat.add_assoc (Mi D i).natDegree]
 refine le_trans (Nat.add_le_add_right s 2) ?_
 clear * - q wt
 unfold N47.H at q
 omega
theorem uCSI (ct:ChartNative47 D) (ix:ℕ) (roof:ix=0 \/ LinearJet.Pencil.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃T:ℕ,At D W T/\T<= H D+2/\(curve D W T).Prim:=by
  intro W
  obtain ⟨m,e,k⟩:=uD0M ct ix roof
  have ex:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec ex
  refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' ex (decrease ct u (by unfold W;omega) x)
  have b:=u.large ct
  unfold W at b
  omega
theorem uCXY (D:ubN) (ct:ChartNative47 D) (ix:ℕ) (roof:ix=0 \/ LinearJet.Pencil.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=2/\v.a≠0/\v.Prim /\
   resultant v.f v.h 5 4≠0 /\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ /\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<= D.W_F+1:=D.hWF_lo
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear * - wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=uCSI ct ix roof
  obtain ⟨n,d⟩:=mirror_res ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:Plane51 (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   .rw[h,derivative_map,native.hy,Polynomial.map_zero]
   .rw[f,<-mapDx,native.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,native.fy,mapDx]
  refine ⟨δ,_,by omega,mirror_a ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.caps.1,k.caps.2,mirror_h ct _ _,mirror_f ct k,pl,uBA9 ct k⟩⟩
  unfold R N47.H at *
  omega
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open ucH.uco.ug1
local notation "σ" => liftRat K L
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:udI D U P S r t u g ix loss)
def Top44 (D:ubN) (U:Finset K) (P S:K-> K[X]) (t:K[X]) (ix δ:ℕ) (h' f':BiPoly L)
  (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (dL:Hasse EL) (y:K-> EK) (T:K->ℕ):=
  ∀j∈U,∃R:ℕ,
   R+(liftH D (P j) (S j*t)).natDegree=4*1048575+cost D+δ+4*(S j*t).natDegree /\
   3*R<= 2*T j/\T j<=2*R /\
   ∀plan:Bool,paidUp (F plan) h' f' dL (revTag (1048575+ix) (σ (y j)))
      ((if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
theorem sky44 (roof:ix=0 \/ LinearJet.Pencil.Reduced.uez.uj3 D ix) (ct:ChartNative47 D) (ne:U.Nonempty) (y:K-> EK)
  (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (δ:ℕ) (h' f':BiPoly L) (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (T:K->ℕ),
   δ<=2 /\
   39*(F false).cost+11*(F true).cost+50*64*(D.ResY.natDegree+16*ix+4) <=
    50*64*((20*1048575+9*cost D-4)+9*δ) ∧
   View (1048575+ix) (4*1048575+cost D+δ) (N47.h D) (N47.f D) h' f' ∧
   Top44 D U P S t ix δ h' f' F dL y T:=by
  obtain ⟨δ,v,de,an,prim,rn,res,b⟩:=ug1.uCXY D ct ix roof
  let zeta:=fun j=>revTag (1048575+ix) (σ (y j))
  let Q:=fun j=>S j*t
  let A:=fun j=>liftH D (P j) (Q j)
  let M:=4*1048575+cost D+δ
  let H:=fun j=>M+4*(Q j).natDegree
  let s:=fun j=>H j-(A j).natDegree
  have reg (j:K) (hj:j∈U):high 0 (zeta j):=by
   have e:ψ ((P j).map ι)=ψ ((Q j).map ι)*σ (y j):=by
    simpa only [map_mul,unS,coe_mapRingHom,Q,Polynomial.map_mul] using congrArg (σ) (eq j hj)
   apply uBPo e (udI.mapped (a.qn hj))
   unfold Q
   rw[natDegree_map,natDegree_map,natDegree_mul (a.base j hj).1 a.tn]
   have:=a.deg j hj
   omega
  have graph (j:K) (hj:j∈U):V(zeta j) v.f=V(zeta j) v.h*dL.d1 (zeta j):=by
   apply b.dir NL
   have e:=congrArg (σ) (dy j hj)
   rw[map_mul,urU,urU,(uAA6 N NL _).1] at e
   exact e
  have p (j:K) (hj:j∈U):(A j).natDegree≤ H j ∧
    high (s j) (V(zeta j) v.h)∧¬high (s j+1) (V(zeta j) v.h):=by
   have e:ψ ((A j).map ι)=ψ ((Q j).map ι)^4*V(σ (y j)) (N47.h D):=by
    simpa only [map_mul,map_pow,unS,urU,coe_mapRingHom,A,Q,Polynomial.map_mul]
     using congrArg (σ) (hom51 D _ _ _ (eq j hj)).1
   have z:=uAuY e (udI.mapped (a.qn hj)) (udI.mapped (a.graph j hj).2)
    (b.hEq _) ((reg j hj).ev v.h)
   rw[natDegree_map,natDegree_map] at z
   exact z
  obtain ⟨F,T,c,pay⟩:=uDh6 NL v b.pl' prim an rn U ne zeta s reg graph
   (fun j hj=>(p j hj).2.1) (fun j hj=>(p j hj).2.2)
  refine ⟨δ,v.h,v.f,F,T,de,by omega,b,?_⟩
  intro j hj
  exact ⟨s j,Nat.sub_add_cancel (p j hj).1,pay j hj⟩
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
open Polynomial ubi FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem Recovered.uBjN (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124):
  Q.top*B^8+Q.mid*B^4*(g^2)^4=Q.e*(g^2)^8:=by
 obtain ⟨t,tn,td,eq⟩:=z.track
 have y:=z.bn
 have x:(g^2).natDegree≤1300:=by rw[natDegree_pow];exact z.gn
 have x4:((g^2)^4).natDegree≤5200:=by rw[natDegree_pow];omega
 have x8:((g^2)^8).natDegree≤10400:=by rw[natDegree_pow];omega
 have y4:(B^4).natDegree≤5200:=by rw[natDegree_pow];omega
 have y8:(B^8).natDegree≤10400:=by rw[natDegree_pow];omega
 have j0:=dm bc.2.2 y8
 have j1:=dm (dm bc.1 y4) x4
 have cp:=ds (da j0 j1) (dm bc.2.1 x8)
 apply sub_eq_zero.mp
 apply (mul_eq_zero.mp (sep (c:=s) ((dm td cp).trans_lt (by omega)) ?_)).resolve_left tn
 intro u hu
 rw[map_mul]
 by_cases n:V(u) t=0
 ·rw[n,zero_mul]
 have xb:V(u) B=V(u) (g^2)*«Z» h d u:=by
  rw[map_pow]
  exact mul_left_cancel₀ n (by rw[←mul_assoc];exact eq u hu)
 simp only[map_sub,map_add,map_mul,xb,map_pow,q u hu]
 ring
omit [CharP K 2] in
theorem ends60 {A B C P Q:BiPoly K} (cp:IsRelPrime P Q) (qn:Q≠0)
 (e:A*P^2+B*P*Q=C*Q^2):
  Q∣A∧(A=0→ Q∣B):=by
 refine ⟨?_,?_⟩
 ·apply (cp.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact ⟨C*Q-B*P,by linear_combination e⟩
 ·intro a
  apply cp.symm.dvd_of_dvd_mul_right
  refine ⟨C,?_⟩
  apply mul_right_cancel₀ qn
  rw[a,zero_mul,zero_add] at e
  linear_combination e
theorem Recovered.uAp7 (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124)
  (m:Q.mid.natDegree≤69) (t:Q.top.natDegree≤14)
  (nz:Q.mid=0→ Q.e=0→ Q.top=0→False):
  g.natDegree≤8∧B.natDegree≤31:=by
 have e:=z.uBjN big Q q bc
 have gn:=pow_ne_zero 2 z.jet.gn
 have g4n:=pow_ne_zero 4 gn
 have rel4:IsRelPrime (B^4) ((g^2)^4):=z.rel.pow_left.pow_right
 have e':Q.top*(B^4)^2+Q.mid*(B^4)*((g^2)^4)=Q.e*((g^2)^4)^2:=by
  linear_combination e
 constructor
 ·obtain ⟨w,x⟩:=ends60 rel4 g4n e'
  have bound (U:BiPoly K) (small:U.natDegree≤69) (dv:(g^2)^4∣U) (un:U≠0):g.natDegree≤8:=by
   have h:=natDegree_le_of_dvd dv un
   rw[natDegree_pow,natDegree_pow] at h;omega
  by_cases ht:Q.top=0
  case neg=>exact bound _ (t.trans (by decide)) w ht
  apply bound _ m (x ht)
  intro hm
  rw[ht,hm,zero_mul,zero_mul,zero_mul,zero_add] at e'
  exact nz hm ((mul_eq_zero.mp e'.symm).resolve_right (pow_ne_zero _ g4n)) ht
 by_cases bn:B=0
 ·simp[bn]
 have b4n:=pow_ne_zero 4 bn
 have rev:Q.e*((g^2)^4)^2+Q.mid*((g^2)^4)*(B^4)=Q.top*(B^4)^2:=by
  rw[←e']
  linear_combination (Q.mid*(B^4)*((g^2)^4))*CharTwo.two_eq_zero (R:=BiPoly K)
 obtain ⟨w,x⟩:=ends60 rel4.symm b4n rev
 by_cases ee:Q.e=0
 case neg=>
  have h:=natDegree_le_of_dvd w ee
  rw[natDegree_pow] at h
  have:=bc.2.1;omega
 have hm:Q.mid≠0:=by
  intro em
  simp only[em,ee,zero_mul,add_zero] at rev
  exact nz em ee ((mul_eq_zero.mp rev.symm).resolve_right (pow_ne_zero _ b4n))
 have h:=natDegree_le_of_dvd (x ee) hm
 rw[natDegree_pow] at h
 omega
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.Layout
open Polynomial Module ubi FifthJet Jet51
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
private theorem uDJ1 {dmax:ℕ} {F A:Type} [Field F] (s:Finset F) (f:F→A→F)
  (S:Finset (A→F)) (cnt:S.card≤dmax) (inc:∀y∈s,f y∈Submodule.span F (↑S:Set (A→F))):
  ∃t⊆s,t.card≤dmax∧∀u:A,(∀y∈t,f y u=0)→∀y∈s,f y u=0:=by
 let v:s→A→F:=fun y=>f y
 obtain ⟨κ,a,ha,hsp,hli⟩:=exists_linearIndependent' F v
 let _ :Fintype κ:=Fintype.ofInjective a ha
 have hcard:=finrank_span_eq_card hli
 rw[hsp] at hcard
 have sub:Submodule.span F (Set.range v)≤Submodule.span F (↑S:Set (A→F)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact inc y y.prop
 have le:Fintype.card κ≤dmax:=by
  rw[←hcard]
  apply le_trans (Submodule.finrank_mono sub)
  exact (finrank_span_le_card _).trans (by simpa using cnt)
 refine ⟨Finset.univ.image (fun i=>(a i).val),?_,Finset.card_image_le.trans (by simpa using le),?_⟩
 ·intro y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
  exact (a i).prop
 intro u test y hy
 let L:(A→F)→ₗ[F] F:=LinearMap.proj u
 have kill:Submodule.span F (Set.range v)≤LinearMap.ker L:=by
  rw[←hsp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (test _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 have m:v ⟨y,hy⟩∈Submodule.span F (Set.range v):=Submodule.subset_span ⟨_,rfl⟩
 exact LinearMap.mem_ker.mp (kill m)
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("y")" => eval₂RingHom φ y
variable (b:Layout) (h f:BiPoly K) (r μ:K[X])
omit [CharP K 2] in
theorem uArl (pc:b.col 2≤12) (s:Finset E):
  ∃t⊆s,t.card≤11∧∀u:b.space K,(∀y∈t,V(y) ((b.family h f r μ).top u)=0)→
   ∀y∈s,V(y) ((b.family h f r μ).top u)=0:=by
 let a (j:Fin 3) (k:Fin 2) (l:ℕ) (u:b.space K):=φ ((b.base j k u).coeff (2*l))
 let marks (j:Fin 3) (k:Fin 2):=(Finset.range (b.n j k+1)).image (a j k)
 let S:=marks 2 0∪marks 2 1
 have bound (j:Fin 3) (k:Fin 2):(marks j k).card≤b.n j k+1:=
  Finset.card_image_le.trans (Finset.card_range _).le
 have count:S.card≤11:=by
  have v:=Finset.card_union_le (marks 2 0) (marks 2 1)
  have t:=bound 2 0
  have w:=bound 2 1
  unfold col at pc
  unfold S
  omega
 refine uDJ1 s (fun y u=>V(y) ((b.family h f r μ).top u)) S count ?_
 intro y _
 let U:=Submodule.span E (↑S:Set (b.space K→E))
 have pay (j:Fin 3) (k:Fin 2) (inc:marks j k⊆S):
   (fun u=>V(y) (b.pol r μ j k u))∈U:=by
  let term (l:ℕ):=φ (r^(2*(b.M-24*j.val-2*k.val-l)))*(y+φ μ)^(2*l)
  have eq:(fun u=>V(y) (b.pol r μ j k u))=
    ∑l∈Finset.range (b.n j k+1),term l • a j k l:=by
   funext u
   simp only[pol,LinearMap.comp_apply,turn,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,map_pow,map_add,evX,evC,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term,a]
   apply Finset.sum_congr rfl
   intro l _
   ring
  rw[eq]
  exact U.sum_mem fun l hl=>U.smul_mem _ (Submodule.subset_span (inc (Finset.mem_image_of_mem _ hl)))
 have colM (j:Fin 3) (c₀:marks j 0⊆S) (c₁:marks j 1⊆S):
   (fun u=>V(y) (b.combined h f r μ j u))∈U:=by
  have e:=U.add_mem (pay j 0 c₀) (U.smul_mem (V(y) (R51 h f)) (pay j 1 c₁))
  change (fun u=>V(y) (b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u))∈U
  simp only[map_add,map_mul]
  exact e
 exact colM 2 Finset.subset_union_left Finset.subset_union_right
end
end ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.Layout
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
set_option maxRecDepth 6300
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
section
open Module unc
theorem tagH51 (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  E(u.tag47 y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
 let D:=(x.d u.z u.hz.mem).D
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[formGraph p w (u.good y hy).mem] at n
 have h:liftH D (u.numer y) (u.denom y)≠0:=by
  rw[u.hu_four x hy]
  exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
   (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
 have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
 rw[(hom51 D _ _ _ (u.uAXh hy)).1] at k
 exact right_ne_zero_of_mul k
end
section
open Module
include N in
theorem uDhi (x:Pin f w g P Az)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.tag47).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140≤(V₀.image u.tag47).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
  (tc:let D:=(x.d u.z u.hz.mem).D
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree≤69)
  (pc:∀a,(F.top a).natDegree≤14)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    ∀y∈U,let r:=u.tag47 y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)∧(y∈V₀→paid k (F.four r)))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card≤11∧∀a,(∀y∈t,E(y) (F.top a)=0)→
   ∀y∈w,E(y) (F.top a)=0)
  (room:11*k< finrank K M):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image u.tag47,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image u.tag47):=by
  refine uAuo N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4≤5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp (V₀.image u.tag47) (Finset.image_mono _ ss) nm ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.tagD51 N x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.tagH51 x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z (ss hz)).2 hz
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image u.tag47):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
end
section
open ufD
theorem uDy2 (rt:IsCoprime (p.r u.z) v.t):
  ∃μ:K[X],μ.natDegree≤(p.r u.z).natDegree ∧
    ∀ y:K,p.r u.z∣u.numer y+μ*u.denom y:=by
  have h:IsCoprime (p.r u.z) p.r₁:=p.cop.add_mul_right_left _
  obtain ⟨μ,md,hd⟩:=remShift (p.r u.z) (p.r₁*v.t) v.V u.hz.rn (h.mul_right rt)
  refine ⟨μ,md,fun y=>?_⟩
  have z:u.numer y+μ*u.denom y=
    p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.r₁*v.t)):=by
   change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
   unfold LinearJet.Pencil.r LinearJet.x
   linear_combination -(C (u.z^q)*μ*p.r₁*v.t)*CharTwo.two_eq_zero (R:=K[X])
  rw[z]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
theorem uBAJ {y:K} (hy:y∈u.V):
  (u.numer y).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree+uez.excess v u.z:=by
 have ud:(v.u u.z y).natDegree≤ v.V.natDegree:=by
  change ((C (u.z^q)+C (y^q))*v.V).natDegree≤_
  rw[←map_add]
  exact natDegree_C_mul_le _ _
 have pd:=w.pd y (u.good y hy).mem
 have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
  (le_refl (w.P y).natDegree))
 unfold numer uez.excess
 rw[show wY=1048575 from rfl]
 exact (natDegree_add_le _ _).trans (by omega)
theorem uCSN (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  (liftH D (u.numer y) (u.denom y)).natDegree ≤
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
 intro D
 obtain ⟨a,b⟩:=safe
 rw[x.a _ u.hz.mem] at a
 rw[x.b _ u.hz.mem] at b
 have t:g.WF-5242874=cost D:=by
  rw[←(x.d u.z u.hz.mem).weight]
  change D.W_F-5242874=D.W_F+1-5242875
  omega
 rw[t] at a b
 have c:=(degABC D).2.2
 have nd:=u.uBAJ hy
 have bd:=u.u2I hy
 have ea:(D.gj 2).natDegree+4*uez.excess v u.z≤ cost D:=a
 have eb:(D.gj 1).natDegree+2*uez.excess v u.z≤ cost D+2*1048575:=b
 have ec:(D.gj 0).natDegree≤ cost D+4*1048575:=c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=u.numer y^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=u.numer y^2)
 have m3:=natDegree_mul_le (p:=D.gj 1*u.numer y^2) (q:=u.denom y^2)
 have m4:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
 rw[natDegree_pow] at m1 m2 m3 m4
 unfold liftH
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end
section
open ufD Module
include N in
theorem uDhg (x:Pin f w g P Az)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.tag47).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140≤(V₀.image u.tag47).card)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    let F:=b.family D.f1 D.f0 (p.r u.z) μ
    ∀y∈U,let r:=u.tag47 y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)∧(y∈V₀→paid k (fun a:V=>F.four r a.val)))
  (room:11*k< finrank K V) (nc:b.ceiling≤124) (mc:b.col 1≤69) (pc:b.col 2≤12):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.tag47∧(U.image u.tag47).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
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
 refine u.uDhi N x U sub many V₀ ss nm Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (p.r u.z) μ n hn u.hz.rn a.val hm he ht)
 ·exact fun a=> b.flat (p.r u.z) μ n a.val
 ·intro _ a
  have m:=b.tc (p.r u.z) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.colDeg (p.r u.z) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.colDeg (p.r u.z) μ a.val hd fd 2).trans (pc.trans (by decide))
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.uArl D.f1 D.f0 (p.r u.z) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end
section
open ufD
def u6P (y:K) (A B:K[X]):=
  ∃ c:K[X],c≠0∧IsCoprime (p.r u.z) c∧u.numer y=c*A∧u.denom y=c*B
theorem u93 {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B):
  φ A=φ B*u.tag47 y∧B≠0∧A.natDegree≤1048575+uez.excess v u.z+B.natDegree:=by
 obtain ⟨c,cn,_,e₁,e₂⟩:=a
 have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr cn
 have e:=u.uAXh hy
 rw[e₁,e₂,map_mul,map_mul,mul_assoc] at e
 have bn:=u.dn hy
 rw[e₂] at bn
 refine ⟨mul_left_cancel₀ n e,right_ne_zero_of_mul bn,?_⟩
 have h:=u.u2I hy
 rw[e₂,natDegree_mul cn (right_ne_zero_of_mul bn)] at h
 by_cases an:A=0
 ·simp[an]
 have z:=u.uBAJ hy
 rw[e₁,natDegree_mul cn an] at z
 omega
theorem uDKN (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B):
  let D:=(x.d u.z u.hz.mem).D
  ∃ H:K[X],H.natDegree≤4*1048575+cost D+4*v.t.natDegree ∧
    φ (p.r u.z)^4*φ H=φ B^4*E(u.tag47 y) D.f1:=by
  intro D
  have b:=u.u93 hy a
  obtain ⟨c,cn,cp,e₁,e₂⟩:=a
  have e:liftH D (u.numer y) (u.denom y)=c^4*liftH D A B:=by
   rw[e₁,e₂];unfold liftH;ring
  have dv:(p.r u.z)^4∣liftH D A B:=by
   apply (show IsCoprime ((p.r u.z)^4) (c^4) from cp.pow).dvd_of_dvd_mul_left
   rw[←e,u.hu_four x hy]
   exact ⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
  obtain ⟨H,he⟩:=dv
  refine ⟨H,?_,?_⟩
  ·by_cases hn:H=0
   ·simp[hn]
   have t:(liftH D (u.numer y) (u.denom y)).natDegree ≤
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.uCSN x safe hy
   rw[e,he,natDegree_mul (pow_ne_zero _ cn) (mul_ne_zero (pow_ne_zero _ u.hz.rn) hn),
    natDegree_mul (pow_ne_zero _ u.hz.rn) hn] at t
   simp only[natDegree_pow] at t
   omega
  ·rw[←map_pow,←map_mul,←he]
   exact (hom51 D _ _ _ b.1).1
include N in
theorem uDjg (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) (U:Finset K) (sub:U⊆u.V)
  (A E₀:K→ K[X]) (divs:∀y∈U,u.u6P y (A y) (E₀ y)):
  let D:=(x.d u.z u.hz.mem).D
  let b:=(p.r u.z).natDegree
  let t:=v.t.natDegree
  let ws:=1048575+b+2*t+uez.excess v u.z
  let H:=4*1048575+cost D+4*t
  ∃ μ:K[X],μ.natDegree≤ b∧∀ y∈U,Nonempty (ufD.Travel51 d D.f1 D.f0 (p.r u.z) μ
    (E₀ y) (u.tag47 y) (b+t) ws (ws+H) (ws+3*H-2)):=by
 intro D b t ws H
 obtain ⟨μ,md,hd⟩:=u.uDy2 ch.rt
 refine ⟨μ,md,fun y yo=>?_⟩
 have hy:=sub yo
 obtain ⟨G,gd,ge⟩:=u.uDKN x ch.safe hy (divs y yo)
 have e:=u.u93 hy (divs y yo)
 obtain ⟨c,cn,cp,ea,eb⟩:=divs y yo
 have n:=e.2.2
 have d₀:=u.u2I hy
 rw[eb,natDegree_mul cn e.2.1] at d₀
 have dv:p.r u.z∣A y+μ*E₀ y:=by
  apply cp.dvd_of_dvd_mul_left
  rw[mul_add,mul_left_comm c μ,←ea,←eb]
  exact hd y
 have l:=u.hz.rg
 exact travel N (u2T D) _ _ _ _ _ _ (u.tagD51 N x hy) e.1 ge
  u.hz.rn dv (b+t) ws H (by unfold b t;omega) (by unfold ws b t;omega)
  (by unfold ws b t;omega) (by unfold ws b t;omega) gd
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:Hasse (FractionRing L[X])}
variable (N':Native (F:=L) dL)
variable {I₀ I₁ J₀ J₁:Type}
section
include N N' in
theorem uBO1 {cut bonus:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.tag47).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140≤(V₀.image u.tag47).card)
  (A E':K→ K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree≤1048575+uez.excess v u.z)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (S₀ T:ℕ) (st:48000000≤ S₀)
  (offer:uADR (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
   v.t.natDegree (uez.excess v u.z) δ S₀ T (F.cost+R.cost) (cut+bonus))
  (ok:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀→T'=T)∧T'≤12000000∧uAEn (cut+bonus) F R D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  intro D
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  obtain ⟨m,md,tt⟩:=u.uDjg N x ch U sub A E' divs
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+uez.excess v u.z) (4*1048575+cost D)
     (p.r u.z).natDegree v.t.natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a v.t≠0:=Polynomial.map_ne_zero v.tn
  obtain ⟨W,wd,valid⟩:=(uBEl N' span view F R (p.r u.z) m).add (Layout.pad68 Q tn mm ce mc (pc.trans (by decide)))
  have td:(a v.t).natDegree=v.t.natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W≤ finrank K V:=Q.uBCM W
  rw[Layout.dim] at wd
  have rank:11*k< finrank K V:=by omega
  refine u.uDhg N x Q m V U sub many V₀ ss nm kp ?_ rank ce mc pc
  intro _ _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (p.r u.z) m (E' y) (u.tag47 y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (u.tag47 y) dL:=by
   unfold u7E
   rw[←urU,←urU,←(uAA6 N N' _).1,←map_mul]
   exact congrArg (liftRat K L) (u.tagD51 N x (sub hy))
  have hd:=u.u93 (sub hy) (divs y hy)
  -- Trials with small fourth coefficient charge supply the rank witnesses.
  -- All other trials only need the first conclusion, so their auxiliary
  -- fourth coefficient bounds are allowed to be larger.
  obtain ⟨T',same,tu,plan⟩:=ok y hy
  rw[←dd] at plan
  by_cases z:y∈V₀
  ·have eq:=same z
   subst T'
   have h:=pay73 N N' span view F R kp v.tn rfl trav (md.trans bw) u.hz.rn hd.2.1 rfl dy (by omega:4*T≤S₀)
    p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
   exact ⟨h.1,fun _=>h.2⟩
  have h:=pay73 N N' span view F R (show 0<k+4*T' by omega) v.tn rfl trav (md.trans bw) u.hz.rn hd.2.1 rfl dy
   (by omega:4*T'≤S₀) p₀ (by omega) plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
  exact ⟨h.1,fun e=>False.elim (z e)⟩
end
section
include N N' in
theorem uDhh {cut bonus:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.tag47).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140≤(V₀.image u.tag47).card)
  (A E':K→ K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (de:δ≤4*uez.excess v u.z+2) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree≤1048575+uez.excess v u.z)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:uol (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (uez.excess v u.z))
  (e:E₀+3*1476501=4*1048575+cost (x.d u.z u.hz.mem).D+70253)
  (s:64404020+8*E₀≤ S₀+Debt) (sd:Debt≤141200)
  (tr:7241999+2*E₀+Debt≤ T+251600) (tmax:T≤12000000)
  (tight:13631475+4*(p.r u.z).natDegree+17*v.t.natDegree+uez.excess v u.z+3*cost (x.d u.z u.hz.mem).D+3*δ≤2*T)
  (tax:uol.uABt (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree
   (uez.excess v u.z) δ S₀ T E₀ cut (P₀.cost+R₀.cost) (P₁.cost+R₁.cost) bonus)
  (pay₀:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀→T'=T)∧T'≤12000000∧uAEn (cut+bonus) P₀ R₀ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T')
  (pay₁:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀→T'=T)∧T'≤12000000∧uAEn (cut+bonus) P₁ R₁ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.tag47 y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree (S₀+T+8*cut-(7241999+2*E₀)) T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧(U.image u.tag47).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tight tax with a|b
  ·exact u.uBO1 N N' x ch U sub many V₀ ss nm A E' divs red δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact u.uBO1 N N' x ch U sub many V₀ ss nm A E' divs red δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxReflectPlans51

section UnitPlainSharp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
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
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3
open LinearJet.Pencil.Reduced.Equiv
local notation "ι" => algebraMap K L
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
include N in
theorem uDK7 (D:ubN) (tag:K→ RatK)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (tc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree≤69)
  (pc:∀a,(F.top a).natDegree≤14)
  (kp:0< k)
  (ok:
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)∧paid k (F.four r))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card≤11∧∀a,(∀y∈t,E(y) (F.top a)=0)→
   ∀y∈w,E(y) (F.top a)=0)
  (room:11*k< finrank K M):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image tag,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image tag):=by
  refine uAuo N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4≤5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp _ (Finset.Subset.refl _) (by omega) ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).1
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).2
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image tag):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
include N in
theorem uCSA (D:ubN) (tag:K→ RatK)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (kp:0< k)
  (ok:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)∧paid k (fun a:V=>F.four r a.val))
  (room:11*k< finrank K V) (nc:b.ceiling≤124) (mc:b.col 1≤69) (pc:b.col 2≤12):
  ∃ T:Finset RatK,T⊆U.image tag∧(U.image tag).card≤T.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T∧g.natDegree≤8∧A.natDegree≤31:=by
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
 refine uDK7 N D tag U dy many Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (1:K[X]) μ n hn (one_ne_zero: (1:K[X])≠0) a.val hm he ht)
 ·exact fun a=> b.flat (1:K[X]) μ n a.val
 ·intro a
  have m:=b.tc (1:K[X]) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.colDeg (1:K[X]) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.colDeg (1:K[X]) μ a.val hd fd 2).trans (pc.trans (by decide))
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.uArl D.f1 D.f0 (1:K[X]) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainSharp60
