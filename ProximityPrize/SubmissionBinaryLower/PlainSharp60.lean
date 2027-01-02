import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeCore50
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMirrorGauge51
set_option Elab.async false
set_option linter.all false
section UnitFourthNatPass48
section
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
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
namespace T47
open Matrix
open UG
lemma hIo (A:Finset I) (y:I-> K):
  ∃Yu:K[X],Yu.derivative=0/\∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
 have c:Function.Surjective (fun z:K=>z^2):=by
  apply Finite.surjective_of_injective
  intro x z a
  change x^2=z^2 at a
  apply sub_eq_zero.mp
  refine eq_zero_of_pow_eq_zero (n:=2) ?_
  linear_combination a+(z^2-x*z)*CharTwo.two_eq_zero (R:=K)
 choose h he using fun i=>c (y i)
 let Yu:=Lagrange.interpolate A BinaryIRSProfile.domain h
 refine⟨Yu^2,RA _,?_⟩
 intro i b
 have v:Yu.eval (BinaryIRSProfile.domain i)=h i:=
  Lagrange.eval_interpolate_at_node h BinaryIRSProfile.domain.injective.injOn b
 rw[eval_pow,v];exact he i
lemma lce (u:v.Equiv w) (x:Pin f w g P Az) (B:q=1\/q=2)
  {V:Finset K} (e:V⊆u.V) (D:∀z∈V,IsCoprime (p.r z) v.t) (J:7<=V.card)
  (a:K):
  let M:=loc (GA g (normalize v.t))
  ∃Yu W:K[X],Yu.derivative=0/\IsCoprime v.t W /\
  ∀z∈V,∃G:K[X],u.umv a z=(C (a^q)+C (z^q))*W+v.t*(p.r z*Yu+M*G):=by
 let A:=GA g (normalize v.t)
 obtain⟨c,h,k⟩:=hIo A u₀
 obtain⟨b,j,l⟩:=hIo A u₁
 let Yu:=c+C (a^q)*b
 let W:=v.V+v.t*(p.r a*b+p.r₁*Yu)
 refine⟨Yu,W,by simp only[Yu,map_add,derivative_mul,derivative_C,h,j,mul_zero,zero_mul,zero_add],v.XA.add_mul_left_right _,?_⟩
 intro z m
 let d:=x.d z (u.good z (e m)).mem
 have n:loc A∣w.P z-(c+C (z^q)*b):=by
  rw[<-pow_one (loc A)]
  apply umV
  intro i o
  have H:=(cRh d (att u x B (e m) (D z m)) i o V (by omega)).1
  rw[<-d.fitSet,d.fullFits] at H
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,k _ o,l _ o,x.msg _ (u.good z (e m)).mem]
  exact sub_eq_zero.mpr (H.trans (d.received i))
 obtain⟨Q,s⟩:=n
 refine⟨p.r a*Q,?_⟩
 change u.umv a z=_+v.t*(p.r z*Yu+loc A*(p.r a*Q))
 rw[HE.Iu.NO.Equiv.umv,sub_eq_iff_eq_add.mp s]
 have r:p.r z=p.r a+(C (a^q)+C (z^q))*p.r₁:=by
  unfold HE.Iu.r HE.x
  linear_combination -C (a^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X])
 rw[r]
 unfold W Yu HE.Iu.NO.Equiv.denom HE.Iu.NO.u HE.x
 linear_combination -(C (a^q)+C (z^q))*p.r₁*v.t*(c+C (a^q)*b)*CharTwo.two_eq_zero (R:=K[X]) -
  C (a^q)*p.r a*v.t*b*CharTwo.two_eq_zero (R:=K[X])
end T47
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open UG uhr
lemma lcd (x:Pin f w g P Az) {c:K} (j:c∈u.V) (hq:q=1\/q=2) (rt:IsCoprime (p.r c) v.t)
  {V:Finset K} (wa:V⊆u.V) (wc:∀z∈V,IsCoprime (p.r z) v.t) (sz:7<=V.card)
  (N:loc (GA g (normalize v.t))∣v.t)
  (xc:loc (GA g (normalize v.t))∣(x.d c (u.good c j).mem).D.gj 0)
  (i:p.r₀.derivative=0) (F:p.r₁.derivative=0):
  ∃ node:aDS (x.d c (u.good c j).mem).D v.t (loc (GA g (normalize v.t))),node.L0=0:=by
 let d:=x.d c (u.good c j).mem
 let h:=loc (GA g (normalize v.t))
 obtain⟨A,B,M,E,H,wd,ea,eb,pm,pe,cH,O,db,dc,_⟩:=u.hzf x j hq rt
 have gg:=(att u x hq j rt).fO1 (N.trans (normalize_associated _).symm.dvd) xc
 have S (a:K[X]) (O:v.t^2∣(v.t*H*a).derivative):h∣a:=by
  have d:=N.trans (uw3 v.tn cH O dc)
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right xc a.derivative)).mp d)
 have xa:=S A O
 have xb:=S B db
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply(cH.mul_left (cH.of_isCoprime_of_dvd_left N)).dvd_of_dvd_mul_left
  exact(dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) N).trans q)
 have s (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t∣v.t.derivative*Q:=by
  have dr:=(dvd_mul_right v.t h).trans (tr Q k q)
  rw[derivative_mul] at dr
  exact(dvd_add_left (dvd_mul_right _ _)).mp dr
 obtain⟨yu,W,T,cW,U⟩:=T47.lce u x hq wa wc sz c
 let a:Fin 7 ↪ ↥V:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.umv c (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have wb (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.ftr c hq rt (a:=z l) (b:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left N)
 let R:=p.r c
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right cW
 have G (k:Fin 7):v.t^6*h∣alz d.D (m k) (n k*v.t):=by
  rw[<-x.aRv p c (u.good c j).mem (m k) (n k*v.t)]
  unfold m n z
  change v.t^6*h∣p.con w c (u.umv c (a k).val) (u.denom (a k).val)
  rw[u.fvN x j (wa (a k).property)]
  exact dvd_zero _
 have ok (k:Fin 7):=T47.l1z d.D v.t R W p.r₁ A B M E yu h m n k ea eb pm pe v.tn
  (G k) xa xb xc (tr _ xa O) (tr _ xb db) (tr _ xc dc)
  (s _ xc dc) (s _ xa O) (s _ xb db)
  (U _ (a k).property).choose (C (c^q)+C ((z k)^q))
  (by simp only[map_add,derivative_C,zero_add]) (U _ (a k).property).choose_spec
  (by unfold n R Iu.r HE.x;linear_combination -C (c^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have o:=T47.solve m n _ _ wb ok
 have J (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
  apply(WC.of_isCoprime_of_dvd_left N).dvd_of_dvd_mul_left
  apply(mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact o 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[<-add_comm (R.derivative*p.r₁),<-derivative_mul,ukK]
 refine⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,T,
  o 5,o 3,o 1,zero,J _ (o 2),J _ (o 4),J _ (o 6)⟩,?_⟩
 change R*p.r₁.derivative+R.derivative*p.r₁=0
 simp only[R,Iu.r,HE.x,map_add,derivative_mul,i,F,derivative_C,zero_mul,mul_zero,zero_add]
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC DC.akH
namespace UG
noncomputable section
section
set_option maxHeartbeats 1100000
variable {t:K[X]}
lemma lci {W:Finset I} {P:K[X]} (a:P.derivative=0) (c:loc W∣P):
  loc W^2∣P:=by
 apply umV
 intro i d
 obtain⟨Q,b⟩:=(atn i W d).trans c
 rw[b,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at a
 rw[b,pow_two]
 exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left a⟩
lemma hIp {W:Finset I} {P a:K[X]} (c:P.derivative=0) (zd:a.derivative=0) (e:a≠0)
  (b:a*loc W∣P):a*loc W^2∣P:=by
 obtain⟨Q,d⟩:=(dvd_mul_right _ _).trans b
 rw[d,derivative_mul,zd,zero_mul,zero_add] at c
 rw[d] at b ⊢
 exact mul_dvd_mul (dvd_refl _) (lci ((mul_eq_zero.mp c).resolve_left e)
  ((mul_dvd_mul_iff_left e).mp b))
structure fHT (D:kA) (t E:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 y:K[X]
 XA:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 l:E^2∣Mi D 0-ρ*y*C₀
 m:t^2*E^2∣Mi D 1-t^2*(ρ*y*B)
 n:t^4*E^2∣Mi D 2-t^4*(ρ*y*A)
 da:t*E^2∣(g*A).derivative-ρ*A
 db:t*E^2∣(g*B).derivative-ρ*B
 dc:t*E^2∣(g*C₀).derivative-ρ*C₀
lemma lch {U:Finset I} (C:t≠0) (z:aDS D t (loc U)) (ln:z.L0=0) (F:loc U∣t)
  (f:∀x:L₀,VH x t=0->VH x (D.gj 0)=0->VH x (D.gj 0).derivative≠0):
  Nonempty (fHT D t (loc U)):=by
 obtain⟨A,B,m,n,H,W,y,ha,hb,hm,hn,s,_,yd,v,O,l,pl,M,N,pk⟩:=z
 change W=0 at ln
 have q:=s.mul_left (s.of_isCoprime_of_dvd_left F)
 rw[ln,zero_mul,add_zero] at M N
 replace M:=q.dvd_of_dvd_mul_left M
 replace N:=q.dvd_of_dvd_mul_left N
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have P:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply(amh _ _).mpr
  intro x
  by_cases h:VH x g=0
  ·have G {p:K[X]} (d:g∣p):VH x p=0:=by obtain⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (f x (G gt) (G P))
  exact .inl h
 have w (a:K[X]) (v:t^2*loc U∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (uhr.uw3 C s ((dvd_mul_right _ _).trans v) ((dvd_mul_right _ _).trans l))
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right P a.derivative)).mp d)
 obtain⟨a,rfl⟩:=w A v
 obtain⟨b,rfl⟩:=w B O
 obtain⟨c,J⟩:=P
 have S:IsCoprime t c:=by
  apply(amh _ _).mpr
  intro x
  by_contra! h
  have T:VH x (D.gj 0)=0:=by rw[J,map_mul,h.2,mul_zero]
  have gn:VH x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,T]
   ring
  apply f x h.1 T
  rw[J,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
  ring
 rw[J] at l pl
 have dh:t∣(t*H).derivative*g:=by
  apply S.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at l
  exact(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans ((dvd_mul_right _ _).trans l))
 obtain⟨L,hl⟩:=dh
 obtain⟨o,V,uv⟩:=s.mul_left (show IsCoprime (loc U^2) H from (s.of_isCoprime_of_dvd_left F).pow_left)
 have Q (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(o*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 let ρ:=-V*L
 have j (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
  replace dp:=hIp (ukK _) (RA _) (pow_ne_zero _ C) dp
  rw[derivative_mul,<-mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,<-mul_add,mul_assoc t t] at dp
  unfold ρ;rw[mul_assoc (-V) L]
  exact Q _ _ ((mul_dvd_mul_iff_left C).mp dp)
 have k (i:Fin 3) (ZZ p:K[X]) (zd:ZZ.derivative=0) (nz:ZZ≠0)
   (hp:t*loc U^2∣(g*p).derivative-ρ*p)
   (di:ZZ*loc U∣Mi D i+ZZ*((g*p).derivative*y)):
   ZZ*loc U^2∣Mi D i-ZZ*(ρ*y*p):=by
  have d:derivative (Mi D i+ZZ*((g*p).derivative*y))=0:=by
   have m0:derivative (Mi D i)=0:=uif _
   have fd:derivative ((g*p).derivative*y)=0:=by rw[derivative_mul,ukK,yd];ring
   rw[map_add,m0,derivative_mul,zd,fd]
   ring
  have e:=hIp d zd nz di
  have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
  convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
  linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
 refine⟨⟨g,a,b,c,ρ,y,S,ha,hb,J,?_,?_,?_,j _ v,j _ O,j _ l⟩⟩
 ·simpa only[one_mul] using k 0 1 c derivative_one one_ne_zero (j _ l)
   (by simpa only[one_mul] using pl)
 ·apply k 1 (t^2) b (RA _) (pow_ne_zero _ C) (j _ O)
  rw[hm,pow_two,mul_assoc t t,mul_assoc t t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only[mul_assoc] using M)
 ·apply k 2 (t^4) a (ufG _) (pow_ne_zero _ C) (j _ v)
  rw[hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only[mul_assoc] using N)
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
lemma lcg {E:K[X]} (p:fHT D t E):
  ∃H,bQ2 t E D.f0 D.f1 H:=by
 obtain⟨α₀,e⟩:=p.l
 obtain⟨α₂,h⟩:=p.m
 obtain⟨α₄,k⟩:=p.n
 obtain⟨α₅,o⟩:=p.da
 obtain⟨α₃,j⟩:=p.db
 obtain⟨α₁,f⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C α₀+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5
 let W:BiPoly K:=C p.ρ*X^1+C (p.ρ*p.y)
 refine⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact utF (utF (u83 (dvd_mul_right _ _)) (u83 (dvd_mul_right _ _))) (eij _ _)
 ·unfold H
  exact(natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.XA
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[ugW.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp e,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,RA,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,ufG,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp f,sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp j,
   sub_eq_iff_eq_add.mp k,sub_eq_iff_eq_add.mp o]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  ring
 ·exact utF (utF (utF (utF (utF (eij α₀ t) (uzb t 1 α₁)) (uzb t 2 α₂)) (uzb t 3 α₃)) (uzb t 4 α₄)) (uzb t 5 α₅)
 ·have d {u v:BiPoly K}:u.natDegree<=5->v.natDegree<=5->(u+v).natDegree<=5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact d (d (d (d (d (show (C α₀:BiPoly K).natDegree<=5 by simp) (uqp 5 (t^1*α₁) (i:=1) (by decide))) (uqp 5 (t^2*α₂) (i:=2) (by decide))) (uqp 5 (t^3*α₃) (i:=3) (by decide))) (uqp 5 (t^4*α₄) (i:=4) (by decide))) (uqp 5 (t^5*α₅) (i:=5) (by decide))
 ·apply anO.small
  unfold W
  exact(natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
 ·unfold W
  exact(natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
lemma lcf {E:K[X]} {F G H:BiPoly K} (h:bQ2 t E F G H) {u:K[X]} (d:u∣t):bQ2 u E F G H:=by
 have a {q:ℕ} {A:BiPoly K} (v:anO t A q):anO u A q:=fun k=>(pow_dvd_pow_of_dvd d _).trans (v k)
 obtain⟨g,A,c,j,f,b,e,m,l⟩:=h.lift
 exact⟨a h.td,h.hd,h.XA.of_isCoprime_of_dvd_left d,⟨g,A,c,j,f,a b,e,a m,l⟩⟩
end
end
end UG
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC
namespace UG
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
open ubr.HE.Iu.NO.Equiv
section
lemma data {V:Finset K} (o:6<=V.card) (t:K[X]) (v:t.Monic)
  (d:∀z∈V,Hz g z (P z) (Az z))
  (e:∀z h,bh0 (d z h).D t) (A:K[X]) (w:A.Monic) (f:∀z h,GCD t ((d z h).D.gj 0) A)
  (tight:Bool) (n:tight=true->∀z c,loc (GA g t)∣t->loc (GA g t)∣(d z c).D.gj 0 ->
    akH.dg7 t (loc (GA g t)) (d z c).D.F):
  ∃p:ueX.UG.Data g (GA g t) V P t,
   p.E.natDegree=(GA g t).card/\p.D.natDegree+p.E.natDegree<=t.natDegree/\p.tight=tight:=by
 obtain⟨z,c⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain⟨R,l,u,m⟩:=et (d z c) (e z c) (f z c) w V o
 let E:=loc (GA g t)
 have s:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have k:E∣A:=⟨R,l.trans (mul_comm _ _)⟩
 have M:R∣A:=⟨E,l⟩
 have b:A∣t:=(f z c).1
 have r (B:K[X]) (ba:B∣A) (y:K) (a:y∈V):
   aBP.avg B (ca g.F) (cb g.F) g.F y (P y):=by
  obtain⟨C,G⟩:=coords (d y a)
  rw[<-(d y a).message]
  exact(e y a).center C G (d y a).aed.symm (ba.trans b) (ba.trans (f y a).2.1)
 have x:R.natDegree+E.natDegree<=t.natDegree:=by
  have:=natDegree_le_of_dvd b v.ne_zero
  rwa [l,natDegree_mul u.ne_zero s.ne_zero] at this
 refine⟨⟨R,E,ca g.F,cb g.F,u,s,v,k.trans b,m,fQl g.F q 0,fQl g.F q 1,
  ?_,r R M,r E k,?_,?_,fun i j=>atn i (GA g t) j,?_,tight,?_,
  fun i J j=>izj (d z c) (e z c) i J j V o⟩,?_,?_,rfl⟩
 ·intro y a
  rw[<-(d y a).aed]
  exact(e y a).shape
 ·intro y a
  let D:=(d y a).D
  have H:GCD t (D.f1.eval D.P) A:=(f y a).dual
   ((dvd_pow_self _ (by decide:2≠0)).trans ((e y a).dS0 D.P))
  rw[<-(d y a).message,<-(d y a).aed,<-kA.f1]
  change ∃L:K[X],D.f1.eval D.P=R*E*L/\IsCoprime t L
  rw[show R*E=A from l.symm]
  exact H.split ((e y a).fT1 b (f y a).2.1 _)
 ·intro y a
  rw[<-(d y a).message,<-(d y a).aed,<-kA.f1]
  exact(d y a).D.u0K
 ·intro i j y a
  have h:=(cRh (d y a) (e y a) i j V o).1
  rw[<-(d y a).fitSet,(d y a).fullFits] at h
  rw[<-(d y a).message,ubx.udz]
  exact h.trans ((d y a).received i)
 ·intro N y a
  rw[<-(d y a).aed]
  exact n N y a (k.trans b) (k.trans (f y a).2.1)
 ·dsimp only
  exact ada (GA g t)
 ·dsimp only
  exact x
end
section
lemma batch (u:v.Equiv w) (x:Pin f w g P Az) (G:q=1\/q=2) (Q:Xo g)
  {V:Finset K} (l:V⊆u.V) (J:∀z∈V,IsCoprime (p.r z) v.t)
  (td:v.t.natDegree<=6755) (O:100001000000<=V.card):
  ∃U⊆V,V.card<=U.card+567420 /\
   ∀W⊆U,6<=W.card -> ∃z:ueX.UG.Data g (GA g (normalize v.t)) W P (normalize v.t),
   z.E.natDegree=(GA g (normalize v.t)).card/\z.D.natDegree+z.E.natDegree<=(normalize v.t).natDegree /\
    (p.r₀.derivative=0->p.r₁.derivative=0->z.tight=true):=by
 let t:=normalize v.t
 have i:t.Monic:=monic_normalize v.tn
 have tn:t.natDegree<=6755:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
 have j:V⊆S:=fun z h=>(u.good z (l h)).mem
 obtain⟨U,m,b,A,am,gc⟩:=eBr x G Q j t i.ne_zero (by omega)
 refine⟨U,m,by omega,?_⟩
 intro W n sz
 let tight:=decide (p.r₀.derivative=0/\p.r₁.derivative=0)
 have gd (z:K) (s:z∈W):GCD t ((x.d z (j (m (n s)))).D.gj 0) A:=by
  rw[<-x.c z (j (m (n s)))]
  exact gc z (n s)
 have M (tr:tight=true) (y:K) (hy:y∈W)
   (th:loc (GA g t)∣t) (ec:loc (GA g t)∣(x.d y (j (m (n hy)))).D.gj 0):
   akH.dg7 t (loc (GA g t)) (x.d y (j (m (n hy)))).D.F:=by
  obtain⟨B,C⟩:=of_decide_eq_true tr
  have R:=(normalize_associated v.t).dvd
  have e:=th.trans R
  have o:=m (n hy)
  obtain⟨N,ln⟩:=u.lcd x (l o) G (J y o) l J (by omega) e ec B C
  have c:=(att u x G (l o) (J y o)).simple
  have sp:∀a:L₀,VH a v.t=0->VH a ((x.d y (j o)).D.gj 0)=0 ->
    VH a ((x.d y (j o)).D.gj 0).derivative≠0:=by
   intro a ha
   exact c a (bdC ha (normalize_associated v.t).symm.dvd)
  obtain⟨r⟩:=lch v.tn N ln e sp
  obtain⟨H,T⟩:=lcg r
  rw[kA.f0,kA.f1] at T
  exact⟨H,lcf T R⟩
 obtain⟨z,a,b,zt⟩:=data sz t i (fun y h=>x.d y (j (m (n h))))
  (fun z s=>att u x G (l (m (n s))) (J z (m (n s)))) A am gd tight M
 exact⟨z,a,b,fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)⟩
end
end
end UG
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC
namespace UG
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
section
open ubr.HE.Iu.NO.Equiv ubr.S47
structure auR (D R:kA) (r t c b J j:K[X]):Prop where
 rn:r≠0
 dr:r.derivative=0
 tn:t≠0
 cn:c≠0
 rt:IsCoprime r t
 rc:IsCoprime r c
 rJ:IsCoprime r J
 rz:IsCoprime r R.ResY
 ra:IsCoprime r (R.gj 2)
 ct:adH D
 h: ∀W:K[X],J*acq D (W+b) c=j*acq R W (r*t)
 f: ∀W:K[X],J*(r*t*c)*liftF D (W+b) c=j*(r*t*c)*liftF R W (r*t)+
  j*acq R W (r*t)*(u7F (r*t) b c).eval W
namespace auR
variable {R:kA} {r t c b J j:K[X]} (s:auR D R r t c b J j)
def eps (t c b:K[X]) (a:K[X][X]):=
 C (t.derivative*c-t*c.derivative)*a-C (t*(b.derivative*c+b*c.derivative))
def cAm (R:kA) (t:K[X]) (B:K[X][X]):=(sc R.f1 t 4).comp B
def dLR (R:kA) (t:K[X]) (B:K[X][X]):=(sc R.f0 t 5).comp B
lemma cxA (D:kA) (r B t:K[X]):
 acq D (r*B) (r*t)=r^4*acq D B t:=by unfold acq;ring
lemma eBG (D:kA) (r B t:K[X]):
 liftF D (r*B) (r*t)=r^5*liftF D B t:=by unfold liftF;ring
lemma dxK (R:kA) {t:K[X]} (a:t≠0) (B:K[X][X]) (x:K[X]):
 (cAm R t B).eval x=acq R (B.eval x) t:=by rw[cAm,eval_comp,ao9 _ a]
lemma fN3 (R:kA) {t:K[X]} (a:t≠0) (B:K[X][X]) (x:K[X]):
 (dLR R t B).eval x=liftF R (B.eval x) t:=by rw[dLR,eval_comp,b7g _ a]
include s
lemma dS2 (w:K[X]):J*c^4*D.f1.eval w=j*acq R (c*w-b) (r*t):=by
 have E:=s.h (c*w-b)
 rw[sub_add_cancel,show acq D (c*w) c=c^4*D.f1.eval w by
  rw[<-bLE,<-cxA,mul_one],<-mul_assoc] at E
 exact E
lemma gOk (w:K[X]):
  J*t*c^6*D.f0.eval w=j*(t*c*liftF R (c*w-b) (r*t)+acq R (c*w-b) (r*t)*
  ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))):=by
 have E:=s.f (c*w-b)
 rw[sub_add_cancel,show liftF D (c*w) c=c^5*D.f0.eval w by
  rw[<-cED,<-eBG,mul_one]] at E
 have a (W:K[X]):(u7F (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
   t*(b.derivative*c+b*c.derivative)):=by
  simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
  ring
 rw[a] at E
 apply mul_left_cancel₀ s.rn
 linear_combination E
lemma dLU:C (J*c^4)*D.f1=C j*cAm R (r*t) (C c*X-C b):=by
 apply Polynomial.funext
 intro W
 rw[eval_mul,eval_C,eval_mul,eval_C,dxK _ (mul_ne_zero s.rn s.tn),eval_sub,
  eval_mul,eval_C,eval_X,eval_C,s.dS2]
lemma jmi:C (J*t*c^6)*D.f0=C j*(C (t*c)*dLR R (r*t) (C c*X-C b)+
  cAm R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)):=by
 apply Polynomial.funext
 intro W
 simp only[eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
  dxK _ (mul_ne_zero s.rn s.tn),fN3 _ (mul_ne_zero s.rn s.tn)]
 exact s.gOk W
end auR
end
namespace auR
variable {R:kA} {r t c b J j:K[X]} (s:auR D R r t c b J j)
section
include s
lemma jcop:IsCoprime r j:=by
 apply(amh _ _).mpr
 intro x
 by_contra! h
 have u {V:K[X]} (a:IsCoprime r V):=((amh _ _).mp a x).resolve_left (not_not.mpr h.1)
 have c:=congrArg (fun p:K[X][X]=>p.map (VH x)) s.dLU
 have b:=congrArg (fun p:K[X][X]=>p.map (VH x)) s.jmi
 have d {L:K[X]} (n:IsCoprime r L):(C (VH x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
 simp only[Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at b c
 exact(ugW.esv s.ct x).elim
  (fun p=>p ((mul_eq_zero.mp b).resolve_left (d ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
  (fun p=>p ((mul_eq_zero.mp c).resolve_left (d (s.rJ.mul_right s.rc.pow_right))))
lemma dGV: ∃μ V:K[X],c*μ-b=r*V:=by
 obtain⟨a,k,h⟩:=s.rc
 exact⟨k*b,-a*b,by linear_combination b*h⟩
lemma iWf: ∃L W:K[X],-(b.derivative*c+b*c.derivative)-c^2*L=r*W:=by
 obtain⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
 let e:=b.derivative*c+b*c.derivative
 refine⟨-k*e,-a*e,?_⟩
 change -e-c^2*(-k*e)=r*(-a*e)
 linear_combination e*h
end
section
include s
lemma iVg {μ V:K[X]} (a:c*μ-b=r*V):
  C (J*c^4)*pull μ r D.f1=C (r^4)*(C j*cAm R t (C c*X+C V)):=by
 apply Polynomial.funext
 intro W
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
 rw[s.dS2,dxK _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
  show c*(r*W+μ)-b=r*(c*W+V) by linear_combination a,cxA]
 ring
lemma iVf {μ V L M:K[X]} (h:c*μ-b=r*V)
  (g:-(b.derivative*c+b*c.derivative)-c^2*L=r*M):
  C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
  C (r^5)*(C j*(C (t*c)*dLR R t (C c*X+C V)+
  cAm R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))):=by
 apply Polynomial.funext
 intro W
 let B:=c*W+V
 let a:=r*W+μ
 have E:c*a-b=r*B:=by unfold a B;linear_combination h
 have d:=s.gOk a
 have e:=s.dS2 a
 rw[E,cxA,eBG] at d
 rw[E,cxA] at e
 have f:(t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
   r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*g
 rw[f] at d
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
  dxK _ s.tn,fN3 _ s.tn,eval_sub]
 change J*t*c^6*(D.f0.eval a-L*D.f1.eval a)=
   r^5*(j*(t*c*liftF R B t+acq R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
 linear_combination d-(L*t*c^2)*e
end
section
include s
lemma carry {μ V:K[X]} (g:c*μ-b=r*V):
  ∃H a L:K[X][X],pull μ r D.f1=C r^4*H/\pull μ r D.f0=C r^4*(C r*a+H*L):=by
 obtain⟨A,M,h⟩:=s.iWf
 have d (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
   (eq:C u*P=C (r^l)*Q):C r^l∣P:=
  ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw[eq,map_pow];exact dvd_mul_right _ _)
 obtain⟨H,e⟩:=d 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.iVg g)
 obtain⟨a,f⟩:=d 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
  _ _ (s.iVf g h)
 refine⟨H,a,C A,e,?_⟩
 rw[e] at f
 linear_combination f
lemma leading {μ:K[X]} {H:K[X][X]} (b:pull μ r D.f1=C r^4*H):
  H.natDegree=4/\H.leadingCoeff=D.gj 2:=by
 have d:(C r*(X:K[X][X])).natDegree=1:=natDegree_C_mul_X _ s.rn
 have a:(pull μ r D.f1).natDegree=4:=by
  rw[pull,natDegree_comp,d,natDegree_taylor,D.uhq,mul_one]
 have rn:C r^4≠(0:K[X][X]):=pow_ne_zero _ (C_ne_zero.mpr s.rn)
 have f:H≠0:=by
  intro h
  rw[b,h,mul_zero,natDegree_zero] at a
  contradiction
 have c:=congrArg (@Polynomial.leadingCoeff K[X] _) b
 rw[pull,leadingCoeff_comp (show (C r*(X:K[X][X])).natDegree≠0 by rw[d];decide),leadingCoeff_C_mul_X,
  leadingCoeff_taylor,natDegree_taylor,D.uhq,leadingCoeff_mul,
  leadingCoeff_pow,leadingCoeff_C] at c
 rw[b,natDegree_mul rn f,<-map_pow,natDegree_C,zero_add] at a
 refine⟨a,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
 have e:D.f1.leadingCoeff=D.gj 2:=by
  unfold Polynomial.leadingCoeff
  rw[D.uhq]
  exact D.ukh 2
 rw[<-c,e,mul_comm]
set_option maxHeartbeats 90000 in
lemma frame {A μ V:K[X]} (n:c*μ-b=r*V) (h:IsCoprime r (D.gj 2))
  (e:(D.gj 2*A).derivative=0):
  Nonempty (DC.Frame r A μ D.F):=by
 obtain⟨H,d,L,j,k⟩:=s.carry n
 obtain⟨l,m⟩:=s.leading j
 have g:D.F.coeff 1=D.f1:=by rw[kA.f1]
 have f:D.F.coeff 0=D.f0:=by rw[kA.f0]
 have a:(D.F.coeff 1).coeff 4=D.gj 2:=by rw[g];exact D.ukh 2
 refine⟨⟨H,d,L,s.rn,s.dr,by rw[g];exact D.uhq.le,
  by rw[f];exact D.uj0,by rw[a];exact h,by rw[a];exact e,?_,by rw[m];exact h.symm,
  l,?_,?_⟩⟩
 ·rw[a,f,ulj]
  exact D.uqE 2
 ·rw[g]
  exact j
 ·rw[f]
  exact k
end
end auR
section
open ubr.S47
lemma iCE (R:kA) {N T:K[X]} (x:L₀)
  (f:VH x (R.gj 2)≠0) (m:VH x R.ResY≠0)
  (l:VH x N≠0\/VH x T≠0) (b:alz R N T=0):
  VH x (acq R N T)≠0:=by
 intro zero
 by_cases a:VH x T=0
 ·have k:=l.resolve_right (not_not.mpr a)
  apply mul_ne_zero f (pow_ne_zero 4 k)
  simpa [acq,a] using zero
 have d:T≠0:=fun e=>a (by rw[e,map_zero])
 have c:VH x (liftF R N T)=0:=by
  unfold alz at b
  have e:=congrArg (VH x) b
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact(mul_eq_zero.mp e).resolve_left a
 rw[<-b7g _ d,<-eval_map_apply] at c
 rw[<-ao9 _ d,<-eval_map_apply] at zero
 have g:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have j:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans g) (natDegree_map_le.trans j) (by decide) c zero
 rw[resultant_map_map] at e
 have h:=a2C R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 a) m e
end
namespace auR
variable {R:kA} {r t c b J j:K[X]} (s:auR D R r t c b J j)
include s
omit s in
lemma f8W (R:kA) (d n t:K[X]):
  alz R (d*n) (d*t)=d^6*alz R n t:=by
 rw[alz,alz,cxA,eBG,derivative_mul,derivative_mul]
 linear_combination d^5*n*t*acq R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))
lemma dLW {N T:K[X]} (c:IsCoprime N T) (b:alz R N (T*t)=0):
  IsCoprime r (acq R N (T*t)):=by
 apply(amh _ _).mpr
 intro x
 by_cases h:VH x r=0
 ·have u {V:K[X]} (a:IsCoprime r V):=((amh _ _).mp a x).resolve_left (not_not.mpr h)
  refine Or.inr (iCE R x (u s.ra) (u s.rz) ?_ b)
  refine((amh _ _).mp c x).imp_right ?_
  intro z
  rw[map_mul]
  exact mul_ne_zero z (u s.rt)
 exact Or.inl h
lemma dDh {μ V n e d:K[X]} (z:c*μ-b=r*V) (w:IsCoprime n e)
  (f:r=d*e) (k:c*D.P-b=d*n) (m:alz R (c*D.P-b) (r*t)=0):
  d∣D.P-μ/\∃h:K[X],IsCoprime r h/\D.f1.eval D.P=d^4*h:=by
 have o:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw[<-f];exact s.rn)
 have a {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw[f] at cq;exact cq.of_mul_left_left
 have g:=a s.rc
 refine⟨g.dvd_of_dvd_mul_left ?_,?_⟩
 ·exact⟨n-e*V,by linear_combination k-z-V*f⟩
 rw[k,f,mul_assoc,f8W] at m
 have v:alz R n (e*t)=0:=(mul_eq_zero.mp m).resolve_left (pow_ne_zero _ o)
 have E:=s.dS2 D.P
 rw[k,f,mul_assoc d e t,cxA] at E
 have x:IsCoprime (d^4) (J*c^4):=a (s.rJ.mul_right s.rc.pow_right) |>.pow_left
 obtain⟨h,q⟩:=x.dvd_of_dvd_mul_left (by rw[E,mul_left_comm];exact dvd_mul_right _ _)
 rw[q,mul_left_comm,mul_left_comm j] at E
 have l:=mul_left_cancel₀ (pow_ne_zero 4 o) E
 have u:=s.jcop.mul_right (s.dLW w v)
 rw[<-l] at u
 exact⟨h,u.of_mul_right_right,q⟩
end auR
end
end UG
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthNatPass48
section UnitBlockDarbouxReflectSky51
section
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
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
section
include N in
lemma mjd (a b:K[X]) (y:RatK) (c:φ a=φ b*y):
  (φ b)^2*d.d1 y=φ (a.derivative*b+a*b.derivative) /\
  (φ b)^3*d.d2 y=φ (hasseDeriv 2 a*b^2+a.derivative*b*b.derivative +
    a*b.derivative^2+a*b*hasseDeriv 2 b):=by
 have d1:=congrArg d.d1 c
 have d2:=congrArg d.d2 c
 rw[d.m1,N.map1,N.map1,hasseDeriv_one] at d1
 rw[d.m2,N.map2,N.map2,N.map1,hasseDeriv_one] at d2
 simp only[map_add,map_mul,map_pow,c]
 constructor
 ·linear_combination -φ b*d1-(φ b*y*φ b.derivative)*CharTwo.two_eq_zero (R:=RatK)
 ·linear_combination -(φ b)^2*d2+φ b*φ b.derivative*d1-
   ((φ b)^2*y*φ (hasseDeriv 2 b)+φ b*φ a.derivative*φ b.derivative)*
    CharTwo.two_eq_zero (R:=RatK)
lemma b4n (D:kA) (a b:K[X]) (y:RatK) (c:φ a=φ b*y):
  φ (acq D a b)=φ b^4*E(y) D.f1/\φ (liftF D a b)=φ b^5*E(y) D.f0:=by
 rw[eiP,u7q,ctP]
 simp only[Gy.quartic,acq,liftF,map_add,map_mul,map_pow,evC,evX,c]
 constructor<;>ring
include N in
lemma lWH (D:kA) {a b:K[X]} (e:b≠0) (y:RatK)
  (c:φ a=φ b*y) (z:alz D a b=0):
  E(y) D.f0=E(y) D.f1*d.d1 y:=by
 obtain⟨h,g⟩:=b4n D a b y c
 have j:φ b≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr e
 apply mul_left_cancel₀ (pow_ne_zero 6 j)
 have f:=congrArg φ z
 rw[alz,map_add,map_mul,map_mul,h,g,<-(mjd N a b y c).1,map_zero] at f
 linear_combination f-(φ b^6*E(y) D.f1*d.d1 y)*CharTwo.two_eq_zero (R:=RatK)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
lemma eif {y:K} (b:y∈u.V):φ (u.ac3 y)=φ (u.denom y)*u.abB y:=by
 have a:φ (u.denom y)≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr (u.dn b)
 rw[abB,mul_div_cancel₀ _ a]
include N in
lemma cx1 (x:Pin f w g P Az) {y:K} (a:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  E(u.abB y) D.f0=E(u.abB y) D.f1*d.d1 (u.abB y):=by
 have e:=u.bsM x a
 rw[x.aRv p u.z u.hz.mem] at e
 exact lWH N _ (u.dn a) (u.abB y) (u.eif a) e
end HE.Iu.NO.Equiv
end
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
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
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open Ew jZ ubw TK ucZ ucK ucb
open ubr ugW DC
namespace UG
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
open ubr.S47
lemma lvG (R:kA) {N T:K[X]} (x:L₀)
  (a:VH x T≠0) (j:VH x R.ResY≠0)
  (b:alz R N T=0):
  VH x (acq R N T)≠0:=by
 intro zero
 have d:T≠0:=fun e=>a (by rw[e,map_zero])
 have c:VH x (liftF R N T)=0:=by
  unfold alz at b
  have e:=congrArg (VH x) b
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact(mul_eq_zero.mp e).resolve_left a
 rw[<-b7g _ d,<-eval_map_apply] at c
 rw[<-ao9 _ d,<-eval_map_apply] at zero
 have f:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have g:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans f) (natDegree_map_le.trans g) (by decide) c zero
 rw[resultant_map_map] at e
 have h:=a2C R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 a) j e
end
end UG
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
section
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix Di:ℕ}
namespace ME
noncomputable section
variable (a:ME D U P S r t u g ix Di)
section
def unJ (D:kA) (r t:K[X]):=
 (Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset).filter (b2f r t)
lemma fob (σ:L≃ₐ[K]L) (v:L) (p:K[X]):
 VH (σ v) p=σ (VH v p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | monomial n a=>
  simp only[aum,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]
  rw[show σ (ι a)=ι a from σ.commutes _]
lemma mKb (D:kA) (r t:K[X]) (σ:L≃ₐ[K]L) (v:L)
  (d:v∈unJ D r t):σ v∈unJ D r t:=by
  obtain⟨e,b,c⟩:=Finset.mem_filter.mp d
  refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
  ·apply Finset.mem_union.mpr
   rcases Finset.mem_union.mp e with k|k
   ·obtain⟨i,a,rfl⟩:=Finset.mem_image.mp k
    exact Or.inl (Finset.mem_image.mpr ⟨i,a,(σ.commutes _).symm⟩)
   ·right
    rw[Multiset.mem_toFinset,mem_roots (mapped D.aQX),IsRoot,<-aum] at k ⊢
    rw[fob,k,map_zero]
  ·rw[fob]
   exact(_root_.map_ne_zero _).mpr b
  ·rw[fob]
   exact(_root_.map_ne_zero _).mpr c
lemma hEN {p:K[X]} (c:IsCoprime p jF) (i:I):VH (x i) p≠0:=by
 change (p.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
 rw[eval_map_apply]
 exact(_root_.map_ne_zero _).mpr (usH c i)
include a in
lemma hTd (b:∀j∈U,IsCoprime (S j) D.ResY)
  {v:L} (f:v∈unJ D r t) (j:K) (c:j∈U):VH v (S j*t)≠0:=by
  obtain⟨e,_,d⟩:=Finset.mem_filter.mp f
  rw[map_mul]
  refine mul_ne_zero ?_ d
  rcases Finset.mem_union.mp e with k|k
  ·obtain⟨i,g,rfl⟩:=Finset.mem_image.mp k
   exact hEN (a.base _ c).2.2.1 i
  ·rw[Multiset.mem_toFinset,mem_roots (mapped D.aQX),IsRoot,<-aum] at k
   exact((amh _ _).mp (b j c) v).resolve_right (not_not.mpr k)
end
section
lemma atu.hTb {M:Finset L} (d:atu M U D P S r t u g):
 unJ D r t⊆M:=by
 intro i b
 exact(Finset.union_subset d.FU d.cash) (Finset.mem_filter.mp b).1
include a
lemma hTe:
  (∑v∈unJ D r t,rootMultiplicity v (uho D))+
    (20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<=D.ResY.natDegree:=by
  obtain⟨M,d⟩:=(ground:∃M,atu M U D P S r t u g)
  have s:=d.hTb
  have e:uho D=D.ResY.map ι:=by
   unfold uho h f
   rw[resultant_map_map]
   rfl
  rw[<-d.spend,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply le_trans _ (cR3 M D.ResY)
  apply Finset.sum_le_sum
  intro v _
  split
  ·next hv=>
   rw[(a.empty v (Finset.mem_filter.mp hv).2).1,add_zero,e]
   exact le_rfl
  ·rw[zero_add]
   by_cases b:b2f r t v
   ·rw[(a.empty v b).1];exact Nat.zero_le _
   ·have h:=(a.covered v b).1
    rw[e] at h;exact h
lemma hTc {j:K} (b:j∈U):
  (∑v∈unJ D r t,ord v (ao9 D P S t j))+
    (4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=(ao9 D P S t j).natDegree:=by
  obtain⟨M,d⟩:=(ground:∃M,atu M U D P S r t u g)
  have s:=d.hTb
  rw[<-d.debit,<-d.hdeg j b,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split
  ·next hv=>rw[(a.empty v (Finset.mem_filter.mp hv).2).2.1,add_zero]
  ·next hv=>
   rw[zero_add]
   by_cases c:b2f r t v
   ·rw[(a.empty v c).2.1]
    symm
    by_cases f:VH v (S j*t)=0
    ·exact a.OY v c.2 j b f
    ·have k:VH v D.ResY≠0:=by
      intro e
      apply hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr ?_),c⟩
      rw[Multiset.mem_toFinset,mem_roots (mapped D.aQX),IsRoot,<-aum]
      exact e
     exact ord_zero (UG.lvG D v f k (a.graph j b).1)
   ·exact((a.covered v c).2 j b).symm
end
section
open ugI
open Gy.Od.SV
def aO7 (D:kA):Finset I:=
 Finset.univ.filter fun i=>2<=D.k i/\Oi (sh D i) 4
lemma mJ7 (s:pX D) (r t:K[X]):
 (∑v∈unJ D r t,u1j s v)+503*D.n0+439*D.n1 <=
   1755*2097152+822*D.n3+30*(ME.aO7 D).card+102*(off s).card:=by
 let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
 have e:unJ D r t⊆M:=Finset.filter_subset _ _
 apply(Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset e) _) _).trans
 rw[bOL M Finset.subset_union_left]
 have b (v:L) (hv:v∈away M):u1j s v=0:=by
  have d:¬∃i:I,x i=v:=by
   rintro⟨i,rfl⟩
   exact(Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold u1j;split
  .contradiction
  .rfl
 rw[Finset.sum_eq_zero b,add_zero]
 have p (i:I):u1j s (x i)+503*zero D i+439*one D i<=1755+822*three D i+30*flag (2<=D.k i/\Oi (sh D i) 4)+102*flag (i∈off s):=by
  rw[hED]
  unfold bQn zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ch6,b5a,b5b,cRH,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 simpa only[ME.aO7] using c
include a in
lemma u8u {j:K} (d:j∈U) {i:I}
 (b:i∈uff D (P j) (S j*t) t):
 x i∈unJ D r t/\aXs D (P j) (S j*t) (x i)=true:=by
 obtain⟨_,c,e⟩:=Finset.mem_filter.mp b
 refine⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
  (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),hEN a.rc i,?_⟩,?_⟩
 .change (t.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
  rw[eval_map_apply]
  exact(_root_.map_ne_zero _).mpr c
 .rw[fTe]
  exact decide_eq_true e
include a in
lemma mKa {j:K} (c:j∈U):
 (uff D (P j) (S j*t) t).card<=(∑v∈unJ D r t,(if aXs D (P j) (S j*t) v then 1 else 0)):=by
 let F:=uff D (P j) (S j*t) t
 have e:F.image x⊆unJ D r t:=by
  intro z d
  obtain⟨i,b,rfl⟩:=Finset.mem_image.mp d
  exact(a.u8u c b).1
 apply le_trans _ (Finset.sum_le_sum_of_subset e)
 rw[Finset.sum_image aer.injOn]
 refine le_of_eq ?_
 have p (i:I) (b:i∈F):(if aXs D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
  if_pos (a.u8u c b).2
 exact((Finset.sum_congr rfl p).trans (by simp[F])).symm
include a in
lemma mJ9 {j:K} (c:j∈U):
 1478981<=(∑v∈unJ D r t,(if aXs D (P j) (S j*t) v then 1 else 0))+Di:=by
 apply(a.many j c).trans
 apply Nat.add_le_add_right
 let F:=uff D (P j) (S j*t) t
 have e:F.image x⊆unJ D r t:=by
  intro z d
  obtain⟨i,b,rfl⟩:=Finset.mem_image.mp d
  exact(a.u8u c b).1
 apply le_trans _ (Finset.sum_le_sum_of_subset e)
 rw[Finset.sum_image aer.injOn]
 refine le_of_eq ?_
 have p (i:I) (b:i∈F):(if aXs D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
  if_pos (a.u8u c b).2
 exact((Finset.sum_congr rfl p).trans (by simp[F])).symm
end
section
open ugI
open Gy.Od.SV
include a in
lemma mKc {j:K} (o:j∈U) {B:ℕ}
  (b:∀v∈unJ D r t,eeA D (P j) (S j*t) B v):
  let V:=unJ D r t
  let R:=∑v∈V,r51 D (P j) (S j*t) v
  let T:=∑v∈V,usW D (P j) (S j*t) B v
  T<=2*R/\(R+2*1478981<=T+2*(Di+D.n0+D.n1) /\
    3*R+1478981<=2*T+Di+D.n0+D.n1+(aO7 D).card):=by
  intro V R T
  let A:=r51 D (P j) (S j*t)
  let M:=usW D (P j) (S j*t) B
  let F:=uff D (P j) (S j*t) t
  have p (v:L) (m:v∈V):A v<=M v/\M v<=2*A v:=by
   obtain⟨x,y,_⟩:=b v m
   exact⟨by unfold A M;omega,y⟩
  constructor
  .unfold R T
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun v m=>(p v m).2
  have e:((F\low D).image x)⊆V:=by
   intro z hz
   obtain⟨i,s,rfl⟩:=Finset.mem_image.mp hz
   exact(a.u8u o (Finset.mem_sdiff.mp s).1).1
  have xh (i:I) (s:i∈F\low D):2<=M (x i)-A (x i):=by
   obtain⟨f,n⟩:=Finset.mem_sdiff.mp s
   have k:2<=D.k i:=by
    by_contra! h
    exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   obtain⟨J,H⟩:=a.u8u o f
   obtain⟨l,_,g⟩:=b _ J
   have:=(g i rfl k H).1
   unfold A M
   omega
  have N:2*(F\low D).card<=∑v∈V,(M v-A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset e)
   rw[Finset.sum_image aer.injOn]
   have h:=Finset.sum_le_sum xh
   rw[Finset.sum_const,smul_eq_mul,mul_comm] at h
   exact h
  have C:R+(∑v∈V,(M v-A v))=T:=by
   change (∑v∈V,A v)+(∑v∈V,(M v-A v))=∑v∈V,M v
   rw[<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v m=>Nat.add_sub_of_le (p v m).1
  have O:=a.many j o
  have l:F.card<=(F\low D).card+(low D).card:=Finset.card_le_card_sdiff_add_card
  rw[awS] at l
  change 1478981<=F.card+Di at O
  refine⟨by omega,?_⟩
  let G:=(F\low D)\aO7 D
  have u:G.image x⊆V:=Finset.Subset.trans (Finset.image_mono x Finset.sdiff_subset) e
  have c (i:I) (h:i∈G):1<=2*M (x i)-3*A (x i):=by
   obtain⟨Q,W⟩:=Finset.mem_sdiff.mp h
   obtain⟨f,mo⟩:=Finset.mem_sdiff.mp Q
   have k:2<=D.k i:=by
    by_contra! h
    exact mo (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   have no:¬Oi (sh D i) 4:=fun w=>W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,w⟩)
   obtain⟨J,H⟩:=a.u8u o f
   have z:=((b _ J).2.2 i rfl k H).2 no
   exact Nat.le_sub_of_add_le (by rw[add_comm];exact z)
  have q:G.card<=∑v∈V,(2*M v-3*A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset u)
   rw[Finset.sum_image aer.injOn]
   simpa using Finset.sum_le_sum c
  have wa:3*R+(∑v∈V,(2*M v-3*A v))=2*T:=by
   change 3*(∑v∈V,A v)+(∑v∈V,(2*M v-3*A v))=2*(∑v∈V,M v)
   rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v m=>Nat.add_sub_of_le (b _ m).1
  have d:(F\low D).card<=G.card+(aO7 D).card:=Finset.card_le_card_sdiff_add_card
  omega
end
end
end ME
end
section
open Polynomial NQ ubi lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {D:kA}
open afk
open Gy.Od.SV Gy.Od.ufD
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open ubQ Gy Gj Gy.Od
open DF.acG.acd.afC
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix Di:ℕ}
variable (a:ME D U P S r t u g ix Di)
lemma mMf (D:kA) (P Q:K[X]) (B:ℕ) (W:Finset L) (a:Bool):
 (∑v∈W,utK D P Q B v a)=
  (if a then 21 else 20)*(∑v∈W,if aXs D P Q v then 1 else 0)+
  (if a then 6 else 8)*(∑v∈W,r51 D P Q v)+
   (if a then (∑v∈W,usW D P Q B v) else 0):=by
 cases a
 .simp only[utK,SV.a9t,Bool.false_eq_true,ite_false,add_zero,Finset.mul_sum,
   <-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split<;> simp
 .simp only[utK,SV.a9t,ite_true,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split<;> simp
def ezn (D:kA) (U:Finset K) (P S:K-> K[X]) (r t u g:K[X])
  (Di:ℕ) (F:Bool-> u9q) (b:Om EL) (y:K-> EK) (T:K->ℕ):=
  ∀j∈U,∃A R:ℕ,1478981<=A+Di/\(uff D (P j) (S j*t) t).card<=A /\
   R+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree) =
      (acq D (P j) (S j*t)).natDegree /\
   T j<=2*R/\(R+2*1478981<=T j+2*(Di+D.n0+D.n1) /\
     3*R+1478981<=2*T j+Di+D.n0+D.n1+(ME.aO7 D).card) /\
   ∀plan:Bool,(F plan).cRO D.f1 D.f0 (r*t) b (y j)
      ((if plan then 21 else 20)*A+(if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
lemma hJ8 (A:adH D) (s:pX D) (k:∀i,D.k i<=3)
  (e:∀j∈U,IsCoprime (S j) D.ResY)
  (y:K-> EK) (C:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (F:Bool-> u9q) (T:K->ℕ),
   39*(F false).cost+11*(F true).cost+50*(503*D.n0+439*D.n1)+
      50*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) <=
    50*(1755*2097152+822*D.n3+30*(ME.aO7 D).card+102*(off s).card+64*D.ResY.natDegree) /\
    ezn D U P S r t u g Di F dL y T:=by
  let W:=ME.unJ D r t
  let Q:=fun j=>S j*t
  let B:=U.sup (fun j=>(acq D (P j) (Q j)).natDegree)
  have q (v:L) (_:v∈W) (j:K) (c:j∈U):r51 D (P j) (Q j) v<=B:=by
   have p:=ME.cR3 {v} (acq D (P j) (Q j))
   rw[Finset.sum_singleton] at p
   exact p.trans (Finset.le_sup (f:=fun i=>(acq D (P i) (Q i)).natDegree) c)
  have x (j:K) (c:j∈U):φ (P j)/φ (Q j)=y j:=by
   have z:φ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] EK)).mpr (a.qn c)
   rw[C j c]
   exact mul_div_cancel_left₀ _ z
  obtain⟨F,cost,o,h⟩:=fill NL N A s k B U P Q (r*t) W
   (ME.mKb D r t) (fun v w=>by
    obtain⟨m,n⟩:=(Finset.mem_filter.mp w).2
    rw[Polynomial.map_mul,eval_mul]
    exact mul_ne_zero m n)
   (fun _ w j c=>a.hTd e w j c) a.graph q
   (fun j c=>by rw[x j c];exact dy j c) (asa.load NL)
  refine⟨F,(fun j=>∑v∈W,usW D (P j) (Q j) B v),?_,?_⟩
  .rw[Finset.sum_add_distrib,<-Finset.mul_sum] at cost
   have b:=ME.mJ7 s r t
   have p:=a.hTe
   unfold W at cost
   omega
  intro j c
  have b:=a.mKc c (o j c)
  refine⟨_,_,a.mJ9 c,a.mKa c,a.hTc c,b.1,b.2,?_⟩
  intro l
  have p:=h j c l
  rw[x j c,mMf] at p
  exact p
end ugI
namespace ug1
variable {W T:ℕ}
lemma liI (s:At D W T) (j:ℕ):(bot D W T j).derivative=0:=by
 unfold bot
 by_cases n:(f D).coeff (2*j)=0
 .rw[n,reflect_zero,map_zero]
 have b:=s.2.2 j n
 have e:=s.1
 apply mul_left_cancel₀ (X_ne_zero (R:=L))
 rw[mul_zero,flip _ _ 0 (by rw[mul_assoc] at b ⊢;omega) (by omega),(native D j).2.1]
 simp
lemma hNX (a:adH D) (s:At D W T):
 Plane51 (a1H D W T).h (a1H D W T).f:=by
 constructor
 .apply Gy.Od.ug1.esd
  intro i b
  rw[show i=2*(i/2)+1 by omega,dzy]
 .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
  rw[coeff_dXBi,coeff_zero]
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  .rw[<-two_mul] at e
   rw[e,(cdx a k).1,liI s]
  .rw[e,(cdx a k).2]
   ext i
   rw[coeff_derivative,coeff_derivative,coeff_zero,<-Nat.cast_succ,<-Nat.cast_succ]
   rcases(show (i+1)%2=0\/(i+1+1)%2=0 by omega) with u|u
   .rw[CharTwo.natCast_eq_mod (i+1),u,Nat.cast_zero,mul_zero]
   .rw[CharTwo.natCast_eq_mod (i+1+1),u,Nat.cast_zero,mul_zero,zero_mul]
 .apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
  rw[coeff_derivative,<-Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_dXBi]
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  .rw[<-two_mul] at e
   rw[e,show (2*k).succ%2=1 by omega,Nat.cast_one,mul_one,(cdx a k).2,dC1 a]
  .rw[e,show (2*k+1).succ%2=0 by omega,Nat.cast_zero,mul_zero,dzy,map_zero]
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
include NL in
lemma mKn (v:Nx L) (O:Plane51 v.h v.f) (o:v.asD) (z:v.a≠0)
 (Q:resultant v.f v.h 5 4≠0)
 (U:Finset K) (N:U.Nonempty) (y:K-> EL) (r:K->ℕ)
 (t:∀ j∈U,high 0 (y j))
 (l:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
 (J:∀j∈U,high (r j) (V(y j) v.h))
 (G:∀j∈U,¬high (r j+1) (V(y j) v.h)):
 ∃ (R:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (T:K->ℕ),
  39*(R false).cost+11*(R true).cost<=50*64*(resultant v.f v.h 5 4).rootMultiplicity 0 /\
  ∀j∈U,3*r j<=2*T j/\T j<=2*r j /\
   ∀d:Bool,cxI (R d) v.h v.f dL (y j)
    ((if d then 6 else 8)*r j+(if d then T j else 0)) (T j):=by
 let B:=U.sup r
 obtain⟨g,C,x,D,m,f,h,q⟩:=hPP NL v o z Q U y r B t l J G
  (fun j n=>Finset.le_sup (f:=r) n)
 let a:asa g B v.h v.f:=⟨0,O,b2p,by simpa using f,by simpa using h⟩
 obtain⟨i,H⟩:=N
 letI:Nonempty (g.IS B):=⟨(q i H).choose⟩
 have P:=q
 choose! s eq using P
 obtain⟨R,c,w⟩:=asa.load NL a false 0 false (U.image s)
  ⟨C,x,D,by intro h;contradiction⟩
 rw[m,biq] at c
 let T (j:K):=bHV false (s j).M (s j).r B
 refine⟨R,T,by simpa only[Bool.false_eq_true,ite_false,zero_add,mul_assoc] using c,?_⟩
 intro j n
 have b:=hPJ false (s j) x
 have e:=(eq j n).1
 change 3*(s j).r<=2*T j/\T j<=2*(s j).r at b
 refine⟨by omega,by omega,?_⟩
 intro d
 by_cases u:0<(s j).r
 .left
  have A:high (8*B+100) (y j-ψ (a.DJ (s j))):=by
   simpa [a,asa.DJ] using (eq _ n).2
  have k:=w _ (Finset.mem_image_of_mem s n) (y j) (l j n) A (Or.inr u) d
  rw[<-e]
  cases d<;> simpa [SV.a9t,aj1,T] using k
 .exact Or.inr ⟨by split_ifs<;> omega,t j n⟩
end ugI
namespace ug1
open Gy.Od.ug1
lemma l3b (D:kA) (c:adH D) (ix:ℕ):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Nx L),δ<=4*ix+2/\v.a≠0/\v.asD /\
   resultant v.f v.h 5 4≠0 /\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ /\
   View W (4*1048575+cost D+δ) (TK.h D) (TK.f D) v.h v.f:=by
  intro W
  have j:5242875<=D.W_F+1:=D.hWF_lo
  have l:H D=4*1048575+cost D:=by unfold TK.H cost;rw[show wY=1048575 from rfl];omega
  have r:R D=20*1048575+9*cost D-4:=by
   clear*-j
   unfold R TK.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at j ⊢
   norm_num
   omega
  have g:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-r,<-l,<-g]
  obtain⟨T,k,m,q⟩:=least c ix
  obtain⟨n,d⟩:=fOk c k (by omega)
  obtain⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor c (by omega))
  subst T
  have o:Plane51 (TK.h D) (TK.f D):=by
   have b:=u2T D
   constructor
   .rw[h,derivative_map,b.hy,Polynomial.map_zero]
   .rw[f,<-b4o,b.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,b.fy,b4o]
  refine⟨δ,_,by omega,fTq c _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.aKA.1,k.aKA.2,dzT c _ _,esr c k,o,hNX c k⟩⟩
  unfold R TK.H at *
  omega
lemma meJ (b:adH D) (ix:ℕ)
  (a:ix=0\/HE.Iu.NO.uez.uj3 D ix):
  ∃T:ℕ,At D (1048575+ix) T/\T<=H D+2:=by
 rcases a with rfl|a
 .simpa using upper b 0
 let T:=H D+1+(H D+1+(1048575+ix))%2
 have q:H D+1<=T/\T<=H D+2:=by unfold T;omega
 have e:5242875<=D.W_F+1:=D.hWF_lo
 refine⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
 .intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=b.hc
  let i:Fin 3:=⟨j,by omega⟩
  have s:=(u07 a i).1
  have c:D.f1.coeff (2*j)=D.gj i:=D.ukh i
  rw[h,coeff_map,c,coe_mapRingHom,natDegree_map]
  rw[Nat.mul_add]
  change (D.gj i).natDegree+(2*j*wY+wY)+2*j*ix<=D.W_F+1 at s
  clear*-q s e;unfold TK.H at q;unfold wY at s
  omega
 intro j n
 have d:=le_natDegree_of_ne_zero n
 have:=b.fc
 let i:Fin 3:=⟨j,by omega⟩
 have s:=(u07 a i).2
 have c:D.f0.coeff (2*j)=Mi D i:=D.uvp i
 rw[f,coeff_map,c,coe_mapRingHom,natDegree_map]
 rw[Nat.mul_add]
 change (Mi D i).natDegree+2*j*wY+2*j*ix<=D.W_F+ix at s
 rw[<-Nat.add_assoc (Mi D i).natDegree]
 refine le_trans (Nat.add_le_add_right s 2) ?_
 clear*-q e
 unfold TK.H at q
 omega
lemma lZ3 (c:adH D) (ix:ℕ) (a:ix=0\/HE.Iu.NO.uez.uj3 D ix):
 let W:=1048575+ix
 ∃T:ℕ,At D W T/\T<=H D+2/\(a1H D W T).asD:=by
 intro W
 obtain⟨m,e,k⟩:=meJ c ix a
 have d:∃T,At D W T:=⟨m,e⟩
 have u:=Nat.find_spec d
 refine⟨_,u,(Nat.find_min' d e).trans k,?_⟩
 by_contra x
 have q:=Nat.find_min' d (fy6 c u (by unfold W;omega) x)
 have b:=u.large c
 unfold W at b
 omega
lemma l3c (D:kA) (c:adH D) (ix:ℕ) (g:ix=0\/HE.Iu.NO.uez.uj3 D ix):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Nx L),δ<=2/\v.a≠0/\v.asD /\
   resultant v.f v.h 5 4≠0 /\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ /\
   View W (4*1048575+cost D+δ) (TK.h D) (TK.f D) v.h v.f:=by
  intro W
  have l:5242875<=D.W_F+1:=D.hWF_lo
  have o:H D=4*1048575+cost D:=by unfold TK.H cost;rw[show wY=1048575 from rfl];omega
  have s:R D=20*1048575+9*cost D-4:=by
   clear*-l
   unfold R TK.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at l ⊢
   norm_num
   omega
  have j:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-s,<-o,<-j]
  obtain⟨T,k,m,q⟩:=lZ3 c ix g
  obtain⟨n,d⟩:=fOk c k (by omega)
  obtain⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor c (by omega))
  subst T
  have r:Plane51 (TK.h D) (TK.f D):=by
   have b:=u2T D
   constructor
   .rw[h,derivative_map,b.hy,Polynomial.map_zero]
   .rw[f,<-b4o,b.fx,Polynomial.map_zero]
   .rw[f,h,derivative_map,b.fy,b4o]
  refine⟨δ,_,by omega,fTq c _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.aKA.1,k.aKA.2,dzT c _ _,esr c k,r,hNX c k⟩⟩
  unfold R TK.H at *
  omega
end ug1
namespace ugI
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Gy.Od.ug1
local notation "σ" => awl K L
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix Di:ℕ}
variable (a:ME D U P S r t u g ix Di)
def eJK (D:kA) (U:Finset K) (P S:K-> K[X]) (t:K[X]) (ix δ:ℕ) (d c:BiPoly L)
 (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (b:Om EL) (y:K-> EK) (T:K->ℕ):=
 ∀j∈U,∃R:ℕ,
  R+(acq D (P j) (S j*t)).natDegree=4*1048575+cost D+δ+4*(S j*t).natDegree /\
  3*R<=2*T j/\T j<=2*R /\
  ∀plan:Bool,cxI (F plan) d c b (aul (1048575+ix) (σ (y j)))
   ((if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
lemma gzo (n:ix=0\/HE.Iu.NO.uez.uj3 D ix) (u:adH D) (x:U.Nonempty) (y:K-> EK)
 (q:∀j∈U,φ (P j)=φ (S j*t)*y j)
 (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
 ∃ (δ:ℕ) (h' f':BiPoly L) (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (T:K->ℕ),
  δ<=2 /\
  39*(F false).cost+11*(F true).cost+50*64*(D.ResY.natDegree+16*ix+4) <=
   50*64*((20*1048575+9*cost D-4)+9*δ) /\
  View (1048575+ix) (4*1048575+cost D+δ) (TK.h D) (TK.f D) h' f' /\
  eJK D U P S t ix δ h' f' F dL y T:=by
 obtain⟨δ,v,w,r,l,C,B,b⟩:=ug1.l3c D u ix n
 let g:=fun j=>aul (1048575+ix) (σ (y j))
 let Q:=fun j=>S j*t
 let A:=fun j=>acq D (P j) (Q j)
 let M:=4*1048575+cost D+δ
 let H:=fun j=>M+4*(Q j).natDegree
 let s:=fun j=>H j-(A j).natDegree
 have m (j:K) (k:j∈U):high 0 (g j):=by
  have e:ψ ((P j).map ι)=ψ ((Q j).map ι)*σ (y j):=by
   simpa only[map_mul,unS,coe_mapRingHom,Q,Polynomial.map_mul] using congrArg (σ) (q j k)
  apply hUc e (ME.mapped (a.qn k))
  unfold Q
  rw[natDegree_map,natDegree_map,natDegree_mul (a.base j k).1 a.tn]
  have:=a.deg j k
  omega
 have graph (j:K) (k:j∈U):V(g j) v.f=V(g j) v.h*dL.d1 (g j):=by
  apply b.dir NL
  have e:=congrArg (σ) (dy j k)
  rw[map_mul,urU,urU,(cK7 N NL _).1] at e
  exact e
 have p (j:K) (k:j∈U):(A j).natDegree<=H j /\
   high (s j) (V(g j) v.h)/\¬high (s j+1) (V(g j) v.h):=by
  have e:ψ ((A j).map ι)=ψ ((Q j).map ι)^4*V(σ (y j)) (TK.h D):=by
   simpa only[map_mul,map_pow,unS,urU,coe_mapRingHom,A,Q,Polynomial.map_mul]
    using congrArg (σ) (b4n D _ _ _ (q j k)).1
  have z:=hJJ e (ME.mapped (a.qn k)) (ME.mapped (a.graph j k).2)
   (b.hEq _) ((m j k).ev v.h)
  rw[natDegree_map,natDegree_map] at z
  exact z
 obtain⟨F,T,c,o⟩:=mKn NL v b.pl' l r C U x g s m graph
  (fun j k=>(p j k).2.1) (fun j k=>(p j k).2.2)
 refine⟨δ,v.h,v.f,F,T,w,by omega,b,?_⟩
 intro j k
 exact⟨s j,Nat.sub_add_cancel (p j k).1,o j k⟩
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
end UnitBlockDarbouxReflectSky51
section UnitBlockDarbouxReflectPlans51
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od
open Polynomial ubi Gj anM Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Om (FractionRing K[X])} (N:Ra (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
lemma aCE.ltC (z:aCE d h f B g 1300 s) (EV:12000<s.card)
  (Q:Block K) (q:Q.iV h d s) (bc:Q.cap 124):
  Q.top*B^8+Q.mid*B^4*(g^2)^4=Q.e*(g^2)^8:=by
 obtain⟨t,tn,td,eq⟩:=z.track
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
 apply(mul_eq_zero.mp (sep (c:=s) ((dm td cp).trans_lt (by omega)) ?_)).resolve_left tn
 intro u hu
 rw[map_mul]
 by_cases n:V(u) t=0
 ·rw[n,zero_mul]
 have xb:V(u) B=V(u) (g^2)*«Z» h d u:=by
  rw[map_pow]
  exact mul_left_cancel₀ n (by rw[<-mul_assoc];exact eq u hu)
 simp only[map_sub,map_add,map_mul,xb,map_pow,q u hu]
 ring
omit [CharP K 2] in
lemma f9l {A B C P Q:BiPoly K} (b:IsRelPrime P Q) (c:Q≠0)
 (e:A*P^2+B*P*Q=C*Q^2):
  Q∣A/\(A=0-> Q∣B):=by
 refine⟨?_,?_⟩
 ·apply(b.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact⟨C*Q-B*P,by linear_combination e⟩
 ·intro a
  apply b.symm.dvd_of_dvd_mul_right
  refine⟨C,?_⟩
  apply mul_right_cancel₀ c
  rw[a,zero_mul,zero_add] at e
  linear_combination e
lemma aCE.uAp7 (z:aCE d h f B g 1300 s) (EV:12000<s.card)
  (Q:Block K) (q:Q.iV h d s) (r:Q.cap 124)
  (m:Q.mid.natDegree<=69) (t:Q.top.natDegree<=14)
  (A:Q.mid=0-> Q.e=0-> Q.top=0->False):
  g.natDegree<=8/\B.natDegree<=31:=by
 have e:=z.ltC EV Q q r
 have gn:=pow_ne_zero 2 z.LS.gn
 have k:=pow_ne_zero 4 gn
 have b:IsRelPrime (B^4) ((g^2)^4):=z.rel.pow_left.pow_right
 have l:Q.top*(B^4)^2+Q.mid*(B^4)*((g^2)^4)=Q.e*((g^2)^4)^2:=by
  linear_combination e
 constructor
 ·obtain⟨w,x⟩:=f9l b k l
  have a (U:BiPoly K) (small:U.natDegree<=69) (dv:(g^2)^4∣U) (un:U≠0):g.natDegree<=8:=by
   have h:=natDegree_le_of_dvd dv un
   rw[natDegree_pow,natDegree_pow] at h;omega
  by_cases o:Q.top=0
  case neg=>exact a _ (t.trans (by decide)) w o
  apply a _ m (x o)
  intro hm
  rw[o,hm,zero_mul,zero_mul,zero_mul,zero_add] at l
  exact A hm ((mul_eq_zero.mp l.symm).resolve_right (pow_ne_zero _ k)) o
 by_cases u:B=0
 ·simp[u]
 have j:=pow_ne_zero 4 u
 have c:Q.e*((g^2)^4)^2+Q.mid*((g^2)^4)*(B^4)=Q.top*(B^4)^2:=by
  rw[<-l]
  linear_combination (Q.mid*(B^4)*((g^2)^4))*CharTwo.two_eq_zero (R:=BiPoly K)
 obtain⟨w,x⟩:=f9l b.symm j c
 by_cases n:Q.e=0
 case neg=>
  have h:=natDegree_le_of_dvd w n
  rw[natDegree_pow] at h
  have:=r.2.1;omega
 have hm:Q.mid≠0:=by
  intro v
  simp only[v,n,zero_mul,add_zero] at c
  exact A v n ((mul_eq_zero.mp c.symm).resolve_right (pow_ne_zero _ j))
 have h:=natDegree_le_of_dvd (x n) hm
 rw[natDegree_pow] at h
 omega
end ProximityPrize.SubmissionBinaryLower.Gy.Od
end
end
namespace ProximityPrize.SubmissionBinaryLower.Gy.Od.ufD.agW
open Polynomial Module ubi Gj anM
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
private lemma nUN {b:ℕ} {F A:Type} [Field F] (s:Finset F) (f:F->A->F)
  (S:Finset (A->F)) (h:S.card<=b) (l:∀y∈s,f y∈Submodule.span F (↑S:Set (A->F))):
  ∃t⊆s,t.card<=b/\∀u:A,(∀y∈t,f y u=0)->∀y∈s,f y u=0:=by
 let v:s->A->F:=fun y=>f y
 obtain⟨κ,a,o,d,j⟩:=exists_linearIndependent' F v
 let _:Fintype κ:=Fintype.ofInjective a o
 have c:=finrank_span_eq_card j
 rw[d] at c
 have n:Submodule.span F (Set.range v)<=Submodule.span F (↑S:Set (A->F)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact l y y.prop
 have q:Fintype.card κ<=b:=by
  rw[<-c]
  apply le_trans (Submodule.finrank_mono n)
  exact(finrank_span_le_card _).trans (by simpa using h)
 refine⟨Finset.univ.image (fun i=>(a i).val),?_,Finset.card_image_le.trans (by simpa using q),?_⟩
 ·intro y k
  obtain⟨i,_,rfl⟩:=Finset.mem_image.mp k
  exact(a i).prop
 intro u g y k
 let L:(A->F)→ₗ[F] F:=LinearMap.proj u
 have e:Submodule.span F (Set.range v)<=LinearMap.ker L:=by
  rw[<-d]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (g _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 have m:v ⟨y,k⟩∈Submodule.span F (Set.range v):=Submodule.subset_span ⟨_,rfl⟩
 exact LinearMap.mem_ker.mp (e m)
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("y")" => eval₂RingHom φ y
variable (b:agW) (h f:BiPoly K) (r μ:K[X])
omit [CharP K 2] in
lemma hG9 (A:b.col 2<=12) (s:Finset E):
  ∃t⊆s,t.card<=11/\∀u:b.space K,(∀y∈t,V(y) ((b.family h f r μ).top u)=0)->
   ∀y∈s,V(y) ((b.family h f r μ).top u)=0:=by
 let a (j:Fin 3) (k:Fin 2) (l:ℕ) (u:b.space K):=φ ((b.base j k u).coeff (2*l))
 let c (j:Fin 3) (k:Fin 2):=(Finset.range (b.n j k+1)).image (a j k)
 let S:=c 2 0∪c 2 1
 have d (j:Fin 3) (k:Fin 2):(c j k).card<=b.n j k+1:=
  Finset.card_image_le.trans (Finset.card_range _).le
 have m:S.card<=11:=by
  have v:=Finset.card_union_le (c 2 0) (c 2 1)
  have t:=d 2 0
  have w:=d 2 1
  unfold col at A
  unfold S
  omega
 refine nUN s (fun y u=>V(y) ((b.family h f r μ).top u)) S m ?_
 intro y _
 let U:=Submodule.span E (↑S:Set (b.space K->E))
 have q (j:Fin 3) (k:Fin 2) (inc:c j k⊆S):
   (fun u=>V(y) (b.Bk r μ j k u))∈U:=by
  let g (l:ℕ):=φ (r^(2*(b.M-24*j.val-2*k.val-l)))*(y+φ μ)^(2*l)
  have x:(fun u=>V(y) (b.Bk r μ j k u))=
    ∑l∈Finset.range (b.n j k+1),g l • a j k l:=by
   funext u
   simp only[Bk,LinearMap.comp_apply,bgG,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,map_pow,map_add,evX,evC,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,a]
   apply Finset.sum_congr rfl
   intro l _
   ring
  rw[x]
  exact U.sum_mem fun l z=>U.smul_mem _ (Submodule.subset_span (inc (Finset.mem_image_of_mem _ z)))
 have o (j:Fin 3) (c₀:c j 0⊆S) (c₁:c j 1⊆S):
   (fun u=>V(y) (b.bcb h f r μ j u))∈U:=by
  have e:=U.add_mem (q j 0 c₀) (U.smul_mem (V(y) (R51 h f)) (q j 1 c₁))
  change (fun u=>V(y) (b.Bk r μ j 0 u+R51 h f*b.Bk r μ j 1 u))∈U
  simp only[map_add,map_mul]
  exact e
 exact o 2 Finset.subset_union_left Finset.subset_union_right
end
end ProximityPrize.SubmissionBinaryLower.Gy.Od.ufD.agW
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
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
section
open Module unc
lemma gbJ (x:Pin f w g P Az) {y:K} (a:y∈u.V):
  E(u.abB y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
 let D:=(x.d u.z u.hz.mem).D
 have n:=w.fn y (u.good y a).mem
 change graph w y≠0 at n
 rw[formGraph p w (u.good y a).mem] at n
 have h:acq D (u.ac3 y) (u.denom y)≠0:=by
  rw[u.eyq x a]
  exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
   (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
 have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
 rw[(b4n D _ _ _ (u.eif a)).1] at k
 exact right_ne_zero_of_mul k
end
section
open Module
include N in
lemma mKW (x:Pin f w g P Az)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (n:U⊆u.V)
  (j:12000<(U.image u.abB).card)
  (c:Finset K) (B:c⊆U) (O:140<=(c.image u.abB).card)
  (F:uoK K M) (l:F.faithful)
  (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
  (C:let D:=(x.d u.z u.hz.mem).D
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (J:∀a,(F.mid a).natDegree<=69)
  (o:∀a,(F.top a).natDegree<=14)
  (H:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    ∀y∈U,let r:=u.abB y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\(y∈c->paid k (F.four r)))
  (h:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (m:11*k< finrank K M):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.abB/\(U.image u.abB).card<=T.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have G:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have s:∀a,∀y∈U.image u.abB,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact(ok z hz).1 a
 have b:∃ A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 (U.image u.abB):=by
  refine hJZ N (u2T D) G (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 j ?_ ?_
   F l flat s C o H (c.image u.abB) (Finset.image_mono _ B) O ?_ h m
  ·intro y hy
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.cx1 N x (n hz)
  ·intro y hy
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.gbJ x (n hz)
  ·intro y hy
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact(ok z (B hz)).2 hz
 obtain⟨A,a,b⟩:=b
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain⟨v,R⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.iV D.f1 d (U.image u.abB):=F.ok v (s v)
 exact⟨_,Finset.Subset.refl _,le_rfl,A,a,b,b.uAp7 j Q q (C v) (J v) (o v)
    (fun W S i=>R (F.esJ _ l v W S i))⟩
end
section
open ufD
lemma m0y (c:IsCoprime (p.r u.z) v.t):
 ∃μ:K[X],μ.natDegree<=(p.r u.z).natDegree /\
   ∀ y:K,p.r u.z∣u.ac3 y+μ*u.denom y:=by
 have h:IsCoprime (p.r u.z) p.r₁:=p.XA.add_mul_right_left _
 obtain⟨μ,b,a⟩:=iOH (p.r u.z) (p.r₁*v.t) v.V u.hz.rn (h.mul_right c)
 refine⟨μ,b,fun y=>?_⟩
 have z:u.ac3 y+μ*u.denom y=
   p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.r₁*v.t)):=by
  change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
  unfold HE.Iu.r HE.x
  linear_combination -(C (u.z^q)*μ*p.r₁*v.t)*CharTwo.two_eq_zero (R:=K[X])
 rw[z]
 exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right a _)
lemma hN7 {y:K} (a:y∈u.V):
  (u.ac3 y).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree+uez.SK v u.z:=by
 have b:(v.u u.z y).natDegree<=v.V.natDegree:=by
  change ((C (u.z^q)+C (y^q))*v.V).natDegree<=_
  rw[<-map_add]
  exact natDegree_C_mul_le _ _
 have pd:=w.pd y (u.good y a).mem
 have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
  (le_refl (w.P y).natDegree))
 unfold ac3 uez.SK
 rw[show wY=1048575 from rfl]
 exact(natDegree_add_le _ _).trans (by omega)
lemma lZ7 (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} (e:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  (acq D (u.ac3 y) (u.denom y)).natDegree <=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
 intro D
 obtain⟨a,b⟩:=safe
 rw[x.a _ u.hz.mem] at a
 rw[x.b _ u.hz.mem] at b
 have t:g.WF-5242874=cost D:=by
  rw[<-(x.d u.z u.hz.mem).weight]
  change D.W_F-5242874=D.W_F+1-5242875
  omega
 rw[t] at a b
 have c:=(afM D).2.2
 have A:=u.hN7 e
 have m:=u.u2I e
 have n:(D.gj 2).natDegree+4*uez.SK v u.z<=cost D:=a
 have o:(D.gj 1).natDegree+2*uez.SK v u.z<=cost D+2*1048575:=b
 have s:(D.gj 0).natDegree<=cost D+4*1048575:=c
 have h:=natDegree_mul_le (p:=D.gj 2) (q:=u.ac3 y^4)
 have j:=natDegree_mul_le (p:=D.gj 1) (q:=u.ac3 y^2)
 have k:=natDegree_mul_le (p:=D.gj 1*u.ac3 y^2) (q:=u.denom y^2)
 have l:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
 rw[natDegree_pow] at h j k l
 unfold acq
 exact(natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end
section
open ufD Module
include N in
lemma mKU (x:Pin f w g P Az)
  (b:agW) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (h:U⊆u.V)
  (j:12000<(U.image u.abB).card)
  (c:Finset K) (W:c⊆U) (R:140<=(c.image u.abB).card)
  (O:0< k)
  (S:let D:=(x.d u.z u.hz.mem).D
    let F:=b.family D.f1 D.f0 (p.r u.z) μ
    ∀y∈U,let r:=u.abB y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\(y∈c->paid k (fun a:V=>F.four r a.val)))
  (l:11*k< finrank K V) (v:b.bdw<=124) (Q:b.col 1<=69) (B:b.col 2<=12):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.abB/\(U.image u.abB).card<=T.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have J:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (p.r u.z) μ
 let C:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have t:=D.uhq.le
 have fd:=D.uj0
 refine u.mKW N x U h j c W R C ?_ ?_ ?_ ?_ ?_ O S ?_ l
 ·intro a H G M
  exact Subtype.ext (b.faithful (p.r u.z) μ n J u.hz.rn a.val H G M)
 ·exact fun a=> b.flat (p.r u.z) μ n a.val
 ·intro _ a
  have m:=b.tc (p.r u.z) μ a.val t fd
  exact⟨m.1.trans v,m.2.1.trans v,m.2.2.trans v⟩
 ·exact fun a=>(b.ceu (p.r u.z) μ a.val t fd 1).trans Q
 ·exact fun a=>(b.ceu (p.r u.z) μ a.val t fd 2).trans (B.trans (by decide))
 ·intro s
  obtain⟨T,h,q,o⟩:=b.hG9 D.f1 D.f0 (p.r u.z) μ B s
  exact⟨T,h,q,fun a=>o a.val⟩
end
section
open ufD
def u6P (y:K) (A B:K[X]):=
 ∃ c:K[X],c≠0/\IsCoprime (p.r u.z) c/\u.ac3 y=c*A/\u.denom y=c*B
lemma u93 {y:K} {A B:K[X]} (f:y∈u.V) (a:u.u6P y A B):
  φ A=φ B*u.abB y/\B≠0/\A.natDegree<=1048575+uez.SK v u.z+B.natDegree:=by
 obtain⟨c,j,_,d,b⟩:=a
 have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr j
 have e:=u.eif f
 rw[d,b,map_mul,map_mul,mul_assoc] at e
 have g:=u.dn f
 rw[b] at g
 refine⟨mul_left_cancel₀ n e,right_ne_zero_of_mul g,?_⟩
 have h:=u.u2I f
 rw[b,natDegree_mul j (right_ne_zero_of_mul g)] at h
 by_cases k:A=0
 ·simp[k]
 have z:=u.hN7 f
 rw[d,natDegree_mul j k] at z
 omega
lemma mlY (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} {A B:K[X]} (n:y∈u.V) (a:u.u6P y A B):
  let D:=(x.d u.z u.hz.mem).D
  ∃ H:K[X],H.natDegree<=4*1048575+cost D+4*v.t.natDegree /\
    φ (p.r u.z)^4*φ H=φ B^4*E(u.abB y) D.f1:=by
  intro D
  have b:=u.u93 n a
  obtain⟨c,q,s,k,l⟩:=a
  have e:acq D (u.ac3 y) (u.denom y)=c^4*acq D A B:=by
   rw[k,l];unfold acq;ring
  have C:(p.r u.z)^4∣acq D A B:=by
   apply(show IsCoprime ((p.r u.z)^4) (c^4) from s.pow).dvd_of_dvd_mul_left
   rw[<-e,u.eyq x n]
   exact⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
  obtain⟨H,o⟩:=C
  refine⟨H,?_,?_⟩
  ·by_cases m:H=0
   ·simp[m]
   have t:(acq D (u.ac3 y) (u.denom y)).natDegree <=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.lZ7 x safe n
   rw[e,o,natDegree_mul (pow_ne_zero _ q) (mul_ne_zero (pow_ne_zero _ u.hz.rn) m),
    natDegree_mul (pow_ne_zero _ u.hz.rn) m] at t
   simp only[natDegree_pow] at t
   omega
  ·rw[<-map_pow,<-map_mul,<-o]
   exact(b4n D _ _ _ b.1).1
include N in
lemma mMz (x:Pin f w g P Az) {B:K-> K[X]} (q:aly u g B) (U:Finset K) (o:U⊆u.V)
  (A E₀:K-> K[X]) (a:∀y∈U,u.u6P y (A y) (E₀ y)):
  let D:=(x.d u.z u.hz.mem).D
  let b:=(p.r u.z).natDegree
  let t:=v.t.natDegree
  let h:=1048575+b+2*t+uez.SK v u.z
  let H:=4*1048575+cost D+4*t
  ∃ μ:K[X],μ.natDegree<=b/\∀ y∈U,Nonempty (ufD.aQ6 d D.f1 D.f0 (p.r u.z) μ
    (E₀ y) (u.abB y) (b+t) h (h+H) (h+3*H-2)):=by
 intro D b t h H
 obtain⟨μ,T,S⟩:=u.m0y q.rt
 refine⟨μ,T,fun y m=>?_⟩
 have k:=o m
 obtain⟨G,Q,R⟩:=u.mlY x q.safe k (a y m)
 have e:=u.u93 k (a y m)
 obtain⟨c,C,J,O,s⟩:=a y m
 have n:=e.2.2
 have j:=u.u2I k
 rw[s,natDegree_mul C e.2.1] at j
 have M:p.r u.z∣A y+μ*E₀ y:=by
  apply J.dvd_of_dvd_mul_left
  rw[mul_add,mul_left_comm c μ,<-O,<-s]
  exact S y
 have l:=u.hz.rg
 exact bH2 N (u2T D) _ _ _ _ _ _ (u.cx1 N x k) e.1 R
  u.hz.rn M (b+t) h H (by unfold b t;omega) (by unfold h b t;omega)
  (by unfold h b t;omega) (by unfold h b t;omega) Q
end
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 SV
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:Om (FractionRing L[X])}
variable (N':Ra (F:=L) dL)
variable {I₀ I₁ J₀ J₁:Type}
section
include N N' in
lemma hSL {jS bonus:ℕ} (x:Pin f w g P Az) {B:K-> K[X]} (ch:aly u g B)
  (U:Finset K) (s:U⊆u.V) (wa:12000<(U.image u.abB).card)
  (j:Finset K) (ss:j⊆U) (nm:140<=(j.image u.abB).card)
  (A i:K-> K[X]) (C:∀y∈U,u.u6P y (A y) (i y))
  (wf:∀y∈U,(i y).natDegree+jS<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (h' f':BiPoly L)
  (l:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.SK v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree<=1048575+uez.SK v u.z)
  (F:aSY L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (c T:ℕ) (st:48000000<=c)
  (O:dhf (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
   v.t.natDegree (uez.SK v u.z) δ c T (F.cost+R.cost) (jS+bonus))
  (ok:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃J:ℕ,(y∈j->J=T)/\J<=12000000/\dhY (jS+bonus) F R D.f1 D.f0 h' f' (p.r u.z) (i y) v.t dL (u.abB y)
       (1048575+uez.SK v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree c J):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.abB/\(U.image u.abB).card<=V.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  intro D
  obtain⟨Q,k,ws,S,rr,ww,mm,ce,mc,pc,kp,G,wb,rk⟩:=O
  obtain⟨m,md,tt⟩:=u.mMz N x ch U s A i C
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have o:Span Q (1048575+uez.SK v u.z) (4*1048575+cost D)
     (p.r u.z).natDegree v.t.natDegree δ:=
   ⟨by omega,mm,S,by omega,rr,ww,bw,l.even⟩
  have tn:a v.t≠0:=Polynomial.map_ne_zero v.tn
  obtain⟨W,wd,b⟩:=(hRc N' o l F R (p.r u.z) m).add (agW.gyX Q tn mm ce mc (pc.trans (by decide)))
  have td:(a v.t).natDegree=v.t.natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.bPR W
  have le:finrank L W<=finrank K V:=Q.hO4 W
  rw[agW.dim] at wd
  have wc:11*k< finrank K V:=by omega
  refine u.mKU N x Q m V U s wa j ss nm kp ?_ wc ce mc pc
  intro _ _ y hy
  obtain⟨q⟩:=tt y hy
  have H:aQ6 d D.f1 D.f0 (p.r u.z) m (i y) (u.abB y) Q.D Q.ws Q.R Q.W:=
   ⟨q.a,q.e,q.g,by rw[S];exact q.bd,by rw[S,ws];exact q.ad,
    by rw[S,rr,ws];exact q.ed.trans (by omega),
    by rw[S,ww,ws];exact q.gd.trans (by omega),q.ae,q.er,q.gw⟩
  have dy:u7E D.f1 D.f0 (u.abB y) dL:=by
   unfold u7E
   rw[<-urU,<-urU,<-(cK7 N N' _).1,<-map_mul]
   exact congrArg (awl K L) (u.cx1 N x (s hy))
  have hd:=u.u93 (s hy) (C y hy)
  obtain⟨J,we,tu,n⟩:=ok y hy
  rw[<-S] at n
  by_cases z:y∈j
  ·have eq:=we z
   subst J
   have h:=gyY N N' o l F R kp v.tn rfl H (md.trans bw) u.hz.rn hd.2.1 rfl dy (by omega:4*T<=c)
    G wb n W (fun a M=>(b a M).2) (fun a M=>(b a M).1)
   exact⟨h.1,fun _=>h.2⟩
  have h:=gyY N N' o l F R (show 0<k+4*J by omega) v.tn rfl H (md.trans bw) u.hz.rn hd.2.1 rfl dy
   (by omega:4*J<=c) G (by omega) n W (fun a M=>(b a M).2) (fun a M=>(b a M).1)
  exact⟨h.1,fun e=>False.elim (z e)⟩
end
section
include N N' in
lemma mKV {jS bonus:ℕ} (x:Pin f w g P Az) {B:K-> K[X]} (ch:aly u g B)
  (U:Finset K) (i:U⊆u.V) (H:12000<(U.image u.abB).card)
  (c:Finset K) (ss:c⊆U) (nm:140<=(c.image u.abB).card)
  (A Q:K-> K[X]) (G:∀y∈U,u.u6P y (A y) (Q y))
  (W:∀y∈U,(Q y).natDegree+jS<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (de:δ<=4*uez.SK v u.z+2) (S R:BiPoly L)
  (J:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.SK v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) S R)
  (bw:(p.r u.z).natDegree<=1048575+uez.SK v u.z)
  (l:aSY L I₀ J₀) (m:aSY L I₁ J₁) (n o:_root_.ProximityPrize.SubmissionBinaryLower.Gy.Od.SV.aw7 L) (h j T k:ℕ)
  (M:uol (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (uez.SK v u.z))
  (e:h+3*1476421=4*1048575+cost (x.d u.z u.hz.mem).D+74963)
  (s:64362820+8*h<= j+k) (sd:k<=145100)
  (tr:7232179+2*h+k<=T+257600) (wa:T<=12000000)
  (O:13631475+4*(p.r u.z).natDegree+17*v.t.natDegree+uez.SK v u.z+3*cost (x.d u.z u.hz.mem).D+3*δ<=2*T)
  (F:uol.cL8 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree
   (uez.SK v u.z) δ j T h jS (l.cost+n.cost) (m.cost+o.cost) bonus)
  (q:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈c->T'=T)/\T'<=12000000/\dhY (jS+bonus) l n D.f1 D.f0 S R (p.r u.z) (Q y) v.t dL (u.abB y)
       (1048575+uez.SK v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree j T')
  (C:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈c->T'=T)/\T'<=12000000/\dhY (jS+bonus) m o D.f1 D.f0 S R (p.r u.z) (Q y) v.t dL (u.abB y)
       (1048575+uez.SK v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree (j+T+8*jS-(7232179+2*h)) T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.abB/\(U.image u.abB).card<=V.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  rcases M.gav de e s sd tr O F with a|b
  ·exact u.hSL N N' x ch U i H c ss nm A Q G W δ S R J bw l n _ _ (by omega) a q
  ·exact u.hSL N N' x ch U i H c ss nm A Q G W δ S R J bw m o _ _ (by omega) b C
end
end HE.Iu.NO.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxReflectPlans51
section UnitPlainSharp60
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
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns
open HE.Iu.NO.Equiv
local notation "ι" => algebraMap K L
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
include N in
lemma mlP (D:kA) (b:K-> RatK)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(b y) D.f0=E(b y) D.f1*d.d1 (b y)/\E(b y) D.f1≠0)
  (j:12000<(U.image b).card)
  (F:uoK K M) (m:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (u:
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree<=69)
  (o:∀a,(F.top a).natDegree<=14)
  (B:0< k)
  (ok:
    ∀y∈U,let r:=b y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\paid k (F.four r))
  (f:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (n:11*k< finrank K M):
  ∃ T:Finset RatK,T⊆U.image b/\(U.image b).card<=T.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have x:D.f1≠0:=by
  intro e
  have h:=D.uhq
  rw[e,natDegree_zero] at h
  contradiction
 have s:∀a,∀y∈U.image b,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y h
  obtain⟨z,l,rfl⟩:=Finset.mem_image.mp h
  exact(ok z l).1 a
 have c:∃ A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 (U.image b):=by
  refine hJZ N (u2T D) x (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 j ?_ ?_
   F m flat s u o B _ (Finset.Subset.refl _) (by omega) ?_ f n
  ·intro y h
   obtain⟨z,l,rfl⟩:=Finset.mem_image.mp h
   exact(dy z l).1
  ·intro y h
   obtain⟨z,l,rfl⟩:=Finset.mem_image.mp h
   exact(dy z l).2
  ·intro y h
   obtain⟨z,l,rfl⟩:=Finset.mem_image.mp h
   exact(ok z l).2
 obtain⟨A,a,c⟩:=c
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain⟨v,C⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.iV D.f1 d (U.image b):=F.ok v (s v)
 exact⟨_,Finset.Subset.refl _,le_rfl,A,a,c,c.uAp7 j Q q (u v) (mc v) (o v)
    (fun H G J=>C (F.esJ _ m v H G J))⟩
include N in
lemma lZV (D:kA) (c:K-> RatK)
  (b:agW) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(c y) D.f0=E(c y) D.f1*d.d1 (c y)/\E(c y) D.f1≠0)
  (f:12000<(U.image c).card)
  (J:0< k)
  (O:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=c y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\paid k (fun a:V=>F.four r a.val))
  (h:11*k< finrank K V) (t:b.bdw<=124) (M:b.col 1<=69) (v:b.col 2<=12):
  ∃ T:Finset RatK,T⊆U.image c/\(U.image c).card<=T.card /\
   ∃A g:BiPoly K,aCE d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have C:D.f1≠0:=by
  intro e
  have H:=D.uhq
  rw[e,natDegree_zero] at H
  contradiction
 let F:=b.family D.f1 D.f0 (1:K[X]) μ
 let w:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have q:=D.uhq.le
 have o:=D.uj0
 refine mlP N D c U dy f w ?_ ?_ ?_ ?_ ?_ J O ?_ h
 ·intro a B x G
  exact Subtype.ext (b.faithful (1:K[X]) μ n C (one_ne_zero:(1:K[X])≠0) a.val B x G)
 ·exact fun a=> b.flat (1:K[X]) μ n a.val
 ·intro a
  have m:=b.tc (1:K[X]) μ a.val q o
  exact⟨m.1.trans t,m.2.1.trans t,m.2.2.trans t⟩
 ·exact fun a=>(b.ceu (1:K[X]) μ a.val q o 1).trans M
 ·exact fun a=>(b.ceu (1:K[X]) μ a.val q o 2).trans (v.trans (by decide))
 ·intro s
  obtain⟨T,u,l,j⟩:=b.hG9 D.f1 D.f0 (1:K[X]) μ v s
  exact⟨T,u,l,fun a=>j a.val⟩
