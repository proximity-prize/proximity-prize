import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
lemma HE.Iu.ccS{D:kA}(_s:pX D)(A:Finset I)
  (a:A⊆ugY D):loc A∣loc (ugY D):=by
 rw[<-pow_one (loc A)]
 apply umV
 intro i b
 rw[pow_one]
 exact atn i _ (a b)
namespace HE.Iu.NO.Equiv
open DF
variable (u:v.Equiv w)
variable {U V:K[X]}
lemma l7H{c:kA}{σ₀:pX c}(a:aU0 w u.z σ₀)
  {y:K}(d:y∈u.V){σ:pX D}(b:aU0 w y σ):
  (delta σ*p.r y*v.t)^4*ph σ₀=
   (p.r u.z*v.t*delta σ₀)^4*(j.h u.z*p.form y σ.R (delta σ)):=by
 have e:=u.iXa a d b
 rw[eyj p (u.good y d).mem b] at e
 rw[eyj p u.hz.mem a]
 apply mul_left_cancel₀ (j.hn y (u.good y d).mem)
 linear_combination -(j.h u.z)*e
lemma l7K{k:kA}{σ₀:pX k}(a:aU0 w u.z σ₀)
  {y:K}(G:y∈u.V){σ:pX D}(b:aU0 w y σ)
  (d:DF σ₀)(h:f.H=loc (ugY k))
  (XA:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
  (q:j.h u.z=U*V)(B:U∣p.r u.z^98000):
  p.r u.z^12*U^7∣d.E*d.C0^2:=by
 let κ:=d.κ
 have mh:=d.mh
 have e:=congrArg (fun Q:K[X]=>op (k.gj 2) κ (jF*Q)) (u.l7H a G b)
 rw[mul_left_comm jF,mul_left_comm jF ((p.r u.z*v.t*delta σ₀)^4),
  ukk _ _ _ _ (ufG _) (uku _),
  ukk _ _ _ _ (ufG _) (uku _),jTh σ₀ _ mh] at e
 have ea:k.gj 2=V*j.A*U:=by rw[<-a.a,j.ea _ u.hz.mem,q];ring
 let J:=jF*(V*p.form y σ.R (delta σ))
 have L:op (k.gj 2) κ (jF*(j.h u.z*p.form y σ.R (delta σ)))=
   U^3*op (V*j.A) κ J:=by
  rw[ea,q,show jF*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
   TD.adR.eha]
 rw[L] at e
 have c:IsCoprime U (delta σ*p.r y*v.t):=XA.pow_left.of_isCoprime_of_dvd_left B
 have m:p.r u.z^4*U^3*(delta σ₀)^2∣atw σ₀ κ*(delta σ*p.r y*v.t)^4:=by
  refine⟨v.t^4*op (V*j.A) κ J,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH σ₀))
  linear_combination e
 have M:p.r u.z^8*U^4∣(delta σ₀*loc (ueL σ₀)^2*loc (off σ₀)^4*d.C0)^2:=by
  rw[<-d.ck,add_pow_char _ _ 2,mul_pow,d.p2,d.q2,d.r2,<-a.a,<-a.b,<-a.c]
  refine dvd_trans ?_ (p.f9a u.z u.hz.mem)
  rw[mul_pow,<-pow_mul,q,mul_pow]
  refine⟨V^4,?_⟩
  ring
 have l:=u.hz.XA
 rw[h] at l
 have g:IsCoprime (p.r u.z) (loc (ueL σ₀)):=
  l.of_isCoprime_of_dvd_right (ccS σ₀ _ (fun i n=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp n).2⟩))
 have o:IsCoprime (p.r u.z) (loc (off σ₀)):=
  l.of_isCoprime_of_dvd_right (ccS σ₀ _ (fun i n=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp n).2.1⟩))
 have s:IsCoprime (p.r u.z) (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  g.pow_right.mul_right o.pow_right
 have C:IsCoprime U (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  s.pow_left.of_isCoprime_of_dvd_left B
 apply(s.pow_left.mul_left C.pow_left).dvd_of_dvd_mul_left
 apply(show IsCoprime (p.r u.z^12*U^7) ((delta σ*p.r y*v.t)^4)
  from XA.pow.mul_left c.pow).dvd_of_dvd_mul_right
 apply(mul_dvd_mul_iff_left (pow_ne_zero 2 (uiH σ₀))).mp
 have x:=mul_dvd_mul m M
 rw[show atw σ₀ κ=loc (ueL σ₀)^4*d.E from d.oe] at x
 convert x using 1<;>ring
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:pX D}{t:K[X]}
lemma ehv{t h H M:K[X]}(j:t≠0)(a:h∣t)(c:IsCoprime t H)(F:K[X])
  (b:t∣H*M+h*F):∀v:K[X],t=h*v -> ∃m:K[X],M=h*m/\v∣H*m+F:=by
 intro v g
 have f:=ne_zero_of_dvd_ne_zero j a
 have d:=(c.of_isCoprime_of_dvd_left a).dvd_of_dvd_mul_left
  ((dvd_add_left (dvd_mul_right h F)).mp (a.trans b))
 obtain⟨m,e⟩:=d
 refine⟨m,e,(mul_dvd_mul_iff_left f).mp ?_⟩
 rw[<-g,mul_add,mul_left_comm h H m,<-e]
 exact b
lemma u7n(A B F l h v m n:K[X]):
 mix A B F (h*v*l) (h*m) (h*n)=h^2*mix A B F (v*l) m n:=by unfold mix;ring
lemma l2p(t h A B F l m n N κ H d:K[X])(j:t≠0)(s:h∣t)
  (k:IsCoprime t H)
  (u:t^2∣(t*H*(h*A)).derivative)(M:t^2∣(t*H*(h*B)).derivative)
  (O:t^2∣(t*H*(h*F)).derivative)
  (w:t∣H*m+d*(h*F))(x:t∣H*n+d*(h*B))(q:t∣d*(h*A)):
  let a:=t^4*(h*A)
  let b:=t^2*(h*B)
  let c:=h*F
  t^18*h^5∣op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)):=by
 dsimp only
 rw[cdM,cRi]
 let J:=N*h^2*(B*mix A B F (t*l) m n+h^2*F*base A B F)
 have e:N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F))=
   (t^2)^4*(h*J):=by unfold J;ring
 rw[e,HE.Iu.NO.Equiv.fTz,ukk _ _ _
  _ (ufG _) (uku _),mul_comm h A,TD.adR.eha]
 have r:=ne_zero_of_dvd_ne_zero j s
 obtain⟨v,hv⟩:=s
 have z:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have y:=ne_zero_of_dvd_ne_zero j z
 have o:=k.of_isCoprime_of_dvd_left z
 have g (X₀:K[X])(p:t^2∣(t*H*(h*X₀)).derivative):
   v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,RA,zero_mul,zero_add,hv,mul_pow] at p
  exact(mul_dvd_mul_iff_left (pow_ne_zero _ r)).mp p
 have C:=hza y o (g A u) (g B M) (g F O)
 rw[mul_left_comm d h] at w x q
 obtain⟨m₀,hm,pm₀⟩:=ehv (h:=h) j ⟨v,hv⟩ k (d*F) w v hv
 obtain⟨n₀,hn₀,pn₀⟩:=ehv (h:=h) j ⟨v,hv⟩ k (d*B) x v hv
 rw[hv] at q
 have D:=fto (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=d) l o
  pm₀ pn₀ ((mul_dvd_mul_iff_left r).mp q)
 let f:=N*(B*mix A B F (v*l) m₀ n₀+F*base A B F)
 have G:J=h^4*f:=by unfold J f;rw[hm,hn₀,hv,u7n];ring
 have E:v^2∣A*f:=by
  unfold f
  rw[mul_left_comm A,mul_add,mul_left_comm A B]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right D _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right C _) _)) _
 obtain⟨W,hw⟩:=lYX κ y o (g A u) E
 exact⟨W,by rw[G,ukk _ _ _ _ (ufG _) (uku _),hw,hv];ring⟩
open Ew.Ns
open ugW Ew ufC
lemma eeQ(m:uh7 D t)(n:adH D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\Df D t<=r.natDegree/\r∣D.gj 0 /\
   ∀x:K[X],t∣(x*D.gj 0).derivative->r∣x:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have d:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have j:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain⟨m2,m1,a,b,ea,eb,_⟩:=m.att
 have g:IsCoprime r (D.gj 0).derivative:=by
  apply(amh _ _).mpr
  intro x
  by_cases h:VH x r=0
  ·right
   have c {p:K[X]}(rp:r∣p):VH x p=0:=by obtain⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have f:=c d
   refine djx n x ?_ ?_ (c j) ?_ ?_ (c (d.trans m1))
    (c (d.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
   ·rw[ea,map_mul,map_pow,f];simp
   ·rw[eb,map_mul,map_pow,f];simp
   ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,f];simp
   ·rw[eb,derivative_mul,RA,zero_mul,zero_add,map_mul,map_pow,f];simp
  exact .inl h
 refine⟨r,rfl,d,?_,j,?_⟩
 ·let A:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have q:Df D t=(loc A).natDegree:=(ada A).symm
  rw[q]
  apply natDegree_le_of_dvd _ (ne_zero_of_dvd_ne_zero m.tn d)
  rw[<-pow_one (loc A)]
  apply umV
  intro i o
  obtain⟨_,hk,hx⟩:=Finset.mem_filter.mp o
  rw[pow_one]
  apply EuclideanDomain.dvd_gcd
  ·exact dvd_iff_isRoot.mpr hx
  have h:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
  have e:=(dvd_iff_isRoot.mp h)
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 ·intro x l
  rw[derivative_mul] at l
  apply g.dvd_of_dvd_mul_right
  exact(dvd_add_right (dvd_mul_of_dvd_right j x.derivative)).mp (d.trans l)
lemma lpM(f:DF s)(l:f.C0.derivative=0)(a:uh7 D t)(c:aDZ D t)(k:adH D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\Df D t<=r.natDegree /\
   t^18*r^5∣f.E*f.C0^2:=by
 obtain⟨r,re,rt,rd,rc,rp⟩:=eeQ a k
 refine⟨r,re,rt,rd,?_⟩
 have e:=ctE a
 have g:IsCoprime t (loc (ueL s)):=e.of_isCoprime_of_dvd_right
  (HE.Iu.ccS s _ (fun i b=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp b).2⟩))
 have h:IsCoprime t (loc (off s)):=e.of_isCoprime_of_dvd_right
  (HE.Iu.ccS s _ (fun i b=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp b).2.1⟩))
 have d:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=g.pow_right.mul_right h.pow_right
 have j:=d.of_isCoprime_of_dvd_left rt
 apply(d.pow_left.mul_left j.pow_left).dvd_of_dvd_mul_left
 rw[<-esK f l]
 obtain⟨A,B,m,n,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=c
 obtain⟨X₁,h1⟩:=rp _ (uw3 a.tn cH pa pc)
 obtain⟨X₂,h2⟩:=rp _ (uw3 a.tn cH pb pc)
 obtain⟨X₃,h3⟩:=rc
 rw[ha,hb,h1,h2,h3,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[h3] at pc pm
 exact l2p _ _ _ _ _ _ _ _ _ _ _ _ a.tn rt cH pa pb pc pm pn pz
end
end uhr
end
section
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace T47
open Matrix
section
def dzS(D:kA)(t R V S A B m e y0:K[X]):Fin 7->K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 let c:=D.gj 0
 ![t^2*H*(Mi D 0+c.derivative*y0),(t*H*c).derivative,t*(H*(m+t*B.derivative*y0)+L*c),
  (t*H*B).derivative,t*(H*(e+t*A.derivative*y0)+L*B),(t*H*A).derivative,t*(L*A)]
lemma f2i(D:kA)(t R V S A B m e y0:K[X])(a b:Fin 7->K[X])(i:Fin 7):
  let H:=R*V
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ dzS D t R V S A B m e y0)=
   (projVandermonde a b i ⬝ᵥ cVU t R V S A B (D.gj 0) m e)+
   t^2*H*n^2*(Mi D 0*n^4+y0*aDy A.derivative B.derivative (D.gj 0).derivative u n):=by
 norm_num[dzS,cVU,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,aDy]
<;>ring
def plain(D:kA)(t A B m e u n:K[X]):=
 Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
 t*n*u*(aDy A.derivative B.derivative (D.gj 0).derivative u n)+
  (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*aDy A B (D.gj 0) u n
lemma epH(D:kA)(t A B m e u n:K[X])
  (a:D.gj 2=t^4*A)(b:D.gj 1=t^2*B)(d:Mi D 1=t*m)(c:Mi D 2=t^3*e):
  alz D u (n*t)=t^4*plain D t A B m e u n:=by
 simp only[plain,alz,liftF,acq,a,b,d,c,derivative_mul,ufG,RA]
 unfold aDy
 ring
lemma iWS(D:kA)(t R V S A B m e y0 h:K[X])(a b:Fin 7->K[X])(i:Fin 7)
  (o:D.gj 2=t^4*A)(p:D.gj 1=t^2*B)(r:Mi D 1=t*m)(q:Mi D 2=t^3*e)
  (v:t≠0)(c:t^6*h∣alz D (a i) (b i*t))
  (x:h∣A)(y:h∣B)(z:h∣D.gj 0)
  (j:t*h∣(t*A).derivative)(db:t*h∣(t*B).derivative)(k:t*h∣(t*D.gj 0).derivative)
  (g:K[X])(s:g.derivative=0)(w:a i=g*V+t*(b i*y0))(l:b i=R+g*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ dzS D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0
 have H:=eBx t R V S W g u n s w l
 have d:h∣aDy A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left x _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left y _) _))
   (dvd_mul_of_dvd_left z _)
 have f:t*h∣t.derivative*aDy A B (D.gj 0) u n+
   t*aDy A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left j (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left k (n^4)) using 1
  simp only[derivative_mul,aDy];ring
 rw[epH D _ _ _ _ _ _ _ o p r q,
  show t^6*h=t^4*(t^2*h) by ring] at c
 obtain⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 v)).mp c
 obtain⟨K₁,h₁⟩:=d
 obtain⟨K₂,h₂⟩:=f
 rw[f2i,bja]
 refine⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂,?_⟩
 dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(aDy A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0)+V*(b i*y0).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂+
  t^2*R*V*(b i)^2*y0*aDy A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
section
lemma l1z(D:kA)(t R V S A B m e y0 h:K[X])(a b:Fin 7->K[X])(i:Fin 7)
  (s:D.gj 2=t^4*A)(v:D.gj 1=t^2*B)(x:Mi D 1=t*m)(w:Mi D 2=t^3*e)
  (z:t≠0)(c:t^6*h∣alz D (a i) (b i*t))
  (E:h∣A)(G:h∣B)(J:h∣D.gj 0)
  (p:t*h∣(t*A).derivative)(db:t*h∣(t*B).derivative)(q:t*h∣(t*D.gj 0).derivative)
  (l:t∣t.derivative*D.gj 0)(j:t∣t.derivative*A)(k:t∣t.derivative*B)
  (Q g:K[X])(y:g.derivative=0)(C:a i=g*V+t*(b i*y0+h*Q))(r:b i=R+g*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ dzS D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0+h*Q
 have H:=eBx t R V S W g u n y C r
 have d:h∣aDy A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left E _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left G _) _))
   (dvd_mul_of_dvd_left J _)
 have o:t∣t.derivative*aDy A B (D.gj 0) u n:=by
  simp only[aDy,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left k _) _))
   (dvd_mul_of_dvd_left l _)
 have f:t*h∣t.derivative*aDy A B (D.gj 0) u n+
   t*aDy A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left p (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left q (n^4)) using 1
  simp only[derivative_mul,aDy];ring
 rw[epH D _ _ _ _ _ _ _ s v x w,
  show t^6*h=t^4*(t^2*h) by ring] at c
 obtain⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 z)).mp c
 obtain⟨K₁,h₁⟩:=d
 obtain⟨K₂,h₂⟩:=f
 obtain⟨K₃,h₃⟩:=o
 rw[f2i,bja]
 refine⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂-R*n*V*Q*K₃,?_⟩
 dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(aDy A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0+h*Q)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0+h*Q)+V*(b i*y0+h*Q).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂-t*R*(b i)*V*h*Q*h₃+
  t^2*R*V*(b i)^2*y0*aDy A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
end T47
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
section
def bsA(u:v.Equiv w)(i:I)(y:K)(a b:I->K):=p.r u.z*v.t*C (a i+y^q*b i)+v.u u.z y
lemma iND(g:TD.ueG S 84 f.a)(α:K):
  ∃T:Finset K,T⊆u.V/\7<=T.card /\
   ∀y∈T,¬(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y:=by
 let V:=u.V.filter (fun y=>(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y)
 have e:V⊆S:=fun y b=>(u.good _ (Finset.mem_filter.mp b).1).mem
 have k:V.card<=84:=by
  by_contra! h
  let m:=rootMultiplicity α (j.h u.z)+1
  have c:(X-C α)^m*j.A∣f.a u.z:=by
   rw[g.interpolate e h _ u.hz.mem]
   apply Finset.dvd_sum
   intro y b
   rw[j.ea _ (e b)]
   exact dvd_mul_of_dvd_right (mul_dvd_mul (Finset.mem_filter.mp b).2 (dvd_refl _)) _
  rw[j.ea _ u.hz.mem] at c
  have d:=(le_rootMultiplicity_iff (j.hn u.z u.hz.mem)).mpr
   ((mul_dvd_mul_iff_right j.an).mp c)
  exact Nat.not_succ_le_self _ d
 refine⟨u.V\V,Finset.sdiff_subset,?_,?_⟩
 ·have:=u.size
  have:=Finset.card_le_card_sdiff_add_card (s:=u.V) (t:=V)
  omega
 ·intro y b z
  exact(Finset.mem_sdiff.mp b).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp b).1,z⟩)
lemma iGZ(b c h r l t a:K[X])(α:K)
  (s:h≠0)(q:r≠0)(n:l≠0)(g:t≠0)
  (m:h^2*((r*t*(l*t))^6*c)=h*r*(a*l)*l^4*t^6*b)
  (j:X-C α∣c)(f:t^6∣b)
  (o:¬(X-C α)^(rootMultiplicity α h+1)∣a):
  t^6*(X-C α)∣b:=by
 let k:=X-C α
 have e:a*b=t^6*(h*r^5*l*c):=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s q) (mul_ne_zero (pow_ne_zero 5 n) (pow_ne_zero 6 g)))
  linear_combination -m
 obtain⟨Q,hq⟩:=f
 rw[hq,mul_left_comm a] at e
 have d:(X-C α)^(rootMultiplicity α h+1)∣a*Q:=by
  rw[mul_left_cancel₀ (pow_ne_zero 6 g) e,pow_succ]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd h α) _) _) j
 rw[hq]
 apply mul_dvd_mul (dvd_refl _)
 by_contra p
 exact o (((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr p).pow_left.dvd_of_dvd_mul_right d)
lemma iz5(D:kA)(t A B m e u n r:K[X])
  (l:D.gj 2=t^4*A)(o:D.gj 1=t^2*B)(q:Mi D 1=t*m)(p:Mi D 2=t^3*e)
  (s:t≠0)(g:alz D u (n*t)=0)
  (h:t∣t.derivative*A)(db:t∣t.derivative*B)(j:t∣t.derivative*D.gj 0):
  t^6∣alz D (u+t*r) (n*t):=by
 rw[T47.epH D _ _ _ _ _ _ _ l o q p] at g ⊢
 have k:=(mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 s)
 rw[show t^6=t^4*t^2 by ring]
 apply mul_dvd_mul (dvd_refl _)
 let f:=T47.aDy A B (D.gj 0) u n
 let c:=T47.aDy A.derivative B.derivative (D.gj 0).derivative u n
 have d:t∣t.derivative*f:=by
  simp only[f,T47.aDy,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left j _)
 obtain⟨K₀,h₀⟩:=d
 let b:=t.derivative*n*u+t*(n.derivative*u+n*u.derivative)
 let a:=n.derivative*r+n*r.derivative
 refine⟨t*n^4*m*r^2+t^3*n^2*e*r^4+
  n*r*c+t*n*(u+t*r)*(A.derivative*t^2*r^4+B.derivative*r^2*n^2)+
  a*f+(b+t^2*a)*(A*t^2*r^4+B*r^2*n^2),?_⟩
 simp only[T47.plain,derivative_add,derivative_mul (f:=t),add_pow_char _ _ 2,
  show (u+t*r)^4=u^4+(t*r)^4 by rw[show 4=2*2 from rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul],
  f,T47.aDy,c,b,a] at *
 linear_combination k+t*t.derivative*n*r*
  ((A*u^4+B*u^2*n^2+D.gj 0*n^4)+t^2*(A*t^2*r^4+B*r^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
end
section
lemma mjR(x:Pin f w g P Az)(y:K)(a:y∈S)(i:I)(b:g.k i=1):
  X-C (BinaryIRSProfile.domain i)∣p.con w y (C (u₀ i+y^q*u₁ i)) 1:=by
 let d:=x.d y a
 rw[x.aRv p y a,bUs,derivative_C,zero_mul,add_zero,<-d.received i]
 have h:=ujA.u7s (D:=d.D) i 0 (Or.inl rfl)
 rw[d.orders,b,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at h
 exact(dvd_pow_self _ (by decide:2*1-0≠0)).trans h
lemma l6K(x:Pin f w g P Az)(s:IsCoprime (p.r u.z) v.t)(n:q=1\/q=2)
  (i:I)(m:g.k i=1){y:K}(e:y∈u.V)
  (o:¬(X-C (BinaryIRSProfile.domain i))^(rootMultiplicity (BinaryIRSProfile.domain i) (j.h u.z)+1)∣j.h y):
  v.t^6*(X-C (BinaryIRSProfile.domain i))∣alz (x.d u.z u.hz.mem).D (u.bsA i y u₀ u₁) (p.r y*v.t):=by
 let T:=C (u₀ i+y^q*u₁ i)
 have l:=u.pull y e (u.bsA i y u₀ u₁) (u.denom y)
 have d:u.bsA i y u₀ u₁=p.r u.z*v.t*T+v.u u.z y:=rfl
 rw[d,u.down y T,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.b01,<-d,x.aRv p u.z u.hz.mem] at l
 refine iGZ _ _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) u.hz.rn (u.good y e).rn v.tn
  l (mjR (p:=p) x y (u.good y e).mem i m) ?_ o
 obtain⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.eik x n s
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 rw[show u.bsA i y u₀ u₁=u.ac3 y+v.t*(p.r u.z*(T-w.P y)) by rw[d,ac3];ring]
 exact iz5 _ _ _ _ _ _ _ _ _ ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  pm pe v.tn ((x.aRv p u.z u.hz.mem _ _).symm.trans (u.bsM x e)) da db dc
lemma l6I(c:q=1\/q=2)(f:IsCoprime (p.r u.z) v.t)
  (i:I)(a b:I->K){y z:K}(d:y≠z):
  IsCoprime v.t (u.bsA i y a b*p.r z-u.bsA i z a b*p.r y):=by
 have e:u.bsA i y a b*p.r z-u.bsA i z a b*p.r y=
  (u.ac3 y*p.r z-u.ac3 z*p.r y)+v.t*(p.r u.z*
   ((C (a i+y^q*b i)-w.P y)*p.r z-(C (a i+z^q*b i)-w.P z)*p.r y)):=by
  simp only[bsA,ac3];ring
 rw[e]
 exact(u.eLx c f d).add_mul_left_right _
lemma l6J(i:I)(a b:I->K)(y:K):
  u.bsA i y a b=(C (u.z^q)+C (y^q))*(v.V+
   v.t*(p.r u.z*C (b i)+p.r₁*C (a i+u.z^q*b i)))+v.t*(p.r y*C (a i+u.z^q*b i)):=by
 simp only[bsA,Iu.r,NO.u,HE.x,map_add,map_mul]
 linear_combination -(p.r₀*C (u.z^q)*C (b i)+C (u.z^q)*p.r₁*C (y^q)*C (b i)+C (u.z^q)^2*p.r₁*C (b i)+p.r₁*C (a i)*C (y^q))*v.t*CharTwo.two_eq_zero (R:=K[X])
end
end HE.Iu.NO.Equiv
end
end ubr
end
section
open ucb ucZ ucK ubw
open Ew
open Ew jZ
structure aDS (D:kA)(t h:K[X]) where
 A:K[X]
 B:K[X]
 m:K[X]
 n:K[X]
 H:K[X]
 L0:K[X]
 y:K[X]
 ea:D.gj 2=t^4*A
 eb:D.gj 1=t^2*B
 em:ubr.Mi D 1=t*m
 en:ubr.Mi D 2=t^3*n
 hc:IsCoprime t H
 ld:L0.derivative=0
 yd:y.derivative=0
 pa:t^2*h∣(t*H*A).derivative
 pb:t^2*h∣(t*H*B).derivative
 pc:t^2*h∣(t*H*D.gj 0).derivative
 pl:h∣ubr.Mi D 0+(D.gj 0).derivative*y
 pm:t*h∣H*(m+t*B.derivative*y)+L0*D.gj 0
 pn:t*h∣H*(n+t*A.derivative*y)+L0*B
 pz:t*h∣L0*A
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open uhr
lemma iGY(x:Pin f w g P Az)(s:q=1\/q=2)(o:IsCoprime (p.r u.z) v.t)(pa:TD.ueG S 84 f.a)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t)(i:I)(N:g.k i=1)(T:v.t.eval (BinaryIRSProfile.domain i)=0):
  Nonempty (aDS (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 let d:=x.d u.z u.hz.mem
 let h:=X-C (BinaryIRSProfile.domain i)
 have j:h∣v.t:=dvd_iff_isRoot.mpr T
 obtain⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.biY x s o
 obtain⟨r,re,rr,_,rc,rp⟩:=eeQ tp (x.RG _ _)
 have J:h∣d.D.gj 0:=by
  have F:=uqS (D:=d.D) i
  rw[d.orders,N,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at F
  have e:=dvd_iff_isRoot.mp F
  simp only[IsRoot,eval_add,eval_mul,eval_pow,T,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 have O:h∣r:=by rw[re];exact EuclideanDomain.dvd_gcd j J
 have xa:=O.trans (rp _ (uw3 v.tn cH da dc))
 have xb:=O.trans (rp _ (uw3 v.tn cH db dc))
 have G (Q:K[X])(k:h∣Q)(q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply(cH.mul_left (cH.of_isCoprime_of_dvd_left j)).dvd_of_dvd_mul_left
  exact(dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) j).trans q)
 obtain⟨U,sub,sz,lo⟩:=u.iND pa (BinaryIRSProfile.domain i)
 let a:Fin 7 ↪ ↥U:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.bsA i (z l) u₀ u₁
 let n:=fun l:Fin 7=>p.r (z l)
 have XA (k l:Fin 7)(hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.l6I s o i u₀ u₁ (y:=z l) (z:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left j)
 let R:=p.r u.z
 let y:=C (u₀ i+u.z^q*u₁ i)
 let W:=v.V+v.t*(R*C (u₁ i)+p.r₁*y)
 have L:IsCoprime v.t (R*W):=o.symm.mul_right (v.XA.add_mul_left_right _)
 have ok (k:Fin 7):=T47.iWS d.D v.t R W p.r₁ A B M E y h m n k ea eb pm pe v.tn
  (u.l6K x o s i N (sub (a k).property) (lo _ (a k).property))
  xa xb J (G _ xa da) (G _ xb db) (G _ J dc)
  (C (u.z^q)+C ((z k)^q)) (by simp only[map_add,derivative_C,zero_add]) (u.l6J i u₀ u₁ (z k))
  (by unfold n R Iu.r HE.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have b:=T47.solve m n _ _ XA ok
 have c (Q:K[X])(p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*y:=by
  apply(L.of_isCoprime_of_dvd_left j).dvd_of_dvd_mul_left
  apply(mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact b 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[<-add_comm (R.derivative*p.r₁),<-derivative_mul,ukK]
 exact⟨⟨A,B,M,E,R*W,_,y,ea,eb,pm,pe,L,ld,derivative_C,
  b 5,b 3,b 1,zero,c _ (b 2),c _ (b 4),c _ (b 6)⟩⟩
end HE.Iu.NO.Equiv
end
end ubr
end
section
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:pX D}{t:K[X]}
section
lemma cQj{τ H a b:K[X]}(c:IsCoprime τ H)
  (d:τ∣(H*a).derivative)(e:τ∣(H*b).derivative):τ∣(a*b).derivative:=by
 apply c.dvd_of_dvd_mul_left
 rw[show H*(a*b).derivative=
   b*(H*a).derivative+a*(H*b).derivative by
  simp only[derivative_mul]
  linear_combination -(H.derivative*a*b)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right e _)
lemma fO8{τ H a b c:K[X]}(d:IsCoprime τ H)
  (e:τ∣(H*a).derivative)(f:τ∣(H*b).derivative)(g:τ∣(H*c).derivative):
  τ^2∣base a b c:=by
 exact dvd_add (pow_dvd_pow_of_dvd (cQj d e g) 2)
  (by rw[pow_two];exact mul_dvd_mul (cQj d e f) (cQj d f g))
lemma mL8{τ H a J:K[X]}(b:IsCoprime τ H)
  (d:τ∣(H*a).derivative)(e:τ^2∣a*J):τ^2∣a.derivative^2*J:=by
 have c:IsCoprime (τ^2) (H^2):=b.pow_left.pow_right
 apply c.dvd_of_dvd_mul_left
 rw[show H^2*(a.derivative^2*J)=(H*a).derivative^2*J+H.derivative^2*a*(a*J) by
  rw[derivative_mul,add_pow_char _ _ 2]
  linear_combination -(H.derivative^2*a^2*J)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 2) _) (dvd_mul_of_dvd_right e _)
lemma iPr{τ H a h M κ J:K[X]}(n:τ≠0)(m:τ.derivative=0)
  (j:hasseDeriv 2 M=κ*M.derivative)(c:h∣M)(e:IsCoprime τ H)
  (l:τ∣(H*a).derivative)(d:τ^2∣a*J)(b:τ^2*h∣a*(a*J).derivative):
  τ^2*h∣op a κ (M*J):=by
 rw[TD.adR.cVx,mul_left_comm a M]
 have k:L κ M=0:=by unfold L;rw[j,CharTwo.add_self_eq_zero]
 have g:L κ (τ^2)=0:=by unfold L;rw[ulk,m,RA];simp
 have f:=mL8 e l d
 obtain⟨U,eu⟩:=d
 have u:h∣a*U.derivative:=by
  rw[eu,derivative_mul,RA,zero_mul,zero_add,mul_left_comm a] at b
  exact(mul_dvd_mul_iff_left (pow_ne_zero 2 n)).mp b
 rw[eu,TD.u4F,k,zero_mul,add_zero,TD.u4F,
  RA,g,zero_mul,zero_mul,add_zero,add_zero,derivative_mul,RA,
  zero_mul,zero_add,mul_add]
 apply dvd_add
 ·apply dvd_add
  ·convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (τ^2)) c) (a*L κ U) using 1
   ring
  convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (τ^2)) u) M.derivative using 1
  ring
 convert mul_dvd_mul f c using 1
 ring
lemma mL7{a b c τ M H h κ Z₀:K[X]}(p:τ≠0)(o:τ.derivative=0)
  (m:h∣M)(j:h∣τ)(n:hasseDeriv 2 M=κ*M.derivative)(d:IsCoprime τ H)
  (g:τ∣(H*a).derivative)(k:τ∣(H*b).derivative)(l:τ∣(H*c).derivative)
  (zm:τ^2∣a*Z₀)(zd:Z₀.derivative=0):
  τ^2*h∣op a κ (M*(b*Z₀+c*base a b c)):=by
 have v:=fO8 d g k l
 have e:(base a b c).derivative=0:=by
  simp only[base,map_add,RA,derivative_mul (f:=(a*b).derivative),
   ukK,mul_zero,zero_mul,add_zero]
 refine iPr p o n m d g ?_ ?_
 ·rw[mul_add,mul_left_comm a b]
  exact dvd_add (dvd_mul_of_dvd_right zm _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
 rw[mul_add a,<-mul_assoc a b,<-mul_assoc a c,map_add,derivative_mul,zd,mul_zero,add_zero,
  derivative_mul (f:=a*c),e,mul_zero,add_zero,mul_add]
 apply dvd_add
 ·rw[mul_left_comm a,mul_comm (a*b).derivative]
  exact mul_dvd_mul zm (j.trans (cQj d g k))
 rw[mul_left_comm a,mul_comm (a*c).derivative]
 exact mul_dvd_mul (dvd_mul_of_dvd_right v _) (j.trans (cQj d g l))
end
section
lemma fwx(s:pX D)(y:K[X])(i j:Fin 3):
  (D.gj i*D.gj j).derivative*(s.R+delta s*y)=delta s*(D.gj i*(Mi D j+(D.gj j).derivative*y)+
   D.gj j*(Mi D i+(D.gj i).derivative*y)):=by
 rw[mul_add,LS s i j,derivative_mul];ring
lemma hTR(s:pX D):
  base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
 unfold base mix
 rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
  LS s 2 0,LS s 2 1,LS s 1 0]
 ring
lemma mL9(s:pX D)(y:K[X]):
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y)=
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)+
    y^2*base (D.gj 2) (D.gj 1) (D.gj 0):=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*(s.R+delta s*y)^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y):=by
  unfold base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   fwx s y 2 0,fwx s y 2 1,fwx s y 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
 rw[<-e,add_pow_char _ _ 2,mul_add,mul_add,<-hTR s]
 ring
lemma mMa(s:pX D)(y g v A B F l m n:K[X])
  (r:t≠0)(b:g≠0)(a:t=g*v)
  (h:D.gj 2=t^4*(g*A))(j:D.gj 1=t^2*(g*B))(k:D.gj 0=g*F)
  (o:Mi D 0=l)(p:Mi D 1=t*(g*m))(q:Mi D 2=t^3*(g*n)):
  let Z₀:=mix A B F (v*l) m n
  Z₀.derivative=0 /\
  mix A B F (v*(l+(g*F).derivative*y)) (m+v*(g*B).derivative*y) (n+v*(g*A).derivative*y)
   =Z₀+(t*y)^2*base A B F:=by
 dsimp only
 have d:=mL9 s y
 have w:(mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)).derivative=0:=by
  have e:=congrArg derivative (hTR s)
  have u:(base (D.gj 2) (D.gj 1) (D.gj 0)).derivative=0:=by
   simp only[base,map_add,RA,derivative_mul (f:=(D.gj 2*D.gj 1).derivative),
    ukK,mul_zero,zero_mul,add_zero]
  rw[derivative_mul,RA,u,zero_mul,mul_zero,zero_add,
   derivative_mul,RA,zero_mul,zero_add] at e
  exact(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (uiH s))
 have x:t^3*(g*n)+(t^4*(g*A)).derivative*y=t^3*(g*(n+v*(g*A).derivative*y)):=by
  rw[derivative_mul,ufG,zero_mul,zero_add,a];ring
 have z:t*(g*m)+(t^2*(g*B)).derivative*y=t*(g*(m+v*(g*B).derivative*y)):=by
  rw[derivative_mul,RA,zero_mul,zero_add,a];ring
 rw[h,j,k,o,p,q,x,z,cdM,cdM,cRi,
  show t*(l+(g*F).derivative*y)=g*v*(l+(g*F).derivative*y) by rw[a],
  u7n,show t*l=g*v*l by rw[a],u7n] at d
 rw[h,j,k,o,p,q,cdM,show t*l=g*v*l by rw[a],u7n] at w
 constructor
 ·have c:=w
  simp only[derivative_mul,RA,show (t^6).derivative=0 by
   rw[show 6=3*2 from rfl,pow_mul,RA],mul_zero,zero_mul,zero_add] at c
  exact(mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left (mul_ne_zero (pow_ne_zero 6 r)
   (pow_ne_zero 2 b)))).resolve_left (pow_ne_zero 2 b)
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 r) (pow_ne_zero 2 b)) (pow_ne_zero 2 b))
 linear_combination d
end
section
lemma ep0{v h U:K[X]}(f:v≠0)(c:v.derivative=0)(b:h.derivative=1)
  (u:v*h∣U)(a:v*h∣U.derivative):v*h^2∣U:=by
 obtain⟨D₀,e⟩:=u
 rw[e,mul_assoc,derivative_mul,c,zero_mul,zero_add,derivative_mul,b,one_mul] at a
 have d:=(mul_dvd_mul_iff_left f).mp a
 obtain⟨J,ej⟩:=(dvd_add_left (dvd_mul_right h D₀.derivative)).mp d
 exact⟨J,by rw[e,ej];ring⟩
lemma ero{F A t g v H h:K[X]}(l:g≠0)(e:v≠0)
  (d:t=g*v)(j:IsCoprime v (H*F))
  (p:t^2*h∣(t*H*(g*F)).derivative)(m:t^2*h∣(t*H*(g*A)).derivative)
  (o:h.derivative=1):
  v.derivative=0/\v*h^2∣(H*A).derivative:=by
 have a (P:K[X])(k:t^2*h∣(t*H*(g*P)).derivative):v^2*h∣(v*(H*P)).derivative:=by
  rw[show t*H*(g*P)=g^2*(v*(H*P)) by rw[d];ring,derivative_mul,RA,
   zero_mul,zero_add,d,mul_pow,mul_assoc] at k
  exact(mul_dvd_mul_iff_left (pow_ne_zero 2 l)).mp k
 have c:=(a F p)
 rw[pow_two,mul_assoc,derivative_mul] at c
 have q:v∣v.derivative:=j.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_right v _)).mp ((dvd_mul_right v _).trans c))
 have b:v.derivative=0:=by
  by_cases z:v.natDegree=0
  ·exact derivative_of_natDegree_zero z
  by_contra n
  exact(Nat.not_le_of_lt (natDegree_derivative_lt z)) (natDegree_le_of_dvd q n)
 have f:=a A m
 rw[pow_two,mul_assoc,derivative_mul,b,zero_mul,zero_add] at f
 refine⟨b,ep0 e b o ((mul_dvd_mul_iff_left e).mp f) ?_⟩
 rw[ukK]
 exact dvd_zero _
lemma ep1{v H a h m F:K[X]}(l:v≠0)(k:v.derivative=0)(d:h.derivative=1)
  (b:IsCoprime (v*h^2) H)(e:a.derivative=0)(g:m.derivative=0)
  (c:v*h^2∣(H*F).derivative)
  (j:v*h∣H*m+a*F):v*h^2∣H*m+a*F:=by
 apply b.dvd_of_dvd_mul_left
 rw[show H*(H*m+a*F)=H^2*m+a*(H*F) by ring]
 apply ep0 l k d
 ·convert dvd_mul_of_dvd_right j H using 1
  ring
 rw[map_add,derivative_mul,RA,g,mul_zero,zero_mul,zero_add,zero_add,
  derivative_mul (f:=a),e,zero_mul,zero_add]
 apply dvd_mul_of_dvd_right
 exact(mul_dvd_mul (dvd_refl v) (dvd_pow_self _ (by decide:2≠0))).trans c
lemma fRo{t g v y A m:K[X]}(h:t≠0)(c:g≠0)(j:t=g*v)
  (b:v.derivative=0)(yd:y.derivative=0)(a:(t*(g*m)).derivative=0):
  (m+v*(g*A).derivative*y).derivative=0:=by
 have e:(t*g).derivative=0:=by
  rw[show t*g=g^2*v by rw[j];ring,derivative_mul,RA,b,zero_mul,mul_zero,zero_add]
 rw[<-mul_assoc,derivative_mul,e,zero_mul,zero_add] at a
 have d:=(mul_eq_zero.mp a).resolve_left (mul_ne_zero h c)
 simp only[map_add,d,derivative_mul (f:=v*(g*A).derivative),derivative_mul (f:=v),b,
  ukK,yd,mul_zero,zero_mul,add_zero]
lemma mLk{t g v F c:K[X]}(d:g≠0)(e:t=g*v)(a:c=g*F)
  (b:g=EuclideanDomain.gcd t c):IsCoprime v F:=by
 refine⟨EuclideanDomain.gcdA t c,EuclideanDomain.gcdB t c,?_⟩
 apply mul_left_cancel₀ d
 rw[mul_one]
 calc
  _=t*EuclideanDomain.gcdA t c+c*EuclideanDomain.gcdB t c:=by
   linear_combination -(EuclideanDomain.gcdA t c)*e-(EuclideanDomain.gcdB t c)*a
  _=g:=by rw[<-EuclideanDomain.gcd_eq_gcd_ab,<-b]
end
section
lemma hAQ{A B F H L m n:K[X]}(l:K[X])(d:IsCoprime t H)
  (b:t∣H*m+L*F)(c:t∣H*n+L*B)(f:t∣L*A):
  t∣mix A B F (t*l) m n:=by
 obtain⟨U,pu⟩:=b
 obtain⟨V,pv⟩:=c
 obtain⟨Z₀,hz⟩:=f
 have b:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have c:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have a:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have e:IsCoprime t (H^2):=d.pow_right
 apply e.dvd_of_dvd_mul_left
 rw[a,b,c,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine⟨t*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
  L*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
lemma iCd(s:pX D)(h g v A B F l m n H a y:K[X])
  (r:t≠0)(j:g≠0)(b:t=g*v)
  (k:h.derivative=1)(hm:h∣jF)(U:h∣g)
  (ea:D.gj 2=t^4*(g*A))(eb:D.gj 1=t^2*(g*B))(ec:D.gj 0=g*F)
  (R:Mi D 0=l)(S:Mi D 1=t*(g*m))(T:Mi D 2=t^3*(g*n))
  (J:IsCoprime t H)(i:IsCoprime v F)
  (z:a.derivative=0)(yd:y.derivative=0)
  (pa:t^2*h∣(t*H*(g*A)).derivative)(pb:t^2*h∣(t*H*(g*B)).derivative)
  (u:t^2*h∣(t*H*(g*F)).derivative)
  (pl:h∣l+(g*F).derivative*y)
  (pm:v*h∣H*(m+v*(g*B).derivative*y)+a*F)
  (pn:v*h∣H*(n+v*(g*A).derivative*y)+a*B)
  (pz:v*h∣a*A):
  (∀f:DF s,(v*h^2)^2*h∣op A f.κ (jF*(B*mix A B F (v*l) m n+F*base A B F))) /\
  (v*h^2)^3∣A*(mix A B F (v*l) m n)^2+B*mix A B F (v*l) m n*base A B F+F*(base A B F)^2:=by
 have p:v≠0:=right_ne_zero_of_mul (b ▸ r:g*v≠0)
 have vt:v∣t:=by rw[b];exact dvd_mul_left _ _
 have gt:g∣t:=by rw[b];exact dvd_mul_right _ _
 have L:=(J.of_isCoprime_of_dvd_left vt)
 have ch:=(J.of_isCoprime_of_dvd_left (U.trans gt))
 have c:IsCoprime (v*h^2) H:=L.mul_left ch.pow_left
 have C:=L.mul_right i
 obtain⟨vd,ac⟩:=ero j p b C u pa k
 have w:=(ero j p b C u pb k).2
 have x:=(ero j p b C u u k).2
 have md:(m+v*(g*B).derivative*y).derivative=0:=by
  apply fRo r j b vd yd
  rw[<-S];exact uif _
 have nd:(n+v*(g*A).derivative*y).derivative=0:=by
  apply fRo r j b vd yd
  have d:(t^2*(t*(g*n))).derivative=0:=by
   rw[<-mul_assoc,<-pow_succ,<-T]
   exact uif _
  rw[derivative_mul,RA,zero_mul,zero_add] at d
  exact(mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 r)
 have V:=ep1 p vd k c z md x pm
 have W:=ep1 p vd k c z nd w pn
 have G:=ep1 (m:=0) p vd k c z derivative_zero ac
   (by rw[mul_zero,zero_add];exact pz)
 rw[mul_zero,zero_add] at G
 have lc:h^2∣l+(g*F).derivative*y:=by
  have d:(l+(g*F).derivative*y).derivative=0:=by
   rw[<-R,map_add,derivative_mul,ukK,yd,mul_zero,zero_mul,zero_add,add_zero]
   exact uif _
  have e:=ep0 one_ne_zero derivative_one k (by rw[one_mul];exact pl:1*h∣l+(g*F).derivative*y)
   (by rw[d];exact dvd_zero _)
  rwa [one_mul] at e
 have E:v*h^2≠0:=mul_ne_zero p (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero j U))
 have td:(v*h^2).derivative=0:=by rw[derivative_mul,vd,RA,zero_mul,mul_zero,zero_add]
 obtain⟨zd,zm⟩:=mMa s y g v A B F l m n r j b ea eb ec R S T
 have q:=fO8 c ac w x
 obtain⟨o,eo⟩:=lc
 have N:=fto o c V W G
 rw[eo,<-mul_assoc v] at zm
 rw[zm,mul_add] at N
 have O:(v*h^2)^2∣A*mix A B F (v*l) m n:=
  (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right q _) _)).mp N
 refine⟨fun f=>mL7 E td hm (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) v)
  f.mh c ac w x O zd,?_⟩
 have P:=hAQ o c V W G
 rw[zm] at P
 let M:=mix A B F (v*l) m n
 let Q:=base A B F
 have d:v*h^2∣M:=(dvd_add_left (dvd_mul_of_dvd_right
  ((dvd_pow_self _ (by decide:2≠0)).trans q) _)).mp P
 rw[pow_succ _ 2,pow_two M,<-mul_assoc A]
 exact dvd_add (dvd_add (mul_dvd_mul O d)
  (by rw[mul_comm (B*M)];exact mul_dvd_mul q (dvd_mul_of_dvd_right d _)))
   (by rw[pow_two Q];exact dvd_mul_of_dvd_right (mul_dvd_mul q
    ((dvd_pow_self _ (by decide:2≠0)).trans q)) _)
