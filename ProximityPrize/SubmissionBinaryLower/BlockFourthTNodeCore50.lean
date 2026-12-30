import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
theorem vP.AAA.site_dvd {D:Mt} (_s:Ra D) (A:Finset I)
  (sub:A⊆ugY D):loc A∣loc (ugY D):=by
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact BYm i _ (sub hi)
namespace vP.AAA.Reduced.Equiv
open Yx
variable (u:v.Equiv w)
variable {U V:K[X]}
theorem SUE {BSM:Mt} {BPH:Ra BSM} (a:CW8 w u.z BPH)
  {y:K} (hy:y∈u.V) {σ:Ra D} (b:CW8 w y σ):
  (delta σ*p.r y*v.t)^4*ph BPH=
   (p.r u.z*v.t*delta BPH)^4*(j.h u.z*p.form y σ.R (delta σ)):=by
 have pm:=u.OtI a hy b
 rw[IiF p (u.good y hy).mem b] at pm
 rw[IiF p u.hz.mem a]
 apply mul_left_cancel₀ (j.hn y (u.good y hy).mem)
 linear_combination -(j.h u.z)*pm
theorem SUH {BSM:Mt} {BPH:Ra BSM} (a:CW8 w u.z BPH)
  {y:K} (hy:y∈u.V) {σ:Ra D} (b:CW8 w y σ)
  (d:Yx BPH) (h:f.H=loc (ugY BSM))
  (WU:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000):
  p.r u.z^12*U^7∣d.E*d.C0^2:=by
 let κ:=d.κ
 have mh:=d.mh
 have e:=congrArg (fun Q:K[X]=>op (BSM.gj 2) κ (LY*Q)) (u.SUE a hy b)
 rw[mul_left_comm LY,mul_left_comm LY ((p.r u.z*v.t*delta BPH)^4),
  ukk _ _ _ _ (ufG _) (uku _),
  ukk _ _ _ _ (ufG _) (uku _),PdP BPH _ mh] at e
 have ea:BSM.gj 2=V*j.A*U:=by rw[<-a.a,j.ea _ u.hz.mem,hu];ring
 let J:=LY*(V*p.form y σ.R (delta σ))
 have p0:op (BSM.gj 2) κ (LY*(j.h u.z*p.form y σ.R (delta σ)))=
   U^3*op (V*j.A) κ J:=by
  rw[ea,hu,show LY*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
   udK.AXl.IC1]
 rw[p0] at e
 have c:IsCoprime U (delta σ*p.r y*v.t):=WU.pow_left.of_isCoprime_of_dvd_left ur
 have div:p.r u.z^4*U^3*(delta BPH)^2∣BMH BPH κ*(delta σ*p.r y*v.t)^4:=by
  refine ⟨v.t^4*op (V*j.A) κ J,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH BPH))
  linear_combination e
 have rd:p.r u.z^8*U^4∣(delta BPH*loc (ueL BPH)^2*loc (off BPH)^4*d.C0)^2:=by
  rw[<-d.ck,add_pow_char _ _ 2,mul_pow,d.p2,d.q2,d.r2,<-a.a,<-a.b,<-a.c]
  refine dvd_trans ?_ (p.LWd u.z u.hz.mem)
  rw[mul_pow,<-pow_mul,hu,mul_pow]
  refine ⟨V^4,?_⟩
  ring
 have cg:=u.hz.WU
 rw[h] at cg
 have g:IsCoprime (p.r u.z) (loc (ueL BPH)):=
  cg.of_isCoprime_of_dvd_right (site_dvd BPH _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have o:IsCoprime (p.r u.z) (loc (off BPH)):=
  cg.of_isCoprime_of_dvd_right (site_dvd BPH _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have co:IsCoprime (p.r u.z) (loc (ueL BPH)^8*loc (off BPH)^8):=
  g.pow_right.mul_right o.pow_right
 have cu:IsCoprime U (loc (ueL BPH)^8*loc (off BPH)^8):=
  co.pow_left.of_isCoprime_of_dvd_left ur
 apply (co.pow_left.mul_left cu.pow_left).dvd_of_dvd_mul_left
 apply (show IsCoprime (p.r u.z^12*U^7) ((delta σ*p.r y*v.t)^4)
  from WU.pow.mul_left c.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (uiH BPH))).mp
 have dm:=mul_dvd_mul div rd
 rw[show BMH BPH κ=loc (ueL BPH)^4*d.E from d.oe] at dm
 convert dm using 1<;>ring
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:Ra D} {t:K[X]}
theorem IDQ {t h H M:K[X]} (tn:t≠0) (ht:h∣t) (cp:IsCoprime t H) (F:K[X])
  (pm:t∣H*M+h*F):∀v:K[X],t=h*v ->∃m:K[X],M=h*m/\v∣H*m+F:=by
 intro v hv
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 have hm:=(cp.of_isCoprime_of_dvd_left ht).dvd_of_dvd_mul_left
  ((dvd_add_left (dvd_mul_right h F)).mp (ht.trans pm))
 obtain ⟨m,e⟩:=hm
 refine ⟨m,e,(mul_dvd_mul_iff_left hn).mp ?_⟩
 rw[<-hv,mul_add,mul_left_comm h H m,<-e]
 exact pm
theorem u7n (A B F l h v m n:K[X]):
  mix A B F (h*v*l) (h*m) (h*n)=h^2*mix A B F (v*l) m n:=by unfold mix;ring
theorem SPm (t h A B F l m n N κ H L₀:K[X]) (tn:t≠0) (ht:h∣t)
  (cp:IsCoprime t H)
  (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
  (pc:t^2∣(t*H*(h*F)).derivative)
  (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)):
  let a:=t^4*(h*A)
  let b:=t^2*(h*B)
  let c:=h*F
  t^18*h^5∣op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)):=by
 dsimp only
 rw[FGw,GUA]
 let J:=N*h^2*(B*mix A B F (t*l) m n+h^2*F*base A B F)
 have e:N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F))=
   (t^2)^4*(h*J):=by unfold J;ring
 rw[e,vP.AAA.Reduced.Equiv.LKT,ukk _ _ _
  _ (ufG _) (uku _),mul_comm h A,udK.AXl.IC1]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have MG (Age:K[X]) (p:t^2∣(t*H*(h*Age)).derivative):
   v^2∣(v*H*Age).derivative:=by
  rw[show t*H*(h*Age)=h^2*(v*H*Age) by rw[hv];ring,
   derivative_mul,uc9,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=Mpe vn cv (MG A pa) (MG B pb) (MG F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨CE5,hm,pm₀⟩:=IDQ (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,Cya,pn₀⟩:=IDQ (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=Jo7 (A:=A) (B:=B) (F:=F) (m:=CE5) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 let AQ5:=N*(B*mix A B F (v*l) CE5 n₀+F*base A B F)
 have je:J=h^4*AQ5:=by unfold J AQ5;rw[hm,Cya,hv,u7n];ring
 have dv:v^2∣A*AQ5:=by
  unfold AQ5
  rw[mul_left_comm A,mul_add,mul_left_comm A B]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right dm _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)) _
 obtain ⟨W,hw⟩:=SM6 κ vn cv (MG A pa) dv
 exact ⟨W,by rw[je,ukk _ _ _ _ (ufG _) (uku _),hw,hv];ring⟩
open ucD.uc3
open ugW ucD ufC
theorem IBb (tp:uh7 D t) (ct:AYY D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\YX D t<=r.natDegree/\r∣D.gj 0/\
   ∀x:K[X],t∣(x*D.gj 0).derivative ->r∣x:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.Au5
 have WU:IsCoprime r (D.gj 0).derivative:=by
  apply (A19 _ _).mpr
  intro x
  by_cases h:ALf x r=0
  .right
   have van {p:K[X]} (rp:r∣p):ALf x p=0:=by obtain ⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have ht:=van rt
   refine G3p ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
    (van (rt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
   .rw[ea,map_mul,map_pow,ht];simp
   .rw[eb,map_mul,map_pow,ht];simp
   .rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,ht];simp
   .rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,ht];simp
  exact .inl h
 refine ⟨r,rfl,rt,?_,rc,?_⟩
 .let A:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have jn:YX D t=(loc A).natDegree:=(AXZ A).symm
  rw[jn]
  apply natDegree_le_of_dvd _ (ne_zero_of_dvd_ne_zero tp.tn rt)
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
  rw[pow_one]
  apply EuclideanDomain.dvd_gcd
  .exact dvd_iff_isRoot.mpr hx
  have h:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
  have e:=(dvd_iff_isRoot.mp h)
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 .intro x dx
  rw[derivative_mul] at dx
  apply WU.dvd_of_dvd_mul_right
  exact (dvd_add_right (dvd_mul_of_dvd_right rc x.derivative)).mp (rt.trans dx)
theorem RpA (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D t) (oI:Brs D t) (ct:AYY D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\YX D t<=r.natDegree/\
   t^18*r^5∣f.E*f.C0^2:=by
 obtain ⟨r,re,rt,rd,rc,rp⟩:=IBb tp ct
 refine ⟨r,re,rt,rd,?_⟩
 have cp:=Fk5 tp
 have cg:IsCoprime t (loc (ueL s)):=cp.of_isCoprime_of_dvd_right
  (vP.AAA.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (vP.AAA.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left rt
 apply (cc.pow_left.mul_left cr.pow_left).dvd_of_dvd_mul_left
 rw[<-LKw f fc]
 obtain ⟨A,B,m,n,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=oI
 obtain ⟨BSS,h1⟩:=rp _ (uw3 tp.tn cH pa pc)
 obtain ⟨X₂,h2⟩:=rp _ (uw3 tp.tn cH pb pc)
 obtain ⟨FNT,h3⟩:=rc
 rw[ha,hb,h1,h2,h3,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[h3] at pc pm
 exact SPm _ _ _ _ _ _ _ _ _ _ _ _ tp.tn rt cH pa pb pc pm pn pz
end
end uhr
end
section
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
section
def HUn (D:Mt) (t R V S A B m e y0:K[X]):Fin 7->K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 let c:=D.gj 0
 ![t^2*H*(Mi D 0+c.derivative*y0),(t*H*c).derivative,t*(H*(m+t*B.derivative*y0)+L*c),
  (t*H*B).derivative,t*(H*(e+t*A.derivative*y0)+L*B),(t*H*A).derivative,t*(L*A)]
theorem LRr (D:Mt) (t R V S A B m e y0:K[X]) (a b:Fin 7->K[X]) (i:Fin 7):
  let H:=R*V
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ HUn D t R V S A B m e y0)=
   (projVandermonde a b i ⬝ᵥ GZK t R V S A B (D.gj 0) m e)+
   t^2*H*n^2*(Mi D 0*n^4+y0*Bnp A.derivative B.derivative (D.gj 0).derivative u n):=by
 norm_num[HUn,GZK,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,Bnp]
 <;>ring
def plain (D:Mt) (t A B m e u n:K[X]):=
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(Bnp A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*Bnp A B (D.gj 0) u n
theorem IcL (D:Mt) (t A B m e u n:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e):
  AV2 D u (n*t)=t^4*plain D t A B m e u n:=by
 simp only[plain,AV2,liftF,ATn,pa,pb,pm,pe,derivative_mul,ufG,uc9]
 unfold Bnp
 ring
theorem Os7 (D:Mt) (t R V S A B m e y0 h:K[X]) (a b:Fin 7->K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:t^6*h∣AV2 D (a i) (b i*t))
  (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
  (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
  (xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0)) (ne:b i=R+xx*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ HUn D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0
 have H:=Ik4 t R V S W xx u n sl ue ne
 have d:h∣Bnp A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
   (dvd_mul_of_dvd_left xc _)
 have f:t*h∣t.derivative*Bnp A B (D.gj 0) u n+
   t*Bnp A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left dc (n^4)) using 1
  simp only[derivative_mul,Bnp];ring
 rw[IcL D _ _ _ _ _ _ _ pa pb pm pe,
  show t^6*h=t^4*(t^2*h) by ring] at graph
 obtain ⟨AS7,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
 obtain ⟨GgY,ACX⟩:=d
 obtain ⟨K₂,AM1⟩:=f
 rw[LRr,CHY]
 refine ⟨R*V*AS7-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*GgY-R*n^2*V*y0*K₂,?_⟩
 dsimp only[L,u,n,W,plain] at*
 linear_combination R*V*h₀-(Bnp A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0)*(a i)*ACX-
  t^2*R*(b i)*(V.derivative*(b i*y0)+V*(b i*y0).derivative)*ACX-
  t*R*(b i)^2*V*y0*AM1+
  t^2*R*V*(b i)^2*y0*Bnp A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem SO6 (D:Mt) (t R V S A B m e y0 h:K[X]) (a b:Fin 7->K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:t^6*h∣AV2 D (a i) (b i*t))
  (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
  (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
  (dc0:t∣t.derivative*D.gj 0) (da0:t∣t.derivative*A) (db0:t∣t.derivative*B)
  (Q xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0+h*Q)) (ne:b i=R+xx*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ HUn D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0+h*Q
 have H:=Ik4 t R V S W xx u n sl ue ne
 have d:h∣Bnp A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
   (dvd_mul_of_dvd_left xc _)
 have d0:t∣t.derivative*Bnp A B (D.gj 0) u n:=by
  simp only[Bnp,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da0 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db0 _) _))
   (dvd_mul_of_dvd_left dc0 _)
 have f:t*h∣t.derivative*Bnp A B (D.gj 0) u n+
   t*Bnp A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left dc (n^4)) using 1
  simp only[derivative_mul,Bnp];ring
 rw[IcL D _ _ _ _ _ _ _ pa pb pm pe,
  show t^6*h=t^4*(t^2*h) by ring] at graph
 obtain ⟨AS7,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
 obtain ⟨GgY,ACX⟩:=d
 obtain ⟨K₂,AM1⟩:=f
 obtain ⟨K₃,BNz⟩:=d0
 rw[LRr,CHY]
 refine ⟨R*V*AS7-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*GgY-R*n^2*V*y0*K₂-R*n*V*Q*K₃,?_⟩
 dsimp only[L,u,n,W,plain] at*
 linear_combination R*V*h₀-(Bnp A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0+h*Q)*(a i)*ACX-
  t^2*R*(b i)*(V.derivative*(b i*y0+h*Q)+V*(b i*y0+h*Q).derivative)*ACX-
  t*R*(b i)^2*V*y0*AM1-t*R*(b i)*V*h*Q*BNz+
  t^2*R*V*(b i)^2*y0*Bnp A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
end T47
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
section
def Dmm (u:v.Equiv w) (i:I) (y:K) (a b:I->K):=p.r u.z*v.t*C (a i+y^q*b i)+v.u u.z y
theorem On9 (pa:udK.ueG S 84 f.a) (α:K):
  ∃T:Finset K,T⊆u.V/\7<=T.card/\
   ∀y∈T,¬(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y:=by
 let V:=u.V.filter (fun y=>(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y)
 have vs:V⊆S:=fun y hy=>(u.good _ (Finset.mem_filter.mp hy).1).mem
 have sm:V.card<=84:=by
  by_contra! h
  let m:=rootMultiplicity α (j.h u.z)+1
  have dt:(X-C α)^m*j.A∣f.a u.z:=by
   rw[pa.interpolate vs h _ u.hz.mem]
   apply Finset.dvd_sum
   intro y hy
   rw[j.ea _ (vs hy)]
   exact dvd_mul_of_dvd_right (mul_dvd_mul (Finset.mem_filter.mp hy).2 (dvd_refl _)) _
  rw[j.ea _ u.hz.mem] at dt
  have d:=(le_rootMultiplicity_iff (j.hn u.z u.hz.mem)).mpr
   ((mul_dvd_mul_iff_right j.an).mp dt)
  exact Nat.not_succ_le_self _ d
 refine ⟨u.V\V,Finset.sdiff_subset,?_,?_⟩
 .have:=u.size
  have:=Finset.card_le_card_sdiff_add_card (s:=u.V) (t:=V)
  omega
 .intro y hy z
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,z⟩)
theorem OjQ (BpV F₁ h r l t lN:K[X]) (α:K)
  (xn:h≠0) (rn:r≠0) (ln:l≠0) (tn:t≠0)
  (eq:h^2*((r*t*(l*t))^6*F₁)=h*r*(lN*l)*l^4*t^6*BpV)
  (ef:X-C α∣F₁) (ef0:t^6∣BpV)
  (lo:¬(X-C α)^(rootMultiplicity α h+1)∣lN):
  t^6*(X-C α)∣BpV:=by
 let k:=X-C α
 have e:lN*BpV=t^6*(h*r^5*l*F₁):=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero xn rn) (mul_ne_zero (pow_ne_zero 5 ln) (pow_ne_zero 6 tn)))
  linear_combination -eq
 obtain ⟨Q,hq⟩:=ef0
 rw[hq,mul_left_comm lN] at e
 have div:(X-C α)^(rootMultiplicity α h+1)∣lN*Q:=by
  rw[mul_left_cancel₀ (pow_ne_zero 6 tn) e,pow_succ]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd h α) _) _) ef
 rw[hq]
 apply mul_dvd_mul (dvd_refl _)
 by_contra ng
 exact lo (((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ng).pow_left.dvd_of_dvd_mul_right div)
theorem Oe2 (D:Mt) (t A B m e u n r:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (g:AV2 D u (n*t)=0)
  (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0):
  t^6∣AV2 D (u+t*r) (n*t):=by
 rw[T47.IcL D _ _ _ _ _ _ _ pa pb pm pe] at g ⊢
 have gz:=(mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 tn)
 rw[show t^6=t^4*t^2 by ring]
 apply mul_dvd_mul (dvd_refl _)
 let f:=T47.Bnp A B (D.gj 0) u n
 let e1:=T47.Bnp A.derivative B.derivative (D.gj 0).derivative u n
 have d:t∣t.derivative*f:=by
  simp only[f,T47.Bnp,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left dc _)
 obtain ⟨AS7,h₀⟩:=d
 let Z0:=t.derivative*n*u+t*(n.derivative*u+n*u.derivative)
 let Z1:=n.derivative*r+n*r.derivative
 refine ⟨t*n^4*m*r^2+t^3*n^2*e*r^4+
  n*r*e1+t*n*(u+t*r)*(A.derivative*t^2*r^4+B.derivative*r^2*n^2)+
  Z1*f+(Z0+t^2*Z1)*(A*t^2*r^4+B*r^2*n^2),?_⟩
 simp only[T47.plain,derivative_add,derivative_mul (f:=t),add_pow_char _ _ 2,
  show (u+t*r)^4=u^4+(t*r)^4 by rw[show 4=2*2 from rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul],
  f,T47.Bnp,e1,Z0,Z1] at*
 linear_combination gz+t*t.derivative*n*r*
  ((A*u^4+B*u^2*n^2+D.gj 0*n^4)+t^2*(A*t^2*r^4+B*r^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem SjA (x:Pin f w g P Az) (y:K) (hy:y∈S) (i:I) (hk:g.k i=1):
  X-C (BinaryIRSProfile.domain i)∣p.con w y (C (Kc i+y^q*Kl i)) 1:=by
 let d:=x.d y hy
 rw[x.CRr p y hy,D6D,derivative_C,zero_mul,add_zero,<-d.Atw i]
 have h:=ujA.u7s (D:=d.D) i 0 (Or.inl rfl)
 rw[d.orders,hk,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at h
 exact (dvd_pow_self _ (by decide:2*1-0≠0)).trans h
theorem STc (x:Pin f w g P Az) (rt:IsCoprime (p.r u.z) v.t) (hq:q=1\/q=2)
  (i:I) (hk:g.k i=1) {y:K} (hy:y∈u.V)
  (lo:¬(X-C (BinaryIRSProfile.domain i))^(rootMultiplicity (BinaryIRSProfile.domain i) (j.h u.z)+1)∣j.h y):
  v.t^6*(X-C (BinaryIRSProfile.domain i))∣AV2 (x.d u.z u.hz.mem).D (u.Dmm i y Kc Kl) (p.r y*v.t):=by
 let T:=C (Kc i+y^q*Kl i)
 have he:=u.pull y hy (u.Dmm i y Kc Kl) (u.denom y)
 have d:u.Dmm i y Kc Kl=p.r u.z*v.t*T+v.u u.z y:=rfl
 rw[d,u.down y T,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.Eqz,<-d,x.CRr p u.z u.hz.mem] at he
 refine OjQ _ _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) u.hz.rn (u.good y hy).rn v.tn
  he (SjA (p:=p) x y (u.good y hy).mem i hk) ?_ lo
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.IEB x hq rt
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 rw[show u.Dmm i y Kc Kl=u.ASr y+v.t*(p.r u.z*(T-w.P y)) by rw[d,ASr];ring]
 exact Oe2 _ _ _ _ _ _ _ _ _ ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  pm pe v.tn ((x.CRr p u.z u.hz.mem _ _).symm.trans (u.D0U x hy)) da db dc
theorem STa (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t)
  (i:I) (a b:I->K) {y z:K} (ne:y≠z):
  IsCoprime v.t (u.Dmm i y a b*p.r z-u.Dmm i z a b*p.r y):=by
 have e:u.Dmm i y a b*p.r z-u.Dmm i z a b*p.r y=
  (u.ASr y*p.r z-u.ASr z*p.r y)+v.t*(p.r u.z*
   ((C (a i+y^q*b i)-w.P y)*p.r z-(C (a i+z^q*b i)-w.P z)*p.r y)):=by
  simp only[Dmm,ASr];ring
 rw[e]
 exact (u.IvT hq rt ne).add_mul_left_right _
theorem STb (i:I) (a b:I->K) (y:K):
  u.Dmm i y a b=(C (u.z^q)+C (y^q))*(v.V+
   v.t*(p.r u.z*C (b i)+p.AIo*C (a i+u.z^q*b i)))+v.t*(p.r y*C (a i+u.z^q*b i)):=by
 simp only[Dmm,AAA.r,Reduced.u,vP.x,map_add,map_mul]
 linear_combination -(p.AE9*C (u.z^q)*C (b i)+C (u.z^q)*p.AIo*C (y^q)*C (b i)+C (u.z^q)^2*p.AIo*C (b i)+p.AIo*C (a i)*C (y^q))*v.t*CharTwo.two_eq_zero (R:=K[X])
end
end vP.AAA.Reduced.Equiv
end
end Wz
end
section
open ucb ucZ ucK ubw
open ucD
open ucD ube
structure Brj (D:Mt) (t h:K[X]) where
 A:K[X]
 B:K[X]
 m:K[X]
 n:K[X]
 H:K[X]
 L0:K[X]
 y:K[X]
 ea:D.gj 2=t^4*A
 eb:D.gj 1=t^2*B
 em:Wz.Mi D 1=t*m
 en:Wz.Mi D 2=t^3*n
 hc:IsCoprime t H
 ld:L0.derivative=0
 yd:y.derivative=0
 pa:t^2*h∣(t*H*A).derivative
 pb:t^2*h∣(t*H*B).derivative
 pc:t^2*h∣(t*H*D.gj 0).derivative
 pl:h∣Wz.Mi D 0+(D.gj 0).derivative*y
 pm:t*h∣H*(m+t*B.derivative*y)+L0*D.gj 0
 pn:t*h∣H*(n+t*A.derivative*y)+L0*B
 pz:t*h∣L0*A
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
open uhr
theorem OjP (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:udK.ueG S 84 f.a)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t) (i:I) (hk:g.k i=1) (ht:v.t.eval (BinaryIRSProfile.domain i)=0):
  Nonempty (Brj (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 let d:=x.d u.z u.hz.mem
 let h:=X-C (BinaryIRSProfile.domain i)
 have th:h∣v.t:=dvd_iff_isRoot.mpr ht
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.Dbs x hq rt
 obtain ⟨r,re,rr,_,rc,rp⟩:=IBb tp (x.AHN _ _)
 have xc:h∣d.D.gj 0:=by
  have q0:=uqS (D:=d.D) i
  rw[d.orders,hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,ht,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 have hr:h∣r:=by rw[re];exact EuclideanDomain.dvd_gcd th xc
 have xa:=hr.trans (rp _ (uw3 v.tn cH da dc))
 have xb:=hr.trans (rp _ (uw3 v.tn cH db dc))
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 obtain ⟨U,sub,sz,lo⟩:=u.On9 pa (BinaryIRSProfile.domain i)
 let a:Fin 7 ↪ ↥U:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.Dmm i (z l) Kc Kl
 let n:=fun l:Fin 7=>p.r (z l)
 have WU (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.STa hq rt i Kc Kl (y:=z l) (z:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r u.z
 let y:=C (Kc i+u.z^q*Kl i)
 let W:=v.V+v.t*(R*C (Kl i)+p.AIo*y)
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right (v.WU.add_mul_left_right _)
 have ok (k:Fin 7):=T47.Os7 d.D v.t R W p.AIo A B M E y h m n k ea eb pm pe v.tn
  (u.STc x rt hq i hk (sub (a k).property) (lo _ (a k).property))
  xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (C (u.z^q)+C ((z k)^q)) (by simp only[map_add,derivative_C,zero_add]) (u.STb i Kc Kl (z k))
  (by unfold n R AAA.r vP.x;linear_combination -C (u.z^q)*p.AIo*CharTwo.two_eq_zero (R:=K[X]))
 have BV8:=T47.solve m n _ _ WU ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*y:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact BV8 0
 have ld:(R*p.AIo.derivative+R.derivative*p.AIo).derivative=0:=by
  rw[<-add_comm (R.derivative*p.AIo),<-derivative_mul,ukK]
 exact ⟨⟨A,B,M,E,R*W,_,y,ea,eb,pm,pe,WC,ld,derivative_C,
  BV8 5,BV8 3,BV8 1,zero,one _ (BV8 2),one _ (BV8 4),one _ (BV8 6)⟩⟩
end vP.AAA.Reduced.Equiv
end
end Wz
end
section
open Wz ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:Ra D} {t:K[X]}
section
theorem GTJ {τ H a b:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative):τ∣(a*b).derivative:=by
 apply cp.dvd_of_dvd_mul_left
 rw[show H*(a*b).derivative=
   b*(H*a).derivative+a*(H*b).derivative by
  simp only[derivative_mul]
  linear_combination -(H.derivative*a*b)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)
theorem LHw {τ H a b c:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative):
  τ^2∣base a b c:=by
 exact dvd_add (pow_dvd_pow_of_dvd (GTJ cp pa pc) 2)
  (by rw[pow_two];exact mul_dvd_mul (GTJ cp pa pb) (GTJ cp pb pc))
theorem S2o {τ H a J:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J):τ^2∣a.derivative^2*J:=by
 have cy:IsCoprime (τ^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[show H^2*(a.derivative^2*J)=(H*a).derivative^2*J+H.derivative^2*a*(a*J) by
  rw[derivative_mul,add_pow_char _ _ 2]
  linear_combination -(H.derivative^2*a^2*J)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pa 2) _) (dvd_mul_of_dvd_right pj _)
theorem OpK {τ H a h M κ J:K[X]} (tn:τ≠0) (td:τ.derivative=0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (mn:h∣M) (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J) (dj:τ^2*h∣a*(a*J).derivative):
  τ^2*h∣op a κ (M*J):=by
 rw[udK.AXl.GYz,mul_left_comm a M]
 have k:L κ M=0:=by unfold L;rw[mh,CharTwo.add_self_eq_zero]
 have k2:L κ (τ^2)=0:=by unfold L;rw[ulk,td,uc9];simp
 have f:=S2o cp pa pj
 obtain ⟨U,eu⟩:=pj
 have u:h∣a*U.derivative:=by
  rw[eu,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm a] at dj
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp dj
 rw[eu,udK.u4F,k,zero_mul,add_zero,udK.u4F,
  uc9,k2,zero_mul,zero_mul,add_zero,add_zero,derivative_mul,uc9,
  zero_mul,zero_add,mul_add]
 apply dvd_add
 .apply dvd_add
  .convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (τ^2)) mn) (a*L κ U) using 1
   ring
  convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (τ^2)) u) M.derivative using 1
  ring
 convert mul_dvd_mul f mn using 1
 ring
theorem S2n {a b c τ M H h κ ABn:K[X]} (tn:τ≠0) (td:τ.derivative=0)
  (hm:h∣M) (ht:h∣τ) (mh:hasseDeriv 2 M=κ*M.derivative) (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative)
  (zm:τ^2∣a*ABn) (zd:ABn.derivative=0):
  τ^2*h∣op a κ (M*(b*ABn+c*base a b c)):=by
 have v:=LHw cp pa pb pc
 have e:(base a b c).derivative=0:=by
  simp only[base,map_add,uc9,derivative_mul (f:=(a*b).derivative),
   ukK,mul_zero,zero_mul,add_zero]
 refine OpK tn td mh hm cp pa ?_ ?_
 .rw[mul_add,mul_left_comm a b]
  exact dvd_add (dvd_mul_of_dvd_right zm _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
 rw[mul_add a,<-mul_assoc a b,<-mul_assoc a c,map_add,derivative_mul,zd,mul_zero,add_zero,
  derivative_mul (f:=a*c),e,mul_zero,add_zero,mul_add]
 apply dvd_add
 .rw[mul_left_comm a,mul_comm (a*b).derivative]
  exact mul_dvd_mul zm (ht.trans (GTJ cp pa pb))
 rw[mul_left_comm a,mul_comm (a*c).derivative]
 exact mul_dvd_mul (dvd_mul_of_dvd_right v _) (ht.trans (GTJ cp pa pc))
end
section
theorem JsJ (s:Ra D) (y:K[X]) (i j:Fin 3):
  (D.gj i*D.gj j).derivative*(s.R+delta s*y)=delta s*(D.gj i*(Mi D j+(D.gj j).derivative*y)+
   D.gj j*(Mi D i+(D.gj i).derivative*y)):=by
 rw[mul_add,oI s i j,derivative_mul];ring
theorem M6V (s:Ra D):
  base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
 unfold base mix
 rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
  oI s 2 0,oI s 2 1,oI s 1 0]
 ring
theorem S2p (s:Ra D) (y:K[X]):
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y)=
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)+
    y^2*base (D.gj 2) (D.gj 1) (D.gj 0):=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*(s.R+delta s*y)^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y):=by
  unfold base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   JsJ s y 2 0,JsJ s y 2 1,JsJ s y 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
 rw[<-e,add_pow_char _ _ 2,mul_add,mul_add,<-M6V s]
 ring
theorem S2q (s:Ra D) (y g v A B F l m n:K[X])
  (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (pa:D.gj 2=t^4*(g*A)) (pb:D.gj 1=t^2*(g*B)) (pc:D.gj 0=g*F)
  (pl:Mi D 0=l) (pm:Mi D 1=t*(g*m)) (pn:Mi D 2=t^3*(g*n)):
  let ABn:=mix A B F (v*l) m n
  ABn.derivative=0/\
  mix A B F (v*(l+(g*F).derivative*y)) (m+v*(g*B).derivative*y) (n+v*(g*A).derivative*y)
   =ABn+(t*y)^2*base A B F:=by
 dsimp only
 have d:=S2p s y
 have w:(mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)).derivative=0:=by
  have e:=congrArg derivative (M6V s)
  have db:(base (D.gj 2) (D.gj 1) (D.gj 0)).derivative=0:=by
   simp only[base,map_add,uc9,derivative_mul (f:=(D.gj 2*D.gj 1).derivative),
    ukK,mul_zero,zero_mul,add_zero]
  rw[derivative_mul,uc9,db,zero_mul,mul_zero,zero_add,
   derivative_mul,uc9,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (uiH s))
 have ea:t^3*(g*n)+(t^4*(g*A)).derivative*y=t^3*(g*(n+v*(g*A).derivative*y)):=by
  rw[derivative_mul,ufG,zero_mul,zero_add,tv];ring
 have eb:t*(g*m)+(t^2*(g*B)).derivative*y=t*(g*(m+v*(g*B).derivative*y)):=by
  rw[derivative_mul,uc9,zero_mul,zero_add,tv];ring
 rw[pa,pb,pc,pl,pm,pn,ea,eb,FGw,FGw,GUA,
  show t*(l+(g*F).derivative*y)=g*v*(l+(g*F).derivative*y) by rw[tv],
  u7n,show t*l=g*v*l by rw[tv],u7n] at d
 rw[pa,pb,pc,pl,pm,pn,FGw,show t*l=g*v*l by rw[tv],u7n] at w
 constructor
 .have dw:=w
  simp only[derivative_mul,uc9,show (t^6).derivative=0 by
   rw[show 6=3*2 from rfl,pow_mul,uc9],mul_zero,zero_mul,zero_add] at dw
  exact (mul_eq_zero.mp ((mul_eq_zero.mp dw).resolve_left (mul_ne_zero (pow_ne_zero 6 tn)
   (pow_ne_zero 2 gn)))).resolve_left (pow_ne_zero 2 gn)
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 tn) (pow_ne_zero 2 gn)) (pow_ne_zero 2 gn))
 linear_combination d
end
section
theorem IcY {v h U:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
  (u:v*h∣U) (ud:v*h∣U.derivative):v*h^2∣U:=by
 obtain ⟨BSM,e⟩:=u
 rw[e,mul_assoc,derivative_mul,vd,zero_mul,zero_add,derivative_mul,hd,one_mul] at ud
 have d:=(mul_dvd_mul_iff_left vn).mp ud
 obtain ⟨J,ej⟩:=(dvd_add_left (dvd_mul_right h BSM.derivative)).mp d
 exact ⟨J,by rw[e,ej];ring⟩
theorem Idk {F A t g v H h:K[X]} (gn:g≠0) (vn:v≠0)
  (tv:t=g*v) (cp:IsCoprime v (H*F))
  (hf:t^2*h∣(t*H*(g*F)).derivative) (ha:t^2*h∣(t*H*(g*A)).derivative)
  (hd:h.derivative=1):
  v.derivative=0/\v*h^2∣(H*A).derivative:=by
 have MG (P:K[X]) (k:t^2*h∣(t*H*(g*P)).derivative):v^2*h∣(v*(H*P)).derivative:=by
  rw[show t*H*(g*P)=g^2*(v*(H*P)) by rw[tv];ring,derivative_mul,uc9,
   zero_mul,zero_add,tv,mul_pow,mul_assoc] at k
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 gn)).mp k
 have fv:=(MG F hf)
 rw[pow_two,mul_assoc,derivative_mul] at fv
 have q:v∣v.derivative:=cp.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_right v _)).mp ((dvd_mul_right v _).trans fv))
 have vd:v.derivative=0:=by
  by_cases z:v.natDegree=0
  .exact derivative_of_natDegree_zero z
  by_contra n
  exact (Nat.not_le_of_lt (natDegree_derivative_lt z)) (natDegree_le_of_dvd q n)
 have f:=MG A ha
 rw[pow_two,mul_assoc,derivative_mul,vd,zero_mul,zero_add] at f
 refine ⟨vd,IcY vn vd hd ((mul_dvd_mul_iff_left vn).mp f) ?_⟩
 rw[ukK]
 exact dvd_zero _
theorem IcZ {v H L₀ h m F:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
  (cp:IsCoprime (v*h^2) H) (ld:L₀.derivative=0) (md:m.derivative=0)
  (fc:v*h^2∣(H*F).derivative)
  (pm:v*h∣H*m+L₀*F):v*h^2∣H*m+L₀*F:=by
 apply cp.dvd_of_dvd_mul_left
 rw[show H*(H*m+L₀*F)=H^2*m+L₀*(H*F) by ring]
 apply IcY vn vd hd
 .convert dvd_mul_of_dvd_right pm H using 1
  ring
 rw[map_add,derivative_mul,uc9,md,mul_zero,zero_mul,zero_add,zero_add,
  derivative_mul (f:=L₀),ld,zero_mul,zero_add]
 apply dvd_mul_of_dvd_right
 exact (mul_dvd_mul (dvd_refl v) (dvd_pow_self _ (by decide:2≠0))).trans fc
theorem LJV {t g v y A m:K[X]} (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (vd:v.derivative=0) (yd:y.derivative=0) (md:(t*(g*m)).derivative=0):
  (m+v*(g*A).derivative*y).derivative=0:=by
 have e:(t*g).derivative=0:=by
  rw[show t*g=g^2*v by rw[tv];ring,derivative_mul,uc9,vd,zero_mul,mul_zero,zero_add]
 rw[<-mul_assoc,derivative_mul,e,zero_mul,zero_add] at md
 have m0:=(mul_eq_zero.mp md).resolve_left (mul_ne_zero tn gn)
 simp only[map_add,m0,derivative_mul (f:=v*(g*A).derivative),derivative_mul (f:=v),vd,
  ukK,yd,mul_zero,zero_mul,add_zero]
theorem S2K {t g v F c:K[X]} (gn:g≠0) (tv:t=g*v) (gc:c=g*F)
  (ge:g=EuclideanDomain.gcd t c):IsCoprime v F:=by
 refine ⟨EuclideanDomain.gcdA t c,EuclideanDomain.gcdB t c,?_⟩
 apply mul_left_cancel₀ gn
 rw[mul_one]
 calc
  _=t*EuclideanDomain.gcdA t c+c*EuclideanDomain.gcdB t c:=by
   linear_combination -(EuclideanDomain.gcdA t c)*tv-(EuclideanDomain.gcdB t c)*gc
  _=g:=by rw[<-EuclideanDomain.gcd_eq_gcd_ab,<-ge]
end
section
theorem MrC {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
  (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
  t∣mix A B F (t*l) m n:=by
 obtain ⟨U,pu⟩:=pm
 obtain ⟨V,pv⟩:=pn
 obtain ⟨ABn,hz⟩:=pz
 have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have num:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have cy:IsCoprime t (H^2):=cp.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+ABn*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine ⟨t*((A*H*l+F*V)^2+(A*U+B*V+ABn*F)*(B*H*l+F*U))+
  L*(F^2*(A*U+B*V+ABn*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
theorem OgC (s:Ra D) (h g v A B F l m n H L₀ y:K[X])
  (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (hd:h.derivative=1) (hm:h∣LY) (hg:h∣g)
  (ea:D.gj 2=t^4*(g*A)) (eb:D.gj 1=t^2*(g*B)) (ec:D.gj 0=g*F)
  (el:Mi D 0=l) (em:Mi D 1=t*(g*m)) (en:Mi D 2=t^3*(g*n))
  (cp:IsCoprime t H) (cf:IsCoprime v F)
  (ld:L₀.derivative=0) (yd:y.derivative=0)
  (pa:t^2*h∣(t*H*(g*A)).derivative) (pb:t^2*h∣(t*H*(g*B)).derivative)
  (pc:t^2*h∣(t*H*(g*F)).derivative)
  (pl:h∣l+(g*F).derivative*y)
  (pm:v*h∣H*(m+v*(g*B).derivative*y)+L₀*F)
  (pn:v*h∣H*(n+v*(g*A).derivative*y)+L₀*B)
  (pz:v*h∣L₀*A):
  (∀f:Yx s,(v*h^2)^2*h∣op A f.κ (LY*(B*mix A B F (v*l) m n+F*base A B F)))/\
  (v*h^2)^3∣A*(mix A B F (v*l) m n)^2+B*mix A B F (v*l) m n*base A B F+F*(base A B F)^2:=by
 have vn:v≠0:=right_ne_zero_of_mul (tv ▸ tn:g*v≠0)
 have vt:v∣t:=by rw[tv];exact dvd_mul_left _ _
 have gt:g∣t:=by rw[tv];exact dvd_mul_right _ _
 have cv:=(cp.of_isCoprime_of_dvd_left vt)
 have ch:=(cp.of_isCoprime_of_dvd_left (hg.trans gt))
 have ct:IsCoprime (v*h^2) H:=cv.mul_left ch.pow_left
 have pv:=cv.mul_right cf
 obtain ⟨vd,ac⟩:=Idk gn vn tv pv pc pa hd
 have bc:=(Idk gn vn tv pv pc pb hd).2
 have cc:=(Idk gn vn tv pv pc pc hd).2
 have md:(m+v*(g*B).derivative*y).derivative=0:=by
  apply LJV tn gn tv vd yd
  rw[<-em];exact uif _
 have nd:(n+v*(g*A).derivative*y).derivative=0:=by
  apply LJV tn gn tv vd yd
  have d:(t^2*(t*(g*n))).derivative=0:=by
   rw[<-mul_assoc,<-pow_succ,<-en]
   exact uif _
  rw[derivative_mul,uc9,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 tn)
 have mc:=IcZ vn vd hd ct ld md cc pm
 have nc:=IcZ vn vd hd ct ld nd bc pn
 have zc:=IcZ (m:=0) vn vd hd ct ld derivative_zero ac
   (by rw[mul_zero,zero_add];exact pz)
 rw[mul_zero,zero_add] at zc
 have lc:h^2∣l+(g*F).derivative*y:=by
  have d:(l+(g*F).derivative*y).derivative=0:=by
   rw[<-el,map_add,derivative_mul,ukK,yd,mul_zero,zero_mul,zero_add,add_zero]
   exact uif _
  have e:=IcY one_ne_zero derivative_one hd (by rw[one_mul];exact pl:1*h∣l+(g*F).derivative*y)
   (by rw[d];exact dvd_zero _)
  rwa [one_mul] at e
 have K2:v*h^2≠0:=mul_ne_zero vn (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero gn hg))
 have td:(v*h^2).derivative=0:=by rw[derivative_mul,vd,uc9,zero_mul,mul_zero,zero_add]
 obtain ⟨zd,zm⟩:=S2q s y g v A B F l m n tn gn tv ea eb ec el em en
 have db:=LHw ct ac bc cc
 obtain ⟨o,eo⟩:=lc
 have dc:=Jo7 o ct mc nc zc
 rw[eo,<-mul_assoc v] at zm
 rw[zm,mul_add] at dc
 have dm:(v*h^2)^2∣A*mix A B F (v*l) m n:=
  (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)).mp dc
 refine ⟨fun f=>S2n K2 td hm (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) v)
  f.mh ct ac bc cc dm zd,?_⟩
 have dw:=MrC o ct mc nc zc
 rw[zm] at dw
 let M:=mix A B F (v*l) m n
 let Q:=base A B F
 have d:v*h^2∣M:=(dvd_add_left (dvd_mul_of_dvd_right
  ((dvd_pow_self _ (by decide:2≠0)).trans db) _)).mp dw
 rw[pow_succ _ 2,pow_two M,<-mul_assoc A]
 exact dvd_add (dvd_add (mul_dvd_mul dm d)
  (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right d _)))
   (by rw[pow_two Q];exact dvd_mul_of_dvd_right (mul_dvd_mul db
    ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
