import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
lemma LinearJet.Pencil.site_dvd {D:ubN}(_s:ubh D)(A:Finset I)(a:A⊆ugY D):loc A∣loc (ugY D):=by
 rw[<-pow_one (loc A)];apply umV;intro i hi;rw[pow_one];exact loc_factor i _ (a hi)
namespace LinearJet.Pencil.Reduced.Equiv
open Twin
variable (u:v.Equiv w)
variable {U V:K[X]}
lemma uCch {e:ubN} {σ₀:ubh e}(a:Agree w u.z σ₀)
  {y:K}(c:y∈u.V) {σ:ubh D}(b:Agree w y σ):
  (delta σ*p.r y*v.t)^4*ph σ₀ =
   (p.r u.z*v.t*delta σ₀)^4*(j.h u.z*p.form y σ.R (delta σ)):=by
 have d:=u.move_ph a c b;rw[form_ph p (u.good y c).mem b] at d;rw[form_ph p u.hz.mem a];apply mul_left_cancel₀ (j.hn y (u.good y c).mem);linear_combination -(j.h u.z)*d
lemma uCck {k:ubN} {σ₀:ubh k}(a:Agree w u.z σ₀)
  {y:K}(x:y∈u.V) {σ:ubh D}(b:Agree w y σ)(d:Twin σ₀)(h:f.H=loc (ugY k))(cop:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))(m:j.h u.z=U*V)(ur:U∣p.r u.z^98000):
  p.r u.z^12*U^7∣d.E*d.C0^2:=by
 let κ:=d.κ;have mh:=d.mh;have e:=congrArg (fun Q:K[X]=>op (k.gj 2) κ (Ndom*Q)) (u.uCch a x b)
 rw[mul_left_comm Ndom,mul_left_comm Ndom ((p.r u.z*v.t*delta σ₀)^4),
  ukk _ _ _ _ (ufG _) (uku _),
  ukk _ _ _ _ (ufG _) (uku _),ph_op σ₀ _ mh] at e
 have ea:k.gj 2=V*j.A*U:=by rw[<-a.a,j.ea _ u.hz.mem,m];ring
 let J:=Ndom*(V*p.form y σ.R (delta σ))
 have p0:op (k.gj 2) κ (Ndom*(j.h u.z*p.form y σ.R (delta σ)))=
   U^3*op (V*j.A) κ J:=by
  rw[ea,m,show Ndom*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
   udK.Square.uAVz]
 rw[p0] at e;have c:IsCoprime U (delta σ*p.r y*v.t):=cop.pow_left.of_isCoprime_of_dvd_left ur
 have q:p.r u.z^4*U^3*(delta σ₀)^2∣OpSite σ₀ κ*(delta σ*p.r y*v.t)^4:=by
  refine ⟨v.t^4*op (V*j.A) κ J,?_⟩;apply mul_left_cancel₀ (pow_ne_zero 2 (uiH σ₀));linear_combination e
 have rd:p.r u.z^8*U^4∣(delta σ₀*loc (ueL σ₀)^2*loc (off σ₀)^4*d.C0)^2:=by
  rw[<-d.ck,add_pow_char _ _ 2,mul_pow,d.p2,d.q2,d.r2,<-a.a,<-a.b,<-a.c];refine dvd_trans ?_ (p.deal_z u.z u.hz.mem);rw[mul_pow,<-pow_mul,m,mul_pow];refine ⟨V^4,?_⟩;ring
 have l:=u.hz.cop;rw[h] at l
 have g:IsCoprime (p.r u.z) (loc (ueL σ₀)):=
  l.of_isCoprime_of_dvd_right (site_dvd σ₀ _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have o:IsCoprime (p.r u.z) (loc (off σ₀)):=
  l.of_isCoprime_of_dvd_right (site_dvd σ₀ _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have co:IsCoprime (p.r u.z) (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  g.pow_right.mul_right o.pow_right
 have s:IsCoprime U (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  co.pow_left.of_isCoprime_of_dvd_left ur
 apply (co.pow_left.mul_left s.pow_left).dvd_of_dvd_mul_left
 apply (show IsCoprime (p.r u.z^12*U^7) ((delta σ*p.r y*v.t)^4)
  from cop.pow.mul_left c.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (uiH σ₀))).mp;have n:=mul_dvd_mul q rd;rw[show OpSite σ₀ κ=loc (ueL σ₀)^4*d.E from d.oe] at n
 convert n using 1<;>ring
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
lemma uAWi {t h H M:K[X]}(g:t≠0)(a:h∣t)(c:IsCoprime t H)(F:K[X])(b:t∣H*M+h*F):∀v:K[X],t=h*v -> ∃m:K[X],M=h*m/\v∣H*m+F:=by
 intro v hv;have f:=ne_zero_of_dvd_ne_zero g a
 have d:=(c.of_isCoprime_of_dvd_left a).dvd_of_dvd_mul_left
  ((dvd_add_left (dvd_mul_right h F)).mp (a.trans b))
 obtain ⟨m,e⟩:=d;refine ⟨m,e,(mul_dvd_mul_iff_left f).mp ?_⟩;rw[<-hv,mul_add,mul_left_comm h H m,<-e];exact b
lemma u7n (A B F l h v m n:K[X]) :
  mix A B F (h*v*l) (h*m) (h*n)=h^2*mix A B F (v*l) m n:=by unfold mix;ring
lemma uCWc (t h A B F l m n N κ H L₀:K[X])(f:t≠0)(o:h∣t)(g:IsCoprime t H)(q:t^2∣(t*H*(h*A)).derivative)(pb:t^2∣(t*H*(h*B)).derivative)(pc:t^2∣(t*H*(h*F)).derivative)(r:t∣H*m+L₀*(h*F))(s:t∣H*n+L₀*(h*B))(j:t∣L₀*(h*A)) :
  let a:=t^4*(h*A);let b:=t^2*(h*B);let c:=h*F
  t^18*h^5∣op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)):=by
 dsimp only;rw[mix_pow,base_pow];let J:=N*h^2*(B*mix A B F (t*l) m n+h^2*F*base A B F)
 have e:N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F)) =
   (t^2)^4*(h*J):=by unfold J;ring
 rw[e,LinearJet.Pencil.Reduced.Equiv.op_power,ukk _ _ _
  _ (ufG _) (uku _),mul_comm h A,udK.Square.uAVz]
 have k:=ne_zero_of_dvd_ne_zero f o;obtain ⟨v,hv⟩:=o;have x:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have w:=ne_zero_of_dvd_ne_zero f x;have i:=g.of_isCoprime_of_dvd_left x
 have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative) :
   v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,uc9,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ k)).mp p
 have db:=uA2b w i (cut A q) (cut B pb) (cut F pc);rw[mul_left_comm L₀ h] at r s j;obtain ⟨m₀,hm,pm₀⟩:=uAWi (h:=h) f ⟨v,hv⟩ g (L₀*F) r v hv;obtain ⟨n₀,hn₀,pn₀⟩:=uAWi (h:=h) f ⟨v,hv⟩ g (L₀*B) s v hv;rw[hv] at j
 have y:=uAhc (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l i
  pm₀ pn₀ ((mul_dvd_mul_iff_left k).mp j)
 let d:=N*(B*mix A B F (v*l) m₀ n₀+F*base A B F);have z:J=h^4*d:=by unfold J d;rw[hm,hn₀,hv,u7n];ring
 have dv:v^2∣A*d:=by
  unfold d;rw[mul_left_comm A,mul_add,mul_left_comm A B]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right y _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)) _
 obtain ⟨W,hw⟩:=uCQ7 κ w i (cut A q) dv;exact ⟨W,by rw[z,ukk _ _ _ _ (ufG _) (uku _),hw,hv];ring⟩
open ucD.uc3
open ugW ucD ufC
lemma uATe (f:uh7 D t)(j:ChartNative47 D) :
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\ucL D t <= r.natDegree/\r∣D.gj 0 /\
   ∀x:K[X],t∣(x*D.gj 0).derivative -> r∣x:=by
 let r:=EuclideanDomain.gcd t (D.gj 0);have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _;have d:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _;obtain ⟨m2,m1,a,b,ea,eb,_⟩:=f.charges
 have g:IsCoprime r (D.gj 0).derivative:=by
  apply (zcop _ _).mpr;intro x
  by_cases h:zmap x r=0
  .right
   have c {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have ht:=c rt
   refine uAHS j x ?_ ?_ (c d) ?_ ?_ (c (rt.trans m1))
    (c (rt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
   .rw[ea,map_mul,map_pow,ht];simp
   .rw[eb,map_mul,map_pow,ht];simp
   .rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,ht];simp
   .rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,ht];simp
  exact .inl h
 refine ⟨r,rfl,rt,?_,d,?_⟩
 .let A:=Finset.univ.filter fun i=> D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have l:ucL D t=(loc A).natDegree:=(loc_deg A).symm;rw[l];apply natDegree_le_of_dvd _ (ne_zero_of_dvd_ne_zero f.tn rt);rw[<-pow_one (loc A)];apply umV;intro i hi;obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi;rw[pow_one];apply EuclideanDomain.dvd_gcd
  .exact dvd_iff_isRoot.mpr hx
  have h:=uqS (D:=D) i;rw[hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
  have e:=(dvd_iff_isRoot.mp h)
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 .intro x dx
  rw[derivative_mul] at dx;apply g.dvd_of_dvd_mul_right;exact (dvd_add_right (dvd_mul_of_dvd_right d x.derivative)).mp (rt.trans dx)
lemma uBdk (f:Twin s)(k:f.C0.derivative=0)(a:uh7 D t)(d:Jet50 D t)(j:ChartNative47 D) :
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\ucL D t <= r.natDegree /\
   t^18*r^5∣f.E*f.C0^2:=by
 obtain ⟨r,re,rt,rd,rc,rp⟩:=uATe a j;refine ⟨r,re,rt,rd,?_⟩;have c:=clear_high a
 have e:IsCoprime t (loc (ueL s)):=c.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have g:IsCoprime t (loc (off s)):=c.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have b:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=e.pow_right.mul_right g.pow_right;have h:=b.of_isCoprime_of_dvd_left rt;apply (b.pow_left.mul_left h.pow_left).dvd_of_dvd_mul_left;rw[<-site_low f k];obtain ⟨A,B,m,n,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=d;obtain ⟨X₁,h1⟩:=rp _ (uw3 a.tn cH pa pc);obtain ⟨X₂,h2⟩:=rp _ (uw3 a.tn cH pb pc);obtain ⟨X₃,h3⟩:=rc;rw[ha,hb,h1,h2,h3,em,en];rw[h1] at pa pz;rw[h2] at pb pn;rw[h3] at pc pm;exact uCWc _ _ _ _ _ _ _ _ _ _ _ _ a.tn rt cH pa pb pc pm pn pz
end
end uhr
end
section
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
section
def lossTail (D:ubN)(t R V S A B m e y0:K[X]):Fin 7-> K[X] :=
 let H:=R*V;let L:=R*S.derivative+R.derivative*S;let c:=D.gj 0
 ![t^2*H*(Mi D 0+c.derivative*y0),(t*H*c).derivative,t*(H*(m+t*B.derivative*y0)+L*c),
  (t*H*B).derivative,t*(H*(e+t*A.derivative*y0)+L*B),(t*H*A).derivative,t*(L*A)]
lemma lossRow (D:ubN)(t R V S A B m e y0:K[X])(a b:Fin 7-> K[X])(i:Fin 7) :
  let H:=R*V;let u:=a i;let n:=b i
  (projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0) =
   (projVandermonde a b i ⬝ᵥ tail50 t R V S A B (D.gj 0) m e)+
   t^2*H*n^2*(Mi D 0*n^4+y0*ph50 A.derivative B.derivative (D.gj 0).derivative u n):=by
 norm_num[lossTail,tail50,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,ph50]
 <;> ring
def plain (D:ubN)(t A B m e u n:K[X]) :=
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(ph50 A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*ph50 A B (D.gj 0) u n
lemma plain_lift (D:ubN)(t A B m e u n:K[X])(a:D.gj 2=t^4*A)(b:D.gj 1=t^2*B)(d:Mi D 1=t*m)(c:Mi D 2=t^3*e) :
  liftC D u (n*t)=t^4*plain D t A B m e u n:=by
 simp only[plain,liftC,liftF,liftH,a,b,d,c,derivative_mul,ufG,uc9];unfold ph50;ring
lemma lossDiv (D:ubN)(t R V S A B m e y0 h:K[X])(a b:Fin 7-> K[X])(i:Fin 7)(o:D.gj 2=t^4*A)(p:D.gj 1=t^2*B)(r:Mi D 1=t*m)(q:Mi D 2=t^3*e)(v:t≠0)(g:t^6*h∣liftC D (a i) (b i*t))(w:h∣A)(x:h∣B)(y:h∣D.gj 0)(j:t*h∣(t*A).derivative)(db:t*h∣(t*B).derivative)(k:t*h∣(t*D.gj 0).derivative)(c:K[X])(s:c.derivative=0)(ue:a i=c*V+t*(b i*y0))(l:b i=R+c*S) :
  t^2*h∣(projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S;let u:=a i;let n:=b i;let W:=n*y0;have H:=elim50 t R V S W c u n s ue l
 have d:h∣ph50 A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left w _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left x _) _))
   (dvd_mul_of_dvd_left y _)
 have f:t*h∣t.derivative*ph50 A B (D.gj 0) u n+
   t*ph50 A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left j (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left k (n^4)) using 1
  simp only[derivative_mul,ph50];ring
 rw[plain_lift D _ _ _ _ _ _ _ o p r q,
  show t^6*h=t^4*(t^2*h) by ring] at g
 obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 v)).mp g;obtain ⟨K₁,h₁⟩:=d;obtain ⟨K₂,h₂⟩:=f;rw[lossRow,row50];refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂,?_⟩;dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(ph50 A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0)+V*(b i*y0).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂+
  t^2*R*V*(b i)^2*y0*ph50 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
section
lemma uCV2 (D:ubN)(t R V S A B m e y0 h:K[X])(a b:Fin 7-> K[X])(i:Fin 7)(s:D.gj 2=t^4*A)(v:D.gj 1=t^2*B)(x:Mi D 1=t*m)(w:Mi D 2=t^3*e)(z:t≠0)(g:t^6*h∣liftC D (a i) (b i*t))(xa:h∣A)(xb:h∣B)(xc:h∣D.gj 0)(p:t*h∣(t*A).derivative)(db:t*h∣(t*B).derivative)(q:t*h∣(t*D.gj 0).derivative)(l:t∣t.derivative*D.gj 0)(j:t∣t.derivative*A)(k:t∣t.derivative*B)(Q c:K[X])(y:c.derivative=0)(ue:a i=c*V+t*(b i*y0+h*Q))(r:b i=R+c*S) :
  t^2*h∣(projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S;let u:=a i;let n:=b i;let W:=n*y0+h*Q;have H:=elim50 t R V S W c u n y ue r
 have d:h∣ph50 A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
   (dvd_mul_of_dvd_left xc _)
 have o:t∣t.derivative*ph50 A B (D.gj 0) u n:=by
  simp only[ph50,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left k _) _))
   (dvd_mul_of_dvd_left l _)
 have f:t*h∣t.derivative*ph50 A B (D.gj 0) u n+
   t*ph50 A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left p (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left q (n^4)) using 1
  simp only[derivative_mul,ph50];ring
 rw[plain_lift D _ _ _ _ _ _ _ s v x w,
  show t^6*h=t^4*(t^2*h) by ring] at g
 obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 z)).mp g;obtain ⟨K₁,h₁⟩:=d;obtain ⟨K₂,h₂⟩:=f;obtain ⟨K₃,h₃⟩:=o;rw[lossRow,row50];refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂-R*n*V*Q*K₃,?_⟩;dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(ph50 A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0+h*Q)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0+h*Q)+V*(b i*y0+h*Q).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂-t*R*(b i)*V*h*Q*h₃+
  t^2*R*V*(b i)^2*y0*ph50 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
section
def localRecv (u:v.Equiv w)(i:I)(y:K)(a b:I-> K):=p.r u.z*v.t*C (a i+y^q*b i)+v.u u.z y
lemma nodeMany (c:udK.ueG S 84 f.a)(α:K) :
  ∃T:Finset K,T⊆u.V/\7<= T.card /\
   ∀y∈T,¬(X-C α)^(rootMultiplicity α (j.h u.z)+1) ∣j.h y:=by
 let V:=u.V.filter (fun y=>(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y)
 have b:V⊆S:=fun y hy=>(u.good _ (Finset.mem_filter.mp hy).1).mem
 have e:V.card<=84:=by
  by_contra! h
  let m:=rootMultiplicity α (j.h u.z)+1
  have dt:(X-C α)^m*j.A∣f.a u.z:=by
   rw[c.interpolate b h _ u.hz.mem];apply Finset.dvd_sum;intro y hy;rw[j.ea _ (b hy)];exact dvd_mul_of_dvd_right (mul_dvd_mul (Finset.mem_filter.mp hy).2 (dvd_refl _)) _
  rw[j.ea _ u.hz.mem] at dt
  have d:=(le_rootMultiplicity_iff (j.hn u.z u.hz.mem)).mpr
   ((mul_dvd_mul_iff_right j.an).mp dt)
  exact Nat.not_succ_le_self _ d
 refine ⟨u.V\V,Finset.sdiff_subset,?_,?_⟩
 .have:=u.size
  have:=Finset.card_le_card_sdiff_add_card (s:=u.V) (t:=V);omega
 .intro y hy z
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,z⟩)
lemma nodeSplit (b c h r l t a:K[X])(α:K)(p:h≠0)(o:r≠0)(m:l≠0)(d:t≠0)(j:h^2*((r*t*(l*t))^6*c)=h*r*(a*l)*l^4*t^6*b)(i:X-C α∣c)(g:t^6∣b)(n:¬(X-C α)^(rootMultiplicity α h+1)∣a) :
  t^6*(X-C α)∣b:=by
 let k:=X-C α
 have e:a*b=t^6*(h*r^5*l*c):=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero p o) (mul_ne_zero (pow_ne_zero 5 m) (pow_ne_zero 6 d)));linear_combination -j
 obtain ⟨Q,hq⟩:=g;rw[hq,mul_left_comm a] at e
 have f:(X-C α)^(rootMultiplicity α h+1)∣a*Q:=by
  rw[mul_left_cancel₀ (pow_ne_zero 6 d) e,pow_succ];exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd h α) _) _) i
 rw[hq];apply mul_dvd_mul (dvd_refl _)
 by_contra ng
 exact n (((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ng).pow_left.dvd_of_dvd_mul_right f)
lemma nodeChange (D:ubN)(t A B m e u n r:K[X])(k:D.gj 2=t^4*A)(l:D.gj 1=t^2*B)(p:Mi D 1=t*m)(o:Mi D 2=t^3*e)(q:t≠0)(g:liftC D u (n*t)=0)(h:t∣t.derivative*A)(db:t∣t.derivative*B)(i:t∣t.derivative*D.gj 0) :
  t^6∣liftC D (u+t*r) (n*t):=by
 rw[T47.plain_lift D _ _ _ _ _ _ _ k l p o] at g ⊢;have j:=(mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 q);rw[show t^6=t^4*t^2 by ring]
 apply mul_dvd_mul (dvd_refl _);let f:=T47.ph50 A B (D.gj 0) u n;let c:=T47.ph50 A.derivative B.derivative (D.gj 0).derivative u n
 have d:t∣t.derivative*f:=by
  simp only[f,T47.ph50,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left i _)
 obtain ⟨K₀,h₀⟩:=d;let b:=t.derivative*n*u+t*(n.derivative*u+n*u.derivative);let a:=n.derivative*r+n*r.derivative
 refine ⟨t*n^4*m*r^2+t^3*n^2*e*r^4+
  n*r*c+t*n*(u+t*r)*(A.derivative*t^2*r^4+B.derivative*r^2*n^2)+
  a*f+(b+t^2*a)*(A*t^2*r^4+B*r^2*n^2),?_⟩
 simp only[T47.plain,derivative_add,derivative_mul (f:=t),add_pow_char _ _ 2,
  show (u+t*r)^4=u^4+(t*r)^4 by rw[show 4=2*2 from rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul],
  f,T47.ph50,c,b,a] at *
 linear_combination j+t*t.derivative*n*r*
  ((A*u^4+B*u^2*n^2+D.gj 0*n^4)+t^2*(A*t^2*r^4+B*r^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
end
section
lemma uDGp (x:Pin f w g P Az)(y:K)(a:y∈S)(i:I)(b:g.k i=1) :
  X-C (BinaryIRSProfile.domain i)∣p.con w y (C (u₀ i+y^q*u₁ i)) 1:=by
 let d:=x.d y a;rw[x.cform p y a,cOne,derivative_C,zero_mul,add_zero,<-d.received i];have h:=ujA.u7s (D:=d.D) i 0 (Or.inl rfl);rw[d.orders,b,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at h;exact (dvd_pow_self _ (by decide:2*1-0≠0)).trans h
lemma uCbd (x:Pin f w g P Az)(o:IsCoprime (p.r u.z) v.t)(m:q=1\/q=2)(i:I)(l:g.k i=1) {y:K}(e:y∈u.V)(n:¬(X-C (BinaryIRSProfile.domain i))^(rootMultiplicity (BinaryIRSProfile.domain i) (j.h u.z)+1) ∣j.h y) :
  v.t^6*(X-C (BinaryIRSProfile.domain i))∣liftC (x.d u.z u.hz.mem).D (u.localRecv i y u₀ u₁) (p.r y*v.t):=by
 let T:=C (u₀ i+y^q*u₁ i);have he:=u.pull y e (u.localRecv i y u₀ u₁) (u.denom y);have d:u.localRecv i y u₀ u₁=p.r u.z*v.t*T+v.u u.z y:=rfl
 rw[d,u.down y T,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.con_mul,<-d,x.cform p u.z u.hz.mem] at he
 refine nodeSplit _ _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) u.hz.rn (u.good y e).rn v.tn
  he (uDGp (p:=p) x y (u.good y e).mem i l) ?_ n
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.uAXl x m o;rw[x.m2 _ u.hz.mem] at pe;rw[x.m1 _ u.hz.mem] at pm;rw[x.c _ u.hz.mem] at dc;rw[show u.localRecv i y u₀ u₁=u.numer y+v.t*(p.r u.z*(T-w.P y)) by rw[d,numer];ring]
 exact nodeChange _ _ _ _ _ _ _ _ _ ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  pm pe v.tn ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x e)) da db dc
lemma uCbb (c:q=1\/q=2)(f:IsCoprime (p.r u.z) v.t)(i:I)(a b:I-> K) {y z:K}(d:y≠z) :
  IsCoprime v.t (u.localRecv i y a b*p.r z-u.localRecv i z a b*p.r y):=by
 have e:u.localRecv i y a b*p.r z-u.localRecv i z a b*p.r y=
  (u.numer y*p.r z-u.numer z*p.r y)+v.t*(p.r u.z*
   ((C (a i+y^q*b i)-w.P y)*p.r z-(C (a i+z^q*b i)-w.P z)*p.r y)):=by
  simp only[localRecv,numer];ring
 rw[e];exact (u.ncomp c f d).add_mul_left_right _
lemma uCbc (i:I)(a b:I-> K)(y:K) :
  u.localRecv i y a b=(C (u.z^q)+C (y^q))*(v.V+
   v.t*(p.r u.z*C (b i)+p.r₁*C (a i+u.z^q*b i)))+v.t*(p.r y*C (a i+u.z^q*b i)):=by
 simp only[localRecv,Pencil.r,Reduced.u,LinearJet.x,map_add,map_mul];linear_combination -(p.r₀*C (u.z^q)*C (b i)+C (u.z^q)*p.r₁*C (y^q)*C (b i)+C (u.z^q)^2*p.r₁*C (b i)+p.r₁*C (a i)*C (y^q))*v.t*CharTwo.two_eq_zero (R:=K[X])
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
open ucb ucZ ucK ubw
open ucD
open ucD ube
structure Node50 (D:ubN)(t h:K[X]) where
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
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open uhr
lemma nodeInput (x:Pin f w g P Az)(j:q=1\/q=2)(c:IsCoprime (p.r u.z) v.t)(pa:udK.ueG S 84 f.a)(tp:uh7 (x.d u.z u.hz.mem).D v.t)(i:I)(hk:g.k i=1)(ht:v.t.eval (BinaryIRSProfile.domain i)=0) :
  Nonempty (Node50 (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 let d:=x.d u.z u.hz.mem;let h:=X-C (BinaryIRSProfile.domain i);have th:h∣v.t:=dvd_iff_isRoot.mpr ht;obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.jet50 x j c;obtain ⟨r,re,rr,_,rc,rp⟩:=uATe tp (x.chart _ _)
 have o:h∣d.D.gj 0:=by
  have q0:=uqS (D:=d.D) i;rw[d.orders,hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,ht,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 have hr:h∣r:=by rw[re];exact EuclideanDomain.dvd_gcd th o
 have xa:=hr.trans (rp _ (uw3 v.tn cH da dc));have xb:=hr.trans (rp _ (uw3 v.tn cH db dc))
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 obtain ⟨U,sub,sz,lo⟩:=u.nodeMany pa (BinaryIRSProfile.domain i);let a:Fin 7 ↪ ↥U:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding;let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.localRecv i (z l) u₀ u₁
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.uCbb j c i u₀ u₁ (y:=z l) (z:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r u.z;let y:=C (u₀ i+u.z^q*u₁ i);let W:=v.V+v.t*(R*C (u₁ i)+p.r₁*y);have s:IsCoprime v.t (R*W):=c.symm.mul_right (v.cop.add_mul_left_right _)
 have ok (k:Fin 7):=T47.lossDiv d.D v.t R W p.r₁ A B M E y h m n k ea eb pm pe v.tn
  (u.uCbd x c j i hk (sub (a k).property) (lo _ (a k).property))
  xa xb o (tr _ xa da) (tr _ xb db) (tr _ o dc)
  (C (u.z^q)+C ((z k)^q)) (by simp only[map_add,derivative_C,zero_add]) (u.uCbc i u₀ u₁ (z k))
  (by unfold n R Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have b:=T47.solve m n _ _ cop ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q :=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*y:=by
  apply (s.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left;apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp;rw[<-mul_assoc];exact b 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[<-add_comm (R.derivative*p.r₁),<-derivative_mul,ukK]
 exact ⟨⟨A,B,M,E,R*W,_,y,ea,eb,pm,pe,s,ld,derivative_C,
  b 5,b 3,b 1,zero,one _ (b 2),one _ (b 4),one _ (b 6)⟩⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
section
lemma tnode_diff {τ H a b:K[X]}(c:IsCoprime τ H)(d:τ∣(H*a).derivative)(e:τ∣(H*b).derivative):τ∣(a*b).derivative:=by
 apply c.dvd_of_dvd_mul_left
 rw[show H*(a*b).derivative =
   b*(H*a).derivative+a*(H*b).derivative by
  simp only[derivative_mul];linear_combination -(H.derivative*a*b)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right e _)
lemma tnode_base {τ H a b c:K[X]}(d:IsCoprime τ H)(e:τ∣(H*a).derivative)(f:τ∣(H*b).derivative)(g:τ∣(H*c).derivative) :
  τ^2∣base a b c:=by
 exact dvd_add (pow_dvd_pow_of_dvd (tnode_diff d e g) 2)
  (by rw[pow_two];exact mul_dvd_mul (tnode_diff d e f) (tnode_diff d f g))
lemma uDjB {τ H a J:K[X]}(b:IsCoprime τ H)(d:τ∣(H*a).derivative)(e:τ^2∣a*J):τ^2∣a.derivative^2*J:=by
 have c:IsCoprime (τ^2) (H^2):=b.pow_left.pow_right;apply c.dvd_of_dvd_mul_left
 rw[show H^2*(a.derivative^2*J)=(H*a).derivative^2*J+H.derivative^2*a*(a*J) by
  rw[derivative_mul,add_pow_char _ _ 2];linear_combination -(H.derivative^2*a^2*J)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 2) _) (dvd_mul_of_dvd_right e _)
lemma tnode_op {τ H a h M κ J:K[X]}(m:τ≠0)(l:τ.derivative=0)(i:hasseDeriv 2 M=κ*M.derivative)(c:h∣M)(e:IsCoprime τ H)(j:τ∣(H*a).derivative)(d:τ^2∣a*J)(b:τ^2*h∣a*(a*J).derivative) :
  τ^2*h∣op a κ (M*J):=by
 rw[udK.Square.op_L47,mul_left_comm a M];have k:L κ M=0:=by unfold L;rw[i,CharTwo.add_self_eq_zero]
 have g:L κ (τ^2)=0:=by unfold L;rw[ulk,l,uc9];simp
 have f:=uDjB e j d;obtain ⟨U,eu⟩:=d
 have u:h∣a*U.derivative:=by
  rw[eu,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm a] at b;exact (mul_dvd_mul_iff_left (pow_ne_zero 2 m)).mp b
 rw[eu,udK.u4F,k,zero_mul,add_zero,udK.u4F,
  uc9,g,zero_mul,zero_mul,add_zero,add_zero,derivative_mul,uc9,
  zero_mul,zero_add,mul_add]
 apply dvd_add
 .apply dvd_add
  .convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (τ^2)) c) (a*L κ U) using 1
   ring
  convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (τ^2)) u) M.derivative using 1
  ring
 convert mul_dvd_mul f c using 1
 ring
lemma uDjA {a b c τ M H h κ Z₀:K[X]}(o:τ≠0)(n:τ.derivative=0)(l:h∣M)(i:h∣τ)(m:hasseDeriv 2 M=κ*M.derivative)(d:IsCoprime τ H)(g:τ∣(H*a).derivative)(j:τ∣(H*b).derivative)(k:τ∣(H*c).derivative)(zm:τ^2∣a*Z₀)(zd:Z₀.derivative=0) :
  τ^2*h∣op a κ (M*(b*Z₀+c*base a b c)):=by
 have v:=tnode_base d g j k
 have e:(base a b c).derivative=0:=by
  simp only[base,map_add,uc9,derivative_mul (f:=(a*b).derivative),
   ukK,mul_zero,zero_mul,add_zero]
 refine tnode_op o n m l d g ?_ ?_
 .rw[mul_add,mul_left_comm a b]
  exact dvd_add (dvd_mul_of_dvd_right zm _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
 rw[mul_add a,<-mul_assoc a b,<-mul_assoc a c,map_add,derivative_mul,zd,mul_zero,add_zero,
  derivative_mul (f:=a*c),e,mul_zero,add_zero,mul_add]
 apply dvd_add
 .rw[mul_left_comm a,mul_comm (a*b).derivative]
  exact mul_dvd_mul zm (i.trans (tnode_diff d g j))
 rw[mul_left_comm a,mul_comm (a*c).derivative];exact mul_dvd_mul (dvd_mul_of_dvd_right v _) (i.trans (tnode_diff d g k))
end
section
lemma uAmv (s:ubh D)(y:K[X])(i j:Fin 3) :
  (D.gj i*D.gj j).derivative*(s.R+delta s*y)=delta s*(D.gj i*(Mi D j+(D.gj j).derivative*y)+
   D.gj j*(Mi D i+(D.gj i).derivative*y)):=by
 rw[mul_add,jet s i j,derivative_mul];ring
lemma uBPN (s:ubh D):
  base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
 unfold base mix
 rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
  jet s 2 0,jet s 2 1,jet s 1 0]
 ring
lemma uDjC (s:ubh D)(y:K[X]) :
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y)=
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)+
    y^2*base (D.gj 2) (D.gj 1) (D.gj 0):=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*(s.R+delta s*y)^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y):=by
  unfold base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   uAmv s y 2 0,uAmv s y 2 1,uAmv s y 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s));rw[<-e,add_pow_char _ _ 2,mul_add,mul_add,<-uBPN s];ring
lemma uDjD (s:ubh D)(y g v A B F l m n:K[X])(q:t≠0)(b:g≠0)(a:t=g*v)(h:D.gj 2=t^4*(g*A))(i:D.gj 1=t^2*(g*B))(j:D.gj 0=g*F)(k:Mi D 0=l)(o:Mi D 1=t*(g*m))(p:Mi D 2=t^3*(g*n)) :
  let Z₀:=mix A B F (v*l) m n
  Z₀.derivative=0 /\
  mix A B F (v*(l+(g*F).derivative*y)) (m+v*(g*B).derivative*y) (n+v*(g*A).derivative*y)
   =Z₀+(t*y)^2*base A B F:=by
 dsimp only;have d:=uDjC s y
 have w:(mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)).derivative=0:=by
  have e:=congrArg derivative (uBPN s)
  have db:(base (D.gj 2) (D.gj 1) (D.gj 0)).derivative=0:=by
   simp only[base,map_add,uc9,derivative_mul (f:=(D.gj 2*D.gj 1).derivative),
    ukK,mul_zero,zero_mul,add_zero]
  rw[derivative_mul,uc9,db,zero_mul,mul_zero,zero_add,
   derivative_mul,uc9,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (uiH s))
 have r:t^3*(g*n)+(t^4*(g*A)).derivative*y=t^3*(g*(n+v*(g*A).derivative*y)):=by
  rw[derivative_mul,ufG,zero_mul,zero_add,a];ring
 have x:t*(g*m)+(t^2*(g*B)).derivative*y=t*(g*(m+v*(g*B).derivative*y)):=by
  rw[derivative_mul,uc9,zero_mul,zero_add,a];ring
 rw[h,i,j,k,o,p,r,x,mix_pow,mix_pow,base_pow,
  show t*(l+(g*F).derivative*y)=g*v*(l+(g*F).derivative*y) by rw[a],
  u7n,show t*l=g*v*l by rw[a],u7n] at d
 rw[h,i,j,k,o,p,mix_pow,show t*l=g*v*l by rw[a],u7n] at w
 constructor
 .have c:=w
  simp only[derivative_mul,uc9,show (t^6).derivative=0 by
   rw[show 6=3*2 from rfl,pow_mul,uc9],mul_zero,zero_mul,zero_add] at c
  exact (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left (mul_ne_zero (pow_ne_zero 6 q)
   (pow_ne_zero 2 b)))).resolve_left (pow_ne_zero 2 b)
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 q) (pow_ne_zero 2 b)) (pow_ne_zero 2 b));linear_combination d
end
section
lemma tnode_flat {v h U:K[X]}(c:v≠0)(b:v.derivative=0)(a:h.derivative=1)(u:v*h∣U)(ud:v*h∣U.derivative):v*h^2∣U:=by
 obtain ⟨D₀,e⟩:=u;rw[e,mul_assoc,derivative_mul,b,zero_mul,zero_add,derivative_mul,a,one_mul] at ud;have d:=(mul_dvd_mul_iff_left c).mp ud;obtain ⟨J,ej⟩:=(dvd_add_left (dvd_mul_right h D₀.derivative)).mp d;exact ⟨J,by rw[e,ej];ring⟩
lemma tnode_cut {F A t g v H h:K[X]}(e:g≠0)(c:v≠0)(b:t=g*v)(d:IsCoprime v (H*F))(l:t^2*h∣(t*H*(g*F)).derivative)(i:t^2*h∣(t*H*(g*A)).derivative)(j:h.derivative=1) :
  v.derivative=0/\v*h^2∣(H*A).derivative:=by
 have cut (P:K[X]) (k:t^2*h∣(t*H*(g*P)).derivative):v^2*h∣(v*(H*P)).derivative:=by
  rw[show t*H*(g*P)=g^2*(v*(H*P)) by rw[b];ring,derivative_mul,uc9,
   zero_mul,zero_add,b,mul_pow,mul_assoc] at k
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 e)).mp k
 have a:=(cut F l);rw[pow_two,mul_assoc,derivative_mul] at a
 have q:v∣v.derivative:=d.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_right v _)).mp ((dvd_mul_right v _).trans a))
 have vd:v.derivative=0:=by
  by_cases z:v.natDegree=0
  .exact derivative_of_natDegree_zero z
  by_contra n
  exact (Nat.not_le_of_lt (natDegree_derivative_lt z)) (natDegree_le_of_dvd q n)
 have f:=cut A i;rw[pow_two,mul_assoc,derivative_mul,vd,zero_mul,zero_add] at f;refine ⟨vd,tnode_flat c vd j ((mul_dvd_mul_iff_left c).mp f) ?_⟩;rw[ukK];exact dvd_zero _
lemma tnode_step {v H a h m F:K[X]}(k:v≠0)(j:v.derivative=0)(d:h.derivative=1)(b:IsCoprime (v*h^2) H)(e:a.derivative=0)(g:m.derivative=0)(c:v*h^2∣(H*F).derivative)(i:v*h∣H*m+a*F):v*h^2∣H*m+a*F:=by
 apply b.dvd_of_dvd_mul_left;rw[show H*(H*m+a*F)=H^2*m+a*(H*F) by ring]
 apply tnode_flat k j d
 .convert dvd_mul_of_dvd_right i H using 1
  ring
 rw[map_add,derivative_mul,uc9,g,mul_zero,zero_mul,zero_add,zero_add,
  derivative_mul (f:=a),e,zero_mul,zero_add]
 apply dvd_mul_of_dvd_right;exact (mul_dvd_mul (dvd_refl v) (dvd_pow_self _ (by decide:2≠0))).trans c
lemma tnode_mov {t g v y A m:K[X]}(d:t≠0)(c:g≠0)(h:t=g*v)(b:v.derivative=0)(yd:y.derivative=0)(a:(t*(g*m)).derivative=0) :
  (m+v*(g*A).derivative*y).derivative=0:=by
 have e:(t*g).derivative=0:=by
  rw[show t*g=g^2*v by rw[h];ring,derivative_mul,uc9,b,zero_mul,mul_zero,zero_add]
 rw[<-mul_assoc,derivative_mul,e,zero_mul,zero_add] at a;have m0:=(mul_eq_zero.mp a).resolve_left (mul_ne_zero d c)
 simp only[map_add,m0,derivative_mul (f:=v*(g*A).derivative),derivative_mul (f:=v),b,
  ukK,yd,mul_zero,zero_mul,add_zero]
lemma uDi9 {t g v F c:K[X]}(d:g≠0)(e:t=g*v)(a:c=g*F)(b:g=EuclideanDomain.gcd t c):IsCoprime v F:=by
 refine ⟨EuclideanDomain.gcdA t c,EuclideanDomain.gcdB t c,?_⟩
 apply mul_left_cancel₀ d
 rw[mul_one]
 calc
  _=t*EuclideanDomain.gcdA t c+c*EuclideanDomain.gcdB t c:=by
   linear_combination -(EuclideanDomain.gcdA t c)*e-(EuclideanDomain.gcdB t c)*a
  _=g:=by rw[<-EuclideanDomain.gcd_eq_gcd_ab,<-b]
end
section
lemma uA89 {A B F H L m n:K[X]}(l:K[X])(c:IsCoprime t H)(a:t∣H*m+L*F)(b:t∣H*n+L*B)(e:t∣L*A):
  t∣mix A B F (t*l) m n:=by
 obtain ⟨U,pu⟩:=a;obtain ⟨V,pv⟩:=b;obtain ⟨Z₀,hz⟩:=e;have a:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have b:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have num:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have d:IsCoprime t (H^2):=c.pow_right;apply d.dvd_of_dvd_mul_left
 rw[num,a,b,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine ⟨t*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
  L*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
lemma tnode_core (s:ubh D)(h g v A B F l m n H k y:K[X])(j:t≠0)(b:g≠0)(a:t=g*v)(c:h.derivative=1)(hm:h∣Ndom)(hg:h∣g)(ea:D.gj 2=t^4*(g*A))(eb:D.gj 1=t^2*(g*B))(ec:D.gj 0=g*F)(el:Mi D 0=l)(em:Mi D 1=t*(g*m))(en:Mi D 2=t^3*(g*n))(cp:IsCoprime t H)(cf:IsCoprime v F)(w:k.derivative=0)(yd:y.derivative=0)(pa:t^2*h∣(t*H*(g*A)).derivative)(pb:t^2*h∣(t*H*(g*B)).derivative)(p:t^2*h∣(t*H*(g*F)).derivative)(pl:h∣l+(g*F).derivative*y)(pm:v*h∣H*(m+v*(g*B).derivative*y)+k*F)(pn:v*h∣H*(n+v*(g*A).derivative*y)+k*B)(pz:v*h∣k*A) :
  (∀f:Twin s,(v*h^2)^2*h∣op A f.κ (Ndom*(B*mix A B F (v*l) m n+F*base A B F))) /\
  (v*h^2)^3∣A*(mix A B F (v*l) m n)^2+B*mix A B F (v*l) m n*base A B F+F*(base A B F)^2:=by
 have i:v≠0:=right_ne_zero_of_mul (a ▸ j:g*v≠0);have vt:v∣t:=by rw[a];exact dvd_mul_left _ _
 have gt:g∣t:=by rw[a];exact dvd_mul_right _ _
 have cv:=(cp.of_isCoprime_of_dvd_left vt);have ch:=(cp.of_isCoprime_of_dvd_left (hg.trans gt));have ct:IsCoprime (v*h^2) H:=cv.mul_left ch.pow_left;have x:=cv.mul_right cf;obtain ⟨vd,ac⟩:=tnode_cut b i a x p pa c;have q:=(tnode_cut b i a x p pb c).2;have r:=(tnode_cut b i a x p p c).2
 have md:(m+v*(g*B).derivative*y).derivative=0:=by
  apply tnode_mov j b a vd yd;rw[<-em];exact uif _
 have nd:(n+v*(g*A).derivative*y).derivative=0:=by
  apply tnode_mov j b a vd yd
  have d:(t^2*(t*(g*n))).derivative=0:=by
   rw[<-mul_assoc,<-pow_succ,<-en];exact uif _
  rw[derivative_mul,uc9,zero_mul,zero_add] at d;exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 j)
 have mc:=tnode_step i vd c ct w md r pm;have nc:=tnode_step i vd c ct w nd q pn
 have z:=tnode_step (m:=0) i vd c ct w derivative_zero ac
   (by rw[mul_zero,zero_add];exact pz)
 rw[mul_zero,zero_add] at z
 have lc:h^2∣l+(g*F).derivative*y:=by
  have d:(l+(g*F).derivative*y).derivative=0:=by
   rw[<-el,map_add,derivative_mul,ukK,yd,mul_zero,zero_mul,zero_add,add_zero];exact uif _
  have e:=tnode_flat one_ne_zero derivative_one c (by rw[one_mul];exact pl:1*h∣l+(g*F).derivative*y)
   (by rw[d];exact dvd_zero _)
  rwa [one_mul] at e
 have aa:v*h^2≠0:=mul_ne_zero i (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero b hg));have td:(v*h^2).derivative=0:=by rw[derivative_mul,vd,uc9,zero_mul,mul_zero,zero_add]
 obtain ⟨zd,zm⟩:=uDjD s y g v A B F l m n j b a ea eb ec el em en;have db:=tnode_base ct ac q r;obtain ⟨o,eo⟩:=lc;have dc:=uAhc o ct mc nc z;rw[eo,<-mul_assoc v] at zm;rw[zm,mul_add] at dc
 have dm:(v*h^2)^2∣A*mix A B F (v*l) m n:=
  (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)).mp dc
 refine ⟨fun f=>uDjA aa td hm (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) v)
  f.mh ct ac q r dm zd,?_⟩
 have dw:=uA89 o ct mc nc z;rw[zm] at dw;let M:=mix A B F (v*l) m n;let Q:=base A B F
 have d:v*h^2∣M:=(dvd_add_left (dvd_mul_of_dvd_right
  ((dvd_pow_self _ (by decide:2≠0)).trans db) _)).mp dw
 rw[pow_succ _ 2,pow_two M,<-mul_assoc A]
 exact dvd_add (dvd_add (mul_dvd_mul dm d)
  (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right d _)))
   (by rw[pow_two Q];exact dvd_mul_of_dvd_right (mul_dvd_mul db
    ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
