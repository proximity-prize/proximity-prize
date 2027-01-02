import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionBinaryLower.BlockZ50Interpolation
set_option Elab.async false
set_option linter.all false
section UnitGroupOfReceiverPoleCount6411
set_option autoImplicit false
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 900000
lemma mmn{L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ](S:Finset κ)(t:κ->L)(m:Function.Injective t)
  (D U V:L[X])(p:D≠0)(b:∀ x:L,D.eval x=0->U.eval x≠0\/V.eval x≠0)
  (a c:κ->L[X])(d:∀ z∈S,(U+C (t z)*V)*a z=D*c z):
  ∃ E:Finset κ,E⊆S/\E.card<=D.natDegree /\
   ∀ z∈S,z∉E->IsCoprime D (U+C (t z)*V)/\D∣a z:=by
 classical
 let roots:=D.roots.toFinset
 let h:=roots.image (fun x=>-U.eval x/V.eval x)
 let E:=S.filter fun z=>t z∈h
 have f:E.card<=h.card:=Finset.card_le_card_of_injOn t
  (fun _ l=>(Finset.mem_filter.mp l).2) (Set.injOn_of_injective m)
 refine⟨E,Finset.filter_subset _ _,f.trans ((Finset.card_image_le).trans
   ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
 intro z l k
 have j:IsCoprime D (U+C (t z)*V):=by
  apply(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
  intro x
  simp only[aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_cases e:D.eval x=0
  ·right
   intro zero
   have g:U.eval x+t z*V.eval x=0:=by simpa using zero
   have q:V.eval x≠0:=by
    intro v
    rw[v,mul_zero,add_zero] at g
    exact(b x e).elim (fun u=>u g) (fun n=>n v)
   have o:t z= -U.eval x/V.eval x:=(eq_div_iff q).mpr (by linear_combination g)
   apply k
   apply Finset.mem_filter.mpr ⟨l,?_⟩
   apply Finset.mem_image.mpr
   exact⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots p).mpr e),o.symm⟩
  ·exact Or.inl e
 refine⟨j,j.dvd_of_dvd_mul_left ?_⟩
 exact⟨c z,d z l⟩
private lemma mke{L:Type*} [Field L] [IsAlgClosed L]
  (D U V:L[X])(f:D≠0):∃ g d u v:L[X],g≠0/\d≠0/\D=g*d/\U=g*u/\V=g*v /\
   ∀ x:L,d.eval x=0->u.eval x≠0\/v.eval x≠0:=by
 classical
 obtain⟨u',v',hu,hv,huv⟩:=extract_gcd U V
 let h:=gcd U V
 obtain⟨d',h',hd,hh,hdh⟩:=extract_gcd D h
 let g:=gcd D h
 have k:g≠0:=fun e=>f (by simpa [g,e] using hd)
 have c:d'≠0:=fun e=>f (by simpa [e] using hd)
 refine⟨g,d',h'*u',h'*v',k,c,hd,?_,?_,?_⟩
 ·change U=g*(h'*u');rw[<-mul_assoc,<-hh];exact hu
 ·change V=g*(h'*v');rw[<-mul_assoc,<-hh];exact hv
 intro x j
 have a:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
  ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
 have b:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
  ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
 simp only[aeval_def,Algebra.algebraMap_self,eval₂_id] at a b
 let n:=a.resolve_left (not_not_intro j)
 rw[eval_mul,eval_mul]
 exact b.imp (mul_ne_zero n) (mul_ne_zero n)
lemma mmo{L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ](S:Finset κ)(t:κ->L)(o:Function.Injective t)
  (D U V:L[X])(p:D≠0)(k:ℕ)(q:D.natDegree< S.card)
  (a c:κ->L[X])(r:∀ z∈S,a z≠0)(bound:∀ z∈S,(a z).natDegree<=k)
  (b:∀ z∈S,(U+C (t z)*V)*a z=D*c z):
  ∃ (d u v:L[X])(E:Finset κ),d≠0/\d.natDegree<=k/\E⊆S/\E.card<=d.natDegree /\
   (∀ z∈S,(u+C (t z)*v)*a z=d*c z)/\(∀ z∈S,z∉E->IsCoprime d (u+C (t z)*v)/\d∣a z):=by
 classical
 obtain⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩:=mke D U V p
 have l (z:κ)(f:z∈S):(u+C (t z)*v)*a z=d*c z:=by
  have h:=b z f
  rw[dd,uu,vv] at h
  apply mul_left_cancel₀ gn
  linear_combination h
 obtain⟨E,sub,card,good⟩:=mmn S t o d u v dn' prim a c l
 have s:d.natDegree<=D.natDegree:=natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ p
 have e:∃ z∈S,z∉E:=by
  by_contra! j
  have m:S⊆E:=fun _ f=>j _ f
  have n:=Finset.card_le_card m
  omega
 obtain⟨z,f,keep⟩:=e
 exact⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z f keep).2 (r z f)).trans
  (bound z f),sub,card,l,good⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
variable {K:Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000
private lemma i6a(p:K[X]):(p^4).derivative=0:=by
 rw[derivative_pow]
 have a:(2:K)=0:=CharP.cast_eq_zero _ 2
 have b:(4:K)=0:=by linear_combination 2*a
 simp[b]
private lemma emP(a c b t N:K[X])(μ:K)(h:C μ*b^4=(a^3*(N*c)).derivative):
  C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative:=by
 rw[show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,i6a,zero_mul,zero_add,<-h]
 ring
lemma mjK(a b c u v w x y z N:K[X])(l m n μ:K)(r:μ≠0)
  (t:C μ*x^4=(a^3*(N*u)).derivative)
  (A:C μ*y^4=(b^3*(N*v)).derivative)
  (D:C μ*z^4=(c^3*(N*w)).derivative)
  (sec:C (l^4)*u*b*c+C (m^4)*v*c*a+C (n^4)*w*a*b=0):
  C l*x*b*c+C m*y*c*a+C n*z*a*b=0:=by
 have j:=emP a u x (b*c) N μ t
 have k:=emP b v y (c*a) N μ A
 have o:=emP c w z (a*b) N μ D
 have g (s:K)(h:K[X]):(C s*h).derivative=C s*h.derivative:=by simp
 have f:=congrArg Polynomial.derivative (show
   C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
   C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
   C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
  linear_combination (a*b*c)^3*N*sec)
 simp only[derivative_add,g,derivative_zero] at f
 rw[<-j,<-k,<-o] at f
 simp only[map_pow] at f
 have d (p q:K[X]):(p+q)^4=p^4+q^4:=by
  simpa using add_pow_char_pow p q 2 2
 have e:C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0:=by
  simp only[d,mul_pow]
  linear_combination f
 exact(pow_eq_zero_iff (by decide:4≠0)).mp ((mul_eq_zero.mp e).resolve_left (C_ne_zero.mpr r))
lemma lsc{L:Type*} [Field L](a b u d:L[X])(m:a≠0)
  (q:a∣b^2)(c:IsCoprime d u)(e:d∣a)(j:u*a=d*b):d^2∣a:=by
 obtain⟨g,ag⟩:=e
 have s:g≠0:=fun f=>m (by simp[ag,f])
 have r:d≠0:=fun t=>m (by simp[ag,t])
 have o:b=g*u:=by
  apply mul_left_cancel₀ r
  calc
   d*b=u*a:=j.symm
   _=d*(g*u):=by rw[ag];ring
 obtain⟨k,hk⟩:=q
 have h:d∣g*u^2:=by
  refine⟨k,?_⟩
  apply mul_left_cancel₀ s
  calc
   g*(g*u^2)=(g*u)^2:=by ring
   _=b^2:=congrArg (fun p:L[X]=>p^2) o.symm
   _=a*k:=hk
   _=g*(d*k):=by rw[ag];ring
 obtain⟨l,f⟩:=(c.pow_right (n:=2)).dvd_of_dvd_mul_right h
 exact⟨l,by rw[ag,f];ring⟩
lemma mjy(a c b N:K[X])(μ:K)(f:μ≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative):a∣b^2:=by
 classical
 have e:a^2∣(a^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  refine⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩
  ring
 rw[<-h] at e
 have d:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr f)
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul]
 exact d.dvd_mul_left.mp e
lemma lsb(a b u d c N:K[X])(μ:K)(v:μ≠0)(q:a≠0)
  (h:C μ*b^4=(a^3*(N*c)).derivative)
  (j:IsCoprime d u)(r:d∣a)(m:u*a=d*b):d^3∣a:=by
 classical
 have H:=lsc a b u d q (mjy a c b N μ v h) j r m
 obtain⟨e,ae⟩:=H
 have t:d≠0:=fun E=>q (by simp[ae,E])
 have z:e≠0:=fun G=>q (by simp[ae,G])
 have w:b=d*e*u:=by
  apply mul_left_cancel₀ t
  calc
   d*b=u*a:=m.symm
   _=d*(d*e*u):=by rw[ae];ring
 have x:(d^6).derivative=0:=by
  rw[derivative_pow]
  have A:(2:K)=0:=CharP.cast_eq_zero _ 2
  have D:(6:K)=0:=by linear_combination 3*A
  simp[D]
 have f:C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 t)
  calc
   d^4*(C μ*(e*u)^4)=C μ*b^4:=by rw[w];ring
   _=(a^3*(N*c)).derivative:=h
   _=d^4*(d^2*(e^3*(N*c)).derivative):=by
    rw[ae,show (d^2*e)^3*(N*c)=d^6*(e^3*(N*c)) by ring,derivative_mul,x,zero_mul,zero_add]
    ring
 have s:e^2∣(e^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  exact⟨C (3:K)*e.derivative*(N*c)+e*(N*c).derivative,by ring⟩
 obtain⟨k,hk⟩:=s
 have o:d^2∣C μ*(e^2*(u^2)^2):=by
  refine⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 z)
  calc
   e^2*(C μ*(e^2*(u^2)^2))=C μ*(e*u)^4:=by ring
   _=d^2*(e^3*(N*c)).derivative:=f
   _=e^2*(d^2*k):=by rw[hk];ring
 have p:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr v)
 have g:d^2∣(e*(u^2))^2:=by
  rw[mul_pow];exact p.dvd_mul_left.mp o
 have y:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp g
 obtain⟨l,el⟩:=(j.pow_right (n:=2)).dvd_of_dvd_mul_right y
 exact⟨l,by rw[ae,el];ring⟩
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl lY ucb ujV
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private lemma izh(a b:K):(a+b)^4=a^4+b^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
private lemma epY(l:K)(c a b:K[X]){D:ℕ}(bd:c.natDegree+a.natDegree+b.natDegree<=D):(C l*c*a*b).natDegree<=D:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b)
 have u:=natDegree_mul_le (p:=C l*c) (q:=a)
 have v:=natDegree_C_mul_le l c
 omega
private lemma lvB(t:ℕ)(A B C₀ a b c:K[X])(l m n:K)
  (p:A.natDegree<=4194300+t)(q:B.natDegree<=4629016)(r:C₀.natDegree<=4629016)
  (s:a.natDegree<=t)(x:b.natDegree<=434716)(y:c.natDegree<=434716)
  (T:Finset I)(D:5063732+t<3*T.card)
  (d:∀ i∈T,∃ y₀ y₁ y₂:K,
   (X-C (BinaryIRSProfile.domain i))^3∣A+a*C y₀ /\
   (X-C (BinaryIRSProfile.domain i))^3∣B+b*C y₁ /\
   (X-C (BinaryIRSProfile.domain i))^3∣C₀+c*C y₂/\l*y₀+m*y₁+n*y₂=0):
  C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*C₀*a*b
 have E:Q.natDegree<=5063732+t:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (epY l A b c (by omega)) (epY m B c a (by omega))))
    (epY n C₀ a b (by omega)))
 have o (i:I)(hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3∣Q:=by
  obtain⟨u,v,w,du,dv,dw,zero⟩:=d i hi
  have z:=congrArg (fun k:K=>(C k:K[X])) zero
  simp only[map_add,map_mul,map_zero] at z
  have f:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have j:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q:=by
   dsimp[Q]
   linear_combination a*b*c*z
  rwa [j] at f
 by_contra g
 change Q≠0 at g
 have h:=utE T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q g (fun _=>3) o
 have e:T.card*3<=Q.natDegree:=by simpa using h
 omega
private lemma uAmF(D:kA)(b:D.W_F<=5677590):
  (D.gj 0).natDegree<=4629016/\(D.gj 2).natDegree<=434716:=by
 have c:=D.uh3 0
 have a:=D.uh3 2
 change (D.gj 0).natDegree<=D.W_F+1-1048575 at c
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at a
 omega
private lemma ctI{A:Type*} [DecidableEq A](T:Finset A)(k:A->ℕ):
  (T.filter fun i=>2<=k i).card=(T.filter fun i=>k i=2).card+(T.filter fun i=>3<=k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=>k i=2)
  (t:=T.filter fun i=>3<=k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases c:i∈T<;>simp only[c,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
private lemma epu{D:kA}(a:D.gj 1=0)(i:I)(b:2<=D.k i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=u2U D a i
 rw[add_comm,<-map_pow] at h
 exact(pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans h
lemma mgj{P Q:I->K}{q:ℕ}{f:Model P Q q}
  {b e g:K}{s u v:K[X]}{o p r:Finset I}
  (a:Hz f b s o)(d₁:Hz f e u p)(d₂:Hz f g v r)
  (j:ami a)(A:ujF.aUK f)
  (n:bl6 f b)(J:a.D.gj 1=0):
  C ((e^q)^4-(g^q)^4)*a.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
  C ((g^q)^4-(b^q)^4)*d₁.D.gj 0*d₂.D.gj 2*a.D.gj 2+
  C ((b^q)^4-(e^q)^4)*d₂.D.gj 0*a.D.gj 2*d₁.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=>2<=a.D.k i
 have card:T.card=a.D.n2+a.D.n3:=by
  unfold T kA.n2 kA.n3
  exact ctI Finset.univ a.D.k
 have d:=(djg a ⟨j.gapLo,j.degreeHi,j.orderCap⟩ A).2
 have d:a.D.W_F+1-5*1048575+2*(a.D.n0+a.D.n1)<537681:=by unfold wY at d;omega
 have O:=a.D.asJ
 change a.D.n0+a.D.n1+a.D.n2+a.D.n3=2097152 at O
 have V:=a.D.hWF_lo
 change 5242875<=a.D.W_F+1 at V
 let t:=a.D.W_F+1-5242875
 have H:5063732+t<3*T.card:=by unfold t;omega
 have R:=a.caQ n J
 have M:d₁.D.gj 1=0:=by rw[d₁.cqT,R,Polynomial.map_zero]
 have N:d₂.D.gj 1=0:=by rw[d₂.cqT,R,Polynomial.map_zero]
 have S:a.D.W_F<=5677590:=by have:=j.degreeHi;omega
 have x:(a.D.gj 0).natDegree<=4194300+t:=by
  have h:=a.D.uh3 0
  change (a.D.gj 0).natDegree<=a.D.W_F+1-1048575 at h
  unfold t
  omega
 have w:(a.D.gj 2).natDegree<=t:=a.D.uh3 2
 have z:f.WF<=5677590:=a.weight ▸ S
 have l:=uAmF d₁.D (d₁.weight.trans_le z)
 have m:=uAmF d₂.D (d₂.weight.trans_le z)
 apply lvB t _ _ _ _ _ _ _ _ _ x l.1 m.1 w l.2 m.2 T H
 intro i U
 have c:2<=a.D.k i:=(Finset.mem_filter.mp U).2
 have E:2<=d₁.D.k i:=by rw[d₁.orders,<-a.orders];exact c
 have G:2<=d₂.D.k i:=by rw[d₂.orders,<-a.orders];exact c
 refine⟨(a.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,epu J i c,
  epu M i E,epu N i G,?_⟩
 rw[a.received,d₁.received,d₂.received]
 simp only[izh,mul_pow]
 ring
end
section
open Hv VE uee lY.kA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private lemma iFv(a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,RA,zero_mul,zero_add]
 ring
lemma mgk(D:kA)(h:D.gj 1=0)
  (κ:K[X])(r:κ.natDegree<=0)(s:hasseDeriv 2 jF=κ*jF.derivative)
  (g:op (D.gj 2) κ (jF*D.gj 0)=0): ∃ B:K[X],
  C (jF.coeff 1)*B^4=((D.gj 2)^3*(jF*D.gj 0)).derivative /\
  (∀ i:I,1<=D.k i->B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) /\
  4*B.natDegree<=3*(D.gj 2).natDegree+jF.natDegree+(D.gj 0).natDegree:=by
 obtain⟨md,μn,_⟩:=ue4
 let a:=D.gj 2
 let c:=D.gj 0
 let Q:=a^3*(jF*c)
 have f:L κ Q=0:=by change L κ (a^3*(jF*c))=0;rw[iFv,show op a κ (jF*c)=0 from g,mul_zero]
 obtain⟨A,B,parts⟩:=fuN Q jF κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero r)) s f
 have d:=congrArg Polynomial.derivative parts
 simp only[derivative_add,derivative_mul,ufG,md,zero_add,mul_zero,add_zero] at d
 refine⟨B,d.symm,?_,?_⟩
 ·intro i w
  let x:=BinaryIRSProfile.domain i
  have n:=u2U D h i
  have l:=(pow_dvd_pow (X-C x) (by omega:1<=2*D.k i-1)).trans n
  rw[pow_one] at l
  have zero:=dvd_iff_isRoot.mp l
  have b:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only[IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have t:jF.eval x=0:=ujw i
  have e:=congrArg (fun p:K[X]=>p.eval x) d
  simp only[Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,t,zero_mul,
   mul_zero,add_zero,zero_add] at e
  apply(iterateFrobenius_inj K 2 2)
  change (B.eval x)^4=(a.eval x*D.y i)^4
  rw[mul_pow]
  apply mul_left_cancel₀ μn
  have m:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination b-CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw[m] at e
  linear_combination -e
 ·have u:=natDegree_derivative_le Q
  have j:=natDegree_mul_le (p:=a^3) (q:=jF*c)
  have v:=natDegree_mul_le (p:=jF) (q:=c)
  have o:=congrArg natDegree d
  rw[natDegree_C_mul μn,natDegree_pow] at o
  rw[natDegree_pow] at j
  change 4*B.natDegree<=3*a.natDegree+jF.natDegree+c.natDegree
  change Q.natDegree<=3*a.natDegree+(jF*c).natDegree at j
  omega
end
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open Hv VE uee
open ProximityPrize.SubmissionBinaryLower.uwa
private lemma iFr{A:Type*} [DecidableEq A](T:Finset A)(k:A->ℕ):
  (T.filter fun i=>2<=k i).card=(T.filter fun i=>k i=2).card+(T.filter fun i=>3<=k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=>k i=2)
  (t:=T.filter fun i=>3<=k i)]
 ·apply congrArg Finset.card
  ext i
  simp only[Finset.mem_union,Finset.mem_filter]
  by_cases c:i∈T<;>simp only[c,false_and,true_and,or_self]<;>omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
lemma mjJ{t u:I->K}{q:ℕ}{f:Model t u q}
  {z e:K}{p s:K[X]}{A j:Finset I}(a:Hz f e s j)
  (h:ami a)(l:ujF.aUK f)
  (g:bl6 f e)(w:a.D.gj 1=0)(d:Hz f z p A):
  ∃ b:K[X],C (jF.coeff 1)*b^4=((d.D.gj 2)^3*(jF*d.D.gj 0)).derivative /\
   (∀ i:I,1<=d.D.k i->b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) /\
   4*b.natDegree<=3*(d.D.gj 2).natDegree+jF.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw[d.cqT,a.caQ g w,Polynomial.map_zero]
 have x:((Finset.univ:Finset I).filter fun i=>2<=d.D.k i).card=a.D.n2+a.D.n3:=by
  rw[d.orders,<-a.orders]
  unfold kA.n2 kA.n3
  exact iFr _ _
 have c:=(djg a ⟨h.gapLo,h.degreeHi,h.orderCap⟩ l).2
 have c:a.D.W_F+1-5*1048575+2*(a.D.n0+a.D.n1)<537681:=by unfold wY at c;omega
 have r:=a.D.asJ
 change a.D.n0+a.D.n1+a.D.n2+a.D.n3=2097152 at r
 have G:d.D.W_F=a.D.W_F:=d.weight.trans a.weight.symm
 have n:=d.D.hWF_lo
 change 5242875<=d.D.W_F+1 at n
 have o:2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<=d.D.k i).card:=by
  rw[x];change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_;omega
 obtain⟨k,mh,kill⟩:=l5U d.D m o
 obtain⟨κ,kd,krel⟩:=u7l
 obtain⟨md,μn,_⟩:=ue4
 have v:jF.derivative≠0:=by rw[md];exact C_ne_zero.mpr μn
 have E:k=κ:=mul_right_cancel₀ v (mh.symm.trans krel)
 exact mgk d.D m k (by rw[E];exact kd) mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T:Type*} [Field F] [Field T]
lemma lu4(ι:F →+* T)(A:F[X][X])(g:T[X])(s:Finset F)
  (b: ∀ n:ℕ,(A.coeff n).natDegree< s.card)
  (c: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι)(t:F):
  g∣(A.map (evalRingHom t)).map ι:=by
 classical
 have a (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast b n))
 have e:(A.map (evalRingHom t)).map ι =
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n
  have h:=congrArg (fun p:F[X]=>ι (p.eval t)) (a n)
  simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
  simpa only[mul_comm] using h
 rw[e]
 apply Finset.dvd_sum
 intro z d
 exact dvd_mul_of_dvd_right (c z d) _
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl lY ucb ujV
open ucK ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.dhl
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority:=high) "Y" => (Polynomial.X:B)
end
section
open uck ucq BE LG uf8
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority:=high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.dhl
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
lemma lSZ{F L:Type*} [Field F] [Field L]
  (ι:F→+*L)(A:F[X][X])(g:L[X])(s:Finset F)
  (b: ∀ i:ℕ,(A.coeff i).natDegree< s.card)
  (c: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X])∣A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X])
 let w (z:F):=(Lagrange.basis s id z).map ι
 have a:A.map (Polynomial.mapRingHom ι) = ∑ z∈s,C (w z)*B z:=by
  apply Polynomial.ext
  intro i
  have h:=congrArg (Polynomial.map ι)
   (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast b i)))
  simp only[Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
   B,w,Polynomial.coe_evalRingHom]
  simpa only[mul_comm] using h
 rw[a]
 apply Finset.dvd_sum
 intro z d
 exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C:L→+*L[X])) (c z d)) _
lemma l1s{R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (a d r:R[X])(x:R)(m:ℕ)(h:m%2=1)
  (g:a=(X-C x)^m*r)(l:r.eval x≠0)
  (b:d*a.derivative=d.derivative*a):d.eval x=0:=by
 have n:m=m-1+1:=by omega
 let t:R[X]:=X-C x
 have k:t.derivative=1:=by simp[t,derivative_sub]
 have p:t.eval x=0:=by simp[t]
 have o:t≠0:=X_sub_C_ne_zero x
 have cast:(m:R[X])=1:=by rw[CharP.cast_eq_mod _ 2,h,Nat.cast_one]
 change a=t^m*r at g
 have c:t^m=t^(m-1)*t:=by rw[<-pow_succ];congr 1
 have j:a.derivative=t^(m-1)*(r+t*r.derivative):=by
  rw[g,derivative_mul,derivative_pow,k,mul_one,map_natCast,cast,one_mul,c]
  ring
 rw[j,g,c] at b
 have f:d*(r+t*r.derivative)=d.derivative*(t*r):=by
  apply mul_left_cancel₀ (pow_ne_zero (m-1) o)
  linear_combination b
 have e:=congrArg (Polynomial.eval x) f
 simp only[eval_mul,eval_add,p,zero_mul,add_zero,mul_zero] at e
 exact(mul_eq_zero.mp e).resolve_right l
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open udD ucZ ubl lY ucb ujV
open Hv ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L:Type*} [Field L] [CharP L 2]
private lemma fTA(x:L)(p:L[X])(a:p≠0)(k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k a) a),ih,Nat.succ_mul]
lemma hPQ(a c N b d u:L[X])(μ x:L)(t:μ≠0)
  (k:a≠0)(q:d≠0)(r:N.eval x≠0)(p:c.eval x≠0)
  (v:a.rootMultiplicity x%2=1)
  (m:C μ*b^4=(a^3*(N*c)).derivative)(g:u*a=d*b):
  d.eval x=0/\4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have o:c≠0:=fun f=>p (by simp[f])
 have l:N≠0:=fun f=>r (by simp[f])
 let Q:=a^3*(N*c)
 have n:Q≠0:=mul_ne_zero (pow_ne_zero _ k) (mul_ne_zero l o)
 have s:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only[Q]
  rw[rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero l o),fTA _ _ k,
   rootMultiplicity_eq_zero p,rootMultiplicity_eq_zero r,zero_add,add_zero]
 obtain⟨neq,dord⟩:=(u4G x Q n).1 (by rw[s];omega)
 have j:b≠0:=fun f=>neq (by rw[<-m,f,zero_pow (by decide),mul_zero])
 have w:u≠0:=by
  intro f
  rw[f,zero_mul] at g
  exact mul_ne_zero q j g.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m
 change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr t) (pow_ne_zero _ j)),
   rootMultiplicity_C,zero_add,fTA _ _ j,dord,s] at h
 have e:=congrArg (Polynomial.rootMultiplicity x) g
 rw[rootMultiplicity_mul (mul_ne_zero w k),rootMultiplicity_mul (mul_ne_zero q j)] at e
 constructor
 ·by_contra none
  rw[rootMultiplicity_eq_zero none] at e
  omega
 ·omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
end UnitGroupOfReceiverPoleCount6411
section UnitGroupOfZeroMiddleHybridDebt6407
section
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open ueK (exceptional)
open ucg (count)
open scoped BigOperators Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def aza {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):Fin 6:=
 if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
  if f.k i=2 then (if exceptional f i then 4 else 3) else 5
noncomputable def eo2 {a b:I->K}{q:ℕ}(f:Model a b q)(c:Fin 6):=
 Finset.univ.filter fun i=>aza f i=c
noncomputable def aEQ {a b:I->K}{q:ℕ}(f:Model a b q)(c:Fin 6):=
 (eo2 f c).card
def bOm:Fin 6->ℕ:= ![0,1,1,2,2,3]
def aAS(p:Do):Fin 6->ℕ:= ![0,p.r,p.u,p.b,p.v,0]
def bhg(p:Do):Fin 6->ℕ:=
 ![p.base+4*p.ag3,p.base+2*p.ag3+p.r,p.base+2*p.ag3+p.u,
  p.base+p.b,p.base+p.v,p.base+p.b+p.lI]
lemma b9L{a b:I->K}{q:ℕ}(p:Do)(f:Model a b q)(i:I)
  (cap:f.k i<=3):
  bOm (aza f i)=f.k i/\aAS p (aza f i)=abw p f i /\
   bhg p (aza f i)=primary p f i:=by
 interval_cases v:f.k i<;>by_cases e:exceptional f i<;>
  norm_num[aza,bOm,aAS,bhg,primary,abw,v,e,add_assoc]
private lemma iB5{J M:Type} [Fintype J] [Semiring M](a:J->Fin 6)(g:Fin 6->M):
  (∑ i,g (a i))=∑ c,((Finset.univ.filter fun i=>a i=c).card:M)*g c:=by
 classical
 have h:=(Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ a g).symm
 simpa only[Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h
lemma cum{M:Type} [Semiring M]{a b:I->K}{q:ℕ}(f:Model a b q)
  (g:Fin 6->M):(∑ i,g (aza f i))=∑ c,(aEQ f c:M)*g c:=
 iB5 (aza f) g
lemma cM1{j l:I->K}{q:ℕ}(f:Model j l q)(cap: ∀ i,f.k i<=3):
  aEQ f 0=count f.k 0 /\
  aEQ f 1=(uqb.cbT f).card /\
  aEQ f 2=(uld.avd f).card /\
  aEQ f 3=(udj.regular f).card /\
  aEQ f 4=Ef.tM f /\
  aEQ f 5=count f.k 3:=by
 classical
 let d:Finset I:=Finset.univ.filter (fun i=>f.k i=2/\exceptional f i)
 have g:d.card=Ef.tM f:=by
  let e:=Finset.univ.filter (fun i:I=>f.k i=2)
  have m:=Finset.card_filter_add_card_filter_not (s:=e) (exceptional f)
  have a:e.filter (exceptional f)=d:=by simp only[e,d,Finset.filter_filter]
  have b:e.filter (fun i=> ¬exceptional f i)=udj.regular f:=by
   simp only[e,udj.regular,Finset.filter_filter]
  rw[a,b] at m
  unfold Ef.tM count
  change d.card=e.card-(udj.regular f).card
  omega
 have p (i:I)(c:Fin 6):
   aza f i=c ↔
    ![f.k i=0,f.k i=1/\¬exceptional f i,f.k i=1/\exceptional f i,
     f.k i=2/\¬exceptional f i,f.k i=2/\exceptional f i,f.k i=3] c:=by
  have h:=cap i
  fin_cases c<;>interval_cases k:f.k i<;>by_cases n:exceptional f i<;>
   simp[aza,k,n]
 have m (c:Fin 6):
   eo2 f c=![Finset.univ.filter (fun i=>f.k i=0),
    uqb.cbT f,uld.avd f,udj.regular f,d,
    Finset.univ.filter (fun i=>f.k i=3)] c:=by
  fin_cases c<;>
   (simp only[eo2,uqb.cbT,uld.avd,
    udj.regular,d,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    apply Finset.filter_congr
    intro i _
    exact p i _)
 unfold aEQ count
 simp only[m]
 exact⟨rfl,rfl,rfl,rfl,g,rfl⟩
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open Sf LA MX
open KW (TB)
open ueK (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def bcA(p:Do)(q H:ℕ)(c:Fin 6):ℤ:=
 let m:=bhg p c
 let a:=m-bOm c
 let T:ℤ:=q*p.seed
 (rankKerD m p.s:ℤ)*(T+1)-q*tH m p.s-
  ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*tH a (p.s-1))
def ay7(p:Do)(q H:ℕ)(c:Fin 6):ℤ:=
 if c=1\/c=3 then
  Fintype.card (DG.aap
   (bhg p c-(if c=1 then p.s else 0)) p.s (aAS p c) p.J q (q*p.seed+p.s*H))
 else 0
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl udD ucZ lY lY.kA
open Hv ujV uea sY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
private lemma f2o(p q:K[X])(x:L)(a:(p.map jK).eval x=0)(b:(q.map jK).eval x=0):
  ((EuclideanDomain.gcd p q).map jK).eval x=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 simp[a,b]
def u9X(D:kA)(r:ℕ):Prop:=
 ∃ B:Finset L,
  B.card<=D.W_F-wY+1-cTA D /\
  (denominator (D.gj 2)).natDegree<=r+D.n0+(uui D).card+
    Ef.HV D+D.n3+B.card /\
  ∀ x∈B,(∀ i:I,jK (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map jK).eval x=0/\((D.gj 0).map jK).eval x=0
lemma l7g(D:kA)(C:D.gj 1=0):
  ∃ E:Finset L,
   u9X D E.card /\
   ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 /\
     (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 let a:=(D.gj 2).map jK
 let c:=(D.gj 0).map jK
 let U:=a.roots.toFinset
 let O:=U.filter fun x=>a.rootMultiplicity x%2=1
 let l:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let u:=(Finset.univ:Finset I).map l
 let g:=(O \ u).filter fun x=>c.eval x≠0
 let p:=(O \ u).filter fun x=>c.eval x=0
 let t:=Finset.univ.filter fun i:I=>(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 let d:=Finset.univ.filter fun i:I=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let b:=Finset.univ.filter fun i:I=>D.k i=0
 let f:=Finset.univ.filter fun i:I=>3<=D.k i
 have G:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.GV
 have M:(denominator (D.gj 2)).natDegree=O.card:=by
  have h:=unq jK (D.gj 2) D.GV U (Finset.Subset.refl _)
  have e (x:L):a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0):=by split_ifs<;>omega
  change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
  rw[h]
  calc
   _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0:=Finset.sum_congr rfl (fun x _=>e x)
   _=_:=by rw[<-Finset.sum_filter];simp[O]
 have q (x:L)(o:x∉u)(i:I):jK (BinaryIRSProfile.domain i)≠x:=
  fun F=>o (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,F⟩)
 have m:p.card<=D.W_F-wY+1-cTA D:=by
  apply lNZ
  ·intro x o;exact q _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp o).1).2
  ·intro x o
   obtain⟨mm,cx⟩:=Finset.mem_filter.mp o
   have hO:=Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
   have W:a.eval x=0:=(rootMultiplicity_pos G).mp (by omega)
   apply f2o _ _ _ W
   apply f2o _ _ _ _ cx
   simp[C]
 have v:t.card<=D.n0+(uui D).card+Ef.HV D+D.n3:=by
  have A:t⊆b∪uui D∪d∪f:=by
   intro i hi
   have H:=(Finset.mem_filter.mp hi).2
   by_cases k0:D.k i=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
   by_cases k3:3<=D.k i
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
   have r:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0:=
    (co8 i (by omega) (by omega)).mpr ⟨H,by simp[C]⟩
   by_cases k1:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,r⟩)))
   exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,r⟩))
  have R:=Finset.card_le_card A
  have S:=Finset.card_union_le (b∪uui D∪d) f
  have T:=Finset.card_union_le (b∪uui D) d
  have V:=Finset.card_union_le b (uui D)
  have w:D.n0=b.card:=by unfold kA.n0;congr 1
  have y:Ef.HV D=d.card:=by unfold Ef.HV;congr 1
  have z:D.n3=f.card:=by unfold kA.n3;congr 1
  rw[w,y,z]
  omega
 have J:O⊆g∪p∪t.map l:=by
  intro x o
  by_cases j:x∈u
  ·obtain⟨i,_,rfl⟩:=Finset.mem_map.mp j
   have N:=(Finset.mem_filter.mp o).2
   have s:(a.eval (l i))=0:=(rootMultiplicity_pos G).mp (by omega)
   change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at s
   rw[eval_map_apply] at s
   have H:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=(jK).injective (by simpa using s)
   exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,rfl⟩)
  ·have Q:=Finset.mem_sdiff.mpr ⟨o,j⟩
   by_cases P:c.eval x=0
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Q,P⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Q,P⟩))
 have n:=Finset.card_le_card J
 have h:=Finset.card_union_le (g∪p) (t.map l)
 rw[Finset.card_map] at h
 have h':=Finset.card_union_le g p
 refine⟨g,⟨p,m,by omega,?_⟩,?_⟩
 ·intro x o
  obtain⟨mm,cx⟩:=Finset.mem_filter.mp o
  obtain⟨ho,hd⟩:=Finset.mem_sdiff.mp mm
  have N:=(Finset.mem_filter.mp ho).2
  exact⟨q x hd,(rootMultiplicity_pos G).mp (by omega),cx⟩
 intro x o
 obtain⟨hh,hc⟩:=Finset.mem_filter.mp o
 obtain⟨ho,hd⟩:=Finset.mem_sdiff.mp hh
 exact⟨(Finset.mem_filter.mp ho).2,q x hd,hc⟩
end
section
open udD ucZ ubl lY ucb ujV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open Hv VE uee
open ProximityPrize.SubmissionBinaryLower.uwa
private lemma mhd(q:ℕ)(a:q=1\/q=2):Function.Injective (fun z:K=>z^q):=by
 rcases a with rfl|rfl
 ·intro z w h;simpa using h
 ·exact frobenius_inj K 2
lemma l53{wg wh:I->K}{q:ℕ}{f:Model wg wh q}
  (hq:q=1\/q=2)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (b: ∀ z∈S,Hz f z (P z) (Az z)){e g:K}(o:e∈S)(R:g∈S)
  (wm:e≠g)(wd:ami (b e o))
  (Q:ujF.aUK f)(M:bl6 f e)
  (we:(b e o).D.gj 1=0)(wk:2*(f.WF-5242874)< S.card):
  ∃ (recv: ↥S->K[X])(d u v:L[X])(E:Finset (↥S)),d≠0/\3*d.natDegree<=f.WF-5242874/\E.card<=d.natDegree /\
   (∀ (z:↥S)(i:I),1<=(b z.val z.property).D.k i ->
     (recv z).eval (BinaryIRSProfile.domain i)=((b z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(b z.val z.property).D.y i) /\
   (∀ z: ↥S,(u+C (jK (z.val^q))*v)*((b z.val z.property).D.gj 2).map jK=
     d*(recv z).map jK) /\
   (∀ z: ↥S,C (jK (jF.coeff 1))*((recv z).map jK)^4 =
     ((((b z.val z.property).D.gj 2).map jK)^3*(jF.map jK*((b z.val z.property).D.gj 0).map jK)).derivative) /\
   (∀ z: ↥S,z∉E->IsCoprime d (u+C (jK (z.val^q))*v)) /\
   (∀ z: ↥S,z∉E->d^3∣((b z.val z.property).D.gj 2).map jK):=by
 classical
 let N (z:↥S):=mjJ (b e o) wd Q M we (b z.val z.property)
 let recv (z:↥S):=(N z).choose
 have l (z:↥S):C (jF.coeff 1)*(recv z)^4 =
   (((b z.val z.property).D.gj 2)^3*(jF*(b z.val z.property).D.gj 0)).derivative:=
  (N z).choose_spec.1
 let t (z:K):=z^q
 let a (z:↥S):=(b z.val z.property).D.gj 2
 let c (z:↥S):=recv z
 let A: ↥S:=⟨e,o⟩
 let H: ↥S:=⟨g,R⟩
 let D:=C (t g-t e)*a A*a H
 let U:=C (t g)*c A*a H-C (t e)*c H*a A
 let V:=c H*a A-c A*a H
 let O (z:↥S):=(a z).map jK
 let cm (z:↥S):=(c z).map jK
 let tm (z:↥S):=jK (t z.val)
 have ti:Function.Injective t:=mhd q hq
 have wn:Function.Injective tm:=by
  intro z w h
  exact Subtype.ext (ti ((jK).injective h))
 have wl:t g-t e≠0:=sub_ne_zero.mpr (fun h=>wm (ti h).symm)
 have T (z:↥S):a z≠0:=(b z.val z.property).D.GV
 have an (z:↥S)(_:z∈(Finset.univ:Finset (↥S))):O z≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (T z)
 have j (z:↥S):(a z).natDegree<=f.WF-5242874:=by
  have h:=(b z.val z.property).D.uh3 2
  change (a z).natDegree<=(b z.val z.property).D.W_F+1-5242875 at h
  rw[(b z.val z.property).weight] at h
  have G (n:ℕ):n+1-5242875=n-5242874:=by omega
  exact(G f.WF) ▸ h
 have J (z:↥S)(_:z∈(Finset.univ:Finset (↥S))):(O z).natDegree<=f.WF-5242874:=
  natDegree_map_le.trans (j z)
 have dn:D≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr wl) (T A)) (T H)
 have wf:(D.map jK).natDegree<(Finset.univ:Finset (↥S)).card:=by
  have h:=natDegree_mul_le (p:=C (t g-t e)*a A) (q:=a H)
  have h':=natDegree_C_mul_le (t g-t e) (a A)
  have hb:=j A
  have hc:=j H
  rw[Finset.card_univ,Fintype.card_coe]
  apply lt_of_le_of_lt natDegree_map_le
  dsimp only[D]
  omega
 have wj (z:↥S)(_:z∈(Finset.univ:Finset (↥S))):
   (U.map jK+C (tm z)*V.map jK)*O z=D.map jK*cm z:=by
  have W:=mgj (b e o) (b g R) (b z.val z.property)
   wd Q M we
  have wb (x y:K):(x-y)^4=x^4-y^4:=by
   simpa using sub_pow_char_pow x y 2
  have mu:jF.coeff 1≠0:=ue4.2.1
  have F:=mjK (a A) (a H) (a z) _ _ _ _ _ _ jF
   (t g-t z.val) (t z.val-t e) (t e-t g) (jF.coeff 1) mu
   (l A) (l H) (l z) (by simpa only[wb,t] using W)
  change C (t g-t z.val)*c A*a H*a z+C (t z.val-t e)*c H*a z*a A +
   C (t e-t g)*c z*a A*a H=0 at F
  simp only[map_sub] at F
  have rr:(U+C (t z.val)*V)*a z=D*c z:=by
   dsimp only[D,U,V]
   rw[map_sub]
   linear_combination F
  simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,O,cm,tm] using
   congrArg (Polynomial.map jK) rr
 obtain⟨d,u,v,E,dn',cap,_,exc,rep,good⟩:=mmo Finset.univ tm wn
  (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
  (f.WF-5242874) wf O cm an J wj
 have s (z:↥S):C (jK (jF.coeff 1))*(cm z)^4 =
   ((O z)^3*(jF.map jK*((b z.val z.property).D.gj 0).map jK)).derivative:=by
  have hm:=congrArg (fun p:K[X]=>p.map jK) (l z)
  simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,<-derivative_map] at hm
  exact hm
 have sq (z:↥S)(hz:z∉E):d^3∣O z:=
  lsb (O z) (cm z) (u+C (tm z)*v) d _ _ (jK (jF.coeff 1))
   ((_root_.map_ne_zero jK).mpr ue4.2.1) (an z (Finset.mem_univ z)) (s z)
   (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
   (rep z (Finset.mem_univ z))
 have wc: ∃ z: ↥S,z∉E:=by
  by_contra! wa
  have h:(Finset.univ:Finset (↥S))⊆E:=fun z _=>wa z
  have wi:=Finset.card_le_card h
  rw[Finset.card_univ,Fintype.card_coe] at wi
  omega
 obtain⟨z,hz⟩:=wc
 have m:=natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
 rw[natDegree_pow] at m
 refine⟨recv,d,u,v,E,dn',m.trans (J z (Finset.mem_univ z)),exc,?_,?_,s,(fun z nz=>(good z (Finset.mem_univ _) nz).1),sq⟩
 ·intro r;exact(N r).choose_spec.2.1
 ·intro r;exact rep r (Finset.mem_univ _)
end
section
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L:Type*} [Field L] [CharP L 2]
private lemma fOm(x:L)(p:L[X])(a:p≠0)(k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k a) a),ih,Nat.succ_mul]
private lemma l7a(x:L)(p:L[X])(a:p.derivative≠0):
  p.rootMultiplicity x<=p.derivative.rootMultiplicity x+1:=by
 have b:p≠0:=fun c=>a (by simp[c])
 by_cases h:p.rootMultiplicity x%2=1
 ·have d:=(u4G x p b).1 h;omega
 ·have d:=(u4G x p b).2 (by omega)
  have e:=(le_rootMultiplicity_iff a).mpr d
  omega
lemma lS0(a c N b d u:L[X])(μ x:L)(A:μ≠0)
  (j:a≠0)(w:d≠0)(y:d.eval x=0)(l:IsCoprime d u)
  (f:C μ*b^4=(a^3*(N*c)).derivative)(g:u*a=d*b):
  4*d.rootMultiplicity x<=a.rootMultiplicity x+1:=by
 have p:u.eval x≠0:=by
  intro v
  obtain⟨r,s,h⟩:=l
  have e:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,y,v,mul_zero,zero_add] at e
  exact zero_ne_one e
 have o:u≠0:=fun z=>p (by simp[z])
 have k:b≠0:=by
  intro z
  apply mul_ne_zero o j
  rw[g,z,mul_zero]
 have n:C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr A) (pow_ne_zero _ k)
 have m:(a^3*(N*c)).derivative≠0:=f ▸ n
 have q:a^3*(N*c)≠0:=fun D=>m (by rw[D,derivative_zero])
 have t:=l7a x _ m
 have e:=congrArg (Polynomial.rootMultiplicity x) f
 rw[rootMultiplicity_mul n,rootMultiplicity_C,zero_add,fOm _ _ k] at e
 rw[rootMultiplicity_mul q,fOm _ _ j] at t
 have E:=congrArg (Polynomial.rootMultiplicity x) g
 rw[rootMultiplicity_mul (mul_ne_zero o j),rootMultiplicity_eq_zero p,zero_add,
  rootMultiplicity_mul (mul_ne_zero w k)] at E
 omega
lemma lhI(a c N b d u f c' l r:L[X])(μ x:L)
  (v:μ≠0)(s:a≠0)(k:d≠0)(z:N.eval x≠0)(y:c.eval x≠0)
  (q:a.rootMultiplicity x%2=1)(n:C μ*b^4=(a^3*(N*c)).derivative)
  (e:u*a=d*b)(g:f≠0)(m:IsCoprime d r)
  (h:C μ*l^4=(f^3*(N*c')).derivative)(j:r*f=d*l):
  (X-C x)^a.rootMultiplicity x∣f:=by
 obtain⟨dx,eq⟩:=hPQ a c N b d u μ x v s k z y q n e
 have t:b≠0:=by
  intro w
  rw[w,rootMultiplicity_zero] at eq
  omega
 have A:u≠0:=by
  intro D
  rw[D,zero_mul] at e
  exact mul_ne_zero k t e.symm
 have o:=congrArg (Polynomial.rootMultiplicity x) e
 rw[rootMultiplicity_mul (mul_ne_zero A s),rootMultiplicity_mul (mul_ne_zero k t)] at o
 have p:=lS0 f c' N l d r μ x v g k dx m h j
 apply(le_rootMultiplicity_iff g).mp
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.uwa
open LG
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
lemma l5R(ι:F→+*L)(a d:F[X][X])(o:IsReduced a d)
  (G:Finset F)(c:∀ i:ℕ,(a.coeff i).natDegree< G.card)(z:F)(x:L)
  (v:((a.map (evalRingHom z)).map ι)≠0)
  (m:ℕ)(N:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)
  (n:m%2=1)(O:2<=m)
  (h:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι):
  ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 /\
  ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 /\
  ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0:=by
 let j:=Polynomial.mapRingHom ι
 let y:L[X]:=C x
 let t:L[X][X]:=X-C y
 have f:=lSZ ι a ((X-C x)^m) G c h
 have D:t^m∣a.map j:=by simpa only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using f
 obtain⟨r,ar⟩:=D
 have M:(a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
 have J:r.eval y≠0:=by
  intro H
  have q:=dvd_iff_isRoot.mpr H
  change t∣r at q
  have E:t^(m+1)∣a.map j:=by obtain⟨u,ur⟩:=q;exact⟨u,by rw[ar,ur,pow_succ];ring⟩
  have k:=_root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) E
  have l:(X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι:=by
   rw[<-M]
   simpa only[t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using k
  have e:=(le_rootMultiplicity_iff v).mpr l
  omega
 obtain⟨g,_,ag,ad⟩:=o.2.2
 have p:d*a.derivative=d.derivative*a:=by rw[ad,ag];ring
 have b:=congrArg (Polynomial.map j) p
 simp only[Polynomial.map_mul,<-derivative_map] at b
 have e:(d.map j).eval y=0:=l1s (a.map j) (d.map j) r y m n ar J b
 have s:t.eval y=0:=by simp[t]
 have A:t.derivative=1:=by simp[t,derivative_sub]
 have w:(a.map j).eval y=0:=by rw[ar,eval_mul,eval_pow,s,zero_pow (by omega),zero_mul]
 refine⟨w,?_,e⟩
 change (a.derivative.map j).eval y=0
 rw[<-derivative_map,ar,derivative_mul,derivative_pow,A,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
  eval_pow,eval_pow,s,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]
end ProximityPrize.SubmissionBinaryLower.uwa
namespace ProximityPrize.SubmissionBinaryLower.dhl
open ucq ubi ubw BE LG
open uf8 uck ucz
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority:=high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
noncomputable def cLp (e:K→+*L)(x:L):K[X][X]→+*L[X][X]:=
 (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))
end ProximityPrize.SubmissionBinaryLower.dhl
namespace ProximityPrize.SubmissionBinaryLower.MX
open ubi ubw ucq umc
section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP L 2]
local notation (priority:=high) "X" => Polynomial.X
noncomputable def u4j (e:K→+*L):
  BiPoly (Polynomial K) →+* BiPoly (Polynomial L):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))
lemma lN1(e:K→+*L)(d:K[X])(n:d.Monic)
  (f:Finset L)(split:d.map e=∏ a∈f,(X-C a))(b:ℕ)
  (Q:BiPoly (Polynomial K))
  (k: ∀ a∈f,alk a^(2*b)∣u4j e Q):
  umZ (d^(2*b))∣Q:=by
 classical
 let χ:K[X]→+*L[X]:=Polynomial.mapRingHom e
 have g:χ.comp C=C.comp e:=by ext u;simp[χ]
 have p:umZ ((d.map e)^(2*b))=amW (Function.Embedding.refl L) f b:=by
  rw[split,<-Finset.prod_pow]
  simp[umZ,amW,alk]
 have c:umZ ((d.map e)^(2*b))∣u4j e Q:=by
  rw[p]
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ h
   have o:IsUnit (i-j):=(sub_ne_zero.mpr h).isUnit
   have l:IsUnit (C i-C j):=by rw[<-map_sub];exact o.map C
   exact((isCoprime_X_sub_C_of_isUnit_sub l).map C).pow
  ·exact k
 change C (((d.map e)^(2*b)).map C)∣Q.map (Polynomial.mapRingHom χ) at c
 change C ((d^(2*b)).map C)∣Q
 rw[C_dvd_iff_dvd_coeff] at c ⊢
 intro j
 apply(map_dvd_map χ (Polynomial.map_injective e e.injective) ((n.pow _).map C)).mp
 have h:=c j
 rw[coeff_map] at h
 have m:(((d^(2*b)).map C).map χ)=(((d.map e)^(2*b)).map C):=by
  rw[Polynomial.map_map,g,<-Polynomial.map_map,Polynomial.map_pow]
 rw[m]
 exact h
end
section
open uck ucz Fa
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
lemma hJV(e:K→+*L)(p:Polynomial (Polynomial K))
  (x:L)(n l:ℕ):
  (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[Polynomial.map_add,map_add,coeff_add,hp,hq]
 | monomial j a=>
  induction a using Polynomial.induction_on' with
  | add a b ha hb=>simp only[map_add,Polynomial.map_add,coeff_add,ha,hb]
  | monomial i c=>
   simp only[Polynomial.map_monomial,
    Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
    taylor_coeff,hasseDeriv_monomial,eval_monomial]
   by_cases h:i=l
   ·subst l
    simp only[ite_true,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
   ·simp only[h,Ne.symm h,ite_false,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]
lemma hJU(e:K→+*L)(Q:BiPoly (Polynomial K))
  (x:L)(j n l:ℕ):
  ((((uiq x 0 (u4j e Q)).coeff j).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n:=by
 simpa [uiq,u4j,taylor_apply,coeff_map] using
  hJV e (Q.coeff j) x n l
end
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl sY Hv ujV lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
lemma l5T(a b:K[X])(u:a≠0):
  ∃ ρ:K[X],ρ.Monic/\(∀ x:L,((ρ.map jK).rootMultiplicity x<=1)) /\
  (∀ x:L,(ρ.map jK).eval x=0↔(a.map jK).rootMultiplicity x%2=1/\(b.map jK).eval x≠0):=by
 classical
 let t:=denominator a
 let g:=EuclideanDomain.gcd t b
 have y:t≠0:=(uta a u).1
 have H:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have G:g∣b:=EuclideanDomain.gcd_dvd_right _ _
 obtain⟨r,tr⟩:=H
 have w:g≠0:=fun z=>y (by simp[tr,z])
 have m:r≠0:=fun z=>y (by simp[tr,z])
 let c:=r.leadingCoeff⁻¹
 have D:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr m)
 let ρ:=C c*r
 have j:ρ.Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr m))
 have f (p:K[X])(n:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have k (x:L):(g.map jK).rootMultiplicity x+(r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2:=by
  have e:=congrArg (fun v:K[X]=>(v.map jK).rootMultiplicity x) tr
  simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (f g w) (f r m))] at e
  exact e.symm.trans (eiX jK a u x)
 have A:(jK c)≠0:=(_root_.map_ne_zero jK).mpr D
 have d (x:L):(ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x:=by
  simp only[ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr A) (f r m)),
   rootMultiplicity_C,zero_add]
 refine⟨ρ,j,(fun x=>by rw[d];have p:=k x;omega),?_⟩
 intro x
 change (ρ.map jK).IsRoot x↔_
 rw[<-rootMultiplicity_pos (f ρ j.ne_zero),d]
 have E:=k x
 constructor
 ·intro o
  have J:(g.map jK).eval x≠0:=fun z=>by have q:=(rootMultiplicity_pos (f g w)).mpr z;omega
  have N:(t.map jK).eval x=0:=by
   rw[tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (f r m)).mp o,mul_zero]
  refine⟨by omega,?_⟩
  intro s
  apply J
  dsimp only[g]
  rw[EuclideanDomain.gcd_eq_gcd_ab]
  simp[N,s]
 ·rintro⟨h,s⟩
  have M:(g.map jK).eval x≠0:=by
   intro z
   obtain⟨l,v⟩:=G
   apply s
   rw[v,Polynomial.map_mul,eval_mul,z,zero_mul]
  rw[rootMultiplicity_eq_zero M] at E
  omega
private lemma luR{F:Type*} [Field F] [IsAlgClosed F](r a:F[X])
  (j:r≠0)(h:a≠0)(b:∀ x:F,r.rootMultiplicity x<=1)
  (d:∀ x:F,r.eval x=0->a.eval x=0):r.natDegree<=a.natDegree:=by
 classical
 let R:=r.roots.toFinset
 let A:=a.roots.toFinset
 have g:R⊆A:=by
  intro x f
  exact Multiset.mem_toFinset.mpr ((mem_roots h).mpr (d x ((mem_roots j).mp (Multiset.mem_toFinset.mp f))))
 have l:=ujo r R (Finset.Subset.refl R)
 have m: ∑ x∈R,r.rootMultiplicity x <= ∑ x∈R,a.rootMultiplicity x:=by
  apply Finset.sum_le_sum
  intro x f
  have e:=(rootMultiplicity_pos h).mpr (d x ((mem_roots j).mp (Multiset.mem_toFinset.mp f)))
  exact(b x).trans e
 have k:=ujo a A (Finset.Subset.refl A)
 have c: ∑ x∈R,a.rootMultiplicity x <= ∑ x∈A,a.rootMultiplicity x:=
  Finset.sum_le_sum_of_subset_of_nonneg g (by intros;omega)
 omega
lemma l4C(D:kA)(d:D.gj 1=0):
  ∃ ρ:K[X],ρ.Monic/\ρ.natDegree<=(D.gj 2).natDegree/\(∀ x:L,(ρ.map jK).rootMultiplicity x<=1) /\
   u9X D ρ.natDegree /\
   ∀ x:L,(ρ.map jK).eval x=0->((D.gj 2).map jK).rootMultiplicity x%2=1 /\
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 obtain⟨E,count,each⟩:=l7g D d
 obtain⟨ρ,mon,simple,eq⟩:=l5T (D.gj 2) (jF*D.gj 0) D.GV
 have h:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.GV
 have a:ρ.natDegree<=(D.gj 2).natDegree:=by
  have j:=luR (ρ.map jK) ((D.gj 2).map jK) h g simple (by
   intro x b
   have o:=((eq x).mp b).1
   exact(rootMultiplicity_pos g).mp (by omega))
  simpa only[natDegree_map] using j
 have f:E⊆(ρ.map jK).roots.toFinset:=by
  intro x b
  obtain⟨o,HZ,c⟩:=each x b
  apply Multiset.mem_toFinset.mpr
  apply(Polynomial.mem_roots h).mpr
  apply(eq x).mpr
  refine⟨o,?_⟩
  rw[Polynomial.map_mul,eval_mul]
  apply mul_ne_zero _ c
  unfold jF
  rw[Polynomial.map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Ne.symm (HZ i))
 have k:=(Finset.card_le_card f).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
 rw[natDegree_map] at k
 obtain⟨B,budget,tax,common⟩:=count
 refine⟨ρ,mon,a,simple,⟨B,budget,by omega,common⟩,?_⟩
 intro x b
 obtain⟨o,n⟩:=(eq x).mp b
 rw[Polynomial.map_mul,eval_mul] at n
 refine⟨o,?_,right_ne_zero_of_mul n⟩
 rintro i rfl
 have e:=Hv.ujw i
 apply left_ne_zero_of_mul n
 rw[eval_map_apply,e,map_zero]
end
section
open ubl udD ucZ lY ucb ujV
open ukA (uep)
open ubi ubw LG sY ucK Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
lemma hSE(p:K[X][X])(z:K)(x:L):
  ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
  ((p.map (evalRingHom z)).map jK).eval x:=by
 have a:(p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
   (p.map (evalRingHom z)).map jK:=by
  apply Polynomial.ext
  intro i
  simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
 rw[<-a]
 have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x)
 simpa only[Polynomial.coe_evalRingHom,eval_C] using h.symm
lemma Hz.fpE{a b:I->K}{q:ℕ}{f:Model a b q}
  {z:K}{p:K[X]}{A:Finset I}(h:Hz f z p A):
  h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z):=by
 have d:h.D.f1.coeff 0=h.D.gj 0:=by simpa only[Fin.val_zero,Nat.mul_zero] using h.D.ukh 0
 have c:h.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-h.aed]
  unfold lY.kA.f1
  rfl
 rw[<-d,c]
 simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
lemma dsy{J M:I->K}{q:ℕ}{f:Model J M q}
  (hq:q=1\/q=2)(S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (b: ∀ z∈S,Hz f z (P z) (Az z)){c l:K}(e:c∈S)(y:l∈S)
  (R:c≠l)(O:ami (b c e))
  (w:ujF.aUK f)(n:bl6 f c)
  (A:(b c e).D.gj 1=0)(r:2*(f.WF-5242874)< S.card)
  (W:mixed q f.F+(f.WF-5242874)/3<S.card)
  (d:K[X][X])(Q:IsReduced ((f.F.coeff 1).coeff 4) d):
  let D:=(b c e).D
  ∃ ρ:K[X],ρ.Monic/\ρ.natDegree<=(D.gj 2).natDegree /\
   (∀ x:L,(ρ.map jK).rootMultiplicity x<=1) /\
   u9X D ρ.natDegree /\
   ∀ x:L,(ρ.map jK).eval x=0 ->
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0 /\
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 /\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 /\
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 /\
    (d.map (Polynomial.mapRingHom jK)).eval (C x)=0:=by
 classical
 let h:=b c e
 let a:=(f.F.coeff 1).coeff 4
 obtain⟨ρ,mon,bounded,simple,count,good⟩:=l4C h.D A
 obtain⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,XA,_⟩:=
  l53 hq S P Az b e y R O w n A r
 let t: ↥S:=⟨c,e⟩
 let G:Finset K:=((Finset.univ:Finset (↥S)) \ E).image Subtype.val
 have p:G.card=S.card-E.card:=by
  rw[show G=((Finset.univ:Finset (↥S)) \ E).image Subtype.val from rfl,
   Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_univ,Fintype.card_coe]
 have H:mixed q f.F< G.card:=by rw[p];omega
 have μn:jK (jF.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have j (z:↥S):((b z.val z.property).D.gj 2).map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (b z.val z.property).D.GV
 refine⟨ρ,mon,bounded,simple,count,?_⟩
 intro x hx
 obtain⟨odd,away,cx⟩:=good x hx
 have nx:(jF.map jK).eval x≠0:=u0m x away
 let m:=((h.D.gj 2).map jK).rootMultiplicity x
 have T:2<=m:=by
  have N:=(hPQ _ _ _ _ _ _ _ x μn (j t) gn nx cx odd (der t) (rep t)).2
  change 4*_+1=3*m at N
  omega
 have o (z':K)(hz:z'∈G):(X-C x)^m∣(a.map (evalRingHom z')).map jK:=by
  obtain⟨s,hs,rs⟩:=Finset.mem_image.mp hz
  subst z'
  have hh:s∉E:=(Finset.mem_sdiff.mp hs).2
  dsimp only[a]
  rw[<-(b s.val s.property).cN7]
  exact lhI _ _ _ _ _ _ _ _ _ _ _ x μn (j t) gn nx cx odd
   (der t) (rep t) (j s) (XA s hh) (der s) (rep s)
 have k:h.D.gj 2=a.map (evalRingHom c):=h.cN7
 have em:((a.map (evalRingHom c)).map jK).rootMultiplicity x=m:=by rw[<-k]
 have un:((a.map (evalRingHom c)).map jK)≠0:=by rw[<-k];exact j t
 have U:=l5R jK a d Q G (fun i=>(eel f.F q _ 1 4 i le_rfl).trans_lt H)
  c x un m em odd T o
 have nz:((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0:=by
  intro z
  have V:=hSE ((f.F.coeff 1).coeff 0) c x
  rw[z,eval_zero,<-Hz.fpE h] at V
  exact cx V.symm
 exact⟨away,cx,nz,U⟩
end
section
open ubl ukA ubi ubw ucZ lY
open ucb ujV LG ucK Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
lemma dsz{v w:I->K}{q:ℕ}{f:Model v w q}
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)(d:∀ z∈S,Hz f z (P z) (Az z))
  (g:K){p:K[X]}{l:Finset I}(base:Hz f g p l)
  (J:(f.F.coeff 1).coeff 2=0)
  (r:K[X])(M:r.Monic)
  (roots:∀ x:L,(r.map jK).eval x=0->((base.D.gj 0).map jK).eval x≠0 /\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0):
  ∃ jR:Finset K,jR.card<=r.natDegree*mixed q f.F /\
   ∀ z∈S,z∉jR->IsCoprime r (((ubu f.F z).coeff 1).eval (P z)):=by
 classical
 let c:=(f.F.coeff 1).coeff 0
 let a:=(f.F.coeff 1).coeff 4
 let E:=(r.map jK).roots.toFinset
 let b (x:L):=S.filter fun z=>((c.map (evalRingHom z)).map jK).eval x=0
 have N:(r.map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr M.ne_zero
 have u (x:L)(hx:x∈E):(r.map jK).eval x=0:=(mem_roots N).mp (Multiset.mem_toFinset.mp hx)
 have G (x:L)(hx:x∈E):(b x).card<=mixed q f.F:=by
  by_contra! h
  have k (n:ℕ):(c.coeff n).natDegree<(b x).card:=
   (eel f.F q _ 1 0 n le_rfl).trans_lt h
  have T (z:K)(A:z∈b x):X-C x∣(c.map (evalRingHom z)).map jK:=
   dvd_iff_isRoot.mpr (Finset.mem_filter.mp A).2
  have H:=lu4 jK c (X-C x) (b x) k T g
  apply(roots x (u x hx)).1
  rw[Hz.fpE base]
  exact dvd_iff_isRoot.mp H
 let jR:=E.biUnion b
 have j:jR.card<=r.natDegree*mixed q f.F:=by
  have n:=Finset.card_biUnion_le (s:=E) (t:=b)
  have U:=Finset.sum_le_sum G
  have V:E.card<=r.natDegree:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[natDegree_map]))
  exact n.trans (U.trans (by simpa only[Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) V))
 refine⟨jR,j,?_⟩
 intro z A m
 let e:=d z A
 have o:e.D.gj 1=0:=by rw[e.cqT,J,Polynomial.map_zero]
 apply(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr
 intro x
 simp only[aeval_def,eval₂_eq_eval_map]
 by_cases hx:(r.map jK).eval x=0
 ·right
  have y:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots N).mpr hx)
  have Q:((c.map (evalRingHom z)).map jK).eval x≠0:=by
   intro W
   exact m (Finset.mem_biUnion.mpr ⟨x,y,Finset.mem_filter.mpr ⟨A,W⟩⟩)
  have O:((e.D.gj 2).map jK).eval x=0:=by
   rw[e.cN7,<-hSE,(roots x hx).2,eval_zero]
  have R:e.D.f1=(ubu f.F z).coeff 1:=by
   rw[<-e.aed]
   unfold kA.f1
   rfl
  rw[<-R,eg1 e.D o,eval_add,eval_mul,eval_C,eval_C,
   Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,O,zero_mul,zero_add,
   Hz.fpE e]
  exact Q
 ·exact Or.inl hx
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz DG
open umc up3 ujb LA
open ukL Sc ucZ
open BE LG MX ueP sY uf8
open ucb ubQ lY ujV
open dhl Fa Fe.Gl BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
section ExteriorTestsSlope2
variable {K₀:Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T:ℕ}
abbrev uwS(b J s cap deg:ℕ):=
 Σ h:Fin b,Fin (J+3*s+2*h.val+1)×Fin (cap+1)×Fin deg
noncomputable def u0J (F:ContactPoly (Polynomial K₀))(a:K₀[X])(b J cap:ℕ):
  afD K₀ w W s q T→ₗ[K₀] (uwS b J s cap a.natDegree->K₀):=
 LinearMap.pi fun⟨h,j,l,i⟩=>
  (lcoeff K₀ i.val).comp ((modByMonicHom a).comp ((hasseDeriv (2*h.val)).comp
   (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
    (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (l43 F))))))
lemma lNU(F:ContactPoly (Polynomial K₀))(a:K₀[X])(d:a.Monic)
  (b J cap:ℕ)(u:afD K₀ w W s q T)(k:u0J F a b J cap u=0)
  {h j l:ℕ}(e:h<b)(g:j<=J+3*s+2*h)(m:l<=cap):
  a∣hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l):=by
 by_cases c:a=1
 ·rw[c];exact one_dvd _
 apply(modByMonic_eq_zero_iff_dvd d).mp
 ext i
 rw[coeff_zero]
 by_cases f:i < a.natDegree
 ·exact congrFun k ⟨⟨h,e⟩,⟨j,Nat.lt_succ_of_le g⟩,⟨l,by omega⟩,⟨i,f⟩⟩
 ·exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ d c).trans_le (by omega))
lemma lNW{a:Type*} [Field a](e:K₀ →+* a)
  (F:ContactPoly (Polynomial K₀))(c:K₀[X])(k:c.Monic)(b J cap:ℕ)
  (u:afD K₀ w W s q T)(m:u0J F c b J cap u=0)
  {h j l:ℕ}(d:h<b)(f:j<=J+3*s+2*h)(g:l<=cap)
  {x:a}(n:(c.map e).eval x=0):
  (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0:=by
 obtain⟨v,hv⟩:=lNU F c k b J cap u m d f g
 rw[taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,n,zero_mul]
lemma dsf(b J s cap deg:ℕ):
  Fintype.card (uwS b J s cap deg) =
  (∑ h:Fin b,(J+3*s+2*h.val+1))*(cap+1)*deg:=by
 simp only[uwS,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 simp only[Finset.sum_mul,Nat.mul_assoc]
private lemma lN4{R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,Polynomial.map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma lNV{c:Type} [Field c] [CharP c 2]{H:ℕ}
  (e:K₀ →+* c)(F:ContactPoly (Polynomial K₀))(d:K₀[X])(m:d.Monic)
  (b J:ℕ)(u:afD K₀ w W s q T)(o:0<w)(height:ucK.mixed q F<=H)
  (n:u0J F d b J (T+s*H) u=0){x:c}(p:(d.map e).eval x=0)
  {h j:ℕ}(g:h<b)(k:j<=J+3*s+2*h):
  ((uiq x 0 (u4j e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0:=by
 ext l
 rw[coeff_zero,hJU]
 by_cases f:l<=T+s*H
 ·exact lNW e F d m b J (T+s*H) u n g k f p
 ·have r:(Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0:=by
   ext a
   rw[coeff_zero,lN4]
   by_contra t
   have z:=DG.uv9 F (source q T u) q H T s height
    (unI o u).2.2.2 a j l t
   simp only[zero_mul,zero_add,one_mul] at z
   omega
  rw[r,Polynomial.map_zero,map_zero,coeff_zero]
end ExteriorTestsSlope2
section TightJetCap1
private def ulP{R:Type*} [CommRing R](p:R[X][X])(n:ℕ):Prop:=
 ∀ (i j:ℕ),n+i<j->(p.coeff j).coeff i=0
private lemma lY0{R:Type*} [CommRing R]{p q:R[X][X]}{n:ℕ}
  (a:ulP p n)(b:ulP q n):ulP (p+q) n:=by
 intro i j e;simp only[coeff_add,a i j e,b i j e,zero_add]
private lemma u7X{R:Type*} [CommRing R]{p q:R[X][X]}{m n:ℕ}
  (f:ulP p m)(g:ulP q n):ulP (p*q) (m+n):=by
 intro i j e
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro c a
 have l:=Finset.HasAntidiagonal.mem_antidiagonal.mp a
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro k b
 have d:=Finset.HasAntidiagonal.mem_antidiagonal.mp b
 by_cases h:m+k.1<c.1
 ·rw[f _ _ h,zero_mul]
 ·rw[g _ _ (by omega),mul_zero]
private lemma ef9{R:Type*} [CommRing R]{p:R[X][X]}{n:ℕ}
  (b:ulP p n)(k:ℕ):ulP (p^k) (k*n):=by
 induction k with
 | zero=>
  intro i j c
  have a:j≠0:=by omega
  have e:(1:R[X][X]).coeff j=0:=coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero a)
  rw[pow_zero,e,coeff_zero]
 | succ k ih=>rw[pow_succ,Nat.succ_mul];exact u7X ih b
private lemma hy7{R:Type*} [CommRing R]{p:R[X][X]}{m n:ℕ}
  (a:ulP p m)(h:m<=n):ulP p n:=by
 intro i j e;exact a _ _ (by omega)
private lemma uA2D{R:Type*} [CommRing R](p:R[X]):ulP (C p:R[X][X]) 0:=by
 intro i j h
 have e:j≠0:=by omega
 simp[coeff_C,e]
private lemma gad{R:Type*} [CommRing R]:ulP (X:R[X][X]) 1:=by
 intro i j h
 have e:j≠1:=by omega
 simp[coeff_X,Ne.symm e]
private lemma hy9{R ι:Type*} [CommRing R](s:Finset ι)(p:ι->R[X][X])(n:ℕ)
  (h: ∀ a∈s,ulP (p a) n):ulP (∑ a∈s,p a) n:=by
 intro i j b
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero (fun a c=>h a c i j b)
private lemma lY1{R:Type*} [CommRing R](A a j:R[X][X])(c:R[X])
  (J s d e k:ℕ)(g:ulP A 4)(f:ulP a 2)(b:ulP j 3)
  (m:e=d-J)(l:d<=J+s)(o:k+e<=s)(n:k+e<=d):
  ulP (C c*j^e*A^k*a^(s-e-k)*(X:R[X][X])^(d-e-k)) (J+3*s):=by
 have h:=u7X (u7X (u7X (u7X (uA2D c) (ef9 b e))
  (ef9 g k)) (ef9 f (s-e-k))) (ef9 gad (d-e-k))
 apply hy7 h
 simp only[zero_add,Nat.mul_one]
 omega
private lemma hOw{R:Type*} [CommRing R](F G H:R[X])(n m:ℕ)
  (j:G.natDegree<=n)(f:H.natDegree<=m)(e:F.natDegree<=1):
  resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m:=by
 let g:=G.natDegree
 let h:=H.natDegree
 have d:n=g+(n-g):=by dsimp only[g];omega
 have c:m=h+(m-h):=by dsimp only[h];omega
 have a:n+m=(g+h)+((n-g)+(m-h)):=by dsimp only[g,h];omega
 have b:=resultant_mul_right F G H 1 e
 rw[a,resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,b]
 rw[d,resultant_add_right_deg _ _ _ _ _ (by rfl:G.natDegree<=g)]
 rw[c,resultant_add_right_deg _ _ _ _ _ (by rfl:H.natDegree<=h)]
 simp only[<- d,<- c,pow_add]
 ring
private lemma l9s{R:Type*} [CommRing R](F H:R[X])(n:ℕ)
  (a:H.natDegree<=1)(b:F.natDegree<=1):
  resultant F (H^n) 1 n=(resultant F H 1 1)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,hOw F (H^n) H n 1 ((natDegree_pow_le_of_le n a).trans (by simp)) a b,
   ih,pow_succ]
private lemma lvD{R:Type*} [CommRing R](G:R[X][X])(d k:ℕ)(h:avb d G):
  G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k):=by
 rw[C_mul_X_pow_eq_monomial]
 apply Polynomial.ext
 intro j
 by_cases e:j=d-k
 ·subst j;simp
 ·rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]
private lemma lvE{R:Type*} [CommRing R](G:R[X][X])(d k:ℕ)
  (h:avb d G)(a:d<k):G.coeff k=0:=by
 apply Polynomial.ext
 intro j
 rw[h _ _ (by omega),coeff_zero]
private lemma l2w{R B:Type*} [CommRing R] [CommRing B](φ:R →+* B)
  (G:R[X][X])(d:ℕ)(h:avb d G):avb d (G.map (Polynomial.mapRingHom φ)):=by
 intro k j e
 simp only[coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]
private lemma mks{R:Type*} [CommRing R] [CharP R 2](F:R[X][X][X])
  (a b:R[X]):resultant F (apj a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1:=by
 rw[unr]
 simp[Finset.sum_range_succ,apj,coeff_mul_X,add_comm]
private lemma l2x{R B:Type*} [CommRing R] [CommRing B](φ:R →+* B)(a b:R):
  (apj a b).map (Polynomial.mapRingHom φ)=apj (φ a) (φ b):=by
 simp only[apj,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom]
private lemma mkA{R:Type*} [CommRing R] [CharP R 2]
  (F G:R[X][X][X])(a b:R[X])(J s d e:ℕ)
  (g:F.natDegree<=1)(p:G.natDegree<=s-e)(f:avb (d-e) G)
  (q:e=d-J)(t:e<=s)(ds:d<=J+s)
  (o:ulP (F.coeff 0) 4)(n:ulP (F.coeff 1) 2)
  (m:ulP (C a*F.coeff 0+C b*X*F.coeff 1) 3):
  ulP (resultant F (apj a b^e*G) 1 s) (J+3*s):=by
 classical
 let c:=apj a b
 have l:c.natDegree<=1:=by
  dsimp only[c,apj]
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·exact(natDegree_C_mul_le _ _).trans natDegree_X_le
  ·rw[natDegree_C];decide
 have v:(c^e).natDegree<=e:=(natDegree_pow_le_of_le e l).trans (by simp)
 change ulP (resultant F (c^e*G) 1 s) _
 have h:=hOw F (c^e) G e (s-e) v p g
 rw[Nat.add_sub_of_le t] at h
 rw[h,l9s F c e l g,show resultant F c 1 1=_ from mks F a b,
  unr,Finset.mul_sum]
 apply hy9
 intro k u
 have x:k<=s-e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp u)
 by_cases w:k<=d-e
 ·rw[lvD G _ _ f]
  have r:=lY1 (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
   ((G.coeff k).coeff (d-e-k)) J s d e k o n m q ds (by omega) (by omega)
  convert r using 1<;>ring
 ·rw[lvE G _ _ f (by omega),zero_mul,zero_mul,mul_zero]
  intro i j _;simp
private lemma l5F{R F:Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
  (φ:F[X][X] →+* R[X])(f:R[X][X][X])(a:F[X][X])(w W s q T J:ℕ)(n:0<w)
  (u:SU w W s q T J a.natDegree (TS a)->F)
  (c:f.natDegree<=1)(j:ulP (f.coeff 0) 4)(h:ulP (f.coeff 1) 2)
  (g:ulP (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 3):
  ulP (resultant f ((aLk a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s):=by
 classical
 let e:=bie w W s q T J a.natDegree (TS a)
 let r:e->ℕ:=fun d=>jS J d.val.val
 let B (d:e):=(aUE a w W s q T J u d).map (Polynomial.mapRingHom φ)
 let H (d:e):=apj (φ a) (φ a.derivative)^(r d)*B d
 have k (d:e):ulP (resultant f (H d) 1 s) (J+3*s):=by
  obtain⟨_,sl,_,_⟩:=unI n
   (LG.extend w (W-tax w a.natDegree J d.val.val) (s-jS J d.val.val) q
    (T-jS J d.val.val*(q+TS a)) (d.val.val-jS J d.val.val) (fun i=>u ⟨d,i⟩))
  have m:=hIJ n (fun i=>u ⟨d,i⟩)
  change avb (d.val.val-r d) (aUE a w W s q T J u d) at m
  change (aUE a w W s q T J u d).natDegree<=s-r d at sl
  have l:=d.property.2.1
  change r d<=s at l
  exact mkA f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) c
   (natDegree_map_le.trans sl) (l2w φ _ _ m) rfl l
   (by dsimp only[r,jS] at l;omega) j h g
 have o:(aLk a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d:e,H d:=by
  change (∑ d:e,apj a a.derivative^(r d)*aUE a w W s q T J u d).map _=_
  simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,l2x,H,B]
 rw[o]
 have b:resultant f (∑ d:e,H d) 1 s = ∑ d:e,resultant f (H d) 1 s:=by
  simp only[unr,finsetSum_coeff,Finset.sum_mul]
  rw[Finset.sum_comm]
 rw[b]
 exact hy9 _ _ _ (fun d _=>k d)
private lemma hG6(e:K →+* L)(x:L)(p:K[X][X]):
  (cLp e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 0=_
 rw[taylor_coeff_zero,Polynomial.coe_mapRingHom]
private lemma loR(e:K →+* L)(x:L)(p:K[X][X]):
  (cLp e x p).coeff 1=(p.derivative.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 1=_
 rw[taylor_coeff,hasseDeriv_one,Polynomial.coe_mapRingHom,derivative_map]
private lemma mF5(F:ContactPoly (Polynomial K))(e:F.natDegree<=1)
  (c:contactDeriv F=0):(F.coeff 1).coeff 1=0/\(F.coeff 1).coeff 3=0:=by
 have d:=(hHF F e c).1
 have b:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 0) d
 have a:=congrArg (fun p:BiPoly (Polynomial K)=>p.coeff 2) d
 simp only[coeff_derivative,coeff_zero] at b a
 constructor
 ·simpa using b
 ·have cast:((2:ℕ):K[X][X])+1=1:=by rw[Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
  rw[cast,mul_one] at a
  exact a
lemma mGJ(e:K →+* L)(x:L)(F:ContactPoly (Polynomial K))
  (d:K[X][X])(E:IsReduced ((F.coeff 1).coeff 4) d)
  (t:F.natDegree<=1)(A:contactDeriv F=0)(G:(F.coeff 0).natDegree<=5)
  (H:(F.coeff 1).natDegree<=4)(D:(F.coeff 1).coeff 2=0)
  (m:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 /\
      (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 /\
      (d.map (Polynomial.mapRingHom e)).eval (C x)=0)
  (w W s q T J:ℕ)(U:1<w)(u:afD K w W s q T)
  (cap:(alI (ajt d) (source q T u)).natDegree<=J):
  ulP ((resultant F (source q T u) 1 s).map (cLp e x)) (J+3*s):=by
 let φ:=cLp e x
 let f:=F.map (Polynomial.mapRingHom φ)
 have a (k n:ℕ):((f.coeff k).coeff n).coeff 0 =
   ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,hG6]
 have g (k n:ℕ):((f.coeff k).coeff n).coeff 1 =
   ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,loR]
 have b (k:ℕ):(f.coeff k).natDegree<=(F.coeff k).natDegree:=by
  change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree<=_
  simp only[coeff_map,Polynomial.coe_mapRingHom]
  exact natDegree_map_le
 obtain⟨one,three⟩:=mF5 F t A
 have O (j:ℕ)(small:4<j):((f.coeff 0).coeff j).coeff 0=0:=by
  by_cases h:5<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((b 0).trans_lt (G.trans_lt h)),coeff_zero]
  ·have z:j=5:=by omega
   rw[z,a,hHH F t A]
   exact m.2.1
 have M (j:ℕ)(small:0<j):((f.coeff 1).coeff j).coeff 0=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((b 1).trans_lt (H.trans_lt h)),coeff_zero]
  ·rw[a]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[D]
   ·simp[three]
   ·exact m.1
 have N (j:ℕ)(small:0<j):((f.coeff 1).coeff j).coeff 1=0:=by
  by_cases h:4<j
  ·rw[coeff_eq_zero_of_natDegree_lt ((b 1).trans_lt (H.trans_lt h)),coeff_zero]
  ·rw[g]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   ·simp[one]
   ·simp[D]
   ·simp[three]
   ·exact m.2.1
 have y:ulP (f.coeff 0) 4:=by
  intro i j P
  cases i with
  | zero=>exact O j (by omega)
  | succ i'=>
   rw[coeff_eq_zero_of_natDegree_lt ((b 0).trans_lt (G.trans_lt (by omega))),coeff_zero]
 have o:ulP (f.coeff 1) 2:=by
  intro i j P
  match i with
  | 0=>exact M j (by omega)
  | 1=>exact N j (by omega)
  | i'+2=>
   rw[coeff_eq_zero_of_natDegree_lt ((b 1).trans_lt (H.trans_lt (by omega))),coeff_zero]
 have r:(φ d).coeff 0=0:=(hG6 e x d).trans m.2.2
 have l:ulP (C (φ d)*f.coeff 0+C (φ d.derivative)*X*f.coeff 1) 3:=by
  apply lY0
  ·intro i j P
   rw[coeff_C_mul]
   match i with
   | 0=>rw[mul_coeff_zero,r,zero_mul]
   | 1=>
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_succ]
    simp only[Finset.Nat.antidiagonal_zero,Finset.sum_singleton,r,zero_mul,zero_add,O j (by omega),mul_zero]
   | i'+2=>
    rw[coeff_eq_zero_of_natDegree_lt ((b 0).trans_lt (G.trans_lt (by omega))),mul_zero,coeff_zero]
  ·exact hy7 (u7X (u7X (uA2D (φ d.derivative)) gad) o) (by decide)
 obtain⟨ci,cs,cw,ct⟩:=unI (show 0<w by omega) u
 obtain⟨v,ve⟩:=ejt E.1 E.2.1 w W s q T J U (source q T u) ci cw cs ct cap
 have c:=l5F φ f d w W s q T J (by omega) v (natDegree_map_le.trans t) y o l
 rw[ve] at c
 have Q:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L))
  F (source q T u) 1 s (Polynomial.mapRingHom (cLp e x))
 exact(congrArg (fun p:L[X][X][X]=>ulP p (J+3*s)) Q).mp c
end TightJetCap1
section DescentAndCapture
private lemma lN2(r:K[X])(b:r.Monic)
  (a: ∀ x:L,(r.map jK).rootMultiplicity x<=1):
  r.map jK = ∏ x∈(r.map jK).roots.toFinset,(X-C x):=by
 classical
 let p:=r.map jK
 have c:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
  intro x
  rw[count_roots];exact a x)
 change p=(p.roots.toFinset.val.map (fun x:L=>X-C x)).prod
 rw[Multiset.toFinset_val,Multiset.dedup_eq_self.mpr c]
 exact(IsAlgClosed.splits p).eq_prod_roots_of_monic (b.map _)
private lemma mmN(x:L)(Q:BiPoly (Polynomial K))(n j:ℕ):
  ((uiq x 0 (u4j jK Q)).coeff j).coeff n =
  ((Q.map (cLp jK x)).coeff j).coeff n:=by
 apply Polynomial.ext
 intro l
 rw[hJU]
 rw[coeff_map]
 change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
 exact(hJV jK (Q.coeff j) x n l).symm
lemma dsx{w y:I->K}{q:ℕ}(f:Model w y q)
  (k:K[X][X])(N:IsReduced ((f.F.coeff 1).coeff 4) k)(M:(f.F.coeff 1).coeff 2=0)
  (W s T J b:ℕ)
  (ρ:K[X])(l:ρ.Monic)(m: ∀ x:L,(ρ.map jK).rootMultiplicity x<=1)
  (v: ∀ x:L,(ρ.map jK).eval x=0 ->
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 /\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 /\
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 /\
    (k.map (Polynomial.mapRingHom jK)).eval (C x)=0)
  (u:afD K wY W s q T)
  (cap:(alI (ajt k) (source q T u)).natDegree<=J)
  (n:u0J f.F ρ b J (T+s*mixed q f.F) u=0):
  umZ (ρ^(2*b))∣resultant f.F (source q T u) 1 s:=by
 classical
 let G:=source q T u
 let Q:=resultant f.F G 1 s
 let e:=Polynomial.mapRingHom jK
 let g:=bmF e f.F
 let a:=bmF e G
 have O:=unI (wY:=wY) (by decide) u
 have E:g.natDegree<=1:=by
  dsimp only[g,bmF,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans f.slope.le
 have U:a.natDegree<=s:=by
  dsimp only[a,bmF,Polynomial.coe_mapRingHom]
  exact natDegree_map_le.trans O.2.1
 have r:contactDeriv g=0:=by rw[<- hBb,f.invariant,map_zero]
 have t:contactDeriv a=0:=by
  change contactDeriv (bmF e G)=0
  rw[<- hBb,show contactDeriv G=0 from O.1,map_zero]
 have c:resultant g a 1 s=u4j jK Q:=by
  exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 s
   (u4j jK)
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr l.ne_zero
 apply lN1 jK ρ l (ρ.map jK).roots.toFinset
  (lN2 ρ l m) b
 intro x hx
 have z:(ρ.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
 obtain⟨un,van⟩:=v x z
 have d: ¬C ((X:L[X][X])-C (C x))∣g.coeff 1:=by
  intro p
  rw[C_dvd_iff_dvd_coeff] at p
  have D:=p 0
  have P:=dvd_iff_isRoot.mp D
  apply un
  change ((g.coeff 1).coeff 0).eval (C x)=0 at P
  simpa only[g,bmF,Polynomial.coe_mapRingHom,coeff_map,e] using P
 have o:=mGJ jK x f.F k N f.slope.le f.invariant (f.degree 0) f.quartic.le M van
  wY W s q T J (by decide) u cap
 let A:=resultant g a 1 s
 rw[<- c]
 apply ut1.egr g a x 0 b s A.natDegree 0 E U r t d
 ·change A.natDegree<=A.natDegree+4*s;omega
 ·intro i j h;omega
 ·intro i V j _ _
  rw[c]
  by_cases H:j<=J+3*s+2*i
  ·exact lNV jK f.F ρ l b J u (by decide) le_rfl n z V H
  ·rw[mmN]
   exact o (2*i) j (by omega)
end DescentAndCapture
end ProximityPrize.SubmissionBinaryLower.uzs
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open LA Sc
open MX ucb
open LG BE sY
open ubx (linePow udz)
open ueK (exceptional)
open udj (regular three)
open udD (G_val)
open uzs
open Fa Fe.Gl
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uoj
end
end UnitGroupOfZeroMiddleHybridDebt6407
section UnitBlockZ50Capture
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open Sf LA MX
open KW (TB)
open ueK (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def usa(s J T H a d:ℕ):ℤ:=
 ∑ i∈Finset.range a,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))
def unv(p:Do)(q H:ℕ)(c:Fin 6):ℤ:=
 if c=2 then usa p.s (p.J+p.s) (q*p.seed) H p.u 4 else
 if c=4 then usa p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0
def uxv(p:Do)(q H:ℕ)(n:Fin 6->ℕ):ℤ:=
 ∑ c,(n c:ℤ)*(bcA p q H c+ay7 p q H c+unv p q H c)
lemma mK0(s J T H a d:ℕ)(c:H<=T)(b:d<=J):
  (∑ i:Fin a,(((ugH s J T H i.val).card:ℤ)-(ugN s J T H d i.val).card))<=
   usa s J T H a d:=by
 unfold usa
 rw[<-Fin.sum_univ_eq_sum_range]
 apply Finset.sum_le_sum
 intro i _
 unfold ugH ugN
 rw[ar8,ar8]
 have h:H<=T+i.val*H:=c.trans (Nat.le_add_right ..)
 have j:d<=J+5*i.val:=b.trans (Nat.le_add_right ..)
 push_cast [Nat.cast_sub h,Nat.cast_sub j]
 have e:0<=((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
 nlinarith only[e]
private lemma hHe{a b:I->K}{q:ℕ}(f:Model a b q)(i:I)(cap:f.k i<=3):
  i∈bhi f↔aza f i=1\/aza f i=3:=by
 interval_cases k:f.k i<;>by_cases c:exceptional f i<;>simp[bhi,aza,k,c]
private lemma lpC{a b:I->K}{q:ℕ}(f:Model a b q)(i:I)(cap:f.k i<=3):
  i∈bcq f↔aza f i=2\/aza f i=4:=by
 interval_cases k:f.k i<;>by_cases c:exceptional f i<;>simp[bcq,aza,k,c]
private lemma lpD{c d:I->K}{q:ℕ}(f:Model c d q)(i:I)
  (cap:f.k i<=3)(e:i∈bcq f):
  (aza f i=2/\aOW f i=4)\/(aza f i=4/\aOW f i=1):=by
 have h:=(Finset.mem_filter.mp e).2
 rcases h.1 with a|b
 ·exact Or.inl ⟨by simp[aza,a,h.2],by simp[aOW,a]⟩
 ·exact Or.inr ⟨by simp[aza,b,h.2],by simp[aOW,b]⟩
private lemma llc{J:Type*} [Fintype J](a b:J->ℕ):
  ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
 simp only[Nat.cast_sum,Finset.sum_sub_distrib]
lemma dsw{N O:I->K}{q:ℕ}(p:Do)(f:Model N O q)
  (cap: ∀ i,f.k i<=3)(H:ℕ)(Q:H<=q*p.seed)(u:4<=p.J+p.s)
  (x: ∀ i,q*(p.s+2*primary p f i)<=q*p.seed+1)
  (y: ∀ i,q*(p.s-1+2*(primary p f i-f.k i))<=q*p.seed-H+1):
  let T:=q*p.seed
  let R:= ↥(bhi f)
  let E:= ↥(bcq f)
  ((∑ i,Fintype.card (FC (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (FC (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
   (∑ r:R,Fintype.card (DG.aap (bcB p f r.val) p.s (abw p f r.val) p.J q
    (T+p.s*H)):ℕ)+
   Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=>abw p f e.val))-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=>abw p f e.val) (fun e=>aOW f e.val)) <=
   uxv p q H (aEQ f):=by
 classical
 let T:=q*p.seed
 let j:=bhi f
 let g:=bcq f
 let R:= ↥j
 let E:= ↥g
 have G (i:I):
   (Fintype.card (FC (primary p f i) p.s q T):ℤ)-
    Fintype.card (FC (primary p f i-f.k i) (p.s-1) q (T-H))=bcA p q H (aza f i):=by
  have A:=TB (primary p f i) p.s q T (x i)
  have B:=TB (primary p f i-f.k i) (p.s-1) q (T-H) (y i)
  obtain⟨k,_,pri⟩:=b9L p f i (cap i)
  unfold bcA
  rw[k,pri]
  dsimp only[T] at A B ⊢
  zify [Q] at A B
  omega
 have M (i:I)(l:i∈j):
   (Fintype.card (DG.aap (bcB p f i) p.s (abw p f i) p.J q (T+p.s*H)):ℤ)=
    ay7 p q H (aza f i):=by
  have d:=(hHe f i (cap i)).mp l
  obtain⟨o,m,pri⟩:=b9L p f i (cap i)
  unfold ay7 bcB
  rw[ite_eq_left d,m,pri,<-o]
  rcases d with P|P<;>simp[P,bOm,T]
 have w (i:I)(l:i∉j):ay7 p q H (aza f i)=0:=by
  exact ite_eq_right (fun h=>l ((hHe f i (cap i)).mpr h))
 have z (i:I)(l:i∈g):
   usa p.s (p.J+p.s) T H (abw p f i) (aOW f i)=unv p q H (aza f i):=by
  obtain⟨_,m,_⟩:=b9L p f i (cap i)
  rcases lpD f i (cap i) l with ⟨a,b⟩|⟨a,b⟩<;>
   rw[<-m,a,b]<;>simp[unv,aAS,T]
 have v (i:I)(l:i∉g):unv p q H (aza f i)=0:=by
  have C: ¬(aza f i=2\/aza f i=4):=
   fun h=>l ((lpC f i (cap i)).mpr h)
  simp[unv,(not_or.mp C).1,(not_or.mp C).2]
 have n:((∑ r:R,Fintype.card (DG.aap (bcB p f r.val) p.s (abw p f r.val) p.J q
    (T+p.s*H)):ℕ):ℤ)=∑ i,ay7 p q H (aza f i):=by
  simp only[Nat.cast_sum]
  rw[Finset.sum_coe_sort j
   (fun r:I=>(Fintype.card (DG.aap (bcB p f r) p.s (abw p f r) p.J q
    (T+p.s*H)):ℤ))]
  calc
   _=∑ i∈j,ay7 p q H (aza f i):=Finset.sum_congr rfl M
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ l=>w i l)
 have t:(Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=>abw p f e.val)):ℤ)-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=>abw p f e.val) (fun e=>aOW f e.val)) <=
    ∑ i,unv p q H (aza f i):=by
  simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
   <-Finset.sum_sub_distrib]
  calc
   _<=∑ i:E,unv p q H (aza f i.val):=by
    apply Finset.sum_le_sum
    intro i _
    apply(mK0 p.s (p.J+p.s) T H _ _ Q
     ((show aOW f i.val<=4 by unfold aOW;split_ifs<;>decide).trans u)).trans
    rw[z i.val i.property]
   _ = ∑ i∈g,unv p q H (aza f i):=
    Finset.sum_coe_sort g (fun i:I=>unv p q H (aza f i))
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ l=>v i l)
 have D:((∑ i,Fintype.card (FC (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (FC (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
   ∑ i,bcA p q H (aza f i):=by
  rw[llc]
  exact Finset.sum_congr rfl (fun i _=>G i)
 dsimp only
 dsimp only[T] at D n t
 rw[D,n]
 unfold uxv
 rw[<-cum f (fun c=>bcA p q H c+ay7 p q H c+unv p q H c)]
 simp only[Finset.sum_add_distrib]
 linarith only[t]
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz DG
open umc up3 ujb LA
open ukL Sc ucZ
open BE LG MX ueP sY uf8
open ucb ubQ lY ujV
open dhl Fa Fe.Gl BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
private lemma lN3{a:Type} [Field a] [CharP a 2](n:ℕ)(h:n<=5):
  Pl ((X:Nu a)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial a)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu a))^n).coeff 0) _ _ _ at b
 rw[<- map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
lemma fyl{f:Type} [Field f] [CharP f 2]
  {h R E:Type*} [Fintype h] [DecidableEq h] [Fintype R] [Fintype E]
  {w W WF s q T H J JB:ℕ}
  (hw:1<w)(hs:1<=s)(hH:H<=T)(wn:W/(w-1)<=JB\/J+s<=JB)
  (x:h ↪ f)(y:h->f[X])(p:R->h)(V:E->h)
  (c:Finset h)(l:ℕ)
  (k m b:h->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (S: ∀ i∈c,∃ r,p r=i/\br r=l)
  (wi: ∀ i,b i≠0 ->
   (∃ r:R,p r=i/\br r=b i)\/(∃ r:E,V r=i/\be r=b i))
  (fc:KerDIdx w WF 1->f[X])(F:ContactPoly (Polynomial f))
  (we:F = ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wg:Irreducible F)(A:F.natDegree=1)(wf:contactDeriv F=0)
  (D:wdeg w F<=WF)(wo:w-1<=WF)
  (G:(F.coeff 1).natDegree=4)
  (wj: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wc: ∀ j,(F.coeff j).natDegree<=5)
  (U:Irreducible (adY F))
  (C: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:f[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wh: ∀ r,k (p r)=2)
  (wk: ∀ r,GU (F.coeff 1) (x (p r))≠0)
  (o:E->Nu f)(db:E->ℕ)
  (hd: ∀ i,db i<=JB)(wd: ∀ i,o i≠0)
  (wm: ∀ i,er i<=5)(hL: ∀ i,Pl (o i) 0 (db i) H)
  (N: ∀ r,(localized (x (V r)) (y (V r)) fc).coeff 0=(X:Nu f)^(er r)*o r)
  (n:f[X])(pn:n≠0)(wa: ∀ i,n.eval (x i)≠0)(g O:ℕ)
  (wl:W=O+2*g*n.natDegree)
  (t: ∀ u:afD f w W s q T,(alI (ajt d) (source q T u)).natDegree<=J ->
   u0J F n g J (T+s*H) u=0 ->
   umZ (n^(2*g))∣resultant F (source q T u) 1 s)
  (wb: ∀j,GU (F.coeff 1) (x (V j))=0)
  (M:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r:R,Fintype.card (DG.aap (m (p r)) s (br r) J q (T+s*H))) +
    Fintype.card (ud2 E s JB T H be) +
    Fintype.card (uwS g J s (T+s*H) n.natDegree) +
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d)) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial f))(afx:Finset f),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*l*c.card<=O+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s <=
    Da Q' (x i) (y i)+(if i∈c then 2*l else 0)) /\
   ∀ z ∉ afx,∀ (P:f[X])(fits:Finset h),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    IsCoprime n (((ubu F z).coeff 1).eval P) ->
    O<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,paid,proper,capG,primary,rtests,etests⟩:=
  lYx hw hs hH wn x y hy k m p V br (fun r=>m (p r)) be
   fc F we height wg A wf U d dn dp cap wc wj C (fun i=>(X:Nu f)^er i) o db hd wd
   (fun i=>lN3 (er i) (wm i)) hL wb (u0J F n g J (T+s*H)) M
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have Q:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=f[X][X]) (F:=FractionRing f[X][X])
   (ajt d) F (source q T u) s J A gs cap.le capG
 exact lpP hw hs x y p V c l k m b br be er S wi
  fc F we height wg A wf D wo G wj wh wk u v n pn wa (2*g) O wl
  (t u capG paid) proper Q primary rtests o N etests
