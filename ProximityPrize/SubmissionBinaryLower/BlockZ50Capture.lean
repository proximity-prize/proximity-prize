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
lemma uDKm {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ](S:Finset κ)(t:κ -> L)(i:Function.Injective t)(D U V:L[X])(k:D≠0)(f:∀ x:L,D.eval x=0 -> U.eval x≠0\/V.eval x≠0)(a c:κ -> L[X])(g:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ E:Finset κ,E⊆S/\E.card<= D.natDegree /\
   ∀ z∈S,z∉E -> IsCoprime D (U+C (t z)*V)/\D∣a z:=by
 classical
 let roots:=D.roots.toFinset;let d:=roots.image (fun x=>-U.eval x/V.eval x)
 let E:=S.filter fun z=>t z∈d
 have h:E.card<= d.card:=Finset.card_le_card_of_injOn t
  (fun _ hz=>(Finset.mem_filter.mp hz).2) (Set.injOn_of_injective i)
 refine ⟨E,Finset.filter_subset _ _,h.trans ((Finset.card_image_le).trans
   ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
 intro z hz good
 have e:IsCoprime D (U+C (t z)*V):=by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr;intro x;simp only[aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_cases root:D.eval x=0
  .right
   intro zero;have b:U.eval x+t z*V.eval x=0:=by simpa using zero
   have l:V.eval x≠0:=by
    intro v;rw[v,mul_zero,add_zero] at b;exact (f x root).elim (fun u=>u b) (fun n=>n v)
   have j:t z= -U.eval x/V.eval x:=(eq_div_iff l).mpr (by linear_combination b)
   apply good;apply Finset.mem_filter.mpr ⟨hz,?_⟩;apply Finset.mem_image.mpr;exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots k).mpr root),j.symm⟩
  .exact Or.inl root
 refine ⟨e,e.dvd_of_dvd_mul_left ?_⟩;exact ⟨c z,g z hz⟩
private lemma uDHK {L:Type*} [Field L] [IsAlgClosed L](D U V:L[X])(c:D≠0):∃ g d u v:L[X],g≠0/\d≠0/\D=g*d/\U=g*u/\V=g*v /\
   ∀ x:L,d.eval x=0 -> u.eval x≠0\/v.eval x≠0:=by
 classical
 obtain ⟨u',v',hu,hv,huv⟩:=extract_gcd U V;let h:=gcd U V;obtain ⟨d',h',hd,hh,hdh⟩:=extract_gcd D h;let g:=gcd D h;have f:g≠0:=fun eq=>c (by simpa [g,eq] using hd)
 have e:d'≠0:=fun eq=>c (by simpa [eq] using hd)
 refine ⟨g,d',h'*u',h'*v',f,e,hd,?_,?_,?_⟩
 .change U=g*(h'*u');rw[<-mul_assoc,<-hh];exact hu
 .change V=g*(h'*v');rw[<-mul_assoc,<-hh];exact hv
 intro x dx
 have a:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
  ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
 have b:=(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
  ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
 simp only[aeval_def,Algebra.algebraMap_self,eval₂_id] at a b;let n:=a.resolve_left (not_not_intro dx);rw[eval_mul,eval_mul];exact b.imp (mul_ne_zero n) (mul_ne_zero n)
lemma uDKn {L:Type*} [Field L] [IsAlgClosed L]
  {κ:Type*} [DecidableEq κ](S:Finset κ)(t:κ -> L)(l:Function.Injective t)(D U V:L[X])(f:D≠0)(b:ℕ)(o:D.natDegree< S.card)(a c:κ -> L[X])(m:∀ z∈S,a z≠0)(bound:∀ z∈S,(a z).natDegree<= b)(i:∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
  ∃ (d u v:L[X])(E:Finset κ),d≠0/\d.natDegree<= b/\E⊆S/\E.card<= d.natDegree /\
   (∀ z∈S,(u+C (t z)*v)*a z=d*c z)/\(∀ z∈S,z∉E -> IsCoprime d (u+C (t z)*v)/\d∣a z):=by
 classical
 obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩:=uDHK D U V f
 have e (z:κ) (hz:z∈S):(u+C (t z)*v)*a z=d*c z:=by
  have h:=i z hz;rw[dd,uu,vv] at h;apply mul_left_cancel₀ gn;linear_combination h
 obtain ⟨E,sub,card,good⟩:=uDKm S t l d u v dn' prim a c e;have le:d.natDegree<= D.natDegree:=natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ f
 have j:∃ z∈S,z∉E:=by
  by_contra! dead
  have k:S⊆E:=fun _ hz=>dead _ hz
  have n:=Finset.card_le_card k;omega
 obtain ⟨z,hz,keep⟩:=j
 exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (m z hz)).trans
  (bound z hz),sub,card,e,good⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
variable {K:Type*} [Field K] [CharP K 2]
set_option maxHeartbeats 1200000
private lemma dFrob4 (p:K[X]):(p^4).derivative=0:=by
 rw[derivative_pow];have h2:(2:K)=0:=CharP.cast_eq_zero _ 2;have h4:(4:K)=0:=by linear_combination 2*h2
 simp[h4]
private lemma expandReceiver (a c b t N:K[X])(μ:K)(h:C μ*b^4=(a^3*(N*c)).derivative) :
  C μ*(b*t)^4=((a*t)^3*(N*(c*t))).derivative:=by
 rw[show (a*t)^3*(N*(c*t))=t^4*(a^3*(N*c)) by ring,derivative_mul,dFrob4,zero_mul,zero_add,<-h]
 ring
lemma uDGi (a b c u v w x y z N:K[X])(l m n μ:K)(o:μ≠0)(r:C μ*x^4=(a^3*(N*u)).derivative)(t:C μ*y^4=(b^3*(N*v)).derivative)(r2:C μ*z^4=(c^3*(N*w)).derivative)(sec:C (l^4)*u*b*c+C (m^4)*v*c*a+C (n^4)*w*a*b=0) :
  C l*x*b*c+C m*y*c*a+C n*z*a*b=0:=by
 have i:=expandReceiver a u x (b*c) N μ r;have j:=expandReceiver b v y (c*a) N μ t;have k:=expandReceiver c w z (a*b) N μ r2;have g (s:K) (h:K[X]):(C s*h).derivative=C s*h.derivative:=by simp
 have d:=congrArg Polynomial.derivative (show
   C (l^4)*((a*(b*c))^3*(N*(u*(b*c))))+
   C (m^4)*((b*(c*a))^3*(N*(v*(c*a))))+
   C (n^4)*((c*(a*b))^3*(N*(w*(a*b))))=0 by
  linear_combination (a*b*c)^3*N*sec)
 simp only[derivative_add,g,derivative_zero] at d;rw[<-i,<-j,<-k] at d;simp only[map_pow] at d
 have e (p q:K[X]):(p+q)^4=p^4+q^4:=by
  simpa using add_pow_char_pow p q 2 2
 have f:C μ*(C l*x*b*c+C m*y*c*a+C n*z*a*b)^4=0:=by
  simp only[e,mul_pow];linear_combination d
 exact (pow_eq_zero_iff (by decide:4≠0)).mp ((mul_eq_zero.mp f).resolve_left (C_ne_zero.mpr o))
lemma uBhs {L:Type*} [Field L](a b u d:L[X])(c:a≠0)(q:a∣b^2)(e:IsCoprime d u)(f:d∣a)(h:u*a=d*b):d^2∣a:=by
 obtain ⟨g,ag⟩:=f
 have m:g≠0:=fun hg=>c (by simp[ag,hg])
 have j:d≠0:=fun hd=>c (by simp[ag,hd])
 have i:b=g*u:=by
  apply mul_left_cancel₀ j
  calc
   d*b=u*a:=h.symm
   _=d*(g*u):=by rw[ag];ring
 obtain ⟨k,hk⟩:=q
 have raw:d∣g*u^2:=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ m
  calc
   g*(g*u^2)=(g*u)^2:=by ring
   _=b^2:=congrArg (fun p:L[X]=>p^2) i.symm
   _=a*k:=hk
   _=g*(d*k):=by rw[ag];ring
 obtain ⟨l,hg⟩:=(e.pow_right (n:=2)).dvd_of_dvd_mul_right raw
 exact ⟨l,by rw[ag,hg];ring⟩
lemma uDGE (a c b N:K[X])(μ:K)(e:μ≠0)(h:C μ*b^4=(a^3*(N*c)).derivative):a∣b^2:=by
 classical
 have d:a^2∣(a^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow];refine ⟨C (3:K)*a.derivative*(N*c)+a*(N*c).derivative,?_⟩;ring
 rw[<-h] at d;have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr e);apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul];exact unit.dvd_mul_left.mp d
lemma uBhr (a b u d c N:K[X])(μ:K)(m:μ≠0)(f:a≠0)(h:C μ*b^4=(a^3*(N*c)).derivative)(g:IsCoprime d u)(r:d∣a)(i:u*a=d*b):d^3∣a:=by
 classical
 have x:=uBhs a b u d f (uDGE a c b N μ m h) g r i
 obtain ⟨e,ae⟩:=x
 have j:d≠0:=fun hd=>f (by simp[ae,hd])
 have w:e≠0:=fun he=>f (by simp[ae,he])
 have t:b=d*e*u:=by
  apply mul_left_cancel₀ j
  calc
   d*b=u*a:=i.symm
   _=d*(d*e*u):=by rw[ae];ring
 have ds:(d^6).derivative=0:=by
  rw[derivative_pow]
  have h2:(2:K)=0:=CharP.cast_eq_zero _ 2
  have h6:(6:K)=0:=by linear_combination 3*h2
  simp[h6]
 have o:C μ*(e*u)^4=d^2*(e^3*(N*c)).derivative:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 j)
  calc
   d^4*(C μ*(e*u)^4)=C μ*b^4:=by rw[t];ring
   _=(a^3*(N*c)).derivative:=h
   _=d^4*(d^2*(e^3*(N*c)).derivative):=by
    rw[ae,show (d^2*e)^3*(N*c)=d^6*(e^3*(N*c)) by ring,derivative_mul,ds,zero_mul,zero_add]
    ring
 have s:e^2∣(e^3*(N*c)).derivative:=by
  rw[derivative_mul,derivative_pow]
  exact ⟨C (3:K)*e.derivative*(N*c)+e*(N*c).derivative,by ring⟩
 obtain ⟨k,hk⟩:=s
 have q:d^2∣C μ*(e^2*(u^2)^2):=by
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 w)
  calc
   e^2*(C μ*(e^2*(u^2)^2))=C μ*(e*u)^4:=by ring
   _=d^2*(e^3*(N*c)).derivative:=o
   _=e^2*(d^2*k):=by rw[hk];ring
 have unit:IsUnit (C μ:K[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr m)
 have p:d^2∣(e*(u^2))^2:=by
  rw[mul_pow];exact unit.dvd_mul_left.mp q
 have v:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp p
 obtain ⟨l,el⟩:=(g.pow_right (n:=2)).dvd_of_dvd_mul_right v
 exact ⟨l,by rw[ae,el];ring⟩
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl ubY ucb ujV
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private lemma fourth_add (a b:K):(a+b)^4=a^4+b^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
private lemma term_bound (l:K)(c a b:K[X])(f:c.natDegree<=4622936)(d:a.natDegree<=428636)(e:b.natDegree<=428636):(C l*c*a*b).natDegree<=5480208:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b);have u:=natDegree_mul_le (p:=C l*c) (q:=a);have v:=natDegree_C_mul_le l c;omega
private lemma uBld (A B C₀ a b c:K[X])(l m n:K)(o:A.natDegree<=4622936)(p:B.natDegree<=4622936)(q:C₀.natDegree<=4622936)(d:a.natDegree<=428636)(e:b.natDegree<=428636)(f:c.natDegree<=428636)(T:Finset I)(x:5480208<3*T.card)(g:∀ i∈T,∃ y₀ y₁ y₂:K,
   (X-C (BinaryIRSProfile.domain i))^3∣A+a*C y₀ /\
   (X-C (BinaryIRSProfile.domain i))^3∣B+b*C y₁ /\
   (X-C (BinaryIRSProfile.domain i))^3∣C₀+c*C y₂/\l*y₀+m*y₁+n*y₂=0):
  C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*C₀*a*b
 have deg:Q.natDegree<=5480208:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (term_bound l A b c o e f) (term_bound m B c a p f d)))
    (term_bound n C₀ a b q d e))
 have s (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3∣Q:=by
  obtain ⟨u,v,w,du,dv,dw,zero⟩:=g i hi;have z:=congrArg (fun k:K=> (C k:K[X])) zero
  simp only[map_add,map_mul,map_zero] at z
  have j:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have r:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q:=by
   dsimp[Q];linear_combination a*b*c*z
  rwa [r] at j
 by_contra bad
 change Q≠0 at bad
 have h:=utE T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q bad (fun _=> 3) s
 have t:T.card*3<= Q.natDegree:=by simpa using h
 omega
private lemma uAmF (D:ubN)(b:D.W_F<=5671510):
  (D.gj 0).natDegree<=4622936/\(D.gj 2).natDegree<=428636:=by
 have c:=D.uh3 0;have a:=D.uh3 2;change (D.gj 0).natDegree<= D.W_F+1-1048575 at c;change (D.gj 2).natDegree<= D.W_F+1-5242875 at a;omega
private lemma high_count {A:Type*} [DecidableEq A](T:Finset A)(k:A->ℕ):
  (T.filter fun i=> 2<= k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3<= k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3<= k i)]
 .apply congrArg Finset.card
  ext i;simp only[Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T<;>simp only[hi,false_and,true_and,or_self]<;>omega
 .apply Finset.disjoint_left.mpr
  intro i x y;have a:=(Finset.mem_filter.mp x).2;have b:=(Finset.mem_filter.mp y).2;omega
private lemma local_cube {D:ubN}(a:D.gj 1=0)(i:I)(b:2<= D.k i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=u2U D a i;rw[add_comm,<-map_pow] at h;exact (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans h
lemma uD2M {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {b e g:K} {w x z:K[X]} {s t v:Finset I}(a:NativeAt f b w s)(d₁:NativeAt f e x t)(d₂:NativeAt f g z v)(c:LowRepresentative a)(aa:ujF.Geometry f)(r:MiddleStable f b)(n:a.D.gj 1=0):
  C ((e^q)^4-(g^q)^4)*a.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
  C ((g^q)^4-(b^q)^4)*d₁.D.gj 0*d₂.D.gj 2*a.D.gj 2+
  C ((b^q)^4-(e^q)^4)*d₂.D.gj 0*a.D.gj 2*d₁.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=> 2<= a.D.k i
 have card:T.card=a.D.n2+a.D.n3:=by
  unfold T ubN.n2 ubN.n3;exact high_count Finset.univ a.D.k
 have h:=(uAGn a ⟨c.gapLo,c.degreeHi,c.orderCap⟩ aa).2;have h:a.D.W_F+1-5*1048575+2*(a.D.n0+a.D.n1)<531402:=by unfold wY at h;omega
 have ag:=a.D.n_sum_eq_N;change a.D.n0+a.D.n1+a.D.n2+a.D.n3=2097152 at ag;have lo:=a.D.hWF_lo;change 5242875<= a.D.W_F+1 at lo;have ad:5480208<3*T.card:=by omega
 have p:=a.generic_middle_zero r n;have ae:d₁.D.gj 1=0:=by rw[d₁.middle_specialization,p,Polynomial.map_zero]
 have af:d₂.D.gj 1=0:=by rw[d₂.middle_specialization,p,Polynomial.map_zero]
 have o:a.D.W_F<=5671510:=by have:=c.degreeHi;omega
 have j:=uAmF a.D o;have cap:f.WF<=5671510:=a.weight ▸ o;have l:=uAmF d₁.D (d₁.weight.trans_le cap);have m:=uAmF d₂.D (d₂.weight.trans_le cap);apply uBld _ _ _ _ _ _ _ _ _ j.1 l.1 m.1 j.2 l.2 m.2 T ad;intro i hi;have d:2<= a.D.k i:=(Finset.mem_filter.mp hi).2;have ab:2<= d₁.D.k i:=by rw[d₁.orders,<-a.orders];exact d
 have ac:2<= d₂.D.k i:=by rw[d₂.orders,<-a.orders];exact d
 refine ⟨(a.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube n i d,
  local_cube ae i ab,local_cube af i ac,?_⟩
 rw[a.received,d₁.received,d₂.received];simp only[fourth_add,mul_pow];ring
end
section
open ucP udk uee ubY.ubN
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private lemma cube_flat (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op;rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add];ring
lemma uD2N (D:ubN)(h:D.gj 1=0)(κ:K[X])(m:κ.natDegree<=0)(n:hasseDeriv 2 Ndom=κ*Ndom.derivative)(g:op (D.gj 2) κ (Ndom*D.gj 0)=0): ∃ B:K[X],
  C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative /\
  (∀ i:I,1<= D.k i->B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) /\
  4*B.natDegree<=3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree:=by
 obtain ⟨md,μn,_⟩:=ue4;let a:=D.gj 2;let c:=D.gj 0;let Q:=a^3*(Ndom*c);have f:L κ Q=0:=by change L κ (a^3*(Ndom*c))=0;rw[cube_flat,show op a κ (Ndom*c)=0 from g,mul_zero]
 obtain ⟨A,B,parts⟩:=uAkO Q Ndom κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero m)) n f
 have der:=congrArg Polynomial.derivative parts;simp only[derivative_add,derivative_mul,ufG,md,zero_add,mul_zero,add_zero] at der;refine ⟨B,der.symm,?_,?_⟩
 .intro i hi
  let x:=BinaryIRSProfile.domain i;have l:=u2U D h i;have d:=(pow_dvd_pow (X-C x) (by omega:1<=2*D.k i-1)).trans l
  rw[pow_one] at d;have zero:=dvd_iff_isRoot.mp d
  have e:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have o:Ndom.eval x=0:=ujw i;have val:=congrArg (fun p:K[X]=> p.eval x) der
  simp only[Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,o,zero_mul,
   mul_zero,add_zero,zero_add] at val
  apply (iterateFrobenius_inj K 2 2);change (B.eval x)^4=(a.eval x*D.y i)^4;rw[mul_pow];apply mul_left_cancel₀ μn
  have j:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination e-CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw[j] at val;linear_combination -val
 .have r:=natDegree_derivative_le Q
  have b:=natDegree_mul_le (p:=a^3) (q:=Ndom*c);have s:=natDegree_mul_le (p:=Ndom) (q:=c);have eq:=congrArg natDegree der;rw[natDegree_C_mul μn,natDegree_pow] at eq;rw[natDegree_pow] at b;change 4*B.natDegree<=3*a.natDegree+Ndom.natDegree+c.natDegree;change Q.natDegree<=3*a.natDegree+(Ndom*c).natDegree at b;omega
end
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open ucP udk uee
open ProximityPrize.SubmissionBinaryLower.uwa
private lemma countHigh {A:Type*} [DecidableEq A](T:Finset A)(k:A->ℕ):
  (T.filter fun i=> 2<= k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3<= k i).card:=by
 rw[<-Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3<= k i)]
 .apply congrArg Finset.card
  ext i;simp only[Finset.mem_union,Finset.mem_filter]
  by_cases c:i∈T<;>simp only[c,false_and,true_and,or_self]<;>omega
 .apply Finset.disjoint_left.mpr
  intro i x y;have a:=(Finset.mem_filter.mp x).2;have b:=(Finset.mem_filter.mp y).2;omega
lemma uDGh {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z g:K} {p s:K[X]} {A j:Finset I}(a:NativeAt f g s j)(c:LowRepresentative a)(l:ujF.Geometry f)(h:MiddleStable f g)(t:a.D.gj 1=0)(d:NativeAt f z p A):
  ∃ b:K[X],C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative /\
   (∀ i:I,1<= d.D.k i→b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) /\
   4*b.natDegree<=3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw[d.middle_specialization,a.generic_middle_zero h t,Polynomial.map_zero]
 have v:((Finset.univ:Finset I).filter fun i=>2<= d.D.k i).card=a.D.n2+a.D.n3:=by
  rw[d.orders,<-a.orders];unfold ubN.n2 ubN.n3;exact countHigh _ _
 have e:=(uAGn a ⟨c.gapLo,c.degreeHi,c.orderCap⟩ l).2;have e:a.D.W_F+1-5*1048575+2*(a.D.n0+a.D.n1)<531402:=by unfold wY at e;omega
 have r:=a.D.n_sum_eq_N;change a.D.n0+a.D.n1+a.D.n2+a.D.n3=2097152 at r;have w:d.D.W_F=a.D.W_F:=d.weight.trans a.weight.symm;have n:=d.D.hWF_lo;change 5242875<= d.D.W_F+1 at n
 have o:2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2<= d.D.k i).card:=by
  rw[v];change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_;omega
 obtain ⟨k,mh,kill⟩:=uCaR d.D m o;obtain ⟨κ,kd,krel⟩:=u7l;obtain ⟨md,μn,_⟩:=ue4;have der:Ndom.derivative≠0:=by rw[md];exact C_ne_zero.mpr μn
 have eq:k=κ:=mul_right_cancel₀ der (mh.symm.trans krel);exact uD2N d.D m k (by rw[eq];exact kd) mh kill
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
lemma uBl2 (ι:F →+* T)(A:F[X][X])(g:T[X])(s:Finset F)(b: ∀ n:ℕ,(A.coeff n).natDegree< s.card)(c: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι)(t:F):
  g∣(A.map (evalRingHom t)).map ι:=by
 classical
 have a (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast b n))
 have e:(A.map (evalRingHom t)).map ι =
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n;have h:=congrArg (fun p:F[X]=> ι (p.eval t)) (a n)
  simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h;simp only[Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul];simpa only [mul_comm] using h
 rw[e];apply Finset.dvd_sum;intro z hz;exact dvd_mul_of_dvd_right (c z hz) _
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open udD ucZ ubl ubY ucb ujV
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
namespace ProximityPrize.SubmissionBinaryLower.uADb
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)
end
section
open uck ucq ucF udR uf8
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.uADb
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.uwa
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
lemma uCIW {F L:Type*} [Field F] [Field L](ι:F→+*L)(A:F[X][X])(g:L[X])(s:Finset F)(b: ∀ i:ℕ,(A.coeff i).natDegree< s.card)(c: ∀ z∈s,g∣(A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X])∣A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X]);let w (z:F):=(Lagrange.basis s id z).map ι
 have a:A.map (Polynomial.mapRingHom ι) = ∑ z∈s,C (w z)*B z:=by
  apply Polynomial.ext;intro i
  have h:=congrArg (Polynomial.map ι)
   (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast b i)))
  simp only[Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
   B,w,Polynomial.coe_evalRingHom]
  simpa only [mul_comm] using h
 rw[a];apply Finset.dvd_sum;intro z hz;exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C:L→+*L[X])) (c z hz)) _
lemma uCTz {R:Type*} [CommRing R] [IsDomain R] [CharP R 2](a d r:R[X])(x:R)(m:ℕ)(i:m%2=1)(b:a=(X-C x)^m*r)(k:r.eval x≠0)(c:d*a.derivative=d.derivative*a):d.eval x=0:=by
 have n:m=m-1+1:=by omega
 let t:R[X]:=X-C x;have dt:t.derivative=1:=by simp[t,derivative_sub]
 have o:t.eval x=0:=by simp[t]
 have l:t≠0:=X_sub_C_ne_zero x;have h:(m:R[X])=1:=by rw[CharP.cast_eq_mod _ 2,i,Nat.cast_one]
 change a=t^m*r at b;have f:t^m=t^(m-1)*t:=by rw[<-pow_succ];congr 1
 have j:a.derivative=t^(m-1)*(r+t*r.derivative):=by
  rw[b,derivative_mul,derivative_pow,dt,mul_one,map_natCast,h,one_mul,f];ring
 rw[j,b,f] at c
 have g:d*(r+t*r.derivative)=d.derivative*(t*r):=by
  apply mul_left_cancel₀ (pow_ne_zero (m-1) l);linear_combination c
 have e:=congrArg (Polynomial.eval x) g;simp only[eval_mul,eval_add,o,zero_mul,add_zero,mul_zero] at e;exact (mul_eq_zero.mp e).resolve_right k
end ProximityPrize.SubmissionBinaryLower.uwa
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open udD ucZ ubl ubY ucb ujV
open ucP ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L:Type*} [Field L] [CharP L 2]
private lemma ordPower (x:L)(p:L[X])(a:p≠0)(k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k a) a),ih,Nat.succ_mul]
lemma uBDi (a c N b d u:L[X])(μ x:L)(q:μ≠0)(g:a≠0)(o:d≠0)(p:N.eval x≠0)(n:c.eval x≠0)(r:a.rootMultiplicity x%2=1)(m:C μ*b^4=(a^3*(N*c)).derivative)(f:u*a=d*b):
  d.eval x=0/\4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have l:c≠0:=fun hz=> n (by simp[hz])
 have j:N≠0:=fun hz=> p (by simp[hz])
 let Q:=a^3*(N*c);have k:Q≠0:=mul_ne_zero (pow_ne_zero _ g) (mul_ne_zero j l)
 have od:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only[Q]
  rw[rootMultiplicity_mul k,rootMultiplicity_mul (mul_ne_zero j l),ordPower _ _ g,
   rootMultiplicity_eq_zero n,rootMultiplicity_eq_zero p,zero_add,add_zero]
 obtain ⟨neq,dord⟩:=(u4G x Q k).1 (by rw[od];omega)
 have e:b≠0:=fun hz=> neq (by rw[<-m,hz,zero_pow (by decide),mul_zero])
 have un:u≠0:=by
  intro hz;rw[hz,zero_mul] at f;exact mul_ne_zero o e f.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m;change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr q) (pow_ne_zero _ e)),
   rootMultiplicity_C,zero_add,ordPower _ _ e,dord,od] at h
 have i:=congrArg (Polynomial.rootMultiplicity x) f;rw[rootMultiplicity_mul (mul_ne_zero un g),rootMultiplicity_mul (mul_ne_zero o e)] at i;constructor
 .by_contra none
  rw[rootMultiplicity_eq_zero none] at i;omega
 .omega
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
noncomputable def pointClass {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):Fin 6:=
 if f.k i=0 then 0 else if f.k i=1 then (if exceptional f i then 2 else 1) else
  if f.k i=2 then (if exceptional f i then 4 else 3) else 5
noncomputable def classSites {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(c:Fin 6):=
 Finset.univ.filter fun i=> pointClass f i=c
noncomputable def classCount {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(c:Fin 6):=
 (classSites f c).card
def classOrder:Fin 6->ℕ:=![0,1,1,2,2,3]
def classMiss (p:Plan):Fin 6->ℕ:=![0,p.r,p.u,p.b,p.v,0]
def classPrimary (p:Plan):Fin 6->ℕ:=
 ![p.base+4*p.tilt,p.base+2*p.tilt+p.r,p.base+2*p.tilt+p.u,
   p.base+p.b,p.base+p.v,p.base+p.b+p.boost]
lemma uAAB {u₀ u₁:I-> K} {q:ℕ}(p:Plan)(f:Model u₀ u₁ q)(i:I)(cap:f.k i<=3):
  classOrder (pointClass f i)=f.k i/\classMiss p (pointClass f i)=missed p f i /\
   classPrimary p (pointClass f i)=primary p f i:=by
 interval_cases v:f.k i<;>by_cases e:exceptional f i <;>
  norm_num[pointClass,classOrder,classMiss,classPrimary,primary,missed,v,e,add_assoc]
private lemma sum_fibers {J M:Type} [Fintype J] [Semiring M](a:J-> Fin 6)(g:Fin 6-> M):
  (∑ i,g (a i))=∑ c,((Finset.univ.filter fun i=> a i=c).card:M)*g c:=by
 classical
 have h:=(Finset.sum_fiberwise_eq_sum_filter' Finset.univ Finset.univ a g).symm;simpa only [Finset.mem_univ,Finset.filter_true,Finset.sum_const,nsmul_eq_mul] using h
lemma sum_class {M:Type} [Semiring M] {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(g:Fin 6-> M):(∑ i,g (pointClass f i))=∑ c,(classCount f c:M)*g c:=
 sum_fibers (pointClass f) g
lemma uASf {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(cap: ∀ i,f.k i<=3):
  classCount f 0=count f.k 0 /\
  classCount f 1=(uqb.regularOnes f).card /\
  classCount f 2=(uld.finiteOnes f).card /\
  classCount f 3=(udj.regular f).card /\
  classCount f 4=ucu.exceptionalCount f /\
  classCount f 5=count f.k 3:=by
 classical
 let d:Finset I:=Finset.univ.filter (fun i=> f.k i=2/\exceptional f i)
 have j:d.card=ucu.exceptionalCount f:=by
  let e:=Finset.univ.filter (fun i:I=> f.k i=2)
  have g:=Finset.card_filter_add_card_filter_not (s:=e) (exceptional f);have a:e.filter (exceptional f)=d:=by simp only[e,d,Finset.filter_filter]
  have b:e.filter (fun i=> ¬exceptional f i)=udj.regular f:=by
   simp only[e,udj.regular,Finset.filter_filter]
  rw[a,b] at g;unfold ucu.exceptionalCount count;change d.card=e.card-(udj.regular f).card;omega
 have p (i:I) (c:Fin 6):
   pointClass f i=c ↔
    ![f.k i=0,f.k i=1/\¬exceptional f i,f.k i=1/\exceptional f i,
     f.k i=2/\¬exceptional f i,f.k i=2/\exceptional f i,f.k i=3] c:=by
  have h:=cap i
  fin_cases c<;>interval_cases k:f.k i<;>by_cases ex:exceptional f i <;>
   simp[pointClass,k,ex]
 have g (c:Fin 6):
   classSites f c=![Finset.univ.filter (fun i=> f.k i=0),
    uqb.regularOnes f,uld.finiteOnes f,udj.regular f,d,
    Finset.univ.filter (fun i=> f.k i=3)] c:=by
  fin_cases c <;>
   (simp only[classSites,uqb.regularOnes,uld.finiteOnes,
    udj.regular,d,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons]
    apply Finset.filter_congr;intro i _;exact p i _)
 unfold classCount count;simp only[g];exact ⟨rfl,rfl,rfl,rfl,j,rfl⟩
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open ueS udC uda
open udH (udb)
open ueK (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def primaryDebt (p:Plan)(q H:ℕ)(c:Fin 6):ℤ:=
 let m:=classPrimary p c;let a:=m-classOrder c;let T:ℤ:=q*p.seed
 (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
  ((rankKerD a (p.s-1):ℤ)*(T-H+1)-q*localMoment a (p.s-1))
def regularDebt (p:Plan)(q H:ℕ)(c:Fin 6):ℤ:=
 if c=1\/c=3 then
  Fintype.card (ubo.TightTests
   (classPrimary p c-(if c=1 then p.s else 0)) p.s (classMiss p c) p.J q (q*p.seed+p.s*H))
 else 0
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl udD ucZ ubY ubY.ubN
open ucP ujV uea uby
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
private lemma mapsGCD (p q:K[X])(x:L)(a:(p.map jK).eval x=0)(b:(q.map jK).eval x=0):
  ((EuclideanDomain.gcd p q).map jK).eval x=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab];simp[a,b]
def u9X (D:ubN)(r:ℕ):Prop:=
 ∃ B:Finset L,
  B.card<= D.W_F-wY+1-fitLoad D /\
  (denominator (D.gj 2)).natDegree<= r+D.n0+(uui D).card+
    ucu.nativeExceptional D+D.n3+B.card /\
  ∀ x∈B,(∀ i:I,jK (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map jK).eval x=0/\((D.gj 0).map jK).eval x=0
lemma uCcC (D:ubN)(t:D.gj 1=0):
  ∃ E:Finset L,
   u9X D E.card /\
   ∀ x∈E,((D.gj 2).map jK).rootMultiplicity x%2=1 /\
     (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 let a:=(D.gj 2).map jK
 let c:=(D.gj 0).map jK
 let U:=a.roots.toFinset
 let O:=U.filter fun x=> a.rootMultiplicity x%2=1
 let j:I ↪ L:=⟨fun i=> jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 let dom:=(Finset.univ:Finset I).map j
 let g:=(O \ dom).filter fun x=> c.eval x≠0
 let d:=(O \ dom).filter fun x=> c.eval x=0
 let l:=Finset.univ.filter fun i:I=> (D.gj 2).eval (BinaryIRSProfile.domain i)=0
 let f:=Finset.univ.filter fun i:I=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
 let b:=Finset.univ.filter fun i:I=>D.k i=0
 let m:=Finset.univ.filter fun i:I=>3<= D.k i
 have p:a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc
 have ae:(denominator (D.gj 2)).natDegree=O.card:=by
  have h:=unq jK (D.gj 2) D.ucc U (Finset.Subset.refl _)
  have e (x:L):a.rootMultiplicity x%2=(if a.rootMultiplicity x%2=1 then 1 else 0):=by split_ifs<;>omega
  change (denominator (D.gj 2)).natDegree=∑ x∈U,a.rootMultiplicity x%2 at h
  rw[h]
  calc
   _ = ∑ x∈U,if a.rootMultiplicity x%2=1 then 1 else 0:=Finset.sum_congr rfl (fun x _=> e x)
   _=_:=by rw[<-Finset.sum_filter];simp[O]
 have o (x:L) (hx:x∉dom) (i:I):jK (BinaryIRSProfile.domain i)≠x:=
  fun eq=> hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
 have v:d.card<= D.W_F-wY+1-fitLoad D:=by
  apply uCCK
  .intro x hx;exact o _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  .intro x hx
   obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
   have hO:=Finset.mem_filter.mp (Finset.mem_sdiff.mp mm).1
   have ax:a.eval x=0:=(rootMultiplicity_pos p).mp (by omega)
   apply mapsGCD _ _ _ ax
   apply mapsGCD _ _ _ _ cx
   simp[t]
 have ad:l.card<= D.n0+(uui D).card+ucu.nativeExceptional D+D.n3:=by
  have aa:l⊆b∪uui D∪f∪m:=by
   intro i hi
   have q:=(Finset.mem_filter.mp hi).2
   by_cases k0:D.k i=0
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0⟩)))
   by_cases k3:3<= D.k i
   .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k3⟩)
   have s:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0:=
    (uAB6 i (by omega) (by omega)).mpr ⟨q,by simp[t]⟩
   by_cases k1:D.k i=1
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k1,s⟩)))
   exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,s⟩))
  have af:=Finset.card_le_card aa
  have ag:=Finset.card_union_le (b∪uui D∪f) m
  have ah:=Finset.card_union_le (b∪uui D) f
  have ai:=Finset.card_union_le b (uui D)
  have w:D.n0=b.card:=by unfold ubN.n0;congr 1
  have y:ucu.nativeExceptional D=f.card:=by unfold ucu.nativeExceptional;congr 1
  have z:D.n3=m.card:=by unfold ubN.n3;congr 1
  rw[w,y,z]
  omega
 have ab:O⊆g∪d∪l.map j:=by
  intro x hx
  by_cases r:x∈dom
  .obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp r
   have ac:=(Finset.mem_filter.mp hx).2
   have root:(a.eval (j i))=0:=(rootMultiplicity_pos p).mp (by omega)
   change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0 at root
   rw[eval_map_apply] at root
   have q:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=(jK).injective (by simpa using root)
   exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩,rfl⟩)
  .have ff:=Finset.mem_sdiff.mpr ⟨hx,r⟩
   by_cases cc:c.eval x=0
   .exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ff,cc⟩))
 have n:=Finset.card_le_card ab
 have h:=Finset.card_union_le (g∪d) (l.map j)
 rw[Finset.card_map] at h
 have h':=Finset.card_union_le g d
 refine ⟨g,⟨d,v,by omega,?_⟩,?_⟩
 .intro x hx
  obtain ⟨mm,cx⟩:=Finset.mem_filter.mp hx
  obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp mm
  have ac:=(Finset.mem_filter.mp ho).2
  exact ⟨o x hd,(rootMultiplicity_pos p).mp (by omega),cx⟩
 intro x hx
 obtain ⟨hh,hc⟩:=Finset.mem_filter.mp hx
 obtain ⟨ho,hd⟩:=Finset.mem_sdiff.mp hh
 exact ⟨(Finset.mem_filter.mp ho).2,o x hd,hc⟩
end
section
open udD ucZ ubl ubY ucb ujV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open ucP udk uee
open ProximityPrize.SubmissionBinaryLower.uwa
private lemma uDAz (q:ℕ)(a:q=1\/q=2):Function.Injective (fun z:K=> z^q):=by
 rcases a with rfl|rfl
 .intro z w h;simpa using h
 .exact frobenius_inj K 2
lemma uCab {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}(hq:q=1\/q=2)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(b: ∀ z∈S,NativeAt f z (P z) (Az z)) {e j:K}(o:e∈S)(aj:j∈S)(ay:e≠j)(ak:LowRepresentative (b e o))(ai:ujF.Geometry f)(ah:MiddleStable f e)(al:(b e o).D.gj 1=0)(aA:2*(f.WF-5242874)< S.card):
  ∃ (recv: ↥S->K[X])(d u v:L[X])(E:Finset (↥S)),d≠0/\3*d.natDegree<= f.WF-5242874/\E.card<= d.natDegree /\
   (∀ (z:↥S)(i:I),1<=(b z.val z.property).D.k i ->
     (recv z).eval (BinaryIRSProfile.domain i)=((b z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(b z.val z.property).D.y i) /\
   (∀ z: ↥S,(u+C (jK (z.val^q))*v)*((b z.val z.property).D.gj 2).map jK=
     d*(recv z).map jK) /\
   (∀ z: ↥S,C (jK (Ndom.coeff 1))*((recv z).map jK)^4 =
     ((((b z.val z.property).D.gj 2).map jK)^3*(Ndom.map jK*((b z.val z.property).D.gj 0).map jK)).derivative) /\
   (∀ z: ↥S,z∉E->IsCoprime d (u+C (jK (z.val^q))*v)) /\
   (∀ z: ↥S,z∉E→d^3∣((b z.val z.property).D.gj 2).map jK):=by
 classical
 let ad (z:↥S):=uDGh (b e o) ak ai ah al (b z.val z.property);let recv (z:↥S):=(ad z).choose
 have aa (z:↥S):C (Ndom.coeff 1)*(recv z)^4 =
   (((b z.val z.property).D.gj 2)^3*(Ndom*(b z.val z.property).D.gj 0)).derivative:=
  (ad z).choose_spec.1
 let t (z:K):=z^q;let a (z:↥S):=(b z.val z.property).D.gj 2;let c (z:↥S):=recv z;let g: ↥S:=⟨e,o⟩;let l: ↥S:=⟨j,aj⟩;let D:=C (t j-t e)*a g*a l;let U:=C (t j)*c g*a l-C (t e)*c l*a g;let V:=c l*a g-c g*a l;let m (z:↥S):=(a z).map jK;let r (z:↥S):=(c z).map jK;let s (z:↥S):=jK (t z.val);have ti:Function.Injective t:=uDAz q hq
 have az:Function.Injective s:=by
  intro z w h;exact Subtype.ext (ti ((jK).injective h))
 have ax:t j-t e≠0:=sub_ne_zero.mpr (fun h=> ay (ti h).symm)
 have ae (z:↥S):a z≠0:=(b z.val z.property).D.ucc
 have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):m z≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (ae z)
 have ab (z:↥S):(a z).natDegree<= f.WF-5242874:=by
  have h:=(b z.val z.property).D.uh3 2;change (a z).natDegree<=(b z.val z.property).D.W_F+1-5242875 at h;rw[(b z.val z.property).weight] at h;have ao (n:ℕ):n+1-5242875=n-5242874:=by omega
  exact (ao f.WF) ▸ h
 have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):(m z).natDegree<= f.WF-5242874:=
  natDegree_map_le.trans (ab z)
 have dn:D≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ax) (ae g)) (ae l)
 have au:(D.map jK).natDegree<(Finset.univ:Finset (↥S)).card:=by
  have h:=natDegree_mul_le (p:=C (t j-t e)*a g) (q:=a l);have h':=natDegree_C_mul_le (t j-t e) (a g);have hb:=ab g;have hc:=ab l;rw[Finset.card_univ,Fintype.card_coe];apply lt_of_le_of_lt natDegree_map_le;dsimp only[D];omega
 have aw (z:↥S) (_:z∈(Finset.univ:Finset (↥S))):
   (U.map jK+C (s z)*V.map jK)*m z=D.map jK*r z:=by
  have ap:=uD2M (b e o) (b j aj) (b z.val z.property)
   ak ai ah al
  have aq (x y:K):(x-y)^4=x^4-y^4:=by
   simpa using sub_pow_char_pow x y 2
  have mu:Ndom.coeff 1≠0:=ue4.2.1
  have raw:=uDGi (a g) (a l) (a z) _ _ _ _ _ _ Ndom
   (t j-t z.val) (t z.val-t e) (t e-t j) (Ndom.coeff 1) mu
   (aa g) (aa l) (aa z) (by simpa only [aq,t] using ap)
  change C (t j-t z.val)*c g*a l*a z+C (t z.val-t e)*c l*a z*a g +
   C (t e-t j)*c z*a g*a l=0 at raw
  simp only[map_sub] at raw
  have rr:(U+C (t z.val)*V)*a z=D*c z:=by
   dsimp only[D,U,V];rw[map_sub];linear_combination raw
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,m,r,s] using
   congrArg (Polynomial.map jK) rr
 obtain ⟨d,u,v,E,dn',cap,_,exc,rep,good⟩:=uDKn Finset.univ s az
  (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
  (f.WF-5242874) au m r an bound aw
 have ag (z:↥S):C (jK (Ndom.coeff 1))*(r z)^4 =
   ((m z)^3*(Ndom.map jK*((b z.val z.property).D.gj 0).map jK)).derivative:=by
  have hm:=congrArg (fun p:K[X]=> p.map jK) (aa z)
  simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,<-derivative_map] at hm;exact hm
 have sq (z:↥S) (hz:z∉E):d^3∣m z:=
  uBhr (m z) (r z) (u+C (s z)*v) d _ _ (jK (Ndom.coeff 1))
   ((_root_.map_ne_zero jK).mpr ue4.2.1) (an z (Finset.mem_univ z)) (ag z)
   (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
   (rep z (Finset.mem_univ z))
 have ar: ∃ z: ↥S,z∉E:=by
  by_contra! dead
  have h:(Finset.univ:Finset (↥S))⊆E:=fun z _=> dead z
  have av:=Finset.card_le_card h;rw[Finset.card_univ,Fintype.card_coe] at av;omega
 obtain ⟨z,hz⟩:=ar;have af:=natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z));rw[natDegree_pow] at af;refine ⟨recv,d,u,v,E,dn',af.trans (bound z (Finset.mem_univ z)),exc,?_,?_,ag,(fun z nz=> (good z (Finset.mem_univ _) nz).1),sq⟩
 .intro ac;exact (ad ac).choose_spec.2.1
 .intro ac;exact rep ac (Finset.mem_univ _)
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {L:Type*} [Field L] [CharP L 2]
private lemma mul_orders (x:L)(p:L[X])(a:p≠0)(k:ℕ):
  (p^k).rootMultiplicity x=k*p.rootMultiplicity x:=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k a) a),ih,Nat.succ_mul]
private lemma uCc5 (x:L)(p:L[X])(a:p.derivative≠0):
  p.rootMultiplicity x<= p.derivative.rootMultiplicity x+1:=by
 have b:p≠0:=fun eq=> a (by simp[eq])
 by_cases h:p.rootMultiplicity x%2=1
 .have d:=(u4G x p b).1 h;omega
 .have d:=(u4G x p b).2 (by omega)
  have e:=(le_rootMultiplicity_iff a).mpr d;omega
lemma uCIX (a c N b d u:L[X])(μ x:L)(t:μ≠0)(f:a≠0)(p:d≠0)(q:d.eval x=0)(m:IsCoprime d u)(i:C μ*b^4=(a^3*(N*c)).derivative)(j:u*a=d*b):
  4*d.rootMultiplicity x<= a.rootMultiplicity x+1:=by
 have ux:u.eval x≠0:=by
  intro v;obtain ⟨r,s,h⟩:=m;have e:=congrArg (eval x) h;simp only[eval_add,eval_mul,eval_one,q,v,mul_zero,zero_add] at e;exact zero_ne_one e
 have un:u≠0:=fun z=> ux (by simp[z])
 have g:b≠0:=by
  intro z;apply mul_ne_zero un f;rw[j,z,mul_zero]
 have l:C μ*b^4≠0:=mul_ne_zero (C_ne_zero.mpr t) (pow_ne_zero _ g);have k:(a^3*(N*c)).derivative≠0:=i ▸ l;have n:a^3*(N*c)≠0:=fun hz=> k (by rw[hz,derivative_zero])
 have o:=uCc5 x _ k;have e:=congrArg (Polynomial.rootMultiplicity x) i;rw[rootMultiplicity_mul l,rootMultiplicity_C,zero_add,mul_orders _ _ g] at e;rw[rootMultiplicity_mul n,mul_orders _ _ f] at o;have re:=congrArg (Polynomial.rootMultiplicity x) j
 rw[rootMultiplicity_mul (mul_ne_zero un f),rootMultiplicity_eq_zero ux,zero_add,
  rootMultiplicity_mul (mul_ne_zero p g)] at re
 omega
lemma uBTm (a c N b d u e l h u':L[X])(μ x:L)(m:μ≠0)(j:a≠0)(g:d≠0)(y:N.eval x≠0)(w:c.eval x≠0)(t:a.rootMultiplicity x%2=1)(r:C μ*b^4=(a^3*(N*c)).derivative)(f:u*a=d*b)(i:e≠0)(q:IsCoprime d u')(n:C μ*h^4=(e^3*(N*l)).derivative)(o:u'*e=d*h):
  (X-C x)^a.rootMultiplicity x∣e:=by
 obtain ⟨dx,eq⟩:=uBDi a c N b d u μ x m j g y w t r f
 have k:b≠0:=by
  intro v;rw[v,rootMultiplicity_zero] at eq;omega
 have un:u≠0:=by
  intro uz;rw[uz,zero_mul] at f;exact mul_ne_zero g k f.symm
 have s:=congrArg (Polynomial.rootMultiplicity x) f;rw[rootMultiplicity_mul (mul_ne_zero un j),rootMultiplicity_mul (mul_ne_zero g k)] at s;have p:=uCIX e l N h d u' μ x m i g dx q n o;apply (le_rootMultiplicity_iff i).mp;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.uwa
open udR
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {F L:Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
lemma uCaO (ι:F→+*L)(a d:F[X][X])(p:IsReduced a d)(G:Finset F)(f:∀ i:ℕ,(a.coeff i).natDegree< G.card)(z:F)(x:L)(s:((a.map (evalRingHom z)).map ι)≠0)(m:ℕ)(em:((a.map (evalRingHom z)).map ι).rootMultiplicity x=m)(o:m%2=1)(en:2<= m)(k:∀ z'∈G,(X-C x)^m∣(a.map (evalRingHom z')).map ι):
  ((a.map (Polynomial.mapRingHom ι)).eval (C x))=0 /\
  ((a.derivative.map (Polynomial.mapRingHom ι)).eval (C x))=0 /\
  ((d.map (Polynomial.mapRingHom ι)).eval (C x))=0:=by
 let j:=Polynomial.mapRingHom ι;let y:L[X]:=C x;let t:L[X][X]:=X-C y;have h:=uCIW ι a ((X-C x)^m) G f k;have ex:t^m∣a.map j:=by simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using h
 obtain ⟨r,ar⟩:=ex
 have sp:(a.map j).map (evalRingHom (ι z))=(a.map (evalRingHom z)).map ι:=by
  apply Polynomial.ext;intro i;simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,j,eval_map_apply]
 have rx:r.eval y≠0:=by
  intro w;have c:=dvd_iff_isRoot.mpr w;change t∣r at c;have gr:t^(m+1)∣a.map j:=by obtain ⟨u,ur⟩:=c;exact ⟨u,by rw[ar,ur,pow_succ];ring⟩
  have l:=_root_.map_dvd (Polynomial.mapRingHom (evalRingHom (ι z))) gr
  have n:(X-C x)^(m+1)∣(a.map (evalRingHom z)).map ι:=by
   rw[<-sp]
   simpa only [t,y,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.coe_evalRingHom,eval_C] using l
  have e:=(le_rootMultiplicity_iff s).mpr n;omega
 obtain ⟨g,_,ag,ad⟩:=p.2.2;have q:d*a.derivative=d.derivative*a:=by rw[ad,ag];ring
 have b:=congrArg (Polynomial.map j) q;simp only[Polynomial.map_mul,<-derivative_map] at b;have e:(d.map j).eval y=0:=uCTz (a.map j) (d.map j) r y m o ar rx b;have ty:t.eval y=0:=by simp[t]
 have dt:t.derivative=1:=by simp[t,derivative_sub]
 have v:(a.map j).eval y=0:=by rw[ar,eval_mul,eval_pow,ty,zero_pow (by omega),zero_mul]
 refine ⟨v,?_,e⟩;change (a.derivative.map j).eval y=0
 rw[<-derivative_map,ar,derivative_mul,derivative_pow,dt,mul_one,eval_add,eval_mul,eval_mul,eval_mul,
  eval_pow,eval_pow,ty,zero_pow (show m-1≠0 by omega),zero_pow (show m≠0 by omega),mul_zero,zero_mul,zero_mul,add_zero]
end ProximityPrize.SubmissionBinaryLower.uwa
namespace ProximityPrize.SubmissionBinaryLower.uADb
open ucq ubi ubw ucF udR
open uf8 uck ucz
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
noncomputable def uAAi (e:K→+*L)(x:L):K[X][X]→+*L[X][X]:=
  (taylorAlgHom (C x)).toRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom e))
end ProximityPrize.SubmissionBinaryLower.uADb
namespace ProximityPrize.SubmissionBinaryLower.uda
open ubi ubw ucq umc
section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP L 2]
local notation (priority := high) "X" => Polynomial.X
noncomputable def u4j (e:K→+*L):
  BiPoly (Polynomial K) →+* BiPoly (Polynomial L):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom e))
lemma uCCM (e:K→+*L)(c:K[X])(o:c.Monic)(f:Finset L)(g:c.map e=∏ a∈f,(X-C a))(b:ℕ)(Q:BiPoly (Polynomial K))(l: ∀ a∈f,fibre a^(2*b)∣u4j e Q):
  umZ (c^(2*b))∣Q:=by
 classical
 let χ:K[X]→+*L[X]:=Polynomial.mapRingHom e;have k:χ.comp C=C.comp e:=by ext u;simp[χ]
 have q:umZ ((c.map e)^(2*b))=locator (Function.Embedding.refl L) f b:=by
  rw[g,<-Finset.prod_pow];simp[umZ,locator,fibre]
 have d:umZ ((c.map e)^(2*b))∣u4j e Q:=by
  rw[q];apply Finset.prod_dvd_of_coprime
  .intro i _ j _ h
   have p:IsUnit (i-j):=(sub_ne_zero.mpr h).isUnit;have m:IsUnit (C i-C j):=by rw[<-map_sub];exact p.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub m).map C).pow
  .exact l
 change C (((c.map e)^(2*b)).map C)∣Q.map (Polynomial.mapRingHom χ) at d;change C ((c^(2*b)).map C)∣Q;rw[C_dvd_iff_dvd_coeff] at d ⊢;intro j;apply (map_dvd_map χ (Polynomial.map_injective e e.injective) ((o.pow _).map C)).mp;have h:=d j;rw[coeff_map] at h
 have n:(((c^(2*b)).map C).map χ)=(((c.map e)^(2*b)).map C):=by
  rw[Polynomial.map_map,k,<-Polynomial.map_map,Polynomial.map_pow]
 rw[n];exact h
end
section
open uck ucz ucV
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
lemma uAuk (e:K→+*L)(p:Polynomial (Polynomial K))(x:L)(n l:ℕ):
  (((taylor (Polynomial.C x) (p.map (Polynomial.mapRingHom e))).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap p).coeff l).map e)).coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp only[Polynomial.map_add,map_add,coeff_add,hp,hq]
 | monomial j a=>
  induction a using Polynomial.induction_on' with
  | add a b ha hb=> simp only[map_add,Polynomial.map_add,coeff_add,ha,hb]
  | monomial i c=>
   simp only[Polynomial.map_monomial,
    Polynomial.Bivariate.swap_monomial_monomial,coeff_monomial,Finsupp.single_apply,
    taylor_coeff,hasseDeriv_monomial,eval_monomial]
   by_cases h:i=l
   .subst l
    simp only[ite_true,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply];simp only[coe_mapRingHom,map_monomial,hasseDeriv_monomial,eval_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_eq_same]
   .simp only[h,Ne.symm h,ite_false,<-C_pow,coeff_mul_C,nsmul_eq_mul,coeff_C_mul,coeff_monomial,Finsupp.single_apply]
    simp only[coe_mapRingHom,map_monomial,<-C_eq_natCast,coeff_C_mul,coeff_monomial,Finsupp.single_apply,h,ite_false,mul_zero,zero_mul,Polynomial.map_zero,map_zero,eval_zero]
lemma uAuj (e:K→+*L)(Q:BiPoly (Polynomial K))(x:L)(j n l:ℕ):
  ((((uiq x 0 (u4j e Q)).coeff j).coeff n).coeff l) =
   (taylor x (((Polynomial.Bivariate.swap (Q.coeff j)).coeff l).map e)).coeff n:=by
 simpa [uiq,u4j,taylor_apply,coeff_map] using
  uAuk e (Q.coeff j) x n l
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open ubl uby ucP ujV ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
lemma uCaQ (a b:K[X])(o:a≠0):
  ∃ ρ:K[X],ρ.Monic/\(∀ x:L,((ρ.map jK).rootMultiplicity x<=1)) /\
  (∀ x:L,(ρ.map jK).eval x=0↔(a.map jK).rootMultiplicity x%2=1/\(b.map jK).eval x≠0):=by
 classical
 let t:=denominator a;let g:=EuclideanDomain.gcd t b;have w:t≠0:=(uta a o).1;have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _;have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _;obtain ⟨r,tr⟩:=gd;have s:g≠0:=fun z=> w (by simp[tr,z])
 have f:r≠0:=fun z=> w (by simp[tr,z])
 let c:=r.leadingCoeff⁻¹;have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr f);let ρ:=C c*r;have k:ρ.Monic:=monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr f));have d (p:K[X]) (n:p≠0):p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have m (x:L):(g.map jK).rootMultiplicity x+(r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2:=by
  have e:=congrArg (fun v:K[X]=> (v.map jK).rootMultiplicity x) tr
  simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (d g s) (d r f))] at e;exact e.symm.trans (uAk9 jK a o x)
 have cc:(jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
 have j (x:L):(ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x:=by
  simp only[ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (d r f)),
   rootMultiplicity_C,zero_add]
 refine ⟨ρ,k,(fun x=> by rw[j];have p:=m x;omega),?_⟩
 intro x;change (ρ.map jK).IsRoot x↔_;rw[<-rootMultiplicity_pos (d ρ k.ne_zero),j];have eq:=m x;constructor
 .intro y
  have gr:(g.map jK).eval x≠0:=fun z=> by have q:=(rootMultiplicity_pos (d g s)).mpr z;omega
  have rt:(t.map jK).eval x=0:=by
   rw[tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (d r f)).mp y,mul_zero]
  refine ⟨by omega,?_⟩
  intro i;apply gr;dsimp only[g];rw[EuclideanDomain.gcd_eq_gcd_ab];simp[rt,i]
 .rintro ⟨h,i⟩
  have gx:(g.map jK).eval x≠0:=by
   intro z;obtain ⟨l,v⟩:=gb;apply i;rw[v,Polynomial.map_mul,eval_mul,z,zero_mul]
  rw[rootMultiplicity_eq_zero gx] at eq;omega
private lemma uBkl {F:Type*} [Field F] [IsAlgClosed F](r a:F[X])(d:r≠0)(c:a≠0)(f:∀ x:F,r.rootMultiplicity x<=1)(b:∀ x:F,r.eval x=0→a.eval x=0):r.natDegree<= a.natDegree:=by
 classical
 let R:=r.roots.toFinset;let A:=a.roots.toFinset
 have g:R⊆A:=by
  intro x hx;exact Multiset.mem_toFinset.mpr ((mem_roots c).mpr (b x ((mem_roots d).mp (Multiset.mem_toFinset.mp hx))))
 have j:=ujo r R (Finset.Subset.refl R)
 have k: ∑ x∈R,r.rootMultiplicity x <= ∑ x∈R,a.rootMultiplicity x:=by
  apply Finset.sum_le_sum;intro x hx;have e:=(rootMultiplicity_pos c).mpr (b x ((mem_roots d).mp (Multiset.mem_toFinset.mp hx)));exact (f x).trans e
 have i:=ujo a A (Finset.Subset.refl A)
 have h: ∑ x∈R,a.rootMultiplicity x <= ∑ x∈A,a.rootMultiplicity x:=
  Finset.sum_le_sum_of_subset_of_nonneg g (by intros;omega)
 omega
lemma uCZ6 (D:ubN)(d:D.gj 1=0):
  ∃ ρ:K[X],ρ.Monic/\ρ.natDegree<=(D.gj 2).natDegree/\(∀ x:L,(ρ.map jK).rootMultiplicity x<=1) /\
   u9X D ρ.natDegree /\
   ∀ x:L,(ρ.map jK).eval x=0->((D.gj 2).map jK).rootMultiplicity x%2=1 /\
    (∀ i:I,jK (BinaryIRSProfile.domain i)≠x)/\((D.gj 0).map jK).eval x≠0:=by
 classical
 obtain ⟨E,count,each⟩:=uCcC D d;obtain ⟨ρ,mon,simple,eq⟩:=uCaQ (D.gj 2) (Ndom*D.gj 0) D.ucc;have b:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero;have a:=(Polynomial.map_ne_zero_iff (jK).injective).mpr D.ucc
 have bound:ρ.natDegree<=(D.gj 2).natDegree:=by
  have g:=uBkl (ρ.map jK) ((D.gj 2).map jK) b a simple (by
   intro x hx;have o:=((eq x).mp hx).1;exact (rootMultiplicity_pos a).mp (by omega))
  simpa only [natDegree_map] using g
 have f:E⊆(ρ.map jK).roots.toFinset:=by
  intro x hx;obtain ⟨o,far,c⟩:=each x hx;apply Multiset.mem_toFinset.mpr;apply (Polynomial.mem_roots b).mpr;apply (eq x).mpr;refine ⟨o,?_⟩;rw[Polynomial.map_mul,eval_mul];apply mul_ne_zero _ c;unfold Ndom;rw[Polynomial.map_prod,eval_prod];apply Finset.prod_ne_zero_iff.mpr;intro i _;simp only[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr (Ne.symm (far i))
 have le:=(Finset.card_le_card f).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _));rw[natDegree_map] at le;obtain ⟨B,budget,tax,common⟩:=count;refine ⟨ρ,mon,bound,simple,⟨B,budget,by omega,common⟩,?_⟩
 intro x hx;obtain ⟨o,n⟩:=(eq x).mp hx;rw[Polynomial.map_mul,eval_mul] at n;refine ⟨o,?_,right_ne_zero_of_mul n⟩;rintro i rfl;have e:=ucP.ujw i;apply left_ne_zero_of_mul n;rw[eval_map_apply,e,map_zero]
end
section
open ubl udD ucZ ubY ucb ujV
open ukA (uep)
open ubi ubw udR uby ucK ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
lemma uBN8 (p:K[X][X])(z:K)(x:L):
  ((p.map (Polynomial.mapRingHom jK)).eval (C x)).eval (jK z) =
  ((p.map (evalRingHom z)).map jK).eval x:=by
 have sp:(p.map (Polynomial.mapRingHom jK)).map (evalRingHom (jK z))=
   (p.map (evalRingHom z)).map jK:=by
  apply Polynomial.ext;intro i;simp only[coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,eval_map_apply]
 rw[<-sp];have h:=Polynomial.eval_map_apply (p:=p.map (Polynomial.mapRingHom jK)) (evalRingHom (jK z)) (C x);simpa only [Polynomial.coe_evalRingHom,eval_C] using h.symm
lemma NativeAt.uAch {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {p:K[X]} {A:Finset I}(h:NativeAt f z p A):
  h.D.gj 0=((f.F.coeff 1).coeff 0).map (evalRingHom z):=by
 have ev:h.D.f1.coeff 0=h.D.gj 0:=by simpa only [Fin.val_zero,Nat.mul_zero] using h.D.ukh 0
 have a:h.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-h.contact];unfold ubY.ubN.f1
  rfl
 rw[<-ev,a];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
lemma uAip {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}(hq:q=1\/q=2)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(c: ∀ z∈S,NativeAt f z (P z) (Az z)) {b k:K}(h:b∈S)(aa:k∈S)(af:b≠k)(ad:LowRepresentative (c b h))(y:ujF.Geometry f)(p:MiddleStable f b)(l:(c b h).D.gj 1=0)(w:2*(f.WF-5242874)< S.card)(ai:mixed q f.F+(f.WF-5242874)/3<S.card)(d:K[X][X])(ae:IsReduced ((f.F.coeff 1).coeff 4) d):
  let D:=(c b h).D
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
 let n₀:=c b h;let a:=(f.F.coeff 1).coeff 4;obtain ⟨ρ,mon,bounded,simple,count,good⟩:=uCZ6 n₀.D l
 obtain ⟨recv,g,u,v,E,gn,cap,exc,_,rep,der,cop,_⟩:=
  uCab hq S P Az c h aa af ad y p l w
 let e: ↥S:=⟨b,h⟩;let G:Finset K:=((Finset.univ:Finset (↥S)) \ E).image Subtype.val
 have t:G.card=S.card-E.card:=by
  rw[show G=((Finset.univ:Finset (↥S)) \ E).image Subtype.val from rfl,
   Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_univ,Fintype.card_coe]
 have ab:mixed q f.F< G.card:=by rw[t];omega
 have μn:jK (Ndom.coeff 1)≠0:=(_root_.map_ne_zero jK).mpr ue4.2.1
 have j (z:↥S):((c z.val z.property).D.gj 2).map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr (c z.val z.property).D.ucc
 refine ⟨ρ,mon,bounded,simple,count,?_⟩;intro x hx;obtain ⟨odd,away,cx⟩:=good x hx;have o:(Ndom.map jK).eval x≠0:=u0m x away;let m:=((n₀.D.gj 2).map jK).rootMultiplicity x
 have ag:2<= m:=by
  have ac:=(uBDi _ _ _ _ _ _ _ x μn (j e) gn o cx odd (der e) (rep e)).2;change 4*_+1=3*m at ac;omega
 have r (z':K) (hz:z'∈G):(X-C x)^m∣(a.map (evalRingHom z')).map jK:=by
  obtain ⟨s,hs,rs⟩:=Finset.mem_image.mp hz;subst z';have hh:s∉E:=(Finset.mem_sdiff.mp hs).2;dsimp only[a];rw[<-(c s.val s.property).leading_specialization]
  exact uBTm _ _ _ _ _ _ _ _ _ _ _ x μn (j e) gn o cx odd
   (der e) (rep e) (j s) (cop s hh) (der s) (rep s)
 have spec:n₀.D.gj 2=a.map (evalRingHom b):=n₀.leading_specialization;have em:((a.map (evalRingHom b)).map jK).rootMultiplicity x=m:=by rw[<-spec]
 have un:((a.map (evalRingHom b)).map jK)≠0:=by rw[<-spec];exact j e
 have ah:=uCaO jK a d ae G (fun i=>(uASi f.F q _ 1 4 i le_rfl).trans_lt ab)
  b x un m em odd ag r
 have nz:((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0:=by
  intro z;have n:=uBN8 ((f.F.coeff 1).coeff 0) b x;rw[z,eval_zero,<-NativeAt.uAch n₀] at n;exact cx n.symm
 exact ⟨away,cx,nz,ah⟩
end
section
open ubl ukA ubi ubw ucZ ubY
open ucb ujV udR ucK ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.uwa
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
lemma uAiq {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(h:∀ z∈S,NativeAt f z (P z) (Az z))(e:K) {m:K[X]} {k:Finset I}(base:NativeAt f e m k)(w:(f.F.coeff 1).coeff 2=0)(r:K[X])(y:r.Monic)(roots:∀ x:L,(r.map jK).eval x=0->((base.D.gj 0).map jK).eval x≠0 /\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0):
  ∃ bad:Finset K,bad.card<= r.natDegree*mixed q f.F /\
   ∀ z∈S,z∉bad->IsCoprime r (((ubu f.F z).coeff 1).eval (P z)):=by
 classical
 let c:=(f.F.coeff 1).coeff 0;let a:=(f.F.coeff 1).coeff 4;let E:=(r.map jK).roots.toFinset;let d (x:L):=S.filter fun z=> ((c.map (evalRingHom z)).map jK).eval x=0
 have g:(r.map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr y.ne_zero;have root (x:L) (hx:x∈E):(r.map jK).eval x=0:=(mem_roots g).mp (Multiset.mem_toFinset.mp hx)
 have p (x:L) (hx:x∈E):(d x).card<= mixed q f.F:=by
  by_contra! large
  have j (n:ℕ):(c.coeff n).natDegree<(d x).card:=
   (uASi f.F q _ 1 0 n le_rfl).trans_lt large
  have ev (z:K) (hz:z∈d x):X-C x∣(c.map (evalRingHom z)).map jK:=
   dvd_iff_isRoot.mpr (Finset.mem_filter.mp hz).2
  have v:=uBl2 jK c (X-C x) (d x) j ev e;apply (roots x (root x hx)).1;rw[NativeAt.uAch base];exact dvd_iff_isRoot.mp v
 let bad:=E.biUnion d
 have i:bad.card<= r.natDegree*mixed q f.F:=by
  have n:=Finset.card_biUnion_le (s:=E) (t:=d);have le:=Finset.sum_le_sum p;have rc:E.card<= r.natDegree:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[natDegree_map]))
  exact n.trans (le.trans (by simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (mixed q f.F) rc))
 refine ⟨bad,i,?_⟩;intro z hz good;let b:=h z hz;have l:b.D.gj 1=0:=by rw[b.middle_specialization,w,Polynomial.map_zero]
 apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr;intro x;simp only[aeval_def,eval₂_eq_eval_map]
 by_cases hx:(r.map jK).eval x=0
 .right
  have o:x∈E:=Multiset.mem_toFinset.mpr ((mem_roots g).mpr hx)
  have cc:((c.map (evalRingHom z)).map jK).eval x≠0:=by
   intro zz;exact good (Finset.mem_biUnion.mpr ⟨x,o,Finset.mem_filter.mpr ⟨hz,zz⟩⟩)
  have ax:((b.D.gj 2).map jK).eval x=0:=by
   rw[b.leading_specialization,<-uBN8,(roots x hx).2,eval_zero]
  have eq:b.D.f1=(ubu f.F z).coeff 1:=by
   rw[<-b.contact];unfold ubN.f1
   rfl
  rw[<-eq,uAVh b.D l,eval_add,eval_mul,eval_C,eval_C,
   Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ax,zero_mul,zero_add,
   NativeAt.uAch b]
  exact cc
 .exact Or.inl hx
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz ubo
open umc up3 ujb udC
open ukL ueF ucZ
open ucF udR uda ueP uby uf8
open ucb ubQ ubY ujV
open uADb ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
section ExteriorTestsSlope2
variable {K₀:Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T:ℕ}
abbrev uwS (b J s cap deg:ℕ):=
 Σ h:Fin b,Fin (J+3*s+2*h.val+1) × Fin (cap+1) × Fin deg
noncomputable def u0J (F:ContactPoly (Polynomial K₀))(a:K₀[X])(b J cap:ℕ):
  Global K₀ w W s q T →ₗ[K₀] (uwS b J s cap a.natDegree->K₀):=
 LinearMap.pi fun ⟨h,j,l,i⟩=>
  (lcoeff K₀ i.val).comp ((modByMonicHom a).comp ((hasseDeriv (2*h.val)).comp
   (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
    (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (uCZY F))))))
lemma uCCF (F:ContactPoly (Polynomial K₀))(a:K₀[X])(d:a.Monic)(b J cap:ℕ)(u:Global K₀ w W s q T)(k:u0J F a b J cap u=0)
  {h j l:ℕ}(e:h<b)(g:j<= J+3*s+2*h)(m:l<= cap):
  a∣hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l):=by
 by_cases c:a=1
 .rw[c];exact one_dvd _
 apply (modByMonic_eq_zero_iff_dvd d).mp;ext i;rw[coeff_zero]
 by_cases f:i < a.natDegree
 .exact congrFun k ⟨⟨h,e⟩,⟨j,Nat.lt_succ_of_le g⟩,⟨l,by omega⟩,⟨i,f⟩⟩
 .exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ d c).trans_le (by omega))
lemma uCCH {c:Type*} [Field c](e:K₀ →+* c)(F:ContactPoly (Polynomial K₀))(a:K₀[X])(i:a.Monic)(b J cap:ℕ)(u:Global K₀ w W s q T)(k:u0J F a b J cap u=0)
  {h j l:ℕ}(d:h<b)(f:j<= J+3*s+2*h)(g:l<= cap)
  {x:c}(m:(a.map e).eval x=0):
  (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0:=by
 obtain ⟨v,hv⟩:=uCCF F a i b J cap u k d f g;rw[taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,m,zero_mul]
lemma uAeG (b J s cap deg:ℕ):
  Fintype.card (uwS b J s cap deg) =
  (∑ h:Fin b,(J+3*s+2*h.val+1))*(cap+1)*deg:=by
 simp only[uwS,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin];simp only[Finset.sum_mul,Nat.mul_assoc]
private lemma uCCP {R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,Polynomial.map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial];simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma uCCG {c:Type} [Field c] [CharP c 2] {H:ℕ}(e:K₀ →+* c)(F:ContactPoly (Polynomial K₀))(d:K₀[X])(k:d.Monic)(b J:ℕ)(u:Global K₀ w W s q T)(n:0<w)(height:ucK.mixed q F<= H)(m:u0J F d b J (T+s*H) u=0) {x:c}(o:(d.map e).eval x=0)
  {h j:ℕ}(g:h<b)(i:j<= J+3*s+2*h):
  ((uiq x 0 (u4j e (resultant F (source q T u) 1 s))).coeff j).coeff (2*h)=0:=by
 ext l;rw[coeff_zero,uAuj]
 by_cases f:l<= T+s*H
 .exact uCCH e F d k b J (T+s*H) u m g i f o
 .have p:(Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l=0:=by
   ext a;rw[coeff_zero,uCCP]
   by_contra ne
   have z:=ubo.uv9 F (source q T u) q H T s height
    (unI n u).2.2.2 a j l ne
   simp only[zero_mul,zero_add,one_mul] at z;omega
  rw[p,Polynomial.map_zero,map_zero,coeff_zero]
end ExteriorTestsSlope2
section TightJetCap1
private def ulP {R:Type*} [CommRing R](p:R[X][X])(n:ℕ):Prop:=
 ∀ (i j:ℕ),n+i<j->(p.coeff j).coeff i=0
private lemma uCQf {R:Type*} [CommRing R] {p q:R[X][X]} {n:ℕ}(a:ulP p n)(b:ulP q n):ulP (p+q) n:=by intro i j e;simp only[coeff_add,a i j e,b i j e,zero_add]
private lemma u7X {R:Type*} [CommRing R] {p q:R[X][X]} {m n:ℕ}(b:ulP p m)(c:ulP q n):ulP (p*q) (m+n):=by
 intro i j e;rw[coeff_mul,finsetSum_coeff];apply Finset.sum_eq_zero;intro a hab;have eq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hab;rw[coeff_mul];apply Finset.sum_eq_zero;intro d hxy;have f:=Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
 by_cases h:m+d.1<a.1
 .rw[b _ _ h,zero_mul]
 .rw[c _ _ (by omega),mul_zero]
private lemma uAUW {R:Type*} [CommRing R] {p:R[X][X]} {n:ℕ}(b:ulP p n)(k:ℕ):ulP (p^k) (k*n):=by
 induction k with
 | zero=>
  intro i j hj;have a:j≠0:=by omega
  have e:(1:R[X][X]).coeff j=0:=coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero a)
  rw[pow_zero,e,coeff_zero]
 | succ k ih=> rw[pow_succ,Nat.succ_mul];exact u7X ih b
private lemma uA2E {R:Type*} [CommRing R] {p:R[X][X]} {m n:ℕ}(a:ulP p m)(h:m<= n):ulP p n:=by intro i j e;exact a _ _ (by omega)
private lemma uA2D {R:Type*} [CommRing R](p:R[X]):ulP (C p:R[X][X]) 0:=by
 intro i j h;have e:j≠0:=by omega
 simp[coeff_C,e]
private lemma jet1_Y {R:Type*} [CommRing R]:ulP (X:R[X][X]) 1:=by
 intro i j h;have e:j≠1:=by omega
 simp[coeff_X,Ne.symm e]
private lemma uA2F {R ι:Type*} [CommRing R](s:Finset ι)(p:ι->R[X][X])(n:ℕ)(h: ∀ a∈s,ulP (p a) n):ulP (∑ a∈s,p a) n:=by
 intro i j b;rw[finsetSum_coeff,finsetSum_coeff];exact Finset.sum_eq_zero (fun a ha=> h a ha i j b)
private lemma uCQg {R:Type*} [CommRing R](A a b:R[X][X])(c:R[X])(J s d e k:ℕ)(i:ulP A 4)(g:ulP a 2)(f:ulP b 3)(l:e=d-J)(j:d<= J+s)(n:k+e<= s)(m:k+e<= d):
  ulP (C c*b^e*A^k*a^(s-e-k)*(X:R[X][X])^(d-e-k)) (J+3*s):=by
 have h:=u7X (u7X (u7X (u7X (uA2D c) (uAUW f e))
  (uAUW i k)) (uAUW g (s-e-k))) (uAUW jet1_Y (d-e-k))
 apply uA2E h;simp only[zero_add,Nat.mul_one];omega
private lemma uBAj {R:Type*} [CommRing R](F G H:R[X])(n m:ℕ)(i:G.natDegree<= n)(f:H.natDegree<= m)(e:F.natDegree<=1):
  resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m:=by
 let g:=G.natDegree;let h:=H.natDegree;have b:n=g+(n-g):=by dsimp only[g];omega
 have a:m=h+(m-h):=by dsimp only[h];omega
 have c:n+m=(g+h)+((n-g)+(m-h)):=by dsimp only[g,h];omega
 have d:=resultant_mul_right F G H 1 e;rw[c,resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,d];rw[b,resultant_add_right_deg _ _ _ _ _ (by rfl:G.natDegree<= g)]
 rw[a,resultant_add_right_deg _ _ _ _ _ (by rfl:H.natDegree<= h)]
 simp only[<- b,<- a,pow_add];ring
private lemma uCeb {R:Type*} [CommRing R](F H:R[X])(n:ℕ)(a:H.natDegree<=1)(b:F.natDegree<=1):
  resultant F (H^n) 1 n=(resultant F H 1 1)^n:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[pow_succ,uBAj F (H^n) H n 1 ((natDegree_pow_le_of_le n a).trans (by simp)) a b,
   ih,pow_succ]
private lemma uBlf {R:Type*} [CommRing R](G:R[X][X])(d k:ℕ)(h:Homogeneous d G):
  G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k):=by
 rw[C_mul_X_pow_eq_monomial];apply Polynomial.ext;intro j
 by_cases e:j=d-k
 .subst j;simp
 .rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]
private lemma uBlh {R:Type*} [CommRing R](G:R[X][X])(d k:ℕ)(h:Homogeneous d G)(a:d<k):G.coeff k=0:=by
 apply Polynomial.ext;intro j;rw[h _ _ (by omega),coeff_zero]
private lemma uCWk {R B:Type*} [CommRing R] [CommRing B](φ:R →+* B)(G:R[X][X])(d:ℕ)(h:Homogeneous d G):Homogeneous d (G.map (Polynomial.mapRingHom φ)):=by
 intro k j e;simp only[coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]
private lemma uDHZ {R:Type*} [CommRing R] [CharP R 2](F:R[X][X][X])(a b:R[X]):resultant F (nativeLinear a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1:=by
 rw[unr];simp[Finset.sum_range_succ,nativeLinear,coeff_mul_X,add_comm]
private lemma uCWl {R B:Type*} [CommRing R] [CommRing B](φ:R →+* B)(a b:R):
  (nativeLinear a b).map (Polynomial.mapRingHom φ)=nativeLinear (φ a) (φ b):=by
 simp only[nativeLinear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  Polynomial.coe_mapRingHom]
private lemma uDHh {R:Type*} [CommRing R] [CharP R 2](F G:R[X][X][X])(a b:R[X])(J s d e:ℕ)(f:F.natDegree<=1)(o:G.natDegree<= s-e)(c:Homogeneous (d-e) G)(p:e=d-J)(r:e<= s)(ds:d<= J+s)(n:ulP (F.coeff 0) 4)(m:ulP (F.coeff 1) 2)(l:ulP (C a*F.coeff 0+C b*X*F.coeff 1) 3):
  ulP (resultant F (nativeLinear a b^e*G) 1 s) (J+3*s):=by
 classical
 let lin:=nativeLinear a b
 have g:lin.natDegree<=1:=by
  dsimp only[lin,nativeLinear];apply (natDegree_add_le _ _).trans;apply max_le
  .exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  .rw[natDegree_C];decide
 have t:(lin^e).natDegree<= e:=(natDegree_pow_le_of_le e g).trans (by simp)
 change ulP (resultant F (lin^e*G) 1 s) _;have h:=uBAj F (lin^e) G e (s-e) t o f;rw[Nat.add_sub_of_le r] at h
 rw[h,uCeb F lin e g f,show resultant F lin 1 1=_ from uDHZ F a b,
  unr,Finset.mul_sum]
 apply uA2F;intro k hk;have w:k<= s-e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 by_cases v:k<= d-e
 .rw[uBlf G _ _ c]
  have q:=uCQg (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
   ((G.coeff k).coeff (d-e-k)) J s d e k n m l p ds (by omega) (by omega)
  convert q using 1<;>ring
 .rw[uBlh G _ _ c (by omega),zero_mul,zero_mul,mul_zero]
  intro i j _;simp
private lemma uCaC {R F:Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2](φ:F[X][X] →+* R[X])(f:R[X][X][X])(a:F[X][X])(w W s q T J:ℕ)(e:0<w)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)->F)(h:f.natDegree<=1)(l:ulP (f.coeff 0) 4)(k:ulP (f.coeff 1) 2)(j:ulP (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 3):
  ulP (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s):=by
 classical
 let b:=Grades w W s q T J a.natDegree (seedDegree a);let r:b->ℕ:=fun d=> cut J d.val.val
 let B (d:b):=(gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ);let H (d:b):=nativeLinear (φ a) (φ a.derivative)^(r d)*B d
 have m (d:b):ulP (resultant f (H d) 1 s) (J+3*s):=by
  obtain ⟨_,sl,_,_⟩:=unI e
   (udR.extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
    (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i=> u ⟨d,i⟩))
  have gr:=uAtT e (fun i=> u ⟨d,i⟩)
  change Homogeneous (d.val.val-r d) (gradedSlice a w W s q T J u d) at gr;change (gradedSlice a w W s q T J u d).natDegree<= s-r d at sl;have c:=d.property.2.1;change r d<= s at c
  exact uDHh f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) h
   (natDegree_map_le.trans sl) (uCWk φ _ _ gr) rfl c
   (by dsimp only[r,cut] at c;omega) l k j
 have n:(gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d:b,H d:=by
  change (∑ d:b,nativeLinear a a.derivative^(r d)*gradedSlice a w W s q T J u d).map _=_;simp only[Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,uCWl,H,B]
 rw[n]
 have g:resultant f (∑ d:b,H d) 1 s = ∑ d:b,resultant f (H d) 1 s:=by
  simp only[unr,finsetSum_coeff,Finset.sum_mul];rw[Finset.sum_comm]
 rw[g];exact uA2F _ _ _ (fun d _=> m d)
private lemma uArg (e:K →+* L)(x:L)(p:K[X][X]):
  (uAAi e x p).coeff 0=(p.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 0=_;rw[taylor_coeff_zero,Polynomial.coe_mapRingHom]
private lemma uBcm (e:K →+* L)(x:L)(p:K[X][X]):
  (uAAi e x p).coeff 1=(p.derivative.map (Polynomial.mapRingHom e)).eval (C x):=by
 change (taylor (C x) _).coeff 1=_;rw[taylor_coeff,hasseDeriv_one,Polynomial.coe_mapRingHom,derivative_map]
private lemma uDbA (F:ContactPoly (Polynomial K))(f:F.natDegree<=1)(e:contactDeriv F=0):(F.coeff 1).coeff 1=0/\(F.coeff 1).coeff 3=0:=by
 have d:=(uAsK F f e).1;have b:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 0) d
 have a:=congrArg (fun p:BiPoly (Polynomial K)=> p.coeff 2) d
 simp only[coeff_derivative,coeff_zero] at b a;constructor
 .simpa using b
 .have c:((2:ℕ):K[X][X])+1=1:=by rw[Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add]
  rw[c,mul_one] at a;exact a
lemma uDcs (e:K →+* L)(x:L)(F:ContactPoly (Polynomial K))(d:K[X][X])(y:IsReduced ((F.coeff 1).coeff 4) d)(b:F.natDegree<=1)(r:contactDeriv F=0)(c:(F.coeff 0).natDegree<=5)(g:(F.coeff 1).natDegree<=4)(t:(F.coeff 1).coeff 2=0)(a:((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x))=0 /\
      (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x)=0 /\
      (d.map (Polynomial.mapRingHom e)).eval (C x)=0)(w W s q T J:ℕ)(hw:1<w)(u:Global K w W s q T)(cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J):
  ulP ((resultant F (source q T u) 1 s).map (uAAi e x)) (J+3*s):=by
 let φ:=uAAi e x;let f:=F.map (Polynomial.mapRingHom φ)
 have l (k n:ℕ):((f.coeff k).coeff n).coeff 0 =
   ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,uArg]
 have aa (k n:ℕ):((f.coeff k).coeff n).coeff 1 =
   ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)):=by
  simp only[f,coeff_map,Polynomial.coe_mapRingHom,φ,uBcm]
 have top (k:ℕ):(f.coeff k).natDegree<=(F.coeff k).natDegree:=by
  change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree<=_;simp only[coeff_map,Polynomial.coe_mapRingHom];exact natDegree_map_le
 obtain ⟨one,three⟩:=uDbA F b r
 have fa (j:ℕ) (small:4<j):((f.coeff 0).coeff j).coeff 0=0:=by
  by_cases h:5<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (c.trans_lt h)),coeff_zero]
  .have z:j=5:=by omega
   rw[z,l,uAsM F b r];exact a.2.1
 have ad (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 0=0:=by
  by_cases h:4<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (g.trans_lt h)),coeff_zero]
  .rw[l]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   .simp[one]
   .simp[t]
   .simp[three]
   .exact a.1
 have ae (j:ℕ) (small:0<j):((f.coeff 1).coeff j).coeff 1=0:=by
  by_cases h:4<j
  .rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (g.trans_lt h)),coeff_zero]
  .rw[aa]
   have cases:j=1\/j=2\/j=3\/j=4:=by omega
   rcases cases with rfl | rfl | rfl | rfl
   .simp[one]
   .simp[t]
   .simp[three]
   .exact a.2.1
 have ac:ulP (f.coeff 0) 4:=by
  intro i j hj
  cases i with
  | zero=> exact fa j (by omega)
  | succ i'=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (c.trans_lt (by omega))),coeff_zero]
 have m:ulP (f.coeff 1) 2:=by
  intro i j hj
  match i with
  | 0=> exact ad j (by omega)
  | 1=> exact ae j (by omega)
  | i'+2=>
   rw[coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (g.trans_lt (by omega))),coeff_zero]
 have o:(φ d).coeff 0=0:=(uArg e x d).trans a.2.2
 have ab:ulP (C (φ d)*f.coeff 0+C (φ d.derivative)*X*f.coeff 1) 3:=by
  apply uCQf
  .intro i j hj
   rw[coeff_C_mul]
   match i with
   | 0=> rw[mul_coeff_zero,o,zero_mul]
   | 1=>
    rw[coeff_mul,Finset.Nat.sum_antidiagonal_succ];simp only[Finset.Nat.antidiagonal_zero,Finset.sum_singleton,o,zero_mul,zero_add,fa j (by omega),mul_zero]
   | i'+2=>
    rw[coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (c.trans_lt (by omega))),mul_zero,coeff_zero]
  .exact uA2E (u7X (u7X (uA2D (φ d.derivative)) jet1_Y) m) (by decide)
 obtain ⟨ci,cs,cw,ct⟩:=unI (show 0<w by omega) u
 obtain ⟨v,ve⟩:=uAzb y.1 y.2.1 w W s q T J hw (source q T u) ci cw cs ct cap;have bound:=uCaC φ f d w W s q T J (by omega) v (natDegree_map_le.trans b) ac m ab
 rw[ve] at bound
 have eq:=resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L))
  F (source q T u) 1 s (Polynomial.mapRingHom (uAAi e x))
 exact (congrArg (fun p:L[X][X][X]=> ulP p (J+3*s)) eq).mp bound
end TightJetCap1
section DescentAndCapture
private lemma uCCN (r:K[X])(b:r.Monic)(a: ∀ x:L,(r.map jK).rootMultiplicity x<=1):
  r.map jK = ∏ x∈(r.map jK).roots.toFinset,(X-C x):=by
 classical
 let p:=r.map jK
 have c:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
  intro x;rw[count_roots];exact a x)
 change p=(p.roots.toFinset.val.map (fun x:L=> X-C x)).prod
 rw[Multiset.toFinset_val,Multiset.dedup_eq_self.mpr c];exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (b.map _)
private lemma uDLR (x:L)(Q:BiPoly (Polynomial K))(n j:ℕ):
  ((uiq x 0 (u4j jK Q)).coeff j).coeff n =
  ((Q.map (uAAi jK x)).coeff j).coeff n:=by
 apply Polynomial.ext;intro l;rw[uAuj];rw[coeff_map];change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l;exact (uAuk jK (Q.coeff j) x n l).symm
lemma uAio {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d:K[X][X])(ad:IsReduced ((f.F.coeff 1).coeff 4) d)(ac:(f.F.coeff 1).coeff 2=0)(W s T J c:ℕ)(ρ:K[X])(g:ρ.Monic)(o: ∀ x:L,(ρ.map jK).rootMultiplicity x<=1)(w: ∀ x:L,(ρ.map jK).eval x=0 ->
    ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 /\
    ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 /\
    (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 /\
    (d.map (Polynomial.mapRingHom jK)).eval (C x)=0)(u:Global K wY W s q T)(cap:(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J)(p:u0J f.F ρ c J (T+s*mixed q f.F) u=0):
  umZ (ρ^(2*c))∣resultant f.F (source q T u) 1 s:=by
 classical
 let G:=source q T u;let Q:=resultant f.F G 1 s;let e:=Polynomial.mapRingHom jK;let a:=mapCPoly e f.F;let b:=mapCPoly e G;have ci:=unI (wY:=wY) (by decide) u
 have aa:a.natDegree<=1:=by
  dsimp only[a,mapCPoly,Polynomial.coe_mapRingHom];exact natDegree_map_le.trans f.slope.le
 have dg:b.natDegree<= s:=by
  dsimp only[b,mapCPoly,Polynomial.coe_mapRingHom];exact natDegree_map_le.trans ci.2.1
 have t:contactDeriv a=0:=by rw[<- uA8k,f.invariant,map_zero]
 have v:contactDeriv b=0:=by
  change contactDeriv (mapCPoly e G)=0;rw[<- uA8k,show contactDeriv G=0 from ci.1,map_zero]
 have l:resultant a b 1 s=u4j jK Q:=by
  exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 s
   (u4j jK)
 have rn:ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr g.ne_zero
 apply uCCM jK ρ g (ρ.map jK).roots.toFinset
  (uCCN ρ g o) c
 intro x hx;have z:(ρ.map jK).eval x=0:=(mem_roots rn).mp (Multiset.mem_toFinset.mp hx);obtain ⟨un,van⟩:=w x z
 have n: ¬C ((X:L[X][X])-C (C x))∣a.coeff 1:=by
  intro m;rw[C_dvd_iff_dvd_coeff] at m;have y:=m 0;have zz:=dvd_iff_isRoot.mp y;apply un;change ((a.coeff 1).coeff 0).eval (C x)=0 at zz;simpa only [a,mapCPoly,Polynomial.coe_mapRingHom,coeff_map,e] using zz
 have r:=uDcs jK x f.F d ad f.slope.le f.invariant (f.degree 0) f.quartic.le ac van
  wY W s q T J (by decide) u cap
 let k:=resultant a b 1 s;rw[<- l];apply ut1.uAUq a b x 0 c s k.natDegree 0 aa dg t v n
 .change k.natDegree<= k.natDegree+4*s;omega
 .intro i j h;omega
 .intro i hi j _ _
  rw[l]
  by_cases ab:j<= J+3*s+2*i
  .exact uCCG jK f.F ρ g c J u (by decide) le_rfl p z hi ab
  .rw[uDLR]
   exact r (2*i) j (by omega)
end DescentAndCapture
end ProximityPrize.SubmissionBinaryLower.uzs
end
namespace ProximityPrize.SubmissionBinaryLower.uoj
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open uck ucz ucK ujb
open udC ueF
open uda ucb
open udR ucF uby
open ubx (linePow udz)
open ueK (exceptional)
open udj (regular three)
open udD (G_val)
open uzs
open ucV ucT.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
end ProximityPrize.SubmissionBinaryLower.uoj
end
end UnitGroupOfZeroMiddleHybridDebt6407
section UnitBlockZ50Capture
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.uoj
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ucZ ucK ucz
open ueS udC uda
open udH (udb)
open ueK (exceptional)
open scoped BigOperators Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def usa (s J T H depth d:ℕ):ℤ:=
 ∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*((T:ℤ)+i*H+1)+((J:ℤ)+5*i+1)*H))
def unv (p:Plan)(q H:ℕ)(c:Fin 6):ℤ:=
 if c=2 then usa p.s (p.J+p.s) (q*p.seed) H p.u 4 else
 if c=4 then usa p.s (p.J+p.s) (q*p.seed) H p.v 1 else 0
def uxv (p:Plan)(q H:ℕ)(n:Fin 6->ℕ):ℤ:=
 ∑ c,(n c:ℤ)*(primaryDebt p q H c+regularDebt p q H c+unv p q H c)
lemma uDhm (s J T H depth d:ℕ)(b:H<= T)(a:d<= J):
  (∑ i:Fin depth,(((ugH s J T H i.val).card:ℤ)-(ugN s J T H d i.val).card))<=
   usa s J T H depth d:=by
 unfold usa;rw[<-Fin.sum_univ_eq_sum_range];apply Finset.sum_le_sum;intro i _;unfold ugH ugN;rw[card_box,card_box];have h:H<= T+i.val*H:=b.trans (Nat.le_add_right ..);have j:d<= J+5*i.val:=a.trans (Nat.le_add_right ..)
 push_cast [Nat.cast_sub h,Nat.cast_sub j]
 have c:0<=((s:ℤ)+2*(i:ℕ)+1)*((d:ℤ)*H):=by positivity
 nlinarith only[c]
private lemma uArp {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I)(cap:f.k i<=3):
  i∈regularSites f↔pointClass f i=1\/pointClass f i=3:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[regularSites,pointClass,k,ex]
private lemma uBdZ {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I)(cap:f.k i<=3):
  i∈exceptionalSites f↔pointClass f i=2\/pointClass f i=4:=by
 interval_cases k:f.k i<;>by_cases ex:exceptional f i<;>simp[exceptionalSites,pointClass,k,ex]
private lemma uBda {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I)(cap:f.k i<=3)(ex:i∈exceptionalSites f):
  (pointClass f i=2/\tailDegree f i=4)\/(pointClass f i=4/\tailDegree f i=1):=by
 have h:=(Finset.mem_filter.mp ex).2;rcases h.1 with one|two
 .exact Or.inl ⟨by simp[pointClass,one,h.2],by simp[tailDegree,one]⟩
 .exact Or.inr ⟨by simp[pointClass,two,h.2],by simp[tailDegree,two]⟩
private lemma uBYB {J:Type*} [Fintype J](a b:J->ℕ):
  ((∑ i,a i:ℕ):ℤ)-(∑ i,b i:ℕ)=∑ i,((a i:ℤ)-b i):=by
 simp only[Nat.cast_sum,Finset.sum_sub_distrib]
lemma uAin {u₀ u₁:I-> K} {q:ℕ}(p:Plan)(f:Model u₀ u₁ q)(cap: ∀ i,f.k i<=3)(H:ℕ)(t:H<= q*p.seed)(v:4<= p.J+p.s)(y: ∀ i,q*(p.s+2*primary p f i)<= q*p.seed+1)(z: ∀ i,q*(p.s-1+2*(primary p f i-f.k i))<= q*p.seed-H+1):
  let T:=q*p.seed
  let R:=↥(regularSites f)
  let E:=↥(exceptionalSites f)
  ((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)+
   (∑ r:R,Fintype.card (ubo.TightTests (primaryTest p f r.val) p.s (missed p f r.val) p.J q
    (T+p.s*H)):ℕ)+
   Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=> missed p f e.val))-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) <=
   uxv p q H (classCount f):=by
 classical
 let T:=q*p.seed
 let R₀:=regularSites f
 let E₀:=exceptionalSites f
 let R:=↥R₀
 let E:=↥E₀
 have ab (i:I):
   (Fintype.card (Seeds (primary p f i) p.s q T):ℤ)-
    Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H))=primaryDebt p q H (pointClass f i):=by
  have A:=udb (primary p f i) p.s q T (y i)
  have B:=udb (primary p f i-f.k i) (p.s-1) q (T-H) (z i)
  obtain ⟨k,_,pri⟩:=uAAB p f i (cap i)
  unfold primaryDebt
  rw[k,pri]
  dsimp only[T] at A B ⊢
  zify [t] at A B
  omega
 have ac (i:I) (hi:i∈R₀):
   (Fintype.card (ubo.TightTests (primaryTest p f i) p.s (missed p f i) p.J q (T+p.s*H)):ℤ)=
    regularDebt p q H (pointClass f i):=by
  have d:=(uArp f i (cap i)).mp hi
  obtain ⟨o,m,pri⟩:=uAAB p f i (cap i)
  unfold regularDebt primaryTest
  rw[ite_eq_left d,m,pri,<-o]
  rcases d with eq|eq<;>simp[eq,classOrder,T]
 have x (i:I) (hi:i∉R₀):regularDebt p q H (pointClass f i)=0:=by
  exact ite_eq_right (fun h=> hi ((uArp f i (cap i)).mpr h))
 have aa (i:I) (hi:i∈E₀):
   usa p.s (p.J+p.s) T H (missed p f i) (tailDegree f i)=unv p q H (pointClass f i):=by
  obtain ⟨_,m,_⟩:=uAAB p f i (cap i)
  rcases uBda f i (cap i) hi with ⟨a,b⟩|⟨a,b⟩ <;>
   rw[<-m,a,b]<;>simp[unv,classMiss,T]
 have w (i:I) (hi:i∉E₀):unv p q H (pointClass f i)=0:=by
  have l: ¬(pointClass f i=2\/pointClass f i=4):=
   fun h=> hi ((uBdZ f i (cap i)).mpr h)
  simp[unv,(not_or.mp l).1,(not_or.mp l).2]
 have g:((∑ r:R,Fintype.card (ubo.TightTests (primaryTest p f r.val) p.s (missed p f r.val) p.J q
    (T+p.s*H)):ℕ):ℤ)=∑ i,regularDebt p q H (pointClass f i):=by
  simp only[Nat.cast_sum]
  rw[Finset.sum_coe_sort R₀
   (fun r:I=> (Fintype.card (ubo.TightTests (primaryTest p f r) p.s (missed p f r) p.J q
    (T+p.s*H)):ℤ))]
  calc
   _=∑ i∈R₀,regularDebt p q H (pointClass f i):=Finset.sum_congr rfl ac
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> x i hi)
 have j:(Fintype.card (ud2 E p.s (p.J+p.s) T H (fun e=> missed p f e.val)):ℤ)-
   Fintype.card (ud7 E p.s (p.J+p.s) T H (fun e=> missed p f e.val) (fun e=> tailDegree f e.val)) <=
    ∑ i,unv p q H (pointClass f i):=by
  simp only[ud2,ud7,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,
   <-Finset.sum_sub_distrib]
  calc
   _<=∑ i:E,unv p q H (pointClass f i.val):=by
    apply Finset.sum_le_sum
    intro i _
    apply (uDhm p.s (p.J+p.s) T H _ _ t
     ((show tailDegree f i.val<=4 by unfold tailDegree;split_ifs<;>decide).trans v)).trans
    rw[aa i.val i.property]
   _ = ∑ i∈E₀,unv p q H (pointClass f i):=
    Finset.sum_coe_sort E₀ (fun i:I=> unv p q H (pointClass f i))
   _=_:=Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=> w i hi)
 have n:((∑ i,Fintype.card (Seeds (primary p f i) p.s q T):ℕ):ℤ)-
   (∑ i,Fintype.card (Seeds (primary p f i-f.k i) (p.s-1) q (T-H)):ℕ)=
   ∑ i,primaryDebt p q H (pointClass f i):=by
  rw[uBYB]
  exact Finset.sum_congr rfl (fun i _=> ab i)
 dsimp only
 dsimp only[T] at n g j
 rw[n,g]
 unfold uxv
 rw[<-sum_class f (fun c=> primaryDebt p q H c+regularDebt p q H c+unv p q H c)]
 simp only[Finset.sum_add_distrib]
 linarith only[j]
end ProximityPrize.SubmissionBinaryLower.uoj
end
section
namespace ProximityPrize.SubmissionBinaryLower.uzs
open Polynomial
open ubi ubw ucq ubl
open ucK uck ucz ubo
open umc up3 ujb udC
open ukL ueF ucZ
open ucF udR uda ueP uby uf8
open ucb ubQ ubY ujV
open uADb ucV ucT.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
private lemma uCCO {a:Type} [Field a] [CharP a 2](n:ℕ)(h:n<=5):
  Bounds ((X:Fibre a)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial a)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0;change Bounds (((Polynomial.C (X:Fibre a))^n).coeff 0) _ _ _ at b;rw[<- map_pow,coeff_C_zero] at b;exact b.mono (by simp) (by simpa using h) (by simp)
lemma uCPK {c:Type} [Field c] [CharP c 2]
  {f R E:Type*} [Fintype f] [DecidableEq f] [Fintype R] [Fintype E]
  {w W WF s q T H J JB:ℕ}(hw:1<w)(hs:1<= s)(hH:H<= T)(aA:W/(w-1)<= JB\/J+s<= JB)(x:f ↪ c)(y:f->c[X])(h:R->f)(ex:E->f)(aa:Finset f)(depth:ℕ)(k m b:f->ℕ)(t:R->ℕ)(p er:E->ℕ)(an: ∀ i∈aa,∃ r,h r=i/\t r=depth)(aw: ∀ i,b i≠0 ->
   (∃ r:R,h r=i/\t r=b i)\/(∃ r:E,ex r=i/\p r=b i))(n:KerDIdx w WF 1->c[X])(F:ContactPoly (Polynomial c))(ad:F = ∑ e,cC (n e)*ucS e.1)(height:mixed q F<= H)(af:Irreducible F)(ac:F.natDegree=1)(ae:contactDeriv F=0)(aj:wdeg w F<= WF)(aB:w-1<= WF)(ak:(F.coeff 1).natDegree=4)(ag: ∀ i,twOrdGE (localized (x i) (y i) n) (k i))(ar: ∀ j,(F.coeff j).natDegree<=5)(ao:Irreducible (liftCRat F))(ai: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) n) a b≠0)(hy: ∀ i,(y i).natDegree<= q)(d:c[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(av: ∀ r,k (h r)=2)(ax: ∀ r,evalXAt (F.coeff 1) (x (h r))≠0)(o:E->Fibre c)(db:E->ℕ)(hd: ∀ i,db i<= JB)(au: ∀ i,o i≠0)(az: ∀ i,er i<=5)(hL: ∀ i,Bounds (o i) 0 (db i) H)(am: ∀ r,(localized (x (ex r)) (y (ex r)) n).coeff 0=(X:Fibre c)^(er r)*o r)(g:c[X])(pn:g≠0)(ap: ∀ i,g.eval (x i)≠0)(l ab:ℕ)(ay:W=ab+2*l*g.natDegree)(ah: ∀ u:Global c w W s q T,(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J ->
   u0J F g l J (T+s*H) u=0 ->
   umZ (g^(2*l))∣resultant F (source q T u) 1 s)(aq: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)(al:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (ubo.TightTests (m (h r)) s (t r) J q (T+s*H))) +
    Fintype.card (ud2 E s JB T H p) +
    Fintype.card (uwS l J s (T+s*H) g.natDegree) +
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ud7 E s JB T H p db)):
  ∃ (Q':BiPoly (Polynomial c))(excluded:Finset c),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*aa.card<= ab+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s <=
    lineOrd Q' (x i) (y i)+(if i∈aa then 2*depth else 0)) /\
   ∀ z ∉ excluded,∀ (P:c[X])(fits:Finset f),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    IsCoprime g (((ubu F z).coeff 1).eval P) ->
    ab<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩:=
  uCPL hw hs hH aA x y hy k m h ex t (fun r=> m (h r)) p
   n F ad height af ac ae ao d dn dp cap ar ag ai (fun i=> (X:Fibre c)^er i) o db hd au
   (fun i=> uCCO (er i) (az i)) hL aq (u0J F g l J (T+s*H)) al
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=c[X][X]) (F:=FractionRing c[X][X])
   (shearRatio d) F (source q T u) s J ac gs cap.le capG
 exact uBdp hw hs x y h ex aa depth k m b t p er an aw
  n F ad height af ac ae aj aB ak ag av ax u v g pn ap (2*l) ab ay
  (ah u capG paid) proper bound primary rtests o am etests
end ProximityPrize.SubmissionBinaryLower.uzs
end
end UnitBlockZ50Capture
