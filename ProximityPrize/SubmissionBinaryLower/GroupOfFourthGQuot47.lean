import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthGQuot47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}(s:f.udK)
section
lemma LL_zero (κ P:K[X])(d:κ.natDegree<=0) :
  L κ (L κ P)=0:=by
 have c:κ.derivative=0:=derivative_of_natDegree_zero (by omega)
 have a:hasseDeriv 2 κ=0:=by
  obtain ⟨k,ke⟩:=natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero d);rw[<-ke];simp[hasseDeriv_C]
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 2) P;simp only[LinearMap.comp_apply,LinearMap.smul_apply] at e;change _=6 • _ at e;have z:((6:ℕ):K[X])=0:=(CharP.cast_eq_zero_iff _ 2 6).mpr (by decide)
 rw[nsmul_eq_mul,z,zero_mul] at e;have f:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P;simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at f;change _=3 • _ at f
 have o:((3:ℕ):K[X])=1:=by
  have b:(2:K[X])=0:=CharP.cast_eq_zero _ 2;norm_cast at b ⊢
 rw[nsmul_eq_mul,o,one_mul] at f;unfold L
 simp only[map_add,unR,c,a,e,f,uAtF,derivative_mul,
  ukK,mul_zero,zero_mul,zero_add,add_zero]
 exact CharTwo.add_self_eq_zero _
lemma u4F (κ S P:K[X]) :
  L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P:=by
 unfold L;rw[unR,derivative_mul];ring
lemma uA0K (κ S M x:K[X])(e:M≠0)(c:L κ M=0)(id:S*M=x^4) :
  S*L κ S+S.derivative^2=0:=by
 have a:=congrArg (L κ) id;have b:=congrArg derivative id;have d:L κ (x^4)=0:=by rw[L,uku,ufG,mul_zero,zero_add]
 rw[u4F,c,mul_zero,zero_add,d] at a;rw[derivative_mul,ufG] at b;apply mul_right_cancel₀ e;linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])
lemma uAt1 (κ A P:K[X])(f:A≠0)(a:IsCoprime A A.derivative)(id:A*P*L κ (A*P)+(A*P).derivative^2=0) :
  A^2∣P:=by
 have c:Squarefree A:=by
  intro x h;obtain ⟨y,e⟩:=h;apply a.isUnit_of_dvd'
  .exact ⟨x*y,by rw[e];ring⟩
  .refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have d:A∣(A*P).derivative^2:=by
  refine ⟨P*L κ (A*P),?_⟩;linear_combination id-A*P*L κ (A*P)*CharTwo.two_eq_zero (R:=K[X])
 have b:=(c.dvd_pow_iff_dvd (by decide:2≠0)).mp d
 rw[derivative_mul] at b;have ap:A∣P:=a.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right A _)).mp b);obtain ⟨Q,e⟩:=ap
 rw[e,show A*(A*Q)=A^2*Q by ring,u4F,uc9,
  zero_mul,add_zero,derivative_mul,uc9,zero_mul,zero_add,
  show L κ (A^2)=A.derivative^2 by rw[L,ulk,uc9,mul_zero,add_zero]] at id
 have h:(A.derivative*Q)^2=A*(A*(Q*L κ Q+Q.derivative^2)):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 f);linear_combination id-A^4*(Q*L κ Q+Q.derivative^2)*CharTwo.two_eq_zero (R:=K[X])
 have g:=(c.dvd_pow_iff_dvd (by decide:2≠0)).mp (show A∣(A.derivative*Q)^2 from ⟨_,h⟩)
 obtain ⟨v,vh⟩:=a.dvd_of_dvd_mul_left g;exact ⟨v,by rw[e,vh];ring⟩
end
section
private lemma uAur {F:Type*} [Field F] [CharP F 2](a:F[X])(e:a≠0) :
  ∃ c:F[X],c≠0/\c*denominator a=a:=by
 let c:=EuclideanDomain.gcd a a.derivative;have b:c∣a:=EuclideanDomain.gcd_dvd_left _ _;have d:c≠0:=by intro n;rw[n] at b;exact e (zero_dvd_iff.mp b)
 exact ⟨c,d,EuclideanDomain.mul_div_cancel' d b⟩
private lemma uBPd (A l x:K[X])(i:A≠0)(f:IsCoprime A A.derivative)(d:A^2∣x*l^3):A^2∣x*l^2:=by
 have a:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply f.isUnit_of_dvd'
  .exact ⟨x*y,by rw[e];ring⟩
  .refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have c:A∣x*l:=by
  apply (a.dvd_pow_iff_dvd (by decide:3≠0)).mp
  rw[mul_pow]
  exact (dvd_pow_self A (by decide:2≠0)).trans
   (d.trans (mul_dvd_mul (dvd_pow_self x (by decide:3≠0)) (dvd_refl _)))
 obtain ⟨y,eq⟩:=c
 have g:A∣y*l^2:=by
  obtain ⟨z,hz⟩:=d
  refine ⟨z,mul_left_cancel₀ i ?_⟩
  calc
   A*(y*l^2)=x*l^3:=by rw[<-mul_assoc,<-eq];ring
   _=A*(A*z):=by rw[hz];ring
 have b:A∣y*l:=by
  apply (a.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[mul_pow]
  exact g.trans (mul_dvd_mul (dvd_pow_self y (by decide:2≠0)) (dvd_refl _))
 obtain ⟨z,hz⟩:=b
 exact ⟨z,by rw[show x*l^2=x*l*l by ring,eq,mul_assoc,hz];ring⟩
private lemma wide_deg (a b l c A:K[X])(g:c≠0)(k:A≠0)(i:b≠0)(j:l≠0)(p:uAC9 a b l A)(f:c*A=a)(n:IsCoprime A A.derivative)(d:A^2∣c*b*l^3)(r:∀ E q:K[X],E≠0 -> b*E=l*q -> A^2∣c*q*E^3) :
  False:=by
 have d₂:=uBPd A l (c*b) k n d
 have deg:=natDegree_le_of_dvd d₂ (mul_ne_zero (mul_ne_zero g i) (pow_ne_zero _ j))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero g i) (pow_ne_zero _ j),
   natDegree_mul g i,natDegree_pow] at deg
 have s:=congrArg natDegree f
 rw[natDegree_mul g k] at s
 rcases p with no|gap|⟨E,en,⟨q,hq⟩,gap|gap2⟩
 .apply no
  rw[<-f,show c*A*b*l^3=A*(c*b*l^3) by ring,show A^3=A*A^2 by ring]
  exact mul_dvd_mul_left _ d
 .omega
 ·
  have h:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero i en)
  have o:A^2∣c*q*l^3:=by
   rw[show c*q*l^3=c*b*l^2*E by linear_combination -(c*l^2)*hq]
   exact dvd_mul_of_dvd_left d₂ _
  have pay:=uBPd A l (c*q) k n o
  have m:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero g h) (pow_ne_zero _ j))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero g h) (pow_ne_zero _ j),natDegree_mul g h,natDegree_pow] at m
  have e:=congrArg natDegree hq
  rw[natDegree_mul i en,natDegree_mul j h] at e
  omega
 .have h:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero i en)
  have pay:=uBPd A E (c*q) k n (r E q en hq)
  have m:=natDegree_le_of_dvd pay (mul_ne_zero (mul_ne_zero g h) (pow_ne_zero _ en))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero g h) (pow_ne_zero _ en),natDegree_mul g h,natDegree_pow] at m
  have e:=congrArg natDegree hq
  rw[natDegree_mul i en,natDegree_mul j h] at e
  omega
private lemma uDAD (a d c b l r M:K[X])(f:c*d=a)(e:a*b*M=l*(r^2)^2) :
  d*(c*b*l^3)*M=(l*r)^4:=by
 linear_combination l^3*e+b*l^3*M*f
lemma uD1n (κ a b l Q R:K[X])(j:κ.natDegree<=0)(g:a≠0)(s:b≠0)(k:l≠0)(n:R.derivative=0)(i:a*b*L κ Q=l*R^2)(p:uAC9 a b l (denominator a)) :
  L κ Q=0:=by
 by_contra mn
 obtain ⟨r,re⟩:=(uiP _).mp n
 obtain ⟨c,cn,f⟩:=uAur a g
 have h:=(uta _ g).1
 rw[re] at i
 have o:=uDAD a (denominator a) c b l r (L κ Q) f i
 have e:=uA0K κ (denominator a*(c*b*l^3)) (L κ Q) (l*r) mn (LL_zero κ Q j) o
 have d:=uAt1 κ (denominator a) (c*b*l^3) h (ueT a g) e
 exact wide_deg a b l c _ cn h s k p f (ueT a g) d (fun E q _ hq=>by
  have m:denominator a*(c*q*E^3)*(L κ Q)=(E*r)^4:=by
   apply mul_left_cancel₀ k
   calc
    l*(denominator a*(c*q*E^3)*(L κ Q))=(c*denominator a)*(l*q)*E^3*(L κ Q):=by ring
    _=a*(b*E)*E^3*(L κ Q):=by rw[f,<-hq]
    _=(a*b*L κ Q)*E^4:=by ring
    _=(l*(r^2)^2)*E^4:=by rw[i]
    _=l*(E*r)^4:=by ring
  exact uAt1 κ (denominator a) (c*q*E^3) h (ueT a g)
   (uA0K κ _ (L κ Q) (E*r) mn (LL_zero κ Q j) m))
lemma uD1m (κ a b l:K[X])(d:a≠0)(i:b≠0)(j:l≠0)(o:uAC9 a b l (denominator a)) :
  op a κ (l*b^3)≠0:=by
 intro p
 have h:L κ (a^3*(l*b^3))=0:=by
  have e:L κ (a^3*(l*b^3))=a*op a κ (l*b^3):=by
   unfold L op
   rw[show a^3=a^2*a by ring]
   simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
   ring
  rw[e,p,mul_zero]
 obtain ⟨c,cn,f⟩:=uAur a d
 have g:=(uta _ d).1
 have n:denominator a*(c*b*l^3)*(a^3*(l*b^3))=(a*b*l)^4:=by
  calc
   _=(c*denominator a)*a^3*b^4*l^4:=by ring
   _=_:=by rw[f];ring
 have k:=mul_ne_zero (pow_ne_zero 3 d) (mul_ne_zero j (pow_ne_zero 3 i))
 have e:=uA0K κ _ _ _ k h n
 exact wide_deg a b l c _ cn g i j o f (ueT a d)
  (uAt1 κ (denominator a) (c*b*l^3) g (ueT a d) e) (fun E q _ hq=>by
  have m:denominator a*(c*q*E^3)*(a^3*(l*b^3))=(a*b*E)^4:=by
   calc
    _=(c*denominator a)*a^3*(l*q)*b^3*E^3:=by ring
    _=a*a^3*(b*E)*b^3*E^3:=by rw[f,<-hq]
    _=(a*b*E)^4:=by ring
  exact uAt1 κ (denominator a) (c*q*E^3) g (ueT a d)
   (uA0K κ _ _ (a*b*E) k h m))
namespace Square
variable {s}(g:s.Square)(r:f.Rich)
lemma zero_label (w:f.Wide)(z:K)(a:z∈S)(c:f.b z≠0) :
  g.Mz r z=0:=by
 have d:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 obtain ⟨R,rf,_,eq⟩:=g.uArz r z a;exact uD1n _ _ _ _ _ _ g.kd (f.an z a) c d rf eq (g.mass.wide z a r)
def M (i:Fin 2):=L g.κ (r.l*s.W i)
lemma m_part (z:K) :
  g.Mz r z=g.M r 0+zc47 q z^2*g.M r 1:=by
 rw[Mz,wz,part,show r.l*(s.W 0+zc47 q z^2*s.W 1)=r.l*s.W 0+(zc47 q z)^2*(r.l*s.W 1) by ring]
 unfold M L
 simp only[map_add,unR,uAnd,ulk,derivative_mul,
  uc9,derivative_C,zero_mul,zero_add,zero_pow (by decide:2≠0)]
 ring
lemma zero_both (w:f.Wide)(k:q=1\/q=2)
  {x y:K}(l:x∈S)(m:y∈S)(j:f.b x≠0)(d:f.b y≠0)(n:x≠y) :
  ∀i,g.M r i=0:=by
 have a:=g.zero_label r w x l j;have c:=g.zero_label r w y m d;rw[g.m_part] at a c
 have h:(zc47 q x-zc47 q y)^2*g.M r 1=0:=by
  linear_combination a-c+(zc47 q y^2-zc47 q x*zc47 q y)*g.M r 1*CharTwo.two_eq_zero (R:=K[X])
 have e:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (uoh k n).ne_zero);rw[e,mul_zero,add_zero] at a;intro i
 fin_cases i
 .exact a
 exact e
end Square
end
namespace Square
variable {s}(g:s.Square)(r:f.Rich)
section
structure Parts where
 A:Fin 2 -> K[X]
 B:Fin 2 -> K[X]
 eq:∀ i,r.l*s.W i=A i^4+Ndom*B i^4
lemma parts (a:∀i,L g.κ (r.l*s.W i)=0):Nonempty (Parts (s:=s) r):=by
 obtain ⟨md,mn,_⟩:=ue4
 choose A B eq using fun i=>uAkO _ _ g.κ _ mn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero g.kd)) g.mh (a i)
 exact ⟨⟨A,B,eq⟩⟩
lemma wp (i:Fin 2) :
  Ndom^3*(r.l*s.W i)=(r.l*(g.t*f.recv i+f.H*g.h i))^4+g.t^2*r.l^4*s.V i:=by
 have e:=s.W_eq i;rw[s.ui,g.dn,g.flat] at e
 have a:g.t^2*f.recv i^2+f.H^2*(g.h i)^2=(g.t*f.recv i+f.H*g.h i)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
 rw[a,<-pow_mul] at e;rw[<-r.hl];linear_combination r.l^4*e
lemma ab_small (A B W:K[X])(e:W=A^4+Ndom*B^4)(g:W.natDegree<=721516)(b:B≠0) :
  A≠0/\4*A.natDegree=2097152+4*B.natDegree:=by
 have d:Ndom*B^4=W+A^4:=by
  rw[e,add_comm (A^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have a:=natDegree_add_le W (A^4);rw[<-d,natDegree_mul ndomN (pow_ne_zero _ b),udu,natDegree_pow,natDegree_pow] at a
 have c:A^4=W+Ndom*B^4:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have f:=natDegree_add_le W (Ndom*B^4);rw[<-c,natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ b),udu,natDegree_pow] at f;refine ⟨?_,by omega⟩
 intro z;rw[z,natDegree_zero] at a;omega
namespace Parts
variable {r}(p:Parts (s:=s) r)
lemma adiv (i:Fin 2):g.t∣(p.A i)^2:=by
 have wz:r.l*s.W i=Ndom*(g.h i)^4+g.t^2*(r.l*s.v i):=by
  rw[W,g.flat,g.dn,<-r.hl];ring
 have v:Ndom.derivative*(p.A i)^4=g.t^2*
   (Ndom.derivative*(r.l*s.v i)+Ndom*(r.l*s.v i).derivative):=by
  have e:=congrArg derivative (p.eq i)
  rw[wz,derivative_add,derivative_mul,ufG,mul_zero,add_zero,
    derivative_mul,uc9,zero_mul,zero_add,
    derivative_add,ufG,zero_add,derivative_mul (f:=Ndom),
    ufG,mul_zero,add_zero] at e
  have eq:=p.eq i;rw[wz] at eq
  linear_combination Ndom*e-Ndom.derivative*eq -
   Ndom*g.t^2*(r.l*s.v i).derivative*CharTwo.two_eq_zero (R:=K[X])
 have dn:IsUnit Ndom.derivative:=by
  rw[ue4.1,isUnit_C,isUnit_iff_ne_zero];exact ue4.2.1
 have a:g.t^2∣(p.A i)^4 :=
  dn.dvd_mul_left.mp ⟨_,v⟩
 rw[show (p.A i)^4=((p.A i)^2)^2 by ring] at a
 exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp a
end Parts
end
namespace Parts
variable {r}(p:Parts (s:=s) r)
include g
lemma degree_A (i:Fin 2)(f:p.A i≠0) :
  2*2097152+4*(p.A i).natDegree<=2*g.t.natDegree+5566300:=by
 have E:=g.wp r i
 rw[p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
   (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,ue4.1] at e
 have n:=C_ne_zero.mpr ue4.2.1;have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ f),
  natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
  natDegree_C,udu] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i);have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i);have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4);rw[natDegree_pow,natDegree_pow] at b;have c:=rl60 r;have v:=g.mass.vd i;omega
lemma degree_B (i:Fin 2)(a:p.B i≠0) :
  4*(p.B i).natDegree+725156<=2*g.t.natDegree:=by
 have b:(r.l*s.W i).natDegree<=721516:=by
  have:=g.W60 r i;exact natDegree_mul_le.trans (by omega)
 have h:=ab_small _ _ _ (p.eq i) b a;have e:=p.degree_A g i h.1;omega
lemma uD1Y (i:Fin 2):(r.l*s.W i).natDegree<=687200:=by
 have m:=g.W60 r i;have c:=rl60 r;have a:=natDegree_mul_le (p:=r.l) (q:=s.W i)
 by_cases n:s.W i=0
 .simp [n]
 have d:=congrArg natDegree (s.W_eq i);rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d;have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i);rw[natDegree_pow] at b;have e:=natDegree_mul_le (p:=s.D) (q:=s.V i);have u:=g.mass.ud i;have v:=g.mass.vd i;have dd:=g.mass.dd;have hu:=f.hu;omega
lemma pair_AB (i j:Fin 2):p.A i*p.B j=p.A j*p.B i:=by
 have E:(p.A i*p.B j+p.A j*p.B i)^4 =
   r.l*s.W i*p.B j^4+r.l*s.W j*p.B i^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  linear_combination -(p.B j)^4*p.eq i-(p.B i)^4*p.eq j-
   Ndom*(p.B i)^4*(p.B j)^4*CharTwo.two_eq_zero (R:=K[X])
 let D:=p.A i*p.B j+p.A j*p.B i
 have e (x y:Fin 2) :
   (r.l*s.W x*p.B y^4).natDegree<2*g.t.natDegree\/r.l*s.W x*p.B y^4=0:=by
  by_cases h:p.B y=0
  .exact Or.inr (by simp[h])
  have b:=p.degree_B g y h;have d:=natDegree_mul_le (p:=r.l*s.W x) (q:=p.B y^4);rw[natDegree_pow] at d;have a:=uD1Y g (r:=r) x;exact Or.inl (by omega)
 have f:g.t∣D^2:=by
  unfold D;rw[add_pow_char _ _ 2,mul_pow,mul_pow];exact dvd_add (dvd_mul_of_dvd_left (p.adiv g i) _) (dvd_mul_of_dvd_left (p.adiv g j) _)
 have de:D=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd f (pow_ne_zero _ n);rw[natDegree_pow] at d;change D^4=_ at E;have de:=congrArg natDegree E;rw[natDegree_pow] at de;have c:=natDegree_add_le (r.l*s.W i*p.B j^4) (r.l*s.W j*p.B i^4);rcases e i j with u|u<;>rcases e j i with v|v
  .omega
  .rw[v,add_zero] at de;omega
  .rw[u,zero_add] at de;omega
  .rw[u,v,zero_add] at E;exact pow_ne_zero _ n E
 exact (eq_neg_of_add_eq_zero_left de).trans (CharTwo.neg_eq _)
end Parts
end Square
section
lemma op_quad (a κ Q:K[X])(b:L κ Q=0):op a κ (a*Q)=0:=by
 apply op_aM;exact (eq_neg_of_add_eq_zero_left b).trans (CharTwo.neg_eq _)
lemma shift_op (κ a b c H l t n W R δ:K[X])(e:δ.derivative=0)(i:hasseDeriv 2 (H*l)=κ*(H*l).derivative)(j:L κ (l*W)=0)(f:a*n^4+H*b*t^2*n^2+c*t^4=H^3*a*W)(g:(H*b*t*(R*t+δ*n)).derivative=0) :
  (b*t)^4*op a κ (H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*op a κ (l*b^3):=by
 have E:(b*t)^4*(H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*(l*b^3)+δ^2*((b*n)^4*(a*(H*l))+(H*b)^4*(a*(l*W))):=by
  rw[mul_pow (H*b*t),add_pow_char _ _ 2]
  linear_combination H*l*b^4*δ^2*f -
   (H*l*b^4*δ^2*(a*n^4+H*b*t^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
 have u:=congrArg (op a κ) E
 have d (x:K[X]) (h:x.derivative=0):hasseDeriv 2 (x^2)=0:=by
  rw[ulk,h,zero_pow (by decide:2≠0)]
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) (d _ g),
   ukk _ _ _ _ (uc9 _) (d _ e),op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ i,op_quad _ _ _ j,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
 exact u
namespace Square
variable {s}(g:s.Square)(r:f.Rich)
lemma uCWY (w:f.Wide)(z:K)(a:z∈S)(c:f.b z≠0) :
  (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z:=by
 obtain ⟨R,_,main,eq⟩:=g.uArz r z a;have d:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 rw[g.zero_label r w z a c,mul_zero] at eq;have n:=sq_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left d);rw[n,mul_zero] at main;exact (eq_neg_of_add_eq_zero_right main.symm).trans (CharTwo.neg_eq _)
lemma row_actual (z:K)(d:z∈S) :
  f.a z*(g.nz z)^4+f.H*f.b z*g.t^2*(g.nz z)^2+f.c z*g.t^4=
   f.H^3*f.a z*s.wz z:=by
 have e:=(s.eq_row z d).1;rw[g.dn,g.nz_sq] at e
 linear_combination g.t^2*e-f.a z*g.wz_main z +
  (g.t^4*f.c z-f.a z*g.t^2*part s.V (C (z^q)^4))*CharTwo.two_eq_zero (R:=K[X])
def twist (z:K)(σ:ubh D):=f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
lemma twist_flat (w:f.Wide)(z:K)(d:z∈S)(a:f.b z≠0)(σ:ubh D)(b:f.H*f.b z=D.gj 1)(h:r.M1 z=Mi D 1):(g.twist z σ).derivative=0:=by
 have e:=g.uCWY r w z d a;rw[h] at e
 have c:(f.H*f.b z*σ.R).derivative=delta σ*Mi D 1:=by
  rw[b];exact uk2 σ 1
 rw[twist,show f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)=
   g.t^2*(f.H*f.b z*σ.R)+delta σ*(f.H*f.b z*g.t*g.nz z) by ring,
   derivative_add,derivative_mul,uc9,zero_mul,zero_add,c,
   derivative_mul (f:=delta σ),show (delta σ).derivative=0 from uif _,
   zero_mul,zero_add,e]
 linear_combination g.t^2*delta σ*Mi D 1*CharTwo.two_eq_zero (R:=K[X])
lemma op_eq (w:f.Wide)(z:K)(d:z∈S)(e:f.b z≠0)(σ:ubh D)(a:f.a z=D.gj 2)(b:f.H*f.b z=D.gj 1)(c:f.c z=D.gj 0)(i:r.M1 z=Mi D 1) :
  (f.b z*g.t)^4*OpSite σ g.κ=(g.twist z σ)^2*op (f.a z) g.κ (r.l*f.b z^3):=by
 have h:=shift_op g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
  (delta σ) (uif _) (by rw[r.hl];exact g.mh)
  (g.zero_label r w z d e) (g.row_actual z d) (g.twist_flat r w z d e σ b i)
 unfold OpSite;rw[<-a,<-b,<-c,<-r.hl];exact h
end Square
end
namespace Square
variable {s}(g:s.Square)(r:f.Rich)
lemma plane_eq (w:f.Wide)(z:K)(i:z∈S)(h:f.b z≠0)(σ:ubh D)(a:f.a z=D.gj 2)(b:f.H*f.b z=D.gj 1)(c:f.c z=D.gj 0)(m:r.M1 z=Mi D 1)(n:OpSite σ g.κ=0) :
  σ.R*g.t=delta σ*g.nz z:=by
 have k:r.l≠0:=by intro e;exact ndomN (by rw[<-r.hl,e,mul_zero])
 have no:=uD1m g.κ _ _ _ (f.an z i) h k (g.mass.wide z i r);have e:=g.op_eq r w z i h σ a b c m;rw[n,mul_zero] at e;have j:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no);have d:=(mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn h) g.tn);exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
lemma uBFM (z:K)(d:z∈S) :
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z:=by
 have e:=(s.eq_row z d).1;rw[g.dn,g.nz_sq] at e;exact e
end Square
section
open ucl
section
local notation "E" => FractionRing K[X]
lemma uArt (S:ubh D)(κ:K[X])(n:hasseDeriv 2 Ndom=κ*Ndom.derivative)(R T:E)(e:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
  OpSite S κ=0:=by
 let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let δ:=S.p.comp (X^2);obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R;obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T;let d:=δ*Dr*Dt;let v:=S.R*Dr*Dt;let r:=Nr*δ*Dt;let t:=Nt*δ*Dr
 have g (f:K[X]) (fn:f≠0):planeMap f≠0 :=
  fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have k:δ≠0:=fun h=>S.hp ((uhb _).mp h)
 have i:=nonZeroDivisors.ne_zero drn;have j:=nonZeroDivisors.ne_zero dtn;have dn:d≠0:=mul_ne_zero (mul_ne_zero k i) j;have ad:=g d dn;have δn':=g δ k;have aa:=g Dr i;have ab:=g Dt j;have ac:=g a D.ucc
 have z:planeValue S=planeMap v/planeMap d:=by
  change planeMap S.R/planeMap δ=_;simp only[d,v,map_mul];field_simp
 have x:R=planeMap r/planeMap d:=by
  rw[<- hr];simp only[d,r,map_mul];field_simp
 have y:T=planeMap t/planeMap d:=by
  rw[<- ht];simp only[d,t,map_mul];field_simp
 have l:a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4:=by
  apply IsFractionRing.injective K[X] E;simp only[map_add,map_mul,map_pow];rw[(unF S).1,z,x,y] at e;simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at e
  change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
   planeMap c)/planeMap a=_ at e
  field_simp at e;linear_combination e
 let Q:=Dr*Dt
 have o:(Q^4)*(δ^2*(Ndom*(b*S.R^2+c*δ^2))+S.R^4*(a*Ndom))=
   (Ndom*r)^4*(a*1)+(Ndom*t)^4*(a*Ndom):=by
  unfold r t;unfold d v r t at l;unfold Q;linear_combination Ndom*l
 have m:=congrArg (op a κ) o;have q:hasseDeriv 2 (δ^2)=0:=by rw[ulk,show δ.derivative=0 from uif _];simp
 have w:op a κ (a*1)=0:=op_aM _ _ _ (by simpa using uku (1:K[X]))
 have s:=mul_ne_zero i j
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) q,
   ukk _ _ _ _ (ufG _) (uku _),op_aM _ _ _ n,
   mul_zero,add_zero,op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ n,w,mul_zero,mul_zero,zero_add] at m
 exact (mul_eq_zero.mp ((mul_eq_zero.mp m).resolve_left (pow_ne_zero _ s))).resolve_left (pow_ne_zero _ k)
end
section
lemma uAvt {F:Type*} [Field F] [CharP F 2] {a b:F}(h:a^4=b^4):a=b:=by
 have E:(a+b)^4=0:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,show (2:ℕ)^2=4 from rfl,h,CharTwo.add_self_eq_zero]
 have z:a+b=0:=by by_contra n;exact pow_ne_zero 4 n E
 exact (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
lemma uC8G (a b c d:RatK)(e:a^4+planeMap Ndom*b^4=c^4+planeMap Ndom*d^4) :
  a=c/\b=d:=by
 have h:=congrArg rationalDerivative e
 have g (t:RatK):rationalDerivative (t^4)=0:=by
  change rationalDerivative (t^(2*2))=0;rw[pow_mul,uhJ]
 rw[ufR,ufR,g,g,ugO,
   ugO,g,g,mul_zero,add_zero,add_zero,
   zero_add,zero_add,ufU,ue4.1] at h
 have n:planeMap (C (Ndom.coeff 1))≠0:=plane_ne (C_ne_zero.mpr ue4.2.1);have f:=mul_left_cancel₀ n h;exact ⟨uAvt (add_right_cancel (by rw[f] at e;exact e)),uAvt f⟩
namespace Square
variable {s}(g:s.Square)(r:f.Rich)
namespace Parts
variable {r}(p:Parts (s:=s) r)
def aa (z:K):=part p.A (C (z^q))
def bb (z:K):=part p.B (C (z^q))
include g
omit g in
lemma split_w (z:K) :
  r.l*s.wz z=p.aa z^4+Ndom*p.bb z^4:=by
 unfold aa bb part wz zc47;rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2];unfold part;linear_combination p.eq 0+(C (z^q))^4*p.eq 1
lemma aadv (z:K):g.t∣(p.aa z)^2:=by
 rw[aa,part,add_pow_char _ _ 2,mul_pow];exact dvd_add (p.adiv g 0) (dvd_mul_of_dvd_right (p.adiv g 1) _)
end Parts
lemma normalized (w:f.Wide)(z:K)(d:z∈S)(j:f.b z≠0)(σ:ubh D)(a:f.a z=D.gj 2)(b:f.H*f.b z=D.gj 1)(c:f.c z=D.gj 0)(m:r.M1 z=Mi D 1)(v:GRecord47 σ) :
  planeMap (r.l*s.wz z) =
    (planeMap (g.t*r.l)*v.R)^4+planeMap Ndom*(planeMap (g.t*r.l)*v.T)^4:=by
 have normal:=v.input.norm;have n:=uArt σ g.κ g.mh _ _ normal;have e:=g.plane_eq r w z d j σ a b c m n;have k:delta σ≠0:=fun h=>σ.hp ((uhb _).mp h)
 have o:planeValue σ=planeMap (g.nz z)/planeMap g.t:=by
  change planeMap σ.R/planeMap (delta σ)=_;apply (div_eq_div_iff (plane_ne k) (plane_ne g.tn)).mpr;rw[<-map_mul,e,mul_comm,map_mul]
 rw[(unF σ).1,o] at normal;simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal;rw[<-a,<-b,<-c] at normal;have an:=plane_ne (f.an z d);have tn:=plane_ne g.tn;have hn:=plane_ne f.hn;have i:=congrArg planeMap (g.row_actual z d);simp only[map_add,map_mul,map_pow] at i;rw[<-r.hl] at normal;simp only[map_mul] at normal;rw[<-r.hl,map_mul,map_mul,map_mul];field_simp[tn,an] at normal;apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) an);linear_combination -planeMap r.l*i+planeMap r.l*normal
end Square
end
namespace Square
section
variable {s}(g:s.Square)(r:f.Rich)
structure Prepared where
 p:Parts (s:=s) r
 κ:ℕ
 rows:∀z∈S,∃D:ubN,∃σ:ubh D,∃v:GRecord47 σ,
   cost D=κ/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\r.l.natDegree=D.n0+D.n1/\f.roots52.natDegree=D.n3 /\
   planeMap (p.aa z)=planeMap (g.t*r.l)*v.R /\
   planeMap (p.bb z)=planeMap (g.t*r.l)*v.T
lemma prepared (e:f.Wide)(h:f.urN)(i:q=1\/q=2)(j:2<= S.card) :
  ∃r:f.Rich,Nonempty (g.Prepared r):=by
 obtain ⟨_,_,r,κ,w⟩:=h
 have d (z:K) (hz:z∈S):f.b z≠0:=by
  obtain ⟨D,σ,inp,_,_,b,_⟩:=w z hz;intro x;exact inp.nonzero (by rw[<-b,x,mul_zero])
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp j;obtain ⟨p⟩:=g.parts r (g.zero_both r e i hx hy (d x hx) (d y hy) ne);refine ⟨r,⟨⟨p,κ,?_⟩⟩⟩;intro z hz;obtain ⟨D,σ,inp,ke,a,b,c,m,ld,n3,_⟩:=w z hz;obtain ⟨v⟩:=uAzd inp;have n:=g.normalized r e z hz (d z hz) σ a b c m v;rw[p.split_w,map_add,map_pow,map_mul,map_pow] at n;exact ⟨D,σ,v,ke,a,b,c,ld,n3,uC8G _ _ _ _ n⟩
namespace Prepared
variable {g r}(l:g.Prepared r)
lemma ln:r.l≠0:=by intro z;exact ndomN (by rw[<-r.hl,z,mul_zero])
include l
def cap:=l.κ+r.l.natDegree
lemma limits (z:K)(d:z∈S) :
  (f.a z).natDegree<= l.cap/\(f.b z).natDegree<= l.cap:=by
 obtain ⟨D,σ,v,ke,a,b,_,ld,_⟩:=l.rows z d;have hn:=congrArg natDegree r.hl;rw[natDegree_mul f.hn (ln (r:=r)),udu] at hn;have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact v.input.bn)
 have c:=congrArg natDegree b;rw[natDegree_mul f.hn bn] at c;obtain ⟨ta,tb,_⟩:=degABC D;unfold wY at tb;unfold cap;rw[a];omega
lemma bbn (z:K)(a:z∈S):l.p.bb z≠0:=by
 obtain ⟨D,σ,v,_,_,_,_,_,_,_,b⟩:=l.rows z a;intro h;have n:=mul_ne_zero (plane_ne (mul_ne_zero g.tn (ln (r:=r)))) v.input.Tn;exact n (by rw[<-b,h,map_zero])
lemma bd (i:Fin 2):(l.p.B i).natDegree<=172800:=by
 by_cases n:l.p.B i=0
 .simp[n]
 have a:=l.p.degree_B g i n;have b:=g.tt60;omega
lemma ratio (z:K) {D:ubN} {σ:ubh D}(v:GRecord47 σ)(a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)(b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  l.p.aa z*v.B.den=l.p.bb z*v.A.secondG v.B:=by
 apply IsFractionRing.injective K[X] RatK;rw[map_mul,map_mul,a,b];have c:=v.data.R_eq;have d:=v.data.T_eq
 change planeMap (g.t*r.l)*v.R*planeMap v.B.den =
   planeMap (g.t*r.l)*v.T*planeMap (v.A.secondG v.B)
 linear_combination planeMap (g.t*r.l)*planeMap v.B.den*c-
  planeMap (g.t*r.l)*planeMap (v.A.secondG v.B)*d
lemma basis (z:K)(k:z∈S) {D:ubN} {σ:ubh D}(v:GRecord47 σ)(a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)(b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  ∃m:Fin 2-> K[X],(∀i,l.p.A i=v.A.secondG v.B*m i) /\
   (∀i,l.p.B i=v.B.den*m i)/\(∀i,(m i).natDegree<=172800):=by
 let G:=v.A.secondG v.B;let e:=v.B.den;have f:=l.ratio z v a b
 have c (i:Fin 2):l.p.A i*e=l.p.B i*G:=by
  have H:l.p.A i*l.p.bb z=l.p.B i*l.p.aa z:=by
   unfold Parts.aa Parts.bb part;linear_combination l.p.pair_AB g i 0+C (z^q)*l.p.pair_AB g i 1
  apply mul_right_cancel₀ (l.bbn z k);change l.p.aa z*e=l.p.bb z*G at f;linear_combination e*H+l.p.B i*f
 have j (i:Fin 2):e∣l.p.B i:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right;exact ⟨l.p.A i,by rw[<-c,mul_comm]⟩
 choose m hm using j
 refine ⟨m,?_,hm,?_⟩
 .intro i
  apply mul_right_cancel₀ v.B.den_ne;rw[c,hm];unfold e G;ring
 .intro i
  by_cases h:m i=0
  .simp[h]
  have d:=l.bd i;rw[hm,natDegree_mul v.B.den_ne h] at d;omega
end Prepared
end
section
variable {s} {g:s.Square} {r:f.Rich}(l:g.Prepared r)
section
def peak49 (f:ubr S q):ℕ:=S.sup fun z=>(f.a z).natDegree-(denominator (f.a z)).natDegree
structure Frame where
 G:K[X]
 e:K[X]
 m:Fin 2 -> K[X]
 mdeg:∀ i,(m i).natDegree<=172800
 ac:∀ i,l.p.A i=G*m i
 bc:∀ i,l.p.B i=e*m i
 gn:G≠0
 en:e≠0
 gd:G.natDegree=524288+e.natDegree
 yn:G^4+Ndom*e^4≠0
 volume:∃ z∈S,3*(G^4+Ndom*e^4).natDegree+1048576+
  2*(part m (C (z^q))).natDegree<=174500+2*g.t.natDegree /\
  (12*l.cap+4*peak49 f+6*(G^4+Ndom*e^4).natDegree+4194304+
  8*(part m (C (z^q))).natDegree<=4194303+8*g.t.natDegree+8*f.roots52.natDegree \/
    8*l.cap+6*peak49 f+6*(part m (C (z^q))).natDegree+8*(G^4+Ndom*e^4).natDegree+1<=
      6*g.t.natDegree+6*f.roots52.natDegree)
namespace Frame
variable {l}(j:Frame l)
def ys:=j.G^4+Ndom*j.e^4
def mz (z:K):=part j.m (C (z^q))
lemma az (z:K):l.p.aa z=j.G*j.mz z:=by
 unfold Parts.aa mz part;rw[j.ac,j.ac];ring
lemma bz (z:K):l.p.bb z=j.e*j.mz z:=by
 unfold Parts.bb mz part;rw[j.bc,j.bc];ring
lemma mz_ne (z:K)(a:z∈S):j.mz z≠0:=by
 intro n;exact l.bbn z a (by rw[j.bz,n,mul_zero])
lemma mz_deg (z:K):(j.mz z).natDegree<=172800:=by simpa only [mz,pow_one] using part_deg j.mdeg (z^q) 1
lemma mw (z:K) :
  r.l*s.wz z=j.ys*(j.mz z)^4:=by
 rw[l.p.split_w,j.az,j.bz,ys,mul_pow,mul_pow];ring
lemma ed (a:S.Nonempty):j.e.natDegree<=172800:=by
 obtain ⟨z,hz⟩:=a
 have b:(l.p.bb z).natDegree<=172800:=by
  simpa only [Parts.bb,pow_one] using part_deg l.bd (z^q) 1
 rw[j.bz,natDegree_mul j.en (j.mz_ne z hz)] at b;omega
lemma ybound:j.ys.natDegree<=164800:=by
 obtain ⟨_,_,cap,_⟩:=j.volume;have a:=g.tt60;unfold ys;omega
lemma rescale (z:K)(h:z∈S) {D:ubN} {σ:ubh D}(v:GRecord47 σ)(a:planeMap (l.p.aa z)=planeMap (g.t*r.l)*v.R)(b:planeMap (l.p.bb z)=planeMap (g.t*r.l)*v.T) :
  ∃P:K[X],P≠0/\j.G=v.A.secondG v.B*P/\j.e=v.B.den*P /\
    planeMap (P*j.mz z)=planeMap (g.t*r.l)*v.data.direction:=by
 have d:=l.ratio z v a b;rw[j.az,j.bz,mul_right_comm,mul_right_comm j.e] at d;have n:=j.mz_ne z h;have c:=mul_right_cancel₀ n d
 have f:v.B.den∣j.e:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right;exact ⟨j.G,by rw[<-c,mul_comm]⟩
 obtain ⟨P,ep⟩:=f;have i:P≠0:=by intro n;exact j.en (by rw[ep,n,mul_zero])
 refine ⟨P,i,?_,ep,?_⟩
 .rw[ep] at c
  apply mul_right_cancel₀ v.B.den_ne;linear_combination c
 .rw[j.bz,ep,map_mul,map_mul] at b
  have e:=v.data.T_eq;rw[map_mul];apply mul_left_cancel₀ (plane_ne v.B.den_ne);linear_combination b+planeMap (g.t*r.l)*e
end Frame
end
section
private lemma uBk3 {F:Type*} [Field F] [CharP F 2](a:F[X])(c:a≠0) :
  (denominator a).natDegree<= a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative;have b:h∣a:=EuclideanDomain.gcd_dvd_left _ _;have he:h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero c b) b;exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ c
lemma frame (s:S.Nonempty):Nonempty (Frame l):=by
 obtain ⟨z,hz,sup⟩:=Finset.exists_mem_eq_sup S s (fun z=>(f.a z).natDegree-(denominator (f.a z)).natDegree)
 obtain ⟨D,σ,v,ke,ae,_,_,ld,n3,a,b⟩:=l.rows z hz;obtain ⟨m,ma,mb,md⟩:=l.basis z hz v a b;let G:=v.A.secondG v.B;let e:=v.B.den;let t:=part m (C (z^q));have k:G≠0:=v.data.secondG_ne;have en:e≠0:=v.B.den_ne
 have j:G.natDegree=524288+e.natDegree :=
  (v.A.uln v.B v.input.bn v.input.width).2
 have aa:l.p.aa z=G*t:=by unfold Parts.aa t part;rw[ma,ma];unfold G;ring
 have bb:l.p.bb z=e*t:=by unfold Parts.bb t part;rw[mb,mb];unfold e;ring
 have tn:t≠0:=by intro h;exact l.bbn z hz (by rw[bb,h,mul_zero])
 have o:G^4+Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e:=by
  have d:Ndom*e^4=(C v.A.gamma)^4*alphaY (C v.A.eta) v.B.num e+G^4:=v.B.locator;rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have i:=pow_ne_zero 4 (C_ne_zero.mpr v.A.gamma_ne);have yn:=(uic (c:=C v.A.eta) v.B.coprime).ne_zero;have nt:G^4+Ndom*e^4≠0:=by rw[o];exact mul_ne_zero i yn
 refine ⟨⟨G,e,m,md,ma,mb,k,en,j,nt,z,hz,?_⟩⟩;have deg:=congrArg spatialDegree a;have ln:=Prepared.ln (r:=r)
 rw[uc8 (plane_ne (mul_ne_zero g.tn ln)) v.data.R_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,aa,natDegree_mul k tn,
   natDegree_mul g.tn ln,j,ld] at deg
 rw[o,natDegree_mul i yn,natDegree_pow,natDegree_C];have w:=v.volume;have x:=v.joint;have dd:=uBk3 (D.gj 2) D.ucc
 have top:peak49 f=(D.gj 2).natDegree-(denominator (D.gj 2)).natDegree:=by
  exact sup.trans (congrArg (fun a:K[X]=>a.natDegree-(denominator a).natDegree) ae)
 rw[top];unfold t at deg;unfold e at deg;have eq:l.cap=cost D+(D.n0+D.n1):=by unfold Prepared.cap;rw[ld,ke]
 have n:=D.hWF_lo;unfold cost wY at eq;unfold wY at n;clear*-w x deg dd eq n n3;constructor<;>omega
end
end
end Square
end
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
noncomputable def lift47:K[X] →+* EL:=(extend (algebraMap K L)).comp planeMap
lemma uA2z:Function.Injective lift47 :=
 (ext).injective.comp (IsFractionRing.injective K[X] E)
lemma uqI {p:K[X]}(a:p≠0):lift47 p≠0:=by
 intro t;exact a (uA2z (t.trans (map_zero lift47).symm))
lemma uAUe (p:K[X])(a:p≠0) :
  spatialDegree (lift47 p)=(p.natDegree:ℤ):=by
 change spatialDegree (ext (planeMap p))=_;rw[uec _ _ (plane_ne a),spatialDegree_algebraMap]
lemma uAF5 (x:L)(p:K[X]) :
  ord x (lift47 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ):=by
 change ord x (ext (planeMap p))=_;rw[extend_algebraMap,ord_algebraMap]
lemma u3h.mult {P:EL} {F G:K[X]}(p:u3h F P)(b:F≠0)(c:G≠0):u3h (F*G) P:=by
 refine ⟨p.1,?_⟩;intro n;obtain ⟨A,h⟩:=p.2 n;refine ⟨A,fun S hs=>(h S hs).trans_le (Finset.sum_le_sum ?_)⟩
 intro x _;unfold u5S
 have a:ord x (lift47 (F*G))=0 -> ord x (lift47 F)=0:=by
  rw[map_mul,ord_mul x (uqI b) (uqI c),uAF5,uAF5];omega
 change (if ord x (lift47 F)=0 then _ else _)<=(if ord x (lift47 (F*G))=0 then _ else _);split_ifs with h1 h2 h3
 .exact le_rfl
 .exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_left _ _)
 .exact (h1 (a h3)).elim
 .exact le_rfl
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}(s:f.udK)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
def u5Q (p:K[X]):Finset L₀:=(p.map ι₀).roots.toFinset
lemma uAlS (p:K[X]):(u5Q p).card<= p.natDegree:=by
 apply (Multiset.toFinset_card_le _).trans;exact (card_roots' _).trans (natDegree_map ι₀).le
namespace ueG
variable {u:K-> K[X]} {i:ℕ} {T:Finset K}
lemma uDKr (c:ueG S i u)(a:T⊆S)(n:∃z∈S,u z≠0) :
  ∃ U⊆T,T.card<= U.card+i/\∀z∈U,u z≠0:=by
 let V:=T.filter (fun z=>u z=0)
 have b:V.card<= i:=by
  by_contra! h
  obtain ⟨z,hz,nz⟩:=n;have d:V⊆S:=(Finset.filter_subset _ _).trans a;apply nz;rw[c.interpolate d h z hz];exact Finset.sum_eq_zero fun w hw=>by rw[(Finset.mem_filter.mp hw).2,mul_zero]
 refine ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left b _),?_⟩
 intro z hz n0;exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,n0⟩)
lemma uAlf (d:ueG S i u)(a:T⊆S)(e:T.Nonempty) :
  ∃ U⊆T,T.card<= U.card+i/\∀z∈U,∀w∈U,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨z,hz,mx⟩:=Finset.exists_max_image T (fun z=>(u z).natDegree) e
 let V:=T.filter (fun w=>(u w).natDegree<(u z).natDegree)
 have c:V.card<= i:=by
  by_contra! h
  have f:V⊆S:=(Finset.filter_subset _ _).trans a
  have k:(u z).natDegree<=(u z).natDegree-1:=by
   conv_lhs=>rw[d.interpolate f h z (a hz)]
   apply natDegree_sum_le_of_forall_le;intro w hw;apply natDegree_mul_le.trans;rw[natDegree_C,zero_add];exact Nat.le_sub_one_of_lt (Finset.mem_filter.mp hw).2
  obtain ⟨w,hw⟩:=Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) h);have:=(Finset.mem_filter.mp hw).2;omega
 have b (w:K) (hw:w∈T\V):(u w).natDegree=(u z).natDegree:=by
  obtain ⟨hw,n⟩:=Finset.mem_sdiff.mp hw;exact le_antisymm (mx w hw) (le_of_not_gt fun t=>n (Finset.mem_filter.mpr ⟨hw,t⟩))
 exact ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
   (Nat.add_le_add_left c _),fun w hw t ht=>(b w hw).trans (b t ht).symm⟩
lemma uAWz (f:ueG S i u)(a:T⊆S)(g:T.Nonempty)(n:∀z∈T,u z≠0)(p:K[X]) :
  ∃ U⊆T,T.card<= U.card+p.natDegree*i/\∀z∈U,∀w∈U,∀x∈u5Q p,
   rootMultiplicity x ((u z).map ι₀)=rootMultiplicity x ((u w).map ι₀):=by
 let d (x:L₀) (z:K):=rootMultiplicity x ((u z).map ι₀)
 choose h hmem hmin using fun x:L₀=>Finset.exists_min_image T (d x) g
 let V (x:L₀):=T.filter fun z=>d x (h x)<d x z
 have e (x:L₀):(V x).card<= i:=by
  by_contra! m
  have j:V x⊆S:=(Finset.filter_subset _ _).trans a
  have k:d x (h x)+1<= d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs=>rw[f.interpolate j m _ (a (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum;intro z hz;rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=(u5Q p).biUnion V
 have cap:A.card<= p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans;have b:=Finset.sum_le_card_nsmul (u5Q p) (fun x=>(V x).card) i (fun x _=>e x)
  exact b.trans (Nat.mul_le_mul_right _ (uAlS p))
 have c (w:K) (hw:w∈T\A) (x:L₀) (hx:x∈u5Q p):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t=>hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx=>(c z hz x hx).trans (c w hw x hx).symm⟩
end ueG
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}(s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r}(j:Frame l)
def num (z:K):=qnum47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z:K):=qden47 (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z:K):EL:=ucl.lift47 (j.num z)/ucl.lift47 (j.den z)
lemma weight (z:K)(e:z∈S) :
  j.den z≠0/\u3h j.G (j.pi z)/\∃v:RatK,planeMap (j.num z)=v^4*planeMap (j.den z):=by
 obtain ⟨D,σ,v,_,ha,hb,_,_,_,a,b⟩:=l.rows z e;obtain ⟨P,pn,g0,e0,pm⟩:=j.rescale z e v a b;have c:=uDA0 v.data v.input pn g0 e0 r.hl g.tn pm;rw[<-ha,<-hb] at c;have d:j.den z≠0:=c.1
 have f:j.pi z=(rho v.data)^4 :=
  (div_eq_iff (uqI d)).mpr c.2
 refine ⟨d,?_,?_⟩
 .rw[f,g0]
  exact (uCHr v.data v.input v.variation).mult v.data.secondG_ne pn
 .have eq:=c.2
  rw[uBEx,<-map_pow,<-map_mul] at eq;exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩
lemma num_ne (z:K)(a:z∈S):j.num z≠0:=by
 intro t;exact (j.weight z a).2.1.1 (by rw[pi,t,map_zero,zero_div])
lemma den_ne (z:K)(a:z∈S):j.den z≠0:=(j.weight z a).1
lemma param (h:f.urN)(o:q=1\/q=2) :
  ueG S 344 j.num/\ueG S 344 j.den:=by
 have a:=h.1;have b:=h.2.1
 have m:ueG S q j.mz:=by
  have d:=(ueG.const (S:=S) (j.m 0)).add
    ((ueG.scalar q).mul (ueG.const (j.m 1)))
  rw[Nat.add_zero,Nat.zero_max] at d;exact d
 have c:=(a.mul b).deriv
 have d:=(((ueG.const (j.e^4)).mul c).mul (ueG.const (Ndom^2))).add
    ((ueG.const (j.G^4)).mul ((a.mul b).mul (ueG.const Ndom)).deriv)
 have i:=(d.pow 2).mul (ueG.const (g.t^4))
 have n:=((((ueG.const ((C (Ndom.coeff 1))^2)).mul (a.pow 4)).mul
   (ueG.const (j.G^8))).mul (ueG.const (f.H^4))).mul (m.pow 4)
 have l:=((c.mul d).mul (ueG.const (Ndom^2))).mul (ueG.const (g.t^4));have k:=(ueG.const (j.e^4)).mul (n.add l);exact ⟨k.mono (by omega),i.mono (by decide)⟩
end Square.Frame
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGQuot47
