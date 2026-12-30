import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option Elab.async false
set_option linter.all false
section UnitCpIdentity60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
def At (x:F)(f:Q)(i:ℤ):Prop:=f≠0/\ord x f= i
def Ge (x:F)(f:Q)(i:ℤ):Prop:=f=0\/i<= ord x f
lemma At.ge (v:At x f i):Ge x f i:=Or.inr v.2.ge
lemma Ge.low (v:Ge x f i)(a:f≠0):i<= ord x f:=v.resolve_left a
lemma Ge.weak (v:Ge x f i)(a:j<= i):Ge x f j:=v.imp_right (le_trans a)
lemma At.lo (v:At x f i)(a:j<= i):Ge x f j:=v.ge.weak a
lemma At.up (v:At x f i)(a:Ge x f j):j<= i:=by rw[<-v.2];exact a.low v.1
lemma At.prod (v:At x f i)(w:At x g j):At x (f*g) (i+j):=
 ⟨mul_ne_zero v.1 w.1,by rw[ord_mul _ v.1 w.1,v.2,w.2]⟩
lemma At.quot (v:At x f i)(w:At x g j):At x (f/g) (i-j):=
 ⟨div_ne_zero v.1 w.1,by rw[ord_div _ v.1 w.1,v.2,w.2]⟩
lemma At.power (v:At x f i)(n:ℕ):At x (f^n) (n*i):=
 ⟨pow_ne_zero _ v.1,by rw[ord_pow _ v.1,v.2]⟩
lemma At.root (n:ℕ)(v:At x (f^n) i)(b:0<n):n*ord x f= i/\f≠0:=by
 have a:f≠0:=by intro h;exact v.1 (by rw[h,zero_pow (by omega)])
 exact ⟨(ord_pow x a n).symm.trans v.2,a⟩
lemma Ge.prod (v:Ge x f i)(w:Ge x g j):Ge x (f*g) (i+j):=by by_cases a:f*g=0;{exact Or.inl a};have u:=left_ne_zero_of_mul a;have t:=right_ne_zero_of_mul a;right;rw[ord_mul _ u t];exact add_le_add (v.low u) (w.low t)
lemma Ge.add (v:Ge x f i)(w:Ge x g i):Ge x (f+g) i:=by by_cases a:f+g=0;{exact Or.inl a};exact Or.inr (by simpa using uhn x a v w)
lemma At.plus (v:At x f i)(w:Ge x g j)(b:i< j):At x (f+g) i:=by by_cases z:g=0;{rwa[z,add_zero]};have a:=uiJ x v.1 z ((v.2.trans_lt b).trans_le (w.low z));exact ⟨a.1,a.2.trans v.2⟩
lemma Ge.raise (n:ℕ)(v:Ge x (f^n) i)(c:∀ b:ℤ,i<=n*b->j<=b):Ge x f j:=by by_cases a:f=0;{exact Or.inl a};exact Or.inr (c _ (by rw[<-ord_pow _ a];exact v.low (pow_ne_zero _ a)))
lemma Ge.diff (v:Ge x f i)(m:j<= i-1\/j<=0/\0 <= i):Ge x (∂ f) j:=by
 by_cases a:∂ f=0
 .exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a;have t:=v.low n
 right
 omega
lemma At.even (v:At x f i)(d:Ge x (∂ f) i):i%2=0:=by
 by_contra bad
 have p:=uq2 x v.1 (by have:=v.2;omega)
 have l:=d.low p.1;rw[p.2,v.2] at l;omega
lemma Ge.cancel (v:Ge x (f+g) i)(w:Ge x g i):Ge x f i:=by simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero] using v.add w
lemma Ge.left (v:Ge x (f*g) i)(w:At x g j):Ge x f (i-j):=by by_cases n:f=0;{exact Or.inl n};have h:=v.low (mul_ne_zero n w.1);rw[ord_mul _ n w.1,w.2] at h;exact Or.inr (by omega)
end Jet60
end
section
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
noncomputable def dl (v:Q):Q:=∂ v/v
lemma dd (v:Q):∂ (∂ v)=0:=uhJ (rationalOdd v)
lemma dlprod {v w:Q}(a:v≠0)(b:w≠0):dl (v*w)=dl v+dl w:=by unfold dl;rw[ugO];field_simp
lemma dld {v:Q}(a:v≠0):∂ (dl v)=dl v^2:=by unfold dl;rw[uv7 _ _ a,dd,zero_mul,zero_add,div_pow,pow_two,pow_two]
lemma dlzero {v:Q}(a:v≠0):dl v=0↔∂ v=0:=by unfold dl;rw[div_eq_zero_iff];exact or_iff_left a
lemma d1:∂ (1:Q)=0:=(uh9 _).mpr ⟨1,by simp⟩
lemma dlextra {v w:Q}(h:v+w=1):∂ v=∂ w:=by have t:=congrArg rationalDerivative h;rw[ufR,d1] at t;exact (eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)
structure Quad (g h x y u z:Q):Prop where
 gn:g≠0
 hn:h≠0
 xn:x≠0
 yn:y≠0
 un:u≠0
 zn:z≠0
 base:x+y=1
 link:u+z=y
 ratio:z*g=u*h
namespace Quad
variable {g h x y u z:FractionRing F[X]} (r:Quad g h x y u z)
include r
lemma line:y*g=u*(g+h):=by rw[<-r.link,add_mul,r.ratio,mul_add]
lemma fn:g+h≠0:=by have a:=mul_ne_zero r.yn r.gn;rw[r.line] at a;exact right_ne_zero_of_mul a
lemma hm:z*(g+h)=h*y:=by rw[mul_add,r.ratio,<-r.link];ring
lemma xy:dl (x*y)=dl x/y:=by rw[dlprod r.xn r.yn];have a:=r.xn;have b:=r.yn;unfold dl;rw[dlextra r.base];field_simp;linear_combination ∂ y*r.base
lemma yx:dl (x*y)=dl y/x:=by rw[r.xy];unfold dl;rw[dlextra r.base,div_right_comm]
lemma lu:dl u+dl (g+h)=dl y+dl g:=by rw[<-dlprod r.un r.fn,<-dlprod r.yn r.gn,r.line]
omit r in
noncomputable def mix (g h x u:Q):Q:=dl (x*u)+∂ h/(g+h)
lemma mix₂:mix g h x u=dl (x*y)+dl g*(h/(g+h)):=by
 rw[mix,dlprod r.xn r.un,dlprod r.xn r.yn,add_assoc,add_assoc];congr 1;have t:dl (g+h)=∂ g/(g+h)+∂ h/(g+h):=by unfold dl;rw[ufR,add_div]
 have e:=r.lu;rw[t] at e
 have q:dl g=dl g*(h/(g+h))+∂ g/(g+h):=by
  have gn:=r.gn;have fn:=r.fn;unfold dl;field_simp
  <;> ring
 linear_combination e+q
lemma mix₃:mix g h x u=dl (x*u*h)+dl h*(g/(g+h)):=by rw[mix,dlprod (mul_ne_zero r.xn r.un) r.hn,add_assoc];congr 1;have hn:=r.hn;have fn:=r.fn;unfold dl;field_simp;linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ h*g
lemma mix₄:mix g h x u=dl (x*y*g)+∂ g/(g+h):=by rw[r.mix₂,dlprod (mul_ne_zero r.xn r.yn) r.gn,add_assoc];congr 1;have gn:=r.gn;have fn:=r.fn;unfold dl;field_simp;linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ g*g
lemma vanish (f:mix g h x u=0):
 (∂ h=0∧∂ (x*u)=0)\/(∂ g=0∧∂ x=0∧∂ y=0):=by
 have s:dl (x*u)=∂ h/(g+h):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 by_cases b:∂ h=0
 .left
  rw[b,zero_div] at s;exact ⟨b,(dlzero (mul_ne_zero r.xn r.un)).mp s⟩
 have d:∂ g=0:=by
  have a:=congrArg rationalDerivative s
  rw[dld (mul_ne_zero r.xn r.un),s,div_pow,uv7 _ _ r.fn,dd,zero_mul,
   zero_add,ufR] at a
  have c:=(div_left_inj' (pow_ne_zero 2 r.fn)).mp a;rw[pow_two] at c;exact add_right_cancel (show ∂ g+∂ h=0+∂ h by rw[zero_add];exact (mul_left_cancel₀ b c).symm)
 right
 rw[r.mix₂,r.xy,(dlzero r.gn).mpr d,zero_mul,add_zero] at f;have e:∂ x=0:=(dlzero r.xn).mp ((div_eq_zero_iff.mp f).resolve_right r.yn);exact ⟨d,e,(dlextra r.base).symm.trans e⟩
end Quad
end Cp60
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpIdentity60
section UnitCpOrder60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
variable {q:F} {a b c:FractionRing F[X]} {i j:ℤ}
lemma lowD (h:At q a i):Ge q (∂ a) (i-i%2):=by by_cases v:∂ a=0;{exact Or.inl v};right;rw[<-h.2];exact ugV _ h.1 v
lemma gdiv (v:Ge q a i)(w:At q b j):Ge q (a/b) (i-j):=by by_cases u:a=0;{left;rw[u,zero_div]};right;rw[ord_div _ u w.1,w.2];exact sub_le_sub (v.low u) le_rfl
lemma lowL (v:At q a i):Ge q (dl a) (-(i%2)):=
 (gdiv (lowD v) v).weak (by omega)
lemma lowSum (v:Ge q a i)(w:Ge q b j)(h:c=a+b)(d:c≠0):
 i<=ord q c\/j<=ord q c:=by have l:=uhn q (show a+b≠0 by rwa[<-h]) v w;rw[<-h] at l;exact min_le_iff.mp l
structure MixOrd (g h x y u z t:ℤ):Prop where
 u₀: -((x+u)%2)<=t\/z-y-h%2<=t
 x₀: -(x%2)-y<=t\/z-y-g%2<=t
 y₀: -(y%2)-x<=t\/z-y-g%2<=t
 u₁: -((x+u+h)%2)<=t\/u-y-h%2<=t
 g₀: -((x+y+g)%2)<=t\/u-y-g%2<=t
structure Orders (q:F) (g h x y u z:Q) (m n i j k l:ℤ):Prop where
 ag:At q g m
 ah:At q h n
 ax:At q x i
 ay:At q y j
 au:At q u k
 az:At q z l
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n k l:ℤ}
variable (r:Quad g h x y u z) (v:Orders q g h x y u z m n i j k l)
include r v
lemma sOrders:At q (g+h) (m+j-k)/\At q (g+h) (n+j-l):=by
 have b:=(v.ay.prod v.ag).2;have a:=(v.ah.prod v.ay).2;rw[r.line,ord_mul q r.un r.fn,v.au.2] at b;rw[<-r.hm,ord_mul q r.zn r.fn,v.az.2] at a;exact ⟨⟨r.fn,by omega⟩,⟨r.fn,by omega⟩⟩
lemma xyLow:Ge q (dl (x*y)) (-(i%2)-j)/\Ge q (dl (x*y)) (-(j%2)-i):=by constructor;{rw[r.xy];exact gdiv (lowL v.ax) v.ay};{rw[r.yx];exact gdiv (lowL v.ay) v.ax}
lemma mixLow (c:mix g h x u≠0):MixOrd m n i j k l (ord q (mix g h x u)):=by
 obtain ⟨gf,hf⟩:=r.sOrders v;obtain ⟨a,b⟩:=r.xyLow v
 have d:Ge q (dl g*(h/(g+h))) (l-j-m%2):=
  ((lowL v.ag).prod (v.ah.quot hf).ge).weak (by omega)
 refine ⟨?_,lowSum a d r.mix₂ c,lowSum b d r.mix₂ c,?_,?_⟩
 .exact lowSum (lowL (v.ax.prod v.au)) ((gdiv (lowD v.ah) hf).weak (by omega)) rfl c
 .exact lowSum (lowL ((v.ax.prod v.au).prod v.ah))
    (((lowL v.ah).prod (v.ag.quot gf).ge).weak (by omega)) r.mix₃ c
 .exact lowSum (lowL ((v.ax.prod v.ay).prod v.ag))
    ((gdiv (lowD v.ag) gf).weak (by omega)) r.mix₄ c
lemma mixG (f:mix g h x u=0)(t:∂ g≠0):
 m-l-i%2<=ord q (∂ g)/\m-l+j-i-j%2<=ord q (∂ g):=by
 have k:=(r.sOrders v).2
 have b:At q (dl g*(h/(g+h))) (ord q (∂ g)-m+(n-(n+j-l))):=
  ((show At q (∂ g) (ord q (∂ g)) from ⟨t,rfl⟩).quot v.ag).prod (v.ah.quot k)
 rw[r.mix₂] at f;have e:dl (x*y)=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _);have d:=r.xyLow v;rw[e] at d;have a:=b.up d.1;have c:=b.up d.2;omega
lemma uLow (un:∂ u≠0):
 let t:=ord q (dl u);
 -(k%2)<=t/\(i-i%2<=t+k\/l-l%2<=t+k)/\(j-j%2<=t+k\/l-l%2<=t+k):=by
 have ueq:∂ u=∂ y+∂ z:=by rw[<-r.link,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have b:=lowSum (lowD v.ay) (lowD v.az) ueq un;rw[<-dlextra r.base] at ueq;have a:=lowSum (lowD v.ax) (lowD v.az) ueq un;refine ⟨(lowL v.au).low (div_ne_zero un r.un),?_⟩;unfold dl;rw[ord_div q un r.un,v.au.2,sub_add_cancel];exact ⟨a,b⟩
lemma yLow (yn:∂ y≠0):
 let t:=ord q (dl y);
 -(j%2)<=t/\i-i%2-j<=t:=by refine ⟨(lowL v.ay).low (div_ne_zero yn r.yn),?_⟩;unfold dl;rw[ord_div q yn r.yn,v.ay.2];have lo:=lowD v.ax;rw[dlextra r.base] at lo;exact sub_le_sub (lo.low yn) le_rfl
end Quad
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpOrder60
section UnitCpLift60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
private lemma sqinj {a b:Q}(e:a^2=b^2):a=b:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=>h.trans (CharTwo.neg_eq b))
private lemma snz {a b:Q}(e:a=b^2)(c:a≠0):b≠0:=by intro h;rw[h,zero_pow (by decide)] at e;exact c e
lemma ds (v w:Q):∂ (v*w^2)=∂ v*w^2:=by rw[ugO,uhJ,mul_zero,add_zero]
lemma dlmax (v:Q)(b:v≠0)(a:∂ v≠0):deg (dl v)<=0:=by unfold dl;rw[ufz a b];have l:=ujh _ a;omega
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:Quad g h x y u z)
include r
lemma hf (a:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,a,zero_div,add_zero]
lemma both (b:∂ g=0)(c:∂ h=0):dl u=dl y:=by
 have e:=r.lu;have a:∂ (g+h)=0:=by rw[ufR,b,c,zero_add]
 rwa[(dlzero r.fn).mpr a,(dlzero r.gn).mpr b,add_zero,add_zero] at e
lemma lift (a:∂ g=0)(b:∂ h=0)(d:∂ x=0):
 ∃ g₁ h₁ x₁ y₁ u₁ z₁:Q,Quad g₁ h₁ x₁ y₁ u₁ z₁ /\
  g=g₁^2/\h=h₁^2/\x=x₁^2/\y=y₁^2/\u=u₁^2/\z=z₁^2:=by
 have dy:∂ y=0:=(dlextra r.base).symm.trans d;have c:∂ u=0:=(dlzero r.un).mp ((r.both a b).trans ((dlzero r.yn).mpr dy));have e:∂ z=0:=by rw[<-r.link,ufR,c,zero_add] at dy;exact dy
 obtain ⟨g₁,ag⟩:=(uh9 g).mp a;obtain ⟨h₁,ah⟩:=(uh9 h).mp b;obtain ⟨x₁,ax⟩:=(uh9 x).mp d;obtain ⟨y₁,ay⟩:=(uh9 y).mp dy;obtain ⟨u₁,au⟩:=(uh9 u).mp c;obtain ⟨z₁,az⟩:=(uh9 z).mp e
 refine ⟨g₁,h₁,x₁,y₁,u₁,z₁,⟨snz ag r.gn,snz ah r.hn,snz ax r.xn,snz ay r.yn,
  snz au r.un,snz az r.zn,sqinj ?_,sqinj ?_,sqinj ?_⟩,ag,ah,ax,ay,au,az⟩
 .rw[add_pow_char _ _ 2,<-ax,<-ay,one_pow,r.base]
 .rw[add_pow_char _ _ 2,<-au,<-az,<-ay,r.link]
 .rw[mul_pow,mul_pow,<-az,<-ag,<-au,<-ah,r.ratio]
lemma qdeg (rG:deg g=524288)(b a:ℤ)(yr:deg y=b)(ur:deg u=a):
 deg (g+h)=b+524288-a:=by have p:=congrArg spatialDegree r.line;rw[uc8 r.yn r.gn,uc8 r.un r.fn,rG,yr,ur] at p;omega
lemma mix_cap (m d:ℤ)(j:2*deg (g+h)<=m)(f:∂ h≠0->2*deg (∂ h)<=m)(s:2*deg (g+h)=d)(i:mix g h x u≠0):2*deg (mix g h x u)<=m-d:=by
 have b:=mul_ne_zero r.xn r.un
 have c:dl (x*u)≠0->deg (dl (x*u))<=(m-d)/2:=by
  intro n;have k:=dlmax _ b (mt (dlzero b).mpr n);omega
 have e:∂ h/(g+h)≠0->deg (∂ h/(g+h))<=(m-d)/2:=by
  intro n;have a:∂ h≠0:=fun he=>n (by rw[he,zero_div])
  rw[ufz a r.fn];have h:=f a;omega
 have cap:=ucs.cap_add c e i;change deg (mix g h x u)<=(m-d)/2 at cap;omega
end Quad
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpLift60
section UnitCpSignal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
inductive Tag where
 | pa | pb | qa | qb | lg | ea | eb | tilt | ha | hb | four | eight
 | np | nq | nr | ns
def Tag.route:Tag->Route
 | .pa|.pb|.np=>.product
 | .qa|.qb|.nr=>.quotient
 | .ea|.eb=>.even
 | .ha|.hb=>.root41
 | .tilt=>.tilt41
 | .four=>.fourth
 | .eight=>.eighth52
 | _=>.logarithm
def Tag.zero:Tag->Bool
 | .np|.nq|.nr|.ns=>false
 | _=>true
def Tag.limit (c:Tag)(b d m:ℤ):ℤ:=match c with
 | .ea=>(m+b/4-d)/2
 | .eight=>m+7
 | _=>0
structure ULow (x y u z l:ℤ):Prop where
 a: -(u%2)<=l
 b:x-x%2<=l+u\/z-z%2<=l+u
 c:y-y%2<=l+u\/z-z%2<=l+u
structure GPay (g x y z v:ℤ):Prop where
 a:g-z-x%2<=v
 b:g-z+y-x-y%2<=v
structure Half (g h x y u z:ℤ):Prop where
 a:g%2=0
 b:h%2=0
 c:x%2=0
 d:y%2=0
 e:u%2=0
 f:z%2=0
def Tag.extra (c:Tag)(g h x y u z v l:ℤ):Prop:=match c with
 | .pa=>ULow x y u z l
 | .pb=>u%2=0/\(z=1->x<=1)
 | .qa|.nq=>h%2=0/\-((x+u)%2)<=l/\MixOrd g h x y u z l
 | .qb|.nr=>h%2=0/\(x+u)%2=0/\GPay g x y z v
 | .ea=>Half g h x y u z/\MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l
 | .eb=>Half g h x y u z/\g%4=0/\x%4=0/\y%4=0
 | .ha=>Half g h x y u z/\MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l/\
   -((x/2+u/2)%2)<=l
 | .hb=>Half g h x y u z/\(x+u)%4=0/\GPay (g/2) (x/2) (y/2) (z/2) (v/2)
 | .tilt=>Half g h x y u z/\g%4=0/\h%4=0/\-((y/2)%2)<=l/\x/2-x/2%2-y/2<=l/\-((u/2)%2)<=l
 | .four|.eight=>u%2=0
 | .ns=>Half g h x y u z
 | _=>True
structure Pick (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 old:c.zero=true→c.route.point g (y-g+2*R) (x+2*R) R T v
 new:c.extra g h x y u z v l
 prod:c=.np->R+T-(R+T)%2<=v
 quo:c=.nr→g-g%2<=v
@[simp] def slit72 (c:Tag) (base left right:ℤ):ℤ:=
 match c with
 | .qa => min base (max left right)
 | _ => base
lemma uDaz (c:Tag)(base b a:ℤ):slit72 c base b a <= base:=by
 cases c <;> simp only[slit72] <;> first | exact min_le_left _ _ | exact le_rfl
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 same:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.route.cap (n/2+2*deg T) m (deg R)
 lc:deg l<=slit72 c (c.limit (n+2097152) d m) (-deg x) (m-deg g+deg h-deg (g+h))
 point:∀ t:F,Pick c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:c=.pb->deg v<=2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g)
def cap63 (c:Tag)(a:Bool)(b d:ℤ):ℤ:=match c with
 | .pa=>if a then max 0 ((b-4*d)/4) else 0
 | .four=>if a then max 0 ((b-4*d+28)/16) else 0
 | _=>0
def ujk (c:Tag)(a:Bool)(g h x y u z v w:ℤ):Prop:=match c with
 | .pa=>if a then MixOrd g h x y u z w else g%2=0 /\ x%2=0 /\ y%2=0
 | .eight=>u%4=0 /\ z%4=0
 | .four=>u%4=0 /\ z%4=0 /\
    (if a then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
     else g%8=0 /\ x%8=0 /\ y%8=0 /\ ULow (x/4) (y/4) (u/4) (z/4) w)
 | .ha=>if a then ULow (x/2) (y/2) (u/2) (z/2) w
    else u%4=0 /\ g-z+x-2*((x/2)%2)<=v /\ g-z+y-2*((y/2)%2)<=v /\ g-2*((z/2)%2)<=v
 | _=>True
def unC (c:Tag)(a active:Bool)(g h x y u z v l w:ℤ):Prop:=match c with
 | .eight=>u%4=0 /\ z%4=0 /\
    (if active then g-g%8<=l /\
      (if a then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
       else (x+u)%8=0 /\ g-z-4*((x/4)%2)<=l /\ g-z+y-x-4*((y/4)%2)<=l)
     else g%8=0)
 | _=>ujk c a g h x y u z v w
def uAYH (c:Tag)(g h x y u z v l:Q)(n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0 /\ deg w<=cap63 c flag (n+2097152) d /\
  ∀ t:F,unC c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
lemma uv2 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}(a:c≠.four /\ c≠.eight /\ c≠.ha /\ c≠.pa):uAYH c g h x y u z v l n d:=by refine ⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [cap63,unC,ujk,spatialDegree]
def Chosen (a:Bool)(g h x y u z R T:Q)(n d m:ℤ):Prop:=
 ∃ c v l,uAYH c g h x y u z v l n d /\ Choice a g h x y u z R T n d m c v l
variable {g h x y u z:FractionRing F[X]}
lemma Quad.here (r:Quad g h x y u z)(t:F):
 Orders t g h x y u z (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z):=
 ⟨⟨r.gn,rfl⟩,⟨r.hn,rfl⟩,⟨r.xn,rfl⟩,⟨r.yn,rfl⟩,⟨r.un,rfl⟩,⟨r.zn,rfl⟩⟩
lemma Quad.liftO {g₁ a b c u₁ d:Q}(s:Quad g₁ a b c u₁ d)(e:g=g₁^2)(f:h=a^2)(p:x=b^2)(q:y=c^2)(o:u=u₁^2)(r:z=d^2)(t:F):
 let m:=ord t g;let n:=ord t h;let i:=ord t x;let j:=ord t y;let k:=ord t u;let l:=ord t z
 Half m n i j k l/\Orders t g₁ a b c u₁ d (m/2) (n/2) (i/2) (j/2) (k/2) (l/2):=by
 simp only[e,f,p,q,o,r,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,
  ord_pow t s.yn,ord_pow t s.un,ord_pow t s.zn]
 constructor
 .constructor<;>omega
 simpa using s.here t
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSignal60
section UnitCpFirst60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs Quad
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
lemma uBV4 (r:Quad g h x y u z)(n:R*T=h*T^2)(j:T≠0)(a:∂ h≠0)(d:∂ u=0)(o:∂ g≠0->deg (∂ g)<=m):
 deg (∂ (R*T))<=2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g):=by
 have f:=congrArg rationalDerivative r.link;rw[ufR,d,zero_add,<-dlextra r.base] at f;have c:=congrArg rationalDerivative r.ratio;rw[ugO,ugO,d,zero_mul,zero_add,f] at c;have k:=congrArg spatialDegree r.ratio;rw[uc8 r.zn r.gn,uc8 r.un r.hn] at k
 have l:deg (u*∂ h)<=max (deg x+deg g) (deg z+m):=by
  have i:=mul_ne_zero r.un a;rw[<-c] at i ⊢;refine cap_add ?_ ?_ i
  .intro t
   have e:=left_ne_zero_of_mul t;rw[uc8 e r.gn];have q:=ujh _ e;omega
  intro t;have b:=right_ne_zero_of_mul t;rw[uc8 r.zn b];have p:=o b;omega
 rw[uc8 r.un a] at l;rw[n,ds,uc8 a (pow_ne_zero _ j),udA j];omega
lemma product (r:Quad g h x y u z)(p:Bool)(rt:h=R/T)(v:R≠0)(e:T≠0)(j:∂ h≠0)(nb:∂ ν≠0->deg (∂ ν)<=0)(gc:∂ g≠0->deg (∂ g)<=m)(tr:deg R=deg T+524288)(dd:d=deg (g+h)+deg R)(td:4*deg T<=n)(rd:R+ν*T=0\/4*deg (R+ν*T)<=n):
 Chosen p g h x y u z R T n d m:=by
 have k:R*T=h*T^2:=by rw[rt];field_simp
 have f:∂ (R*T)≠0:=by rw[k,ds];exact mul_ne_zero j (pow_ne_zero _ e)
 have cap:deg (∂ (R*T))<=(n/2+2*deg T)/2:=by
  have c:=uAki R T ν n e nb td rd f;omega
 have l (t:F):ord t R+ord t T-(ord t R+ord t T)%2<=ord t (∂ (R*T)):=by
  rw[<-ord_mul t v e];exact ugV t (mul_ne_zero v e) f
 cases p
 .refine ⟨.np,_,1,uv2 (by simp),⟨rfl,f,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],trivial,fun _=>l t,by simp⟩
 by_cases du:∂ u=0
 .refine ⟨.pb,_,1,uv2 (by simp),⟨rfl,f,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,fun _=>uBV4 r k e j du gc⟩⟩
  intro t;refine ⟨fun _=>l t,⟨flat_order r.un du t,?_⟩,by simp,by simp⟩
  intro s
  by_contra! big
  obtain ⟨ne,ordz⟩:=uiJ t r.zn r.xn (s.trans_lt big)
  have aa:∂ (z+x)=0:=by
   have q:=congrArg rationalDerivative r.link;rw[ufR,du,zero_add,<-dlextra r.base] at q;rw[ufR,q,<-two_mul,CharTwo.two_eq_zero,zero_mul]
  have o:=flat_order ne aa t;rw[ordz,s] at o;clear*-o;omega
 have w:uAYH .pa g h x y u z (∂ (R*T)) (dl u) n d:=by
  by_cases i:mix g h x u=0
  .obtain ⟨dg,dx,dy⟩:=(r.vanish i).resolve_left (fun t=>j t.1)
   refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t;exact ⟨flat_order r.gn dg t,flat_order r.xn dx t,flat_order r.yn dy t⟩
  refine ⟨true,false,_,i,?_,fun t=>r.mixLow (r.here t) i⟩
  have dh:4*deg (∂ h)<=n-4*deg T:=by
   rw[k,ds,uc8 j (pow_ne_zero _ e),udA e] at cap;omega
  have hm:=r.mix_cap (max (2*deg (g+h)) (2*deg (∂ h))) (2*deg (g+h))
    (le_max_left _ _) (fun _=>le_max_right _ _) rfl i
  simp only[cap63,if_true];omega
 refine ⟨.pa,_,_,w,⟨rfl,f,div_ne_zero du r.un,cap,dlmax _ r.un du,?_,by simp⟩⟩
 intro t;obtain ⟨a,b,c⟩:=r.uLow (r.here t) du;exact ⟨fun _=>l t,⟨a,b,c⟩,by simp,by simp⟩
lemma uDBM (r:Quad g h x y u z)(e:∂ h=0)(d:∂ g≠0)(k:deg (∂ g)<=m)(b:dl (x*u)≠0):
 deg (dl (x*u))<=max (-deg x) (m-deg g+deg h-deg (g+h)):=by
 have f:dl (x*u)=dl y/x + dl g*(h/(g+h)):=by rw[<-r.hf e,r.mix₂,r.yx]
 rw[f] at b ⊢;refine cap_add ?_ ?_ b
 .intro a
  have c:dl y≠0:=fun z=>a (by rw[z,zero_div])
  have j:=dlmax _ r.yn (mt (dlzero r.yn).mpr c);rw[ufz c r.xn];exact le_trans (by omega) (le_max_left _ _)
 intro _;have i:dl g≠0:=mt (dlzero r.gn).mp d;rw[uc8 i (div_ne_zero r.hn r.fn),ufz r.hn r.fn];unfold dl;rw[ufz d r.gn];exact le_trans (by omega) (le_max_right _ _)
lemma bothActive (r:Quad g h x y u z)(l:Bool)(v:h=R/T)(s:R≠0)(tn:T≠0)(f:∂ h=0)(e:∂ g≠0)(j:deg (∂ g)<=m):
 Chosen l g h x y u z R T n d m:=by
 have o (t:F):ord t g-(ord t g)%2<=ord t (∂ g):=ugV t r.gn e;have i (t:F):ord t h%2=0:=flat_order r.hn f t
 have p (t:F):(ord t R+ord t T)%2=0:=by
  have w:=i t;rw[v,ord_div t s tn] at w;omega
 by_cases k:mix g h x u=0
 .have q:∂ (x*u)=0:=(dlzero (mul_ne_zero r.xn r.un)).mp ((r.hf f).symm.trans k)
  have low (t:F):(ord t x+ord t u)%2=0/\
    GPay (ord t g) (ord t x) (ord t y) (ord t z) (ord t (∂ g)):=by
   have a:=flat_order (mul_ne_zero r.xn r.un) q t;rw[ord_mul t r.xn r.un] at a;obtain ⟨b,c⟩:=r.mixG (r.here t) k e;exact ⟨a,b,c⟩
  cases l
  .refine ⟨.nr,_,1,uv2 (by simp),⟨rfl,e,one_ne_zero,j,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
   intro t;exact ⟨by simp[Tag.zero],⟨i t,low t⟩,by simp,fun _=>o t⟩
  refine ⟨.qb,_,1,uv2 (by simp),⟨rfl,e,one_ne_zero,j,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨fun _=>⟨p t,o t⟩,⟨i t,low t⟩,by simp,by simp⟩
 have mu:dl (x*u)≠0:=(r.hf f) ▸ k;have uc:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
 have low (t:F): -((ord t x+ord t u)%2)<=ord t (dl (x*u)) /\
   MixOrd (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine ⟨(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩;rw[<-r.hf f];exact r.mixLow (r.here t) k
 cases l
 .refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],uc,?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],⟨i t,low t⟩,by simp,by simp⟩
 refine ⟨.qa,_,dl (x*u),uv2 (by simp),⟨rfl,e,mu,j,le_min uc (uDBM r f e j mu),?_,by simp⟩⟩
 intro t;exact ⟨fun _=>⟨p t,o t⟩,⟨i t,low t⟩,by simp,by simp⟩
lemma pure (r:Quad g h x y u z)(i:∂ g=0)(c:∂ h=0)(j:∂ x≠0)(k:Bool):
 Chosen k g h x y u z R T n d m:=by
 have yn:∂ y≠0:=(dlextra r.base) ▸ j;have o:dl y≠0:=div_ne_zero yn r.yn;have q:=dlmax y r.yn yn
 cases k
 .have e:dl (x*u)=dl (x*y):=by rw[dlprod r.xn r.un,dlprod r.xn r.yn,r.both i c]
  have l:mix g h x u≠0:=by rw[r.hf c,e,r.xy];exact div_ne_zero (div_ne_zero j r.xn) r.yn
  have f:dl (x*u)≠0:=(r.hf c) ▸ l;have p:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr f);refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,f,by simp[Tag.route,Route.cap,spatialDegree],p,?_,by simp⟩⟩
  intro t;refine ⟨by simp[Tag.zero],⟨flat_order r.hn c t,(lowL ((r.here t).ax.prod (r.here t).au)).low f,?_⟩,by simp,by simp⟩
  rw[<-r.hf c];exact r.mixLow (r.here t) l
 refine ⟨.lg,dl y,1,uv2 (by simp),⟨rfl,o,one_ne_zero,q,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 intro t;obtain ⟨a,b⟩:=r.yLow (r.here t) yn;have e:=flat_order r.gn i t;exact ⟨fun _=>⟨e,by omega,by omega⟩,trivial,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpFirst60
section UnitCpSecond60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
lemma uDeD {g h x y u z:Q}(r:Quad g h x y u z)(m:∂ h=0)(i:∂ u=0)(k:∂ g≠0)(q:F):
 let a:=ord q g;let d:=ord q x;let e:=ord q y;let b:=ord q z
 a-b+d-d%2<=ord q (∂ g) /\ a-b+e-e%2<=ord q (∂ g) /\ a-b%2<=ord q (∂ g):=by
 have f:=congrArg rationalDerivative r.ratio;rw[ugO,ugO,m,i,zero_mul,mul_zero,add_zero] at f;have j:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _);have zn:∂ z≠0:=left_ne_zero_of_mul (j.symm ▸ mul_ne_zero r.zn k);have c:∂ y=∂ z:=by rw[<-r.link,ufR,i,zero_add]
 have l:∂ x=∂ z:=(dlextra r.base).trans c;have xo:=ugV q r.xn (l ▸ zn);have yo:=ugV q r.yn (c ▸ zn);have zo:=ugV q r.zn zn;have n:=congrArg (ord q) j;rw[ord_mul q zn r.gn,ord_mul q r.zn k] at n;rw[l] at xo;rw[c] at yo;dsimp only;omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private lemma uBlK {g ν V:Q} {u:ℤ}(f:g+ν≠0->deg (g+ν)<= u)(u0:0<= u)(e: ∃ h:Q,deg (ν+h^4)<4)(i:g=V^2)(b: ∂ V≠0):
  deg ((∂ V)^2)<= u+3:=by
 obtain ⟨h,hh⟩:=e;let L:=V+h^2;have a: ∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have c:L≠0:=by
  intro z;apply b;rw[<-a,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have d:L^2=(g+ν)+(ν+h^4):=by
  unfold L;rw[add_pow_char _ _ 2,<-pow_mul,<-i,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^2)<= u+3:=by
  have n:=pow_ne_zero 2 c;rw[d] at n ⊢;exact cap_add (fun z=> by have:=f z;omega) (fun _=> by omega) n
 have bound:=ujh L (a ▸ b);rw[a] at bound;rw[udA c] at cap;rw[udA b];omega
lemma uBlJ {R T ν U:Q} {n:ℤ}(b:T≠0)(l:4*deg T<=n)(k:R+ν*T=0\/4*deg (R+ν*T)<=n)(j: ∃ h:Q,deg (ν+h^8)<8)(ue:R/T=U^4)(a: ∂ U≠0):
  deg ((∂ U)^4*T^2)<=(n/2+2*deg T)/2+7:=by
 obtain ⟨h,hh⟩:=j;let L:=U+h^2;have c: ∂ L=∂ U:=by unfold L;rw[ufR,uhJ,add_zero]
 have d:L≠0:=by
  intro z;apply a;rw[<-c,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have i:L^4=(R+ν*T)/T+(ν+h^8):=by
  have f:(R+ν*T)/T=R/T+ν:=by rw[add_div,mul_div_cancel_right₀ _ b]
  unfold L
  rw[show (U+h^2)^4=U^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul,<-ue,f,
   add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)<= n/4-deg T+7:=by
  have e:=pow_ne_zero 4 d;rw[i] at e ⊢;apply cap_add _ (fun _=> by omega) e
  intro z;have g:R+ν*T≠0:=fun hh=>z (by rw[hh,zero_div])
  rw[ufz g b];have h:=k.resolve_left g;omega
 have bound:=ujh L (c ▸ a);rw[c] at bound;rw[udA d] at cap;rw[uc8 (pow_ne_zero _ a) (pow_ne_zero _ b),udA a,udA b];omega
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
lemma flatH (j:∂ h₁=0)(i:∂ g₁≠0)(gu:g+ν≠0->deg (g+ν)<=m)(m0:0<=m)(low: ∃ b:Q,deg (ν+b^4)<4):
 Chosen true g h x y u z R T n d m:=by
 have r:=uBlK gu m0 low ag i;have q:=pow_ne_zero 2 i
 have p (t:F):Route.root41.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t ((∂ g₁)^2)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;have a1:=a.a;have v:=a.b;have a3:=a.c;have a4:=flat_order s.hn j t;have w:=b.ah.2;rw[rt,ord_div t rn tn] at w v;have b2:=(lowD b.ag).low i;rw[ord_pow t i];unfold Route.point;refine ⟨by omega,by omega,by omega,?_⟩
  omega
 by_cases l:mix g₁ h₁ x₁ u₁=0
 .have nf:∂ (x₁*u₁)=0:=(dlzero (mul_ne_zero s.xn s.un)).mp ((s.hf j).symm.trans l)
  refine ⟨.hb,_,1,uv2 (by simp),⟨rfl,q,one_ne_zero,r,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;have c:=flat_order (mul_ne_zero s.xn s.un) nf t;rw[ord_mul t s.xn s.un,b.ax.2,b.au.2] at c;obtain ⟨d₁,d₂⟩:=s.mixG b l i;refine ⟨fun _=>p t,⟨a,?_,?_⟩,by simp,by simp⟩
  .have ax:=a.c;have au:=a.e;omega
  rw[ord_pow t i];constructor<;>omega
 have mu:dl (x₁*u₁)≠0:=(s.hf j) ▸ l;have uc:=dlmax _ (mul_ne_zero s.xn s.un) (mt (dlzero (mul_ne_zero s.xn s.un)).mpr mu);refine ⟨.ha,_,dl (x₁*u₁),?_,⟨rfl,q,mu,r,uc,?_,by simp⟩⟩
 .by_cases k:∂ u₁=0
  .refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t;have f:=flat_order s.un k t;obtain ⟨a,b,c⟩:=uDeD s j k i t
   simp only[unC,ujk,Bool.false_eq_true,if_false,ag,ax,ay,az,au,ord_pow t s.gn,
      ord_pow t s.xn,ord_pow t s.yn,ord_pow t s.zn,ord_pow t s.un,ord_pow t i]
   omega
  refine ⟨true,false,_,div_ne_zero k s.un,dlmax _ s.un k,?_⟩;intro t;obtain ⟨_,o⟩:=s.liftO ag ah ax ay au az t;obtain ⟨a,b,c⟩:=s.uLow o k;exact ⟨a,b,c⟩
 intro t;obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;refine ⟨fun _=>p t,⟨a,?_,(lowL (b.ax.prod b.au)).low mu⟩,by simp,by simp⟩
 rw[<-s.hf j];exact s.mixLow b l
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSecond60
section UnitCpTilt60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
private lemma uBlA {g ν V:Q} {u:ℤ}(f:g+ν≠0->deg (g+ν)<=u)(u0:0<=u)(e: ∃ h:Q,deg (ν+h^8)<8)(i:g=V^4)(b:∂ V≠0):
  deg ((∂ V)^4)<=u+7:=by
 obtain ⟨h,hh⟩:=e;let L:=V+h^2;have a:∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have c:L≠0:=by
  intro z;apply b;rw[<-a,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have d:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   <-pow_mul,<-i,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)<=u+7:=by
  have n:=pow_ne_zero 4 c;rw[d] at n ⊢;exact cap_add (fun z=>by have:=f z;omega) (fun _=>by omega) n
 have bound:=ujh L (a ▸ b);rw[a] at bound;rw[udA c] at cap;rw[udA b];omega
include s ag ah ax ay au az rt rn tn
lemma tilt (k:∂ h₁=0)(j:∂ g₁=0)(v:∂ x₁≠0)(td:4*deg T<=n):
 Chosen true g h x y u z R T n d m:=by
 have dy:∂ y₁≠0:=(dlextra s.base) ▸ v;have i:dl y₁≠0:=div_ne_zero dy s.yn;have w:dl u₁≠0:=by rw[s.both j k];exact i
 have lc:=dlmax y₁ s.yn dy
 have vc:deg (T*dl y₁)<=(n/2+2*deg T)/4:=by
  rw[uc8 tn i];omega
 refine ⟨.tilt,_,dl y₁,uv2 (by simp),⟨rfl,mul_ne_zero tn i,i,vc,lc,?_,by simp⟩⟩
 intro t;obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;have t1:=flat_order s.gn j t;have t2:=flat_order s.hn k t;rw[b.ag.2] at t1;rw[b.ah.2] at t2;have l:ord t g%4=0:=by have:=a.a;omega
 have r:ord t h%4=0:=by have:=a.b;omega
 have q:=r;rw[rt,ord_div t rn tn] at q;obtain ⟨o,p⟩:=s.yLow b dy
 have un: -((ord t u/2)%2)<=ord t (dl y₁):=by
  rw[<-s.both j k];exact (lowL b.au).low w
 refine ⟨?_,⟨a,l,r,o,p,un⟩,by simp,by simp⟩
 intro _;have e:=a.c;have f:=a.d;rw[ord_mul t tn i];exact ⟨by omega,q,l,ord t x/2,ord t y/2,by omega,by omega,by omega,by omega⟩
lemma lowBoth (dh:∂ h₁=0)(dg:∂ g₁=0)(dx:∂ x₁=0)(td:4*deg T<=n)(rd:R+ν*T=0\/4*deg (R+ν*T)<=n)(q: ∃ b:Q,deg (ν+b^8)<8)(tr:deg R=deg T+524288)(dd:d=deg (g+h)+deg R)(gu:g+ν≠0->deg (g+ν)<=m)(m0:0<=m):
 Chosen true g h x y u z R T n d m:=by
 obtain ⟨g₂,h₂,x₂,y₂,u₂,z₂,b,fg,fh,fx,fy,fu,fz⟩:=s.lift dg dh dx;have w:R/T=h₂^4:=by rw[<-rt,ah,fh,<-pow_mul]
 have oo (t:F):ord t R-ord t T=4*ord t h₂:=by
  rw[<-ord_div t rn tn,w,ord_pow t b.hn];rfl
 have r (t:F):ord t g%4=0/\ord t x%4=0/\ord t y%4=0/\ord t u%2=0:=by
  rw[ag,ax,ay,au,fg,fx,fy,ord_pow t (pow_ne_zero _ b.gn),ord_pow t (pow_ne_zero _ b.xn),
   ord_pow t (pow_ne_zero _ b.yn),ord_pow t b.gn,ord_pow t b.xn,ord_pow t b.yn,ord_pow t s.un]
  refine ⟨by omega,by omega,by omega,by omega⟩
 have k (t:F):
    ord t g=4*ord t g₂ /\ ord t h=4*ord t h₂ /\ ord t x=4*ord t x₂ /\
    ord t y=4*ord t y₂ /\ ord t u=4*ord t u₂ /\ ord t z=4*ord t z₂:=by
  simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,ord_pow t s.yn,
    ord_pow t s.un,ord_pow t s.zn,fg,fh,fx,fy,fu,fz,ord_pow t b.gn,ord_pow t b.hn,
    ord_pow t b.xn,ord_pow t b.yn,ord_pow t b.un,ord_pow t b.zn,ord_pow t (pow_ne_zero _ b.gn),
    ord_pow t (pow_ne_zero _ b.hn),ord_pow t (pow_ne_zero _ b.xn),ord_pow t (pow_ne_zero _ b.yn),
    ord_pow t (pow_ne_zero _ b.un),ord_pow t (pow_ne_zero _ b.zn)]
  omega
 by_cases c:∂ h₂=0
 .have p (l:Q) (t:F):Pick .eight (ord t g) (ord t h) (ord t x) (ord t y)
     (ord t u) (ord t z) (ord t R) (ord t T) (ord t R) (ord t l):=by
   obtain ⟨a1,a2,a3,a4⟩:=r t;have e:=oo t;have f:=flat_order b.hn c t;exact ⟨fun _=>⟨by omega,by omega,by omega,by omega,a1,by omega,by omega⟩,a4,by simp,by simp⟩
  by_cases j:∂ g₂=0
  .refine ⟨.eight,R,1,?_,⟨rfl,rn,one_ne_zero,le_rfl,?_,p 1,by simp⟩⟩
   .refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
    intro t;have e:=k t;have f:=flat_order b.gn j t;simp only[unC,Bool.false_eq_true,if_false];omega
   simp only[slit72,Tag.limit,spatialDegree,map_one,RatFunc.intDegree_one];omega
  have eg:g=g₂^4:=by rw[ag,fg,<-pow_mul]
  have bd:=uBlA gu m0 q eg j;refine ⟨.eight,R,(∂ g₂)^4,?_,⟨rfl,rn,pow_ne_zero _ j,le_rfl,bd,p _,by simp⟩⟩
  by_cases i:mix g₂ h₂ x₂ u₂=0
  .have nf:∂ (x₂*u₂)=0:=(dlzero (mul_ne_zero b.xn b.un)).mp ((b.hf c).symm.trans i)
   refine ⟨false,true,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t;have f:=flat_order (mul_ne_zero b.xn b.un) nf t;rw[ord_mul t b.xn b.un] at f;obtain ⟨c₁,c₂⟩:=b.mixG (b.here t) i j;have ab:=ugV t b.gn j;obtain ⟨q1,q2,q3,q4,q5,q6⟩:=k t;simp only[unC,Bool.false_eq_true,if_false,if_true,ord_pow t j,q1,q3,q4,q5,q6];omega
  have mu:dl (x₂*u₂)≠0:=(b.hf c) ▸ i;have lim:=dlmax _ (mul_ne_zero b.xn b.un) (mt (dlzero (mul_ne_zero b.xn b.un)).mpr mu);refine ⟨true,true,_,mu,lim,?_⟩;intro t;obtain ⟨q1,q2,q3,q4,q5,q6⟩:=k t;have ab:=ugV t b.gn j;simp only[unC,if_true,ord_pow t j,q1,q2,q3,q4,q5,q6];refine ⟨by omega,by omega,by omega,?_⟩
  rw[<-b.hf c]
  convert b.mixLow (b.here t) i using 1<;>first | omega | rfl
 have vc:=uBlJ tn td rd q w c;have vn:=mul_ne_zero (pow_ne_zero 4 c) (pow_ne_zero 2 tn);refine ⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 .by_cases i:mix g₂ h₂ x₂ u₂=0
  .obtain ⟨gflat,xflat,yflat⟩:=(b.vanish i).resolve_left (fun a=> c a.1)
   have o:∂ u₂≠0:=by
    intro v;have iz:∂ z₂=0:=by rw[<-b.link,ufR,v,zero_add] at yflat;exact yflat
    have t:=congrArg rationalDerivative b.ratio;rw[ugO,ugO,iz,v,gflat,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t;exact mul_ne_zero b.un c t.symm
   refine ⟨false,false,_,div_ne_zero o b.un,dlmax _ b.un o,?_⟩;intro t;obtain ⟨q1,q2,q3,q4,q5,q6⟩:=k t;obtain ⟨a₁,a₂,a₃⟩:=b.uLow (b.here t) o;have A:=flat_order b.gn gflat t;have ad:=flat_order b.xn xflat t;have ae:=flat_order b.yn yflat t;simp only[unC,ujk,Bool.false_eq_true,if_false,q1,q3,q4,q5,q6];refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:ULow (ord t x₂) (ord t y₂) (ord t u₂) (ord t z₂) (ord t (dl u₂)):=⟨a₁,a₂,a₃⟩
   convert l using 1<;> first | omega | rfl
  have aa:deg (mix g₂ h₂ x₂ u₂)<=max 0 ((n+2097152-4*d+28)/16):=by
   have ac:g+h=(g₂+h₂)^4:=by
    rw[ag,ah,fg,fh,<-pow_mul,<-pow_mul];exact (add_pow_char_pow _ _ 2 2).symm
   rw[ac,udA b.fn] at dd;have conv:=vc
   rw[uc8 (pow_ne_zero 4 c) (pow_ne_zero 2 tn),
    udA c,udA tn] at conv
   refine cap_add (fun e=>(dlmax _ (mul_ne_zero b.xn b.un)
     (mt (dlzero (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ i
   intro _;rw[ufz c b.fn];omega
  refine ⟨true,false,_,i,aa,?_⟩;intro t;obtain ⟨q1,q2,q3,q4,q5,q6⟩:=k t;have e:=b.mixLow (b.here t) i;simp only[unC,ujk,if_true,q1,q2,q3,q4,q5,q6];refine ⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t;obtain ⟨a1,a2,a3,a4⟩:=r t;have e:=oo t;have f:=ugV t b.hn c;refine ⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[ord_mul t (pow_ne_zero _ c) (pow_ne_zero _ tn),ord_pow t c,ord_pow t tn];omega
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpTilt60
section UnitCpEven60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
lemma highH (f:∂ h₁≠0)(gu:g+ν≠0->deg (g+ν)<=m)(m0:0<=m)(td:4*deg T<=n)(r:R+ν*T=0\/4*deg (R+ν*T)<=n)(low: ∃ b:Q,deg (ν+b^4)<4)(tr:deg R=deg T+524288)(dd:d=deg (g+h)+deg R):
 Chosen true g h x y u z R T n d m:=by
 have j:deg (T*∂ h₁)<=(n/2+2*deg T)/4:=by
  have l:=uBOO R T ν h₁ n tn td r low (rt.symm.trans ah) f;omega
 have q:=mul_ne_zero tn f
 have k (t:F):Route.even.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t (T*∂ h₁)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;obtain ⟨a1,a2,a3,a4,_,_⟩:=a;have w:=(lowD b.ah).low f;rw[ord_mul t tn f];rw[rt,ord_div t rn tn] at a2 w;exact ⟨by omega,by omega,by omega,by omega,(ord t R-ord t T)/2,by omega,by omega⟩
 by_cases i:mix g₁ h₁ x₁ u₁=0
 .obtain ⟨dg,dx,dy⟩:=(s.vanish i).resolve_left (fun p=>f p.1)
  refine ⟨.eb,_,1,uv2 (by simp),⟨rfl,q,one_ne_zero,j,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;have q1:=flat_order s.gn dg t;have q2:=flat_order s.xn dx t;have q3:=flat_order s.yn dy t;rw[b.ag.2] at q1;rw[b.ax.2] at q2;rw[b.ay.2] at q3;refine ⟨fun _=>k t,⟨a,?_⟩,by simp,by simp⟩
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a;exact ⟨by omega,by omega,by omega⟩
 have o:2*deg (g₁+h₁)=deg (g+h):=by
  rw[ag,ah,<-add_pow_char _ _ 2,udA s.fn];rfl
 have df:2*deg (g₁+h₁)<=m+n/4-deg T:=by
  rw[o]
  have eq:g+h=(g+ν)+(R+ν*T)/T:=by
   rw[rt,add_div,mul_div_cancel_right₀ _ tn,add_assoc,add_comm (R/T),<-add_assoc ν,
    CharTwo.add_self_eq_zero,zero_add]
  have v:g+h≠0:=by rw[ag,ah,<-add_pow_char _ _ 2];exact pow_ne_zero _ s.fn
  rw[eq] at v ⊢;refine cap_add (fun b=>by have:=gu b;omega) ?_ v
  intro b;have c:R+ν*T≠0:=fun e=>b (by rw[e,zero_div])
  rw[ufz c tn];have:=r.resolve_left c;omega
 have ch:∂ h₁≠0->2*deg (∂ h₁)<=m+n/4-deg T:=by
  rw[uc8 tn f] at j;omega
 have lc:deg (mix g₁ h₁ x₁ u₁)<=(m+(n+2097152)/4-d)/2:=by
  have cc:=s.mix_cap _ _ df ch o i;omega
 refine ⟨.ea,_,_,uv2 (by simp),⟨rfl,q,i,j,lc,?_,by simp⟩⟩
 intro t;obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t;exact ⟨fun _=>k t,⟨a,s.mixLow b i⟩,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpEven60
section UnitCpCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open ucs
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
lemma choose (r:Quad g h x y u z)(k:Bool)(i:h=R/T)(e:R≠0)(j:T≠0)(nb:∂ ν≠0->deg (∂ ν)<=0)(o:g+ν≠0->deg (g+ν)<=m)(m0:0<=m)(p:4*deg T<=n)(v:R+ν*T=0\/4*deg (R+ν*T)<=n)(aa: ∃ b:Q,deg (ν+b^4)<4)(ab: ∃ b:Q,deg (ν+b^8)<8)(w:deg R=deg T+524288)(q:d=deg (g+h)+deg R):
 Chosen k g h x y u z R T n d m:=by
 have gc:∂ g≠0->deg (∂ g)<=m:=by
  intro a
  have eq:∂ g=∂ (g+ν)+∂ ν:=by
   rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at a ⊢;refine cap_add ?_ (fun n=>(nb n).trans m0) a
  intro n;refine le_trans (ujh _ n) ((sub_le_self _ (by decide:(0:ℤ)<=1)).trans (o ?_))
  intro z;apply n;rw[z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 by_cases l:∂ h=0
 case neg=>exact product r k i e j l nb gc w q p v
 by_cases a:∂ g=0
 case neg=>exact bothActive r k i e j l a (gc a)
 by_cases dx:∂ x=0
 case neg=>exact pure r a l dx k
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=r.lift a l dx
 cases k
 .refine ⟨.ns,1,1,uv2 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.route,Route.cap,spatialDegree],
    by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],(s.liftO ag ah ax ay au az t).1,by simp,by simp⟩
 by_cases f:∂ h₁=0
 case neg=>exact highH s ag ah ax ay au az i e j f o m0 p v aa w q
 by_cases b:∂ g₁=0
 case neg=>exact flatH s ag ah ax ay au az i e j f b o m0 aa
 by_cases c:∂ x₁=0
 .exact lowBoth s ag ah ax ay au az i e j f b c p v ab w q o m0
 exact tilt s ag ah ax ay au az i e j f b c p
def Tri (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
lemma triangle {a b c:Q}(d:a≠0)(e:b≠0)(f:c≠0)(g:a+b=c)(t:F):
 Tri (ord t a) (ord t b) (ord t c):=by obtain ⟨p,q,r⟩:=u44 t d e f g;exact ⟨min_le_iff.mp r,min_le_iff.mp q,min_le_iff.mp p⟩
structure Loc (c:Tag) (K O L A G Y₀ R T V W:ℤ):Prop where
 atPlace:∃ x y u z:ℤ,
   2*x=K-2*A-4*R/\2*y=O+2*G-L-2*A-4*R/\u=O+2*G+T-A-2*R/\z=O+G+Y₀-A-R/\
   Tri x y 0/\Tri u z y/\Pick c (G-Y₀) (R-T) x y u z R T V W
lemma loc_old {k o l a b e p q v w:ℤ} {c:Tag}(h:Loc c k o l a b e p q v w)(d:c.zero=true):
 ∃ J W:ℤ,2*J=o-l+2*e-2*a/\2*W=k-2*a/\c.route.point (b-e) J W p q v:=by obtain ⟨x,y,u,z,r,s,_,_,_,_,t⟩:=h.atPlace;exact ⟨y-(b-e)+2*p,x+2*p,by omega,by omega,t.old d⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open ucs
def grade (c:Tag)(k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .pa =>6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w
 | .pb =>3*k+a-2*d+3*o+10*i-3*T+4*v
 | .qa =>4*k-3*l-a+13*i-2*R+4*H+2*w
 | .qb =>2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v
 | .lg =>k-l+5*i+yy+v
 | .ea =>2*k-l+a-z+6*i-R+2*H+v+2*w
 | .eb =>2*k-s+a+d-z+7*i+yy+2*v
 | .tilt =>2*k-2*l+a-z+10*i-b+2*w
 | .ha =>21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w
 | .hb =>2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v
 | .four =>14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v
 | .eight =>7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R
 | .np =>k+d+4*i+P+v
 | .nq =>7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w
 | .nr =>4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy)
 | .ns =>k-2*l+2*o-2*z+8*i+4*P
structure Cell (c:Tag) (o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ):Prop where
 data:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ f d s π₀ zd i e
 bs:0<=b/\b <= i
 g0:0<=g
 g1:0<=g₁
 node:e=1 -> y=(if 0<g then 1 else 0)/\f=(if 0<g₁ then 1 else 0)
 par:l%2=f
 s0:0 <= s
 boost:b=1 -> a=0\/0 < m -> m+1<=k+2*i
 h0:0<=H
 hc:H+i<=1
 hh:H<=e
 tp:0<=T+k+3*i
 ro: -π₀-1+e<=4*R
 one:b=1 -> a=1 -> k =  -2 -> 0<=R
 sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q
 sharper:0<g -> m+i-e<=a+2*Q
 yr:0<=yy
 red:g=0\/yy=0
 ze:c.zero=true -> g=g₁/\y=f/\l<=2*s-o/\(i=0 -> m=0 -> a=3 -> h=1 -> s=1 -> 2<=k)/\(0<s -> l=2*s-o)/\yy=zd
 nz:c.zero=false -> d<=P/\0<=P+d/\(P+d)%2=0/\g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P
 raw:Loc c (k+4*H) o l a g yy R T v w
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma Cell.ke {c:Tag}(j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k%2=0:=by obtain ⟨_,_,_,_,p,_⟩:=j.raw.atPlace;omega
lemma Cell.tr {c:Tag}(j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k+4*H>=θ-l\/k+4*H>=2*a+4*R:=by obtain ⟨_,_,_,_,p,q,_,_,⟨t,_⟩,_⟩:=j.raw.atPlace;have f:=j.data.wronskian;omega
lemma Cell.large {c:Tag}(j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 l <=  -o-2*min (yy+R) (g+T)/\(yy+R=g+T\/l =  -o-2*min (yy+R) (g+T)):=by obtain ⟨_,_,_,_,_,q,t,u,_,⟨r,s,w⟩,_⟩:=j.raw.atPlace;omega
end
section
open ucs
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
lemma uCMo {F:Type}(c:Tag)(e:Finset F)(k l s a d o z i b yy P R H T v w:F->ℤ):
 (∑ x∈e,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈e,k x) (∑ x∈e,l x) (∑ x∈e,s x) (∑ x∈e,a x) (∑ x∈e,d x) (∑ x∈e,o x) (∑ x∈e,z x) (∑ x∈e,i x) (∑ x∈e,b x) (∑ x∈e,yy x) (∑ x∈e,P x) (∑ x∈e,R x) (∑ x∈e,H x) (∑ x∈e,T x) (∑ x∈e,v x) (∑ x∈e,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma uCMn (c:Tag)(k l s a d o z i b yy P R H T v w j e f:ℤ)(r:0<=grade c k l s a d o z i b yy P R H T v w)(g:i<=j)(h:v<=e)(m:w<=f):
 0<=grade c k l s a d o z j b yy P R H T e f:=by
 cases c<;>simp only[grade] at *<;>omega
end
section
set_option maxHeartbeats 2800000
def supplement (t:Route)(k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth=>0<=28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28)
 | .eighth52=>0<=7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R
 | .root41=>0<=21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3)\/0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .tilt41=>0<=2*k-2*l+a-z+10*p-b
 | .even=>0<=16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)\/0<=8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304)
 | .product=>0<=24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)\/0<=3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient=>0<=4*k-3*l-a+13*p-2*R+4*v\/0<=2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .logarithm=>0<=k-l+5*p+y
def persist (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0<=4*k+4*d+16*p+4*P+(B+4*R-4194304) \/
 0<=7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v \/
 0<=8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-6*b+2*P-2*R+(a+h-2*j+4*y) \/
 0<=k-2*l+2*j-2*z+8*p+4*P
lemma pay (c:Tag)(k l s a d j z p b y R v B u e o h P T m D:ℤ)(f:0<=grade c k l s a d j z p b y P R v T
  (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))(zero:c.zero=true→m=u-y)(cap:4*(m+y)<=a+h-2*j)(i:R=T+524288)(g:2*D=e-2*o):
 (c.zero=true->supplement c.route k l s a d j z p b y R v B u e o)/\(c.zero=false->persist k l s a d j z p b y R v B h P):=by
 cases c<;>simp only[Tag.zero,Tag.route,Tag.limit,grade,Route.cap,
   Bool.true_eq_false,Bool.false_eq_true,supplement,persist,
   false_implies,true_implies,and_true,true_and] at *<;>omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpCuts60
section UnitCpNative60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
def height {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T):ℤ:=
   (max A.layer.num.natDegree A.layer.den.natDegree:ℤ)-A.layer.den.natDegree
noncomputable def distance {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T):ℤ:=
   deg A.phi-(A.layer.den.natDegree:ℤ)+524288
def umA (c:Tag)(f:Bool)(d O e A a b R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=d-2*A-4*R/\2*y=O+2*a-e-2*A-4*R/\u=O+2*a+T-A-2*R/\z=O+a+b-A-R/\
    ujk c f (a-b) (R-T) x y u z V W
def ulN (c:Tag)(f active:Bool)(d O e A a b R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=d-2*A-4*R/\2*y=O+2*a-e-2*A-4*R/\u=O+2*a+T-A-2*R/\z=O+a+b-A-R/\
    unC c f active (a-b) (R-T) x y u z V U W
structure Pass {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T) (r:K[X])
  (c:Tag) (v l:G):Prop where
 same:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l<=c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)
 lc72:deg l<=slit72 c (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
  ((D.gj 2).natDegree+2*deg R-deg (udG p q r)/2) (height A+deg R-distance A)
 atSite:∀ x:L,Loc c (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0 /\ deg extra<=cap63 c flag (NativeAlphaData.bound4 D s) (distance A) /\
  ∀ x:L,ulN c flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra)
 pb:c=.pb->2*deg v<=4*deg T+max
  (deg (udG p q r)-2*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))-2*deg R)
  (2*height A)
lemma native
  {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(p0:s.P0≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(i:R≠0)(h:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(tr:deg R=deg T+524288)(bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402):∃ c v l,Pass A r c v l:=by
 let a:=planeMap (D.gj 2);let f:=A.layer.next;let d:=planeMap A.layer.den;let e:=planeMap A.G;let c:=planeMap (C A.gamma);let g:=e/d;let J:=f*A.phi*d/a;let w:=(c*R)^2+g*J;have an:a≠0:=nz _ D.ucc;have t:f≠0:=A.layer.next_ne;have o:d≠0:=nz _ A.layer.den_ne;have qe:planeMap q=f*e^2:=A.layer.wronskian;have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm;have gn:g≠0:=div_ne_zero en o;have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero t pn) o) an;have ag:=utn s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c;rw[<-A.gamma_eq,map_pow,map_pow]
 have ue:ud5 s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm;rw[qe,ue,he] at ag
 have we:udG p q r=w^2*a^2:=by
  have ao:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w;rw[ao,add_pow_char _ _ 2,div_pow];field_simp;linear_combination -ag-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have y:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n;obtain ⟨td,rd⟩:=A.u2l h norm
 have tl:4*deg (ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rwa[uec jK _ h]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 \/
   4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases zero:R+planeMap A.nu*T=0
  .left;rw[zero,map_zero]
  right
  rw[uec jK _ zero];exact rd.resolve_left zero
 have eq:ext w=(ext (c*R))^2+ext g*ext J:=by unfold w;simp only[map_add,map_pow,map_mul]
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gu:ext g+ext (planeMap A.nu)≠0 ->
   deg (ext g+ext (planeMap A.nu))<=
    height A:=by
  unfold height;rw[<-map_add]
  have al:g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den:=by
   unfold g e d;simp only[NativeAlphaData.G,alphaG,map_add,map_mul];field_simp[show planeMap A.layer.den≠0 from o];linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
  rw[al];intro n;have vn:=(_root_.map_ne_zero ext).mp n
  have nl:planeMap (C A.gamma*A.layer.num)≠0:=
   fun z=> vn (by rw[z,zero_div])
  rw[uec jK _ vn,ufz nl o,
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.layer.num)<=(C A.gamma).natDegree+A.layer.num.natDegree:=natDegree_mul_le;rw[natDegree_C,zero_add] at m;omega
 have am (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ i)];unfold c;rw[uiZ,zero_add]
 let U:=planeMap q*T/a;let Z₀:=f*e*d*R/a;let b:=(c*R)^2;have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn i);have uu:U≠0:=div_ne_zero (mul_ne_zero (nz _ qn) h) an;have zz:Z₀≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t en) o) i) an;have ph:A.phi=d*R+e*T:=rfl
 have ak:U+Z₀=g*J:=by
  unfold g J U Z₀;rw[qe,ph];field_simp;ring
 have ai:g*Z₀=U*(R/T):=by
  unfold g U Z₀;rw[qe];field_simp
 have gf:g+R/T=A.phi/(d*T):=by
  unfold g;rw[ph];field_simp;ring
 have dg:distance A=deg (ext g+ext (R/T))+deg (ext R):=by
  rw[<-map_add,gf,uec jK _ (div_ne_zero pn (mul_ne_zero o h)),
    ufz pn (mul_ne_zero o h),uc8 o h,
    uec jK _ i]
  unfold d;rw[spatialDegree_algebraMap];unfold distance;omega
 have eb:=ne _ bb
 have qu:Quad (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext Z₀/ext b):=by
  refine ⟨ne _ gn,ne _ (div_ne_zero i h),div_ne_zero (ne _ y) eb,
     div_ne_zero (ne _ (mul_ne_zero gn jn)) eb,div_ne_zero (ne _ uu) eb,
     div_ne_zero (ne _ zz) eb,?_,?_,?_⟩
  .have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[<-add_div,<-map_add,wb,div_self eb]
  .rw[<-add_div,<-map_add,ak]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext Z₀),<-map_mul,ai,map_mul]
 have t' :deg (ext R)=deg (ext T)+524288:=by
  rw[uec jK _ i,uec jK _ h,tr]
 obtain ⟨k,v,l,⟨flag,active,extra,en63,lim63,info⟩,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (ne _ i) (ne _ h)
  (ext_deriv (nu_low A)) gu (by unfold height;omega) tl rl (uABQ A) (uAVp A) t' dg
 have vc:=j.vc
 have ed:deg e=524288+(A.layer.den.natDegree:ℤ):=by
  unfold e planeMap;rw[spatialDegree_algebraMap,A.G_degree bn qn q2 width];omega
 have gd:deg g=524288:=by
  unfold g;rw[ufz en o];have aq:deg d=A.layer.den.natDegree:=by unfold d planeMap;rw[spatialDegree_algebraMap]
  omega
 have aa:=j.lc
 have xd:deg (ext w/ext b)=deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R:=by
  have cd:deg c=0:=by unfold c planeMap;rw[spatialDegree_algebraMap,natDegree_C];rfl
  have bd:deg b=2*deg R:=by
   unfold b;rw[udA (mul_ne_zero cn i),uc8 cn i,cd,zero_add]
   rfl
  have ad:deg a=(D.gj 2).natDegree:=by unfold a planeMap;rw[spatialDegree_algebraMap]
  rw[ufz (ne _ y) eb,uec jK _ y,uec jK _ bb,bd,
    we,uc8 (pow_ne_zero _ y) (pow_ne_zero _ an),udA y,udA an,ad]
  omega
 have qd:height A-deg (ext g)+deg (ext (R/T))-deg (ext g+ext (R/T))=height A+deg R-distance A:=by
  rw[uec jK _ gn,gd,uec jK _ (div_ne_zero i h),ufz i h];rw[uec jK _ i] at dg;clear*-dg tr;omega
 rw[xd,qd,show -(deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R)=
   ((D.gj 2).natDegree:ℤ)+2*deg R-deg (udG p q r)/2 by omega] at aa
 have lc:deg l<=k.limit (NativeAlphaData.bound4 D s) (distance A) (height A):=by
  rw[sub_add_cancel] at aa;exact aa.trans (uDaz _ _ _ _)
 rw[uec jK _ i,uec jK _ h] at vc;rw[sub_add_cancel] at aa lim63
 have ae (x:L):Loc k (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) /\
  ulN k flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra):=by
  have uo:=congrArg (fun a=> ord x (ext a)) ue
  have wo:=congrArg (fun a=> ord x (ext a)) we
  simp only[map_mul,map_pow] at uo wo;rw[ord_mul x (ne _ t) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw[ord_mul x (pow_ne_zero _ (ne _ y)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ y),
   ord_pow x (ne _ an)] at wo
  have ge:ord x (ext g)=ord x (ext e)-ord x (ext d):=by
   unfold g;rw[map_div₀,ord_div x (ne _ en) (ne _ o)]
  have je:ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a):=by
   unfold J;simp only[map_mul,map_div₀]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (ne _ t) (ne _ pn)) (ne _ o)) (ne _ an),
    ord_mul x (mul_ne_zero (ne _ t) (ne _ pn)) (ne _ o),ord_mul x (ne _ t) (ne _ pn)]
  have bo:ord x (ext b)=2*ord x (ext R):=by
   unfold b;rw[map_pow,ord_pow x (ne _ (mul_ne_zero cn i)),am];rfl
  have Uo:ord x (ext U)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a):=by
   unfold U
   rw[qe,map_div₀,map_mul,map_mul,map_pow,ord_div x
     (mul_ne_zero (mul_ne_zero (ne _ t) (pow_ne_zero _ (ne _ en))) (ne _ h)) (ne _ an),
     ord_mul x (mul_ne_zero (ne _ t) (pow_ne_zero _ (ne _ en))) (ne _ h),
     ord_mul x (ne _ t) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en)]
   rfl
  have Zo:ord x (ext Z₀)=ord x (ext f)+ord x (ext e)+ord x (ext d)+ord x (ext R)-ord x (ext a):=by
   unfold Z₀;simp only[map_div₀,map_mul]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ t) (ne _ en)) (ne _ o)) (ne _ i)) (ne _ an),
     ord_mul x (mul_ne_zero (mul_ne_zero (ne _ t) (ne _ en)) (ne _ o)) (ne _ i),
     ord_mul x (mul_ne_zero (ne _ t) (ne _ en)) (ne _ o),ord_mul x (ne _ t) (ne _ en)]
  have ah:=triangle qu.xn qu.yn one_ne_zero qu.base x;rw[ord_one] at ah;have ap:=triangle qu.un qu.zn qu.yn qu.link x;have ac:=info x;have af:=j.point x;rw[ge,map_div₀,ord_div x (ne _ i) (ne _ h)] at af ac;let xx:=ord x (ext w/ext b);let yy:=ord x (ext (g*J)/ext b);let uu63:=ord x (ext U/ext b);let ab:=ord x (ext Z₀/ext b)
  suffices aj:2*xx=ord x (ext (udG p q r))-2*ord x (ext a)-4*ord x (ext R) /\
    2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (ud5 s q r)))-2*ord x (ext a)-4*ord x (ext R) /\
    uu63=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R) /\
    ab=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R) by
   obtain ⟨a₁,a₂,a₃,a₄⟩:=aj;exact ⟨⟨⟨xx,yy,uu63,ab,a₁,a₂,a₃,a₄,ah,ap,af⟩⟩,xx,yy,uu63,ab,a₁,a₂,a₃,a₄,ac⟩
  dsimp only[xx,yy,uu63,ab];refine ⟨?_,?_,?_,?_⟩
  .rw[ord_div x (ne _ y) eb,bo]
   omega
  .rw[ord_div x (ne _ (mul_ne_zero gn jn)) eb,bo,map_mul,ord_mul x (ne _ gn) (ne _ jn),ge,je]
   omega
  .rw[ord_div x (ne _ uu) eb,bo,Uo]
  rw[ord_div x (ne _ zz) eb,bo,Zo];ring
 refine ⟨k,v,l,⟨by rw[j.same];simp,j.vn,j.ln,vc,lc,aa,fun x=>(ae x).1,
   ⟨flag,active,extra,en63,lim63,fun x=>(ae x).2⟩,?_⟩⟩
 intro hk;have bound:=j.pb hk
 rw[uec jK _ h,ufz (ne _ y) eb,
    ufz (ne _ uu) eb,uec jK _ y,uec jK _ uu,
    uec jK _ gn,uec jK _ (div_ne_zero i h),
    ufz i h] at bound
 have ud:deg U=deg A.layer.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[ufz (mul_ne_zero (nz _ qn) h) an,uc8 (nz _ qn) h,congrArg spatialDegree qe,
   uc8 t (pow_ne_zero _ en),udA en]
  rfl
 rw[we,uc8 (pow_ne_zero _ y) (pow_ne_zero _ an),udA y,udA an];clear*-bound ed gd ud tr;omega
