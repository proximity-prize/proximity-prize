import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option Elab.async false
set_option linter.all false
section UnitCpIdentity60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
namespace ajb
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
def At (x:F) (f:Q) (i:ℤ):Prop:=f≠0/\ord x f= i
def Ge (x:F) (f:Q) (i:ℤ):Prop:=f=0\/i<=ord x f
lemma At.ge (v:At x f i):Ge x f i:=Or.inr v.2.ge
lemma Ge.low (v:Ge x f i) (a:f≠0):i<=ord x f:=v.resolve_left a
lemma Ge.aeE (v:Ge x f i) (a:j<=i):Ge x f j:=v.imp_right (le_trans a)
lemma At.lo (v:At x f i) (a:j<=i):Ge x f j:=v.ge.aeE a
lemma At.up (v:At x f i) (a:Ge x f j):j<=i:=by rw[<-v.2];exact a.low v.1
lemma At.prod (v:At x f i) (w:At x g j):At x (f*g) (i+j):=
 ⟨mul_ne_zero v.1 w.1,by rw[sC _ v.1 w.1,v.2,w.2]⟩
lemma At.quot (v:At x f i) (w:At x g j):At x (f/g) (i-j):=
 ⟨div_ne_zero v.1 w.1,by rw[Xq _ v.1 w.1,v.2,w.2]⟩
lemma At.QB (v:At x f i) (n:ℕ):At x (f^n) (n*i):=
 ⟨pow_ne_zero _ v.1,by rw[tI _ v.1,v.2]⟩
lemma At.root (n:ℕ) (v:At x (f^n) i) (b:0<n):n*ord x f= i/\f≠0:=by
 have a:f≠0:=by intro h;exact v.1 (by rw[h,zero_pow (by omega)])
 exact⟨(tI x a n).symm.trans v.2,a⟩
lemma Ge.prod (v:Ge x f i) (w:Ge x g j):Ge x (f*g) (i+j):=by
 by_cases a:f*g=0
 ·exact Or.inl a
 have u:=left_ne_zero_of_mul a
 have t:=right_ne_zero_of_mul a
 right
 rw[sC _ u t]
 exact add_le_add (v.low u) (w.low t)
lemma Ge.add (v:Ge x f i) (w:Ge x g i):Ge x (f+g) i:=by
 by_cases a:f+g=0
 ·exact Or.inl a
 exact Or.inr (by simpa using uhn x a v w)
lemma At.plus (v:At x f i) (w:Ge x g j) (b:i< j):At x (f+g) i:=by
 by_cases z:g=0
 ·rwa [z,add_zero]
 have a:=uiJ x v.1 z ((v.2.trans_lt b).trans_le (w.low z))
 exact⟨a.1,a.2.trans v.2⟩
lemma Ge.raise (n:ℕ) (v:Ge x (f^n) i)
 (c:∀ b:ℤ,i<=n*b->j<=b):Ge x f j:=by
 by_cases a:f=0
 ·exact Or.inl a
 exact Or.inr (c _ (by rw[<-tI _ a];exact v.low (pow_ne_zero _ a)))
lemma Ge.diff (v:Ge x f i) (m:j<=i-1\/j<=0/\0<=i):Ge x (∂ f) j:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a
 have t:=v.low n
 right
 omega
lemma At.even (v:At x f i) (d:Ge x (∂ f) i):i%2=0:=by
 by_contra a
 have p:=uq2 x v.1 (by have:=v.2;omega)
 have l:=d.low p.1
 rw[p.2,v.2] at l
 omega
lemma Ge.cancel (v:Ge x (f+g) i) (w:Ge x g i):Ge x f i:=by
 simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero] using v.add w
lemma Ge.left (v:Ge x (f*g) i) (w:At x g j):Ge x f (i-j):=by
 by_cases n:f=0
 ·exact Or.inl n
 have h:=v.low (mul_ne_zero n w.1)
 rw[sC _ n w.1,w.2] at h
 exact Or.inr (by omega)
end ajb
end
section
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
noncomputable def dl (v:Q):Q:=∂ v/v
lemma dd (v:Q):∂ (∂ v)=0:=uhJ (Hj v)
lemma bHL {v w:Q} (a:v≠0) (b:w≠0):dl (v*w)=dl v+dl w:=by
 unfold dl
 rw[TA]
 field_simp
lemma dld {v:Q} (a:v≠0):∂ (dl v)=dl v^2:=by
 unfold dl
 rw[uv7 _ _ a,dd,zero_mul,zero_add,div_pow,pow_two,pow_two]
lemma aZJ {v:Q} (a:v≠0):dl v=0↔∂ v=0:=by
 unfold dl;rw[div_eq_zero_iff];exact or_iff_left a
lemma d1:∂ (1:Q)=0:=(uh9 _).mpr ⟨1,by simp⟩
lemma a88 {v w:Q} (h:v+w=1):∂ v=∂ w:=by
 have t:=congrArg rationalDerivative h
 rw[ufR,d1] at t
 exact(eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)
structure aFr (g h x y u z:Q):Prop where
 gn:g≠0
 hn:h≠0
 xn:x≠0
 yn:y≠0
 un:u≠0
 zn:z≠0
 base:x+y=1
 link:u+z=y
 ratio:z*g=u*h
namespace aFr
variable {g h x y u z:FractionRing F[X]} (r:aFr g h x y u z)
include r
lemma line:y*g=u*(g+h):=by rw[<-r.link,add_mul,r.ratio,mul_add]
lemma fn:g+h≠0:=by
 have a:=mul_ne_zero r.yn r.gn
 rw[r.line] at a
 exact right_ne_zero_of_mul a
lemma hm:z*(g+h)=h*y:=by
 rw[mul_add,r.ratio,<-r.link]
 ring
lemma xy:dl (x*y)=dl x/y:=by
 rw[bHL r.xn r.yn]
 have a:=r.xn
 have b:=r.yn
 unfold dl
 rw[a88 r.base]
 field_simp
 linear_combination ∂ y*r.base
lemma yx:dl (x*y)=dl y/x:=by
 rw[r.xy]
 unfold dl
 rw[a88 r.base,div_right_comm]
lemma lu:dl u+dl (g+h)=dl y+dl g:=by
 rw[<-bHL r.un r.fn,<-bHL r.yn r.gn,r.line]
omit r in
noncomputable def mix (g h x u:Q):Q:=dl (x*u)+∂ h/(g+h)
lemma mix₂:mix g h x u=dl (x*y)+dl g*(h/(g+h)):=by
 rw[mix,bHL r.xn r.un,bHL r.xn r.yn,add_assoc,add_assoc]
 congr 1
 have t:dl (g+h)=∂ g/(g+h)+∂ h/(g+h):=by unfold dl;rw[ufR,add_div]
 have e:=r.lu
 rw[t] at e
 have q:dl g=dl g*(h/(g+h))+∂ g/(g+h):=by
  have gn:=r.gn
  have fn:=r.fn
  unfold dl
  field_simp
  <;> ring
 linear_combination e+q
lemma mix₃:mix g h x u=dl (x*u*h)+dl h*(g/(g+h)):=by
 rw[mix,bHL (mul_ne_zero r.xn r.un) r.hn,add_assoc]
 congr 1
 have hn:=r.hn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ h*g
lemma mix₄:mix g h x u=dl (x*y*g)+∂ g/(g+h):=by
 rw[r.mix₂,bHL (mul_ne_zero r.xn r.yn) r.gn,add_assoc]
 congr 1
 have gn:=r.gn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ g*g
lemma vanish (f:mix g h x u=0):
 (∂ h=0/\∂ (x*u)=0)\/(∂ g=0/\∂ x=0/\∂ y=0):=by
 have s:dl (x*u)=∂ h/(g+h):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 by_cases b:∂ h=0
 ·left
  rw[b,zero_div] at s
  exact⟨b,(aZJ (mul_ne_zero r.xn r.un)).mp s⟩
 have d:∂ g=0:=by
  have a:=congrArg rationalDerivative s
  rw[dld (mul_ne_zero r.xn r.un),s,div_pow,uv7 _ _ r.fn,dd,zero_mul,
   zero_add,ufR] at a
  have c:=(div_left_inj' (pow_ne_zero 2 r.fn)).mp a
  rw[pow_two] at c
  exact add_right_cancel (show ∂ g+∂ h=0+∂ h by rw[zero_add];exact(mul_left_cancel₀ b c).symm)
 right
 rw[r.mix₂,r.xy,(aZJ r.gn).mpr d,zero_mul,add_zero] at f
 have e:∂ x=0:=(aZJ r.xn).mp ((div_eq_zero_iff.mp f).resolve_right r.yn)
 exact⟨d,e,(a88 r.base).symm.trans e⟩
end aFr
end KV
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpIdentity60
section UnitCpOrder60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
variable {q:F} {a b c:FractionRing F[X]} {i j:ℤ}
lemma bxC (h:At q a i):Ge q (∂ a) (i-i%2):=by
 by_cases v:∂ a=0
 ·exact Or.inl v
 right
 rw[<-h.2]
 exact ugV _ h.1 v
lemma cEF (v:Ge q a i) (w:At q b j):Ge q (a/b) (i-j):=by
 by_cases u:a=0
 ·left;rw[u,zero_div]
 right;rw[Xq _ u w.1,w.2];exact sub_le_sub (v.low u) le_rfl
lemma blm (v:At q a i):Ge q (dl a) (-(i%2)):=
 (cEF (bxC v) v).aeE (by omega)
lemma ceH (v:Ge q a i) (w:Ge q b j) (h:c=a+b) (d:c≠0):
 i<=ord q c\/j<=ord q c:=by
 have l:=uhn q (show a+b≠0 by rwa [<-h]) v w
 rw[<-h] at l
 exact min_le_iff.mp l
structure b1J (g h x y u z t:ℤ):Prop where
 u₀: -((x+u)%2)<=t\/z-y-h%2<=t
 x₀: -(x%2)-y<=t\/z-y-g%2<=t
 y₀: -(y%2)-x<=t\/z-y-g%2<=t
 u₁: -((x+u+h)%2)<=t\/u-y-h%2<=t
 g₀: -((x+y+g)%2)<=t\/u-y-g%2<=t
structure dFs (q:F) (g h x y u z:Q) (m n i j k l:ℤ):Prop where
 ag:At q g m
 ah:At q h n
 ax:At q x i
 ay:At q y j
 au:At q u k
 az:At q z l
namespace aFr
variable {g h x y u z:FractionRing F[X]} {m n k l:ℤ}
variable (r:aFr g h x y u z) (v:dFs q g h x y u z m n i j k l)
include r v
lemma f3m:At q (g+h) (m+j-k)/\At q (g+h) (n+j-l):=by
 have b:=(v.ay.prod v.ag).2
 have a:=(v.ah.prod v.ay).2
 rw[r.line,sC q r.un r.fn,v.au.2] at b
 rw[<-r.hm,sC q r.zn r.fn,v.az.2] at a
 exact⟨⟨r.fn,by omega⟩,⟨r.fn,by omega⟩⟩
lemma gzC:Ge q (dl (x*y)) (-(i%2)-j)/\Ge q (dl (x*y)) (-(j%2)-i):=by
 constructor
 ·rw[r.xy];exact cEF (blm v.ax) v.ay
 ·rw[r.yx];exact cEF (blm v.ay) v.ax
lemma ceJ (c:mix g h x u≠0):b1J m n i j k l (ord q (mix g h x u)):=by
 obtain⟨d,e⟩:=r.f3m v
 obtain⟨a,b⟩:=r.gzC v
 have f:Ge q (dl g*(h/(g+h))) (l-j-m%2):=
  ((blm v.ag).prod (v.ah.quot e).ge).aeE (by omega)
 refine⟨?_,ceH a f r.mix₂ c,ceH b f r.mix₂ c,?_,?_⟩
 ·exact ceH (blm (v.ax.prod v.au)) ((cEF (bxC v.ah) e).aeE (by omega)) rfl c
 ·exact ceH (blm ((v.ax.prod v.au).prod v.ah))
    (((blm v.ah).prod (v.ag.quot d).ge).aeE (by omega)) r.mix₃ c
 ·exact ceH (blm ((v.ax.prod v.ay).prod v.ag))
    ((cEF (bxC v.ag) d).aeE (by omega)) r.mix₄ c
lemma fjq (f:mix g h x u=0) (t:∂ g≠0):
 m-l-i%2<=ord q (∂ g)/\m-l+j-i-j%2<=ord q (∂ g):=by
 have k:=(r.f3m v).2
 have b:At q (dl g*(h/(g+h))) (ord q (∂ g)-m+(n-(n+j-l))):=
  ((show At q (∂ g) (ord q (∂ g)) from ⟨t,rfl⟩).quot v.ag).prod (v.ah.quot k)
 rw[r.mix₂] at f
 have e:dl (x*y)=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 have d:=r.gzC v
 rw[e] at d
 have a:=b.up d.1
 have c:=b.up d.2
 omega
lemma fyC (un:∂ u≠0):
 let t:=ord q (dl u);
 -(k%2)<=t/\(i-i%2<=t+k\/l-l%2<=t+k)/\(j-j%2<=t+k\/l-l%2<=t+k):=by
 have a:∂ u=∂ y+∂ z:=by rw[<-r.link,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have c:=ceH (bxC v.ay) (bxC v.az) a un
 rw[<-a88 r.base] at a
 have b:=ceH (bxC v.ax) (bxC v.az) a un
 refine⟨(blm v.au).low (div_ne_zero un r.un),?_⟩
 unfold dl
 rw[Xq q un r.un,v.au.2,sub_add_cancel]
 exact⟨b,c⟩
lemma hWS (yn:∂ y≠0):
 let t:=ord q (dl y);
 -(j%2)<=t/\i-i%2-j<=t:=by
 refine⟨(blm v.ay).low (div_ne_zero yn r.yn),?_⟩
 unfold dl
 rw[Xq q yn r.yn,v.ay.2]
 have a:=bxC v.ax
 rw[a88 r.base] at a
 exact sub_le_sub (a.low yn) le_rfl
end aFr
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpOrder60
section UnitCpLift60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
private lemma c0R {a b:Q} (e:a^2=b^2):a=b:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=>h.trans (CharTwo.neg_eq b))
private lemma snz {a b:Q} (e:a=b^2) (c:a≠0):b≠0:=by
 intro h;rw[h,zero_pow (by decide)] at e;exact c e
lemma ds (v w:Q):∂ (v*w^2)=∂ v*w^2:=by
 rw[TA,uhJ,mul_zero,add_zero]
lemma buE (v:Q) (b:v≠0) (a:∂ v≠0):deg (dl v)<=0:=by
 unfold dl
 rw[ufz a b]
 have l:=ujh _ a
 omega
namespace aFr
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:aFr g h x y u z)
include r
lemma hf (a:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,a,zero_div,add_zero]
lemma both (dg:∂ g=0) (b:∂ h=0):dl u=dl y:=by
 have e:=r.lu
 have a:∂ (g+h)=0:=by rw[ufR,dg,b,zero_add]
 rwa [(aZJ r.fn).mpr a,(aZJ r.gn).mpr dg,add_zero,add_zero] at e
lemma lift (dg:∂ g=0) (p:∂ h=0) (s:∂ x=0):
 ∃ g₁ a c d b e:Q,aFr g₁ a c d b e /\
  g=g₁^2/\h=a^2/\x=c^2/\y=d^2/\u=b^2/\z=e^2:=by
 have l:∂ y=0:=(a88 r.base).symm.trans s
 have q:∂ u=0:=(aZJ r.un).mp ((r.both dg p).trans ((aZJ r.yn).mpr l))
 have t:∂ z=0:=by rw[<-r.link,ufR,q,zero_add] at l;exact l
 obtain⟨g₁,m⟩:=(uh9 g).mp dg
 obtain⟨a,n⟩:=(uh9 h).mp p
 obtain⟨c,o⟩:=(uh9 x).mp s
 obtain⟨d,j⟩:=(uh9 y).mp l
 obtain⟨b,f⟩:=(uh9 u).mp q
 obtain⟨e,k⟩:=(uh9 z).mp t
 refine⟨g₁,a,c,d,b,e,⟨snz m r.gn,snz n r.hn,snz o r.xn,snz j r.yn,
  snz f r.un,snz k r.zn,c0R ?_,c0R ?_,c0R ?_⟩,m,n,o,j,f,k⟩
 ·rw[add_pow_char _ _ 2,<-o,<-j,one_pow,r.base]
 ·rw[add_pow_char _ _ 2,<-f,<-k,<-j,r.link]
 ·rw[mul_pow,mul_pow,<-k,<-m,<-f,<-n,r.ratio]
lemma nRs (rG:deg g=524288) (b a:ℤ)
  (yr:deg y=b) (c:deg u=a):
 deg (g+h)=b+524288-a:=by
 have p:=congrArg jO r.line
 rw[EU r.yn r.gn,EU r.un r.fn,rG,yr,c] at p
 omega
lemma f2r (m d:ℤ)
 (p:2*deg (g+h)<=m) (j:∂ h≠0->2*deg (∂ h)<=m)
 (s:2*deg (g+h)=d) (o:mix g h x u≠0):2*deg (mix g h x u)<=m-d:=by
 have f:=mul_ne_zero r.xn r.un
 have b:dl (x*u)≠0->deg (dl (x*u))<=(m-d)/2:=by
  intro n
  have k:=buE _ f (mt (aZJ f).mpr n)
  omega
 have c:∂ h/(g+h)≠0->deg (∂ h/(g+h))<=(m-d)/2:=by
  intro n
  have a:∂ h≠0:=fun l=>n (by rw[l,zero_div])
  rw[ufz a r.fn]
  have h:=j a
  omega
 have e:=O5.aIF b c o
 change deg (mix g h x u)<=(m-d)/2 at e
 omega
end aFr
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpLift60
section UnitCpSignal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5
inductive Tag where
 | pa | pb | qa | qb | lg | ea | eb | ag3 | ha | hb | four | aaD
 | np | nq | nr | ns
def Tag.FL:Tag->VG
 | .pa|.pb|.np => .product
 | .qa|.qb|.nr|.nq => .quotient
 | .ea|.eb => .even
 | .ha|.hb => .root41
 | .ag3 => .bgU
 | .four => .GW
 | .aaD => .eighth52
 | _ => .a8j
def Tag.zero:Tag->Bool
 | .np|.nq|.nr|.ns=>false
 | _=>true
def Tag.limit (c:Tag) (b d m:ℤ):ℤ:=match c with
 | .ea=>(m+b/4-d)/2
 | .aaD=>m+7
 | _=>0
structure c4v (x y u z l:ℤ):Prop where
 a: -(u%2)<=l
 b:x-x%2<=l+u\/z-z%2<=l+u
 c:y-y%2<=l+u\/z-z%2<=l+u
structure eSm (g x y z v:ℤ):Prop where
 a:g-z-x%2<=v
 b:g-z+y-x-y%2<=v
structure b5I (g h x y u z:ℤ):Prop where
 a:g%2=0
 b:h%2=0
 c:x%2=0
 d:y%2=0
 e:u%2=0
 f:z%2=0
def Tag.extra (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pa=>c4v x y u z l
 | .pb=>u%2=0/\(z=1->x<=1)
 | .qa|.nq=>h%2=0/\-((x+u)%2)<=l/\b1J g h x y u z l
 | .qb|.nr=>h%2=0/\(x+u)%2=0/\eSm g x y z v
 | .ea=>b5I g h x y u z/\b1J (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l
 | .eb=>b5I g h x y u z/\g%4=0/\x%4=0/\y%4=0
 | .ha=>b5I g h x y u z/\b1J (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l/\
  -((x/2+u/2)%2)<=l
 | .hb=>b5I g h x y u z/\(x+u)%4=0/\eSm (g/2) (x/2) (y/2) (z/2) (v/2)
 | .ag3=>b5I g h x y u z/\g%4=0/\h%4=0/\-((y/2)%2)<=l/\x/2-x/2%2-y/2<=l/\-((u/2)%2)<=l
 | .four|.aaD=>u%2=0
 | .ns=>b5I g h x y u z
 | _=>True
def Tag.iMG (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pb=>u%2=0/\(z%2=1->x<=z)
 | _=>c.extra g h x y u z v l
structure aod (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 QZ:c.zero=true->c.FL.DJ g (y-g+2*R) (x+2*R) R T v
 extraData666:c.iMG g h x y u z v l
 prod:c=.np->R+T-(R+T)%2<=v
 quo:c=.nr->g-g%2<=v
lemma aod.new {c:Tag} {g h x y u z R T v l:ℤ}
 (p:aod c g h x y u z R T v l):c.extra g h x y u z v l:=by
 have t:=p.extraData666
 cases c <;> first | exact t | skip
 change u%2=0/\(z%2=1->x<=z) at t
 change u%2=0/\(z=1->x<=1)
 exact⟨t.1,fun a=>a ▸ t.2 (by omega)⟩
@[simp] def slit72 (c:Tag) (base left right:ℤ):ℤ:=
 match c with
 | .qa=>min base (max left right)
 | _=>base
lemma mFY (c:Tag) (base left right:ℤ):slit72 c base left right<=base:=by
 cases c <;> simp only[slit72] <;> first | exact min_le_left _ _ | exact le_rfl
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 abl:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.FL.cap (n/2+2*deg T) m (deg R)
 lc:deg l<=slit72 c (c.limit (n+2097152) d m) (-deg x) (m-deg g+deg h-deg (g+h))
 DJ:∀ t:F,aod c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:((c=.nq→∂ h=0/\l=dl (x*u)/\(∂ g≠0->v=∂ g))/\(c=.pb->∀ β:ℤ,(∂ x≠0->deg (∂ x)<=β)->deg v<=2*deg T+max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g-deg u) (m+deg h-deg g))) /\
  (c=.nr→∂ y≠0/\deg v=deg (∂ y)-deg y-deg x+deg g-deg h+deg (g+h))
def adh (c:Tag) (a:Bool) (b d:ℤ):ℤ:=match c with
 | .pb=>if a then -1 else 0
 | .pa=>if a then max 0 ((b-4*d)/4) else 0
 | .four=>if a then max 0 ((b-4*d+28)/16) else 0
 | _=>0
def bhG (c:Tag) (a:Bool) (b d δ e:ℤ):ℤ:=match c with
 | .pb=>if a then min (min (-1) (δ-1)) (if e%4=2 then -1 else -2) else 0
 | _=>adh c a b d
lemma ijy (c:Tag) (a:Bool) (b d δ e:ℤ):
 bhG c a b d δ e<=adh c a b d:=by
 cases c <;> cases a <;> simp[bhG,adh] <;> omega
def ujk (c:Tag) (a:Bool) (g h x y u z v w:ℤ):Prop:=match c with
 | .pa=>if a then b1J g h x y u z w else g%2=0/\x%2=0/\y%2=0
 | .aaD=>u%4=0/\z%4=0
 | .four=>u%4=0/\z%4=0 /\
    (if a then b1J (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
     else g%8=0/\x%8=0/\y%8=0/\c4v (x/4) (y/4) (u/4) (z/4) w)
 | .ha=>if a then c4v (x/2) (y/2) (u/2) (z/2) w
    else u%4=0/\g-z+x-2*((x/2)%2)<=v/\g-z+y-2*((y/2)%2)<=v/\g-2*((z/2)%2)<=v
 | _=>True
def unC (c:Tag) (a active:Bool) (g h x y u z v l w:ℤ):Prop:=match c with
 | .pb=>if a then -(x%2)<=w/\y-y%2-x<=w/\z-z%2-x<=w else x%2=0/\y%2=0/\z%2=0
 | .aaD=>u%4=0/\z%4=0 /\
    (if active then g-g%8<=l /\
      (if a then b1J (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
       else (x+u)%8=0/\g-z-4*((x/4)%2)<=l/\g-z+y-x-4*((y/4)%2)<=l)
     else g%8=0)
 | .ha=>if a then c4v (x/2) (y/2) (u/2) (z/2) w
    else u%4=0/\g-z+x-2*((x/2)%2)<=v/\g-z+y-2*((y/2)%2)<=v /\
      g-2*((z/2)%2)<=v/\2*l=v-g+z-x
 | _=>ujk c a g h x y u z v w
def eiv (c:Tag) (g h x y u z v l:Q) (n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0/\deg w<=bhG c flag (n+2097152) d (deg y-deg x) (2*deg x) /\
  ∀ t:F,unC c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
lemma uv2 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}
 (a:c≠.four/\c≠.aaD/\c≠.ha/\c≠.pa/\c≠.pb):eiv c g h x y u z v l n d:=by
 refine⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [bhG,adh,unC,ujk,jO]
def aly (a:Bool) (g h x y u z R T:Q) (n d m:ℤ):Prop:=
 ∃ c v l,eiv c g h x y u z v l n d/\Choice a g h x y u z R T n d m c v l
variable {g h x y u z:FractionRing F[X]}
lemma aFr.OX (r:aFr g h x y u z) (t:F):
 dFs t g h x y u z (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z):=
 ⟨⟨r.gn,rfl⟩,⟨r.hn,rfl⟩,⟨r.xn,rfl⟩,⟨r.yn,rfl⟩,⟨r.un,rfl⟩,⟨r.zn,rfl⟩⟩
lemma aFr.bRZ {g₁ a c d b e:Q}
 (s:aFr g₁ a c d b e)
 (f:g=g₁^2) (o:h=a^2) (q:x=c^2) (r:y=d^2) (p:u=b^2) (v:z=e^2)
 (t:F):
 let m:=ord t g
 let n:=ord t h
 let i:=ord t x
 let j:=ord t y
 let k:=ord t u
 let l:=ord t z
 b5I m n i j k l/\dFs t g₁ a c d b e (m/2) (n/2) (i/2) (j/2) (k/2) (l/2):=by
 simp only[f,o,q,r,p,v,tI t s.gn,tI t s.hn,tI t s.xn,
  tI t s.yn,tI t s.un,tI t s.zn]
 constructor
 ·constructor<;>omega
 simpa using s.OX t
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSignal60
section UnitCpFirst60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5 aFr
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
lemma liM (r:aFr g h x y u z) (l:R*T=h*T^2) (s:T≠0)
 (j:∂ h≠0) (du:∂ u=0) (w:∂ g≠0->deg (∂ g)<=m)
 (β:ℤ) (bd:∂ x≠0->deg (∂ x)<=β):
 deg (∂ (R*T))<=2*deg T+max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g-deg u) (m+deg h-deg g):=by
 have p:=congrArg rationalDerivative r.link
 rw[ufR,du,zero_add,<-a88 r.base] at p
 have o:=congrArg rationalDerivative r.ratio
 rw[TA,TA,du,zero_mul,zero_add,p] at o
 have b:=congrArg jO r.ratio
 rw[EU r.zn r.gn,EU r.un r.hn] at b
 have e:deg (u*∂ h)<=max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g) (deg z+m):=by
  have q:=mul_ne_zero r.un j
  rw[<-o] at q ⊢
  refine aIF ?_ ?_ q
  ·intro t
   have c:=left_ne_zero_of_mul t
   rw[EU c r.gn]
   have f:=ujh _ c
   have a:=a88 r.base
   have d:=ujh y (show ∂ y≠0 from a ▸ c)
   rw[<-a] at d
   have k:Hj x≠0:=by
    intro A;apply c;change (Hj x)^2=0;rw[A,zero_pow (by decide)]
   have C:deg (∂ x)=2*deg (Hj x):=by
    change deg ((Hj x)^2)=_
    rw[El k];rfl
   have B:=bd c
   clear*-f d C B
   omega
  intro t
  have n:=right_ne_zero_of_mul t
  rw[EU r.zn n]
  have v:=w n
  omega
 rw[EU r.un j] at e
 rw[l,ds,EU j (pow_ne_zero _ s),El s]
 omega
lemma iHi (r:aFr g h x y u z) (du:∂ u=0) (v l:Q) (n d:ℤ):
 eiv .pb g h x y u z v l n d:=by
 have k:∂ z=∂ y:=by
  have p:=congrArg rationalDerivative r.link
  rw[ufR,du,zero_add] at p
  exact p
 by_cases a:∂ x=0
 ·have e:∂ y=0:=(a88 r.base).symm.trans a
  refine⟨false,false,1,one_ne_zero,by simp[bhG,adh,jO],?_⟩
  intro t
  exact⟨aCB r.xn a t,aCB r.yn e t,aCB r.zn (k.trans e) t⟩
 refine⟨true,false,dl x,div_ne_zero a r.xn,?_,?_⟩
 ·change deg (∂ x/x)<=min (min (-1) (deg y-deg x-1)) (if (2*deg x)%4=2 then -1 else -2)
  rw[ufz a r.xn]
  have o:=ujh x a
  have j:=a88 r.base
  have e:∂ y≠0:=j ▸ a
  have c:=ujh y e
  rw[<-j] at c
  have b:Hj x≠0:=by
   intro s;apply a;change (Hj x)^2=0;rw[s,zero_pow (by decide)]
  have q:deg (∂ x)=2*deg (Hj x):=by
   change deg ((Hj x)^2)=_
   rw[El b];rfl
  split <;> omega
 ·intro t
  have m:=bxC (r.OX t).ay
  have f:=bxC (r.OX t).az
  rw[k] at f
  rw[<-a88 r.base] at m f
  refine⟨(blm (r.OX t).ax).low (div_ne_zero a r.xn),?_⟩
  unfold dl
  rw[Xq t a r.xn]
  exact⟨sub_le_sub (m.low a) le_rfl,sub_le_sub (f.low a) le_rfl⟩
lemma product (r:aFr g h x y u z) (C:Bool)
 (W:h=R/T) (H:R≠0) (l:T≠0) (s:∂ h≠0)
 (P:∂ ν≠0->deg (∂ ν)<=0) (O:∂ g≠0->deg (∂ g)<=m)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (i:4*deg T<=n) (V:R+ν*T=0\/4*deg (R+ν*T)<=n):
 aly C g h x y u z R T n d m:=by
 have k:R*T=h*T^2:=by rw[W];field_simp
 have o:∂ (R*T)≠0:=by rw[k,ds];exact mul_ne_zero s (pow_ne_zero _ l)
 have e:deg (∂ (R*T))<=(n/2+2*deg T)/2:=by
  have c:=hDj R T ν n l P i V o
  omega
 have B (t:F):ord t R+ord t T-(ord t R+ord t T)%2<=ord t (∂ (R*T)):=by
  rw[<-sC t H l]
  exact ugV t (mul_ne_zero H l) o
 cases C
 ·refine⟨.np,_,1,uv2 (by simp),⟨rfl,o,one_ne_zero,e,by simp[Tag.limit,jO],?_,by simp⟩⟩
  intro t;exact⟨by simp[Tag.zero],trivial,fun _=>B t,by simp⟩
 by_cases j:∂ u=0
 ·refine⟨.pb,_,1,iHi r j _ _ _ _,⟨rfl,o,one_ne_zero,e,by simp[Tag.limit,jO],?_,⟨⟨by simp,fun _=>liM r k l s j O⟩,by simp⟩⟩⟩
  intro t
  refine⟨fun _=>B t,⟨aCB r.un j t,?_⟩,by simp,by simp⟩
  intro U
  by_contra! w
  obtain⟨S,p⟩:=uiJ t r.zn r.xn w
  have A:∂ (z+x)=0:=by
   have D:=congrArg rationalDerivative r.link
   rw[ufR,j,zero_add,<-a88 r.base] at D
   rw[ufR,D,<-two_mul,CharTwo.two_eq_zero,zero_mul]
  have f:=aCB S A t
  rw[p] at f
  clear*-f U;omega
 have v:eiv .pa g h x y u z (∂ (R*T)) (dl u) n d:=by
  by_cases q:mix g h x u=0
  ·obtain⟨J,M,N⟩:=(r.vanish q).resolve_left (fun t=>s t.1)
   refine⟨false,false,1,one_ne_zero,by simp[bhG,adh,jO],?_⟩
   intro t
   exact⟨aCB r.gn J t,aCB r.xn M t,aCB r.yn N t⟩
  refine⟨true,false,_,q,?_,fun t=>r.ceJ (r.OX t) q⟩
  have dh:4*deg (∂ h)<=n-4*deg T:=by
   rw[k,ds,EU s (pow_ne_zero _ l),El l] at e
   omega
  have hm:=r.f2r (max (2*deg (g+h)) (2*deg (∂ h))) (2*deg (g+h))
    (le_max_left _ _) (fun _=>le_max_right _ _) rfl q
  simp only[bhG,adh,if_true]
  omega
 refine⟨.pa,_,_,v,⟨rfl,o,div_ne_zero j r.un,e,buE _ r.un j,?_,by simp⟩⟩
 intro t
 obtain⟨a,b,c⟩:=r.fyC (r.OX t) j
 exact⟨fun _=>B t,⟨a,b,c⟩,by simp,by simp⟩
lemma mht (r:aFr g h x y u z)
 (e:∂ h=0) (d:∂ g≠0) (l:deg (∂ g)<=m) (b:dl (x*u)≠0):
 deg (dl (x*u))<=max (-deg x) (m-deg g+deg h-deg (g+h)):=by
 have f:dl (x*u)=dl y/x + dl g*(h/(g+h)):=by rw[<-r.hf e,r.mix₂,r.yx]
 rw[f] at b ⊢
 refine aIF ?_ ?_ b
 ·intro a
  have c:dl y≠0:=fun z=>a (by rw[z,zero_div])
  have k:=buE _ r.yn (mt (aZJ r.yn).mpr c)
  rw[ufz c r.xn]
  exact le_trans (by omega) (le_max_left _ _)
 intro _
 have j:dl g≠0:=mt (aZJ r.gn).mp d
 rw[EU j (div_ne_zero r.hn r.fn),ufz r.hn r.fn]
 unfold dl
 rw[ufz d r.gn]
 exact le_trans (by omega) (le_max_right _ _)
lemma iXm (r:aFr g h x y u z) (c:mix g h x u=0) (b:∂ g≠0):
 ∂ y≠0/\deg (∂ g)=deg (∂ y)-deg y-deg x+deg g-deg h+deg (g+h):=by
 rw[r.mix₂,r.yx] at c
 have a:dl y/x=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left c).trans (CharTwo.neg_eq _)
 have e:=mul_ne_zero (div_ne_zero b r.gn) (div_ne_zero r.hn r.fn)
 unfold dl at a
 have yn:∂ y≠0:=by
  intro q
  rw[q,zero_div,zero_div] at a
  exact e a.symm
 have d:=congrArg jO a
 rw[ufz (div_ne_zero yn r.yn) r.xn,ufz yn r.yn,
   EU (div_ne_zero b r.gn) (div_ne_zero r.hn r.fn),ufz b r.gn,ufz r.hn r.fn] at d
 exact⟨yn,by omega⟩
lemma ivb (r:aFr g h x y u z) (p:Bool)
 (C:h=R/T) (B:R≠0) (D:T≠0) (f:∂ h=0) (e:∂ g≠0)
 (j:deg (∂ g)<=m):
 aly p g h x y u z R T n d m:=by
 have q (t:F):ord t g-(ord t g)%2<=ord t (∂ g):=ugV t r.gn e
 have o (t:F):ord t h%2=0:=aCB r.hn f t
 have s (t:F):(ord t R+ord t T)%2=0:=by
  have w:=o t
  rw[C,Xq t B D] at w
  omega
 by_cases k:mix g h x u=0
 ·have A:∂ (x*u)=0:=(aZJ (mul_ne_zero r.xn r.un)).mp ((r.hf f).symm.trans k)
  have low (t:F):(ord t x+ord t u)%2=0/\
    eSm (ord t g) (ord t x) (ord t y) (ord t z) (ord t (∂ g)):=by
   have a:=aCB (mul_ne_zero r.xn r.un) A t
   rw[sC t r.xn r.un] at a
   obtain⟨b,c⟩:=r.fjq (r.OX t) k e
   exact⟨a,b,c⟩
  cases p
  ·refine⟨.nr,_,1,uv2 (by simp),⟨rfl,e,one_ne_zero,j,by simp[Tag.limit,jO],?_,⟨by simp,fun _=>iXm r k e⟩⟩⟩
   intro t;exact⟨by simp[Tag.zero],⟨o t,low t⟩,by simp,fun _=>q t⟩
  refine⟨.qb,_,1,uv2 (by simp),⟨rfl,e,one_ne_zero,j,by simp[Tag.limit,jO],?_,by simp⟩⟩
  intro t;exact⟨fun _=>⟨s t,q t⟩,⟨o t,low t⟩,by simp,by simp⟩
 have l:dl (x*u)≠0:=(r.hf f) ▸ k
 have v:=buE _ (mul_ne_zero r.xn r.un) (mt (aZJ (mul_ne_zero r.xn r.un)).mpr l)
 have low (t:F): -((ord t x+ord t u)%2)<=ord t (dl (x*u)) /\
   b1J (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine⟨(blm ((r.OX t).ax.prod (r.OX t).au)).low l,?_⟩
  rw[<-r.hf f]
  exact r.ceJ (r.OX t) k
 cases p
 ·refine⟨.nq,∂ g,dl (x*u),uv2 (by simp),⟨rfl,e,l,j,v,?_,by simp[f]⟩⟩
  intro t;exact⟨by simp[Tag.zero],⟨o t,low t⟩,by simp,by simp⟩
 refine⟨.qa,_,dl (x*u),uv2 (by simp),⟨rfl,e,l,j,le_min v (mht r f e j l),?_,by simp⟩⟩
 intro t;exact⟨fun _=>⟨s t,q t⟩,⟨o t,low t⟩,by simp,by simp⟩
lemma pure (r:aFr g h x y u z)
 (dg:∂ g=0) (c:∂ h=0) (j:∂ x≠0) (k:Bool) (m0:0<=m):
 aly k g h x y u z R T n d m:=by
 have yn:∂ y≠0:=(a88 r.base) ▸ j
 have o:dl y≠0:=div_ne_zero yn r.yn
 have q:=buE y r.yn yn
 cases k
 ·have e:dl (x*u)=dl (x*y):=by rw[bHL r.xn r.un,bHL r.xn r.yn,r.both dg c]
  have l:mix g h x u≠0:=by rw[r.hf c,e,r.xy];exact div_ne_zero (div_ne_zero j r.xn) r.yn
  have f:dl (x*u)≠0:=(r.hf c) ▸ l
  have p:=buE _ (mul_ne_zero r.xn r.un) (mt (aZJ (mul_ne_zero r.xn r.un)).mpr f)
  refine⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,f,by simpa[Tag.FL,VG.cap,jO] using m0,p,?_,by simp[c,dg]⟩⟩
  intro t
  refine⟨by simp[Tag.zero],⟨aCB r.hn c t,(blm ((r.OX t).ax.prod (r.OX t).au)).low f,?_⟩,by simp,by simp⟩
  rw[<-r.hf c]
  exact r.ceJ (r.OX t) l
 refine⟨.lg,dl y,1,uv2 (by simp),⟨rfl,o,one_ne_zero,q,by simp[Tag.limit,jO],?_,by simp⟩⟩
 intro t
 obtain⟨a,b⟩:=r.hWS (r.OX t) yn
 have e:=aCB r.gn dg t
 exact⟨fun _=>⟨e,by omega,by omega⟩,trivial,by simp,by simp⟩
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpFirst60
section UnitCpSecond60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open aFr
lemma mHH {g h x y u z:Q} (r:aFr g h x y u z)
   (n:∂ h=0) (du:∂ u=0) (m:∂ g≠0) (q:F):
 let a:=ord q g
 let c:=ord q x
 let d:=ord q y
 let b:=ord q z
 a-b+c-c%2<=ord q (∂ g)/\a-b+d-d%2<=ord q (∂ g)/\a-b%2<=ord q (∂ g) /\
 ord q (dl (x*u))=ord q (∂ g)-a+b-c:=by
 have j:=congrArg rationalDerivative r.ratio
 rw[TA,TA,n,du,zero_mul,mul_zero,add_zero] at j
 have l:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left j).trans (CharTwo.neg_eq _)
 have zn:∂ z≠0:=left_ne_zero_of_mul (l.symm ▸ mul_ne_zero r.zn m)
 have f:∂ y=∂ z:=by rw[<-r.link,ufR,du,zero_add]
 have e:∂ x=∂ z:=(a88 r.base).trans f
 have p:=ugV q r.xn (e ▸ zn)
 have s:=ugV q r.yn (f ▸ zn)
 have t:=ugV q r.zn zn
 have k:ord q (dl (x*u))=ord q (∂ z)-ord q x:=by
  rw[bHL r.xn r.un,(aZJ r.un).mpr du,add_zero]
  unfold dl
  rw[Xq q (show ∂ x≠0 by rw[e];exact zn) r.xn,e]
 have o:=congrArg (ord q) l
 rw[sC q zn r.gn,sC q r.zn m] at o
 rw[e] at p
 rw[f] at s
 dsimp only
 omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private lemma lvk {g ν V:Q} {u:ℤ}
  (k:g+ν≠0->deg (g+ν)<=u) (o:0<=u)
  (f: ∃ h:Q,deg (ν+h^4)<4) (l:g=V^2) (e: ∂ V≠0):
  deg ((∂ V)^2)<=u+3:=by
 obtain⟨h,m⟩:=f
 let L:=V+h^2
 have d: ∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have j:L≠0:=by
  intro z;apply e;rw[<-d,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have b:L^2=(g+ν)+(ν+h^4):=by
  unfold L
  rw[add_pow_char _ _ 2,<-pow_mul,<-l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have c:deg (L^2)<=u+3:=by
  have n:=pow_ne_zero 2 j
  rw[b] at n ⊢
  exact aIF (fun z=> by have:=k z;omega) (fun _=> by omega) n
 have a:=ujh L (d ▸ e)
 rw[d] at a
 rw[El j] at c
 rw[El e]
 omega
lemma lvj {R T ν U:Q} {n:ℤ} (c:T≠0)
  (q:4*deg T<=n) (o:R+ν*T=0\/4*deg (R+ν*T)<=n)
  (g: ∃ h:Q,deg (ν+h^8)<8) (p:R/T=U^4) (du: ∂ U≠0):
  deg ((∂ U)^4*T^2)<=(n/2+2*deg T)/2+7:=by
 obtain⟨h,j⟩:=g
 let L:=U+h^2
 have e: ∂ L=∂ U:=by unfold L;rw[ufR,uhJ,add_zero]
 have k:L≠0:=by
  intro z;apply du;rw[<-e,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have b:L^4=(R+ν*T)/T+(ν+h^8):=by
  have f:(R+ν*T)/T=R/T+ν:=by rw[add_div,mul_div_cancel_right₀ _ c]
  unfold L
  rw[show (U+h^2)^4=U^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul,<-p,f,
   add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have d:deg (L^4)<=n/4-deg T+7:=by
  have l:=pow_ne_zero 4 k
  rw[b] at l ⊢
  apply aIF _ (fun _=> by omega) l
  intro z
  have m:R+ν*T≠0:=fun j=>z (by rw[j,zero_div])
  rw[ufz m c]
  have h:=o.resolve_left m
  omega
 have a:=ujh L (e ▸ du)
 rw[e] at a
 rw[El k] at d
 rw[EU (pow_ne_zero _ du) (pow_ne_zero _ c),El du,El c]
 omega
variable (s:aFr g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
lemma bRY (k:∂ h₁=0) (j:∂ g₁≠0)
 (J:g+ν≠0->deg (g+ν)<=m) (m0:0<=m) (low: ∃ b:Q,deg (ν+b^4)<4):
 aly true g h x y u z R T n d m:=by
 have C:=lvk J m0 low ag j
 have B:=pow_ne_zero 2 j
 have p (t:F):VG.root41.DJ (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t ((∂ g₁)^2)):=by
  obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
  have O:=a.a
  have D:=a.b
  have P:=a.c
  have S:=aCB s.hn k t
  have H:=b.ah.2
  rw[rt,Xq t rn tn] at H D
  have U:=(bxC b.ag).low j
  rw[tI t j]
  unfold VG.DJ
  refine⟨by omega,by omega,by omega,?_⟩
  omega
 by_cases q:mix g₁ h₁ x₁ u₁=0
 ·have M:∂ (x₁*u₁)=0:=(aZJ (mul_ne_zero s.xn s.un)).mp ((s.hf k).symm.trans q)
  refine⟨.hb,_,1,uv2 (by simp),⟨rfl,B,one_ne_zero,C,by simp[Tag.limit,jO],?_,by simp⟩⟩
  intro t
  obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
  have c:=aCB (mul_ne_zero s.xn s.un) M t
  rw[sC t s.xn s.un,b.ax.2,b.au.2] at c
  obtain⟨w,A⟩:=s.fjq b q j
  refine⟨fun _=>p t,⟨a,?_,?_⟩,by simp,by simp⟩
  ·have ax:=a.c;have au:=a.e;omega
  rw[tI t j]
  constructor<;>omega
 have r:dl (x₁*u₁)≠0:=(s.hf k) ▸ q
 have N:=buE _ (mul_ne_zero s.xn s.un) (mt (aZJ (mul_ne_zero s.xn s.un)).mpr r)
 refine⟨.ha,_,dl (x₁*u₁),?_,⟨rfl,B,r,C,N,?_,by simp⟩⟩
 ·by_cases l:∂ u₁=0
  ·refine⟨false,false,1,one_ne_zero,by simp[bhG,adh,jO],?_⟩
   intro t
   have f:=aCB s.un l t
   obtain⟨a,b,c,v⟩:=mHH s k l j t
   simp only[unC,ujk,Bool.false_eq_true,if_false,ag,ax,ay,az,au,tI t s.gn,
      tI t s.xn,tI t s.yn,tI t s.zn,tI t s.un,tI t j]
   omega
  refine⟨true,false,_,div_ne_zero l s.un,buE _ s.un l,?_⟩
  intro t
  obtain⟨_,o⟩:=s.bRZ ag ah ax ay au az t
  obtain⟨a,b,c⟩:=s.fyC o l
  exact⟨a,b,c⟩
 intro t
 obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
 refine⟨fun _=>p t,⟨a,?_,(blm (b.ax.prod b.au)).low r⟩,by simp,by simp⟩
 rw[<-s.hf k]
 exact s.ceJ b q
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpSecond60
section UnitCpTilt60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open aFr
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:aFr g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
private lemma lvc {g ν V:Q} {u:ℤ}
  (k:g+ν≠0->deg (g+ν)<=u) (o:0<=u)
  (f: ∃ h:Q,deg (ν+h^8)<8) (l:g=V^4) (e:∂ V≠0):
  deg ((∂ V)^4)<=u+7:=by
 obtain⟨h,m⟩:=f
 let L:=V+h^2
 have d:∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have j:L≠0:=by
  intro z;apply e;rw[<-d,z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have b:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   <-pow_mul,<-l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have c:deg (L^4)<=u+7:=by
  have n:=pow_ne_zero 4 j
  rw[b] at n ⊢
  exact aIF (fun z=>by have:=k z;omega) (fun _=>by omega) n
 have a:=ujh L (d ▸ e)
 rw[d] at a
 rw[El j] at c
 rw[El e]
 omega
include s ag ah ax ay au az rt rn tn
lemma ag3 (k:∂ h₁=0) (dg:∂ g₁=0) (w:∂ x₁≠0)
 (M:4*deg T<=n):
 aly true g h x y u z R T n d m:=by
 have l:∂ y₁≠0:=(a88 s.base) ▸ w
 have j:dl y₁≠0:=div_ne_zero l s.yn
 have B:dl u₁≠0:=by rw[s.both dg k];exact j
 have A:=buE y₁ s.yn l
 have J:deg (T*dl y₁)<=(n/2+2*deg T)/4:=by
  rw[EU tn j]
  omega
 refine⟨.ag3,_,dl y₁,uv2 (by simp),⟨rfl,mul_ne_zero tn j,j,J,A,?_,by simp⟩⟩
 intro t
 obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
 have C:=aCB s.gn dg t
 have D:=aCB s.hn k t
 rw[b.ag.2] at C
 rw[b.ah.2] at D
 have q:ord t g%4=0:=by have:=a.a;omega
 have v:ord t h%4=0:=by have:=a.b;omega
 have r:=v
 rw[rt,Xq t rn tn] at r
 obtain⟨o,p⟩:=s.hWS b l
 have H: -((ord t u/2)%2)<=ord t (dl y₁):=by
  rw[<-s.both dg k]
  exact(blm b.au).low B
 refine⟨?_,⟨a,q,v,o,p,H⟩,by simp,by simp⟩
 intro _
 have e:=a.c
 have f:=a.d
 rw[sC t tn j]
 exact⟨by omega,r,q,ord t x/2,ord t y/2,by omega,by omega,by omega,by omega⟩
lemma iWT (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁=0)
 (td:4*deg T<=n) (rd:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (wc: ∃ b:Q,deg (ν+b^8)<8) (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (gu:g+ν≠0->deg (g+ν)<=m) (m0:0<=m):
 aly true g h x y u z R T n d m:=by
 obtain⟨k,o,p,H,j,w,b,fg,fh,fx,fy,fu,fz⟩:=s.lift dg dh dx
 have eq:R/T=o^4:=by rw[<-rt,ah,fh,<-pow_mul]
 have oo (t:F):ord t R-ord t T=4*ord t o:=by
  rw[<-Xq t rn tn,eq,tI t b.hn];rfl
 have wd (t:F):ord t g%4=0/\ord t x%4=0/\ord t y%4=0/\ord t u%2=0:=by
  rw[ag,ax,ay,au,fg,fx,fy,tI t (pow_ne_zero _ b.gn),tI t (pow_ne_zero _ b.xn),
   tI t (pow_ne_zero _ b.yn),tI t b.gn,tI t b.xn,tI t b.yn,tI t s.un]
  refine⟨by omega,by omega,by omega,by omega⟩
 have c (t:F):
    ord t g=4*ord t k /\ ord t h=4*ord t o /\ ord t x=4*ord t p /\
    ord t y=4*ord t H /\ ord t u=4*ord t j /\ ord t z=4*ord t w:=by
  simp only[ag,ah,ax,ay,au,az,tI t s.gn,tI t s.hn,tI t s.xn,tI t s.yn,
    tI t s.un,tI t s.zn,fg,fh,fx,fy,fu,fz,tI t b.gn,tI t b.hn,
    tI t b.xn,tI t b.yn,tI t b.un,tI t b.zn,tI t (pow_ne_zero _ b.gn),
    tI t (pow_ne_zero _ b.hn),tI t (pow_ne_zero _ b.xn),tI t (pow_ne_zero _ b.yn),
    tI t (pow_ne_zero _ b.un),tI t (pow_ne_zero _ b.zn)]
  omega
 by_cases r:∂ o=0
 ·have D (l:Q) (t:F):aod .aaD (ord t g) (ord t h) (ord t x) (ord t y)
     (ord t u) (ord t z) (ord t R) (ord t T) (ord t R) (ord t l):=by
   obtain⟨a1,a2,a3,a4⟩:=wd t
   have e:=oo t
   have f:=aCB b.hn r t
   exact⟨fun _=>⟨by omega,by omega,by omega,by omega,a1,by omega,by omega⟩,a4,by simp,by simp⟩
  by_cases C:∂ k=0
  ·refine⟨.aaD,R,1,?_,⟨rfl,rn,one_ne_zero,le_rfl,?_,D 1,by simp⟩⟩
   ·refine⟨false,false,1,one_ne_zero,by simp[bhG,adh,jO],?_⟩
    intro t
    have e:=c t
    have f:=aCB b.gn C t
    simp only[unC,Bool.false_eq_true,if_false]
    omega
   simp only[slit72,Tag.limit,jO,map_one,RatFunc.intDegree_one]
   omega
  have eg:g=k^4:=by rw[ag,fg,<-pow_mul]
  have bd:=lvc gu m0 wc eg C
  refine⟨.aaD,R,(∂ k)^4,?_,⟨rfl,rn,pow_ne_zero _ C,le_rfl,bd,D _,by simp⟩⟩
  by_cases B:mix k o p j=0
  ·have nf:∂ (p*j)=0:=(aZJ (mul_ne_zero b.xn b.un)).mp ((b.hf r).symm.trans B)
   refine⟨false,true,1,one_ne_zero,by simp[bhG,adh,jO],?_⟩
   intro t
   have f:=aCB (mul_ne_zero b.xn b.un) nf t
   rw[sC t b.xn b.un] at f
   obtain⟨wi,wj⟩:=b.fjq (b.OX t) B C
   have wb:=ugV t b.gn C
   obtain⟨J,q2,M,N,O,P⟩:=c t
   simp only[unC,Bool.false_eq_true,if_false,if_true,tI t C,J,M,N,O,P]
   omega
  have mu:dl (p*j)≠0:=(b.hf r) ▸ B
  have wf:=buE _ (mul_ne_zero b.xn b.un) (mt (aZJ (mul_ne_zero b.xn b.un)).mpr mu)
  refine⟨true,true,_,mu,wf,?_⟩
  intro t
  obtain⟨J,q2,M,N,O,P⟩:=c t
  have wb:=ugV t b.gn C
  simp only[unC,if_true,tI t C,J,q2,M,N,O,P]
  refine⟨by omega,by omega,by omega,?_⟩
  rw[<-b.hf r]
  convert b.ceJ (b.OX t) B using 1<;>first | omega | rfl
 have vc:=lvj tn td rd wc eq r
 have vn:=mul_ne_zero (pow_ne_zero 4 r) (pow_ne_zero 2 tn)
 refine⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,jO],?_,by simp⟩⟩
 ·by_cases B:mix k o p j=0
  ·obtain⟨v,S,q⟩:=(b.vanish B).resolve_left (fun a=> r a.1)
   have du:∂ j≠0:=by
    intro d0
    have iz:∂ w=0:=by rw[<-b.link,ufR,d0,zero_add] at q;exact q
    have t:=congrArg rationalDerivative b.ratio
    rw[TA,TA,iz,d0,v,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t
    exact mul_ne_zero b.un r t.symm
   refine⟨false,false,_,div_ne_zero du b.un,buE _ b.un du,?_⟩
   intro t
   obtain⟨J,q2,M,N,O,P⟩:=c t
   obtain⟨U,V,W⟩:=b.fyC (b.OX t) du
   have A:=aCB b.gn v t
   have wg:=aCB b.xn S t
   have wh:=aCB b.yn q t
   simp only[unC,ujk,Bool.false_eq_true,if_false,J,M,N,O,P]
   refine⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:c4v (ord t p) (ord t H) (ord t j) (ord t w) (ord t (dl j)):=⟨U,V,W⟩
   convert l using 1<;> first | omega | rfl
  have wa:deg (mix k o p j)<=max 0 ((n+2097152-4*d+28)/16):=by
   have we:g+h=(k+o)^4:=by
    rw[ag,ah,fg,fh,<-pow_mul,<-pow_mul]
    exact(add_pow_char_pow _ _ 2 2).symm
   rw[we,El b.fn] at dd
   have i:=vc
   rw[EU (pow_ne_zero 4 r) (pow_ne_zero 2 tn),
    El r,El tn] at i
   refine aIF (fun e=>(buE _ (mul_ne_zero b.xn b.un)
     (mt (aZJ (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ B
   intro _
   rw[ufz r b.fn]
   omega
  refine⟨true,false,_,B,wa,?_⟩
  intro t
  obtain⟨J,q2,M,N,O,P⟩:=c t
  have e:=b.ceJ (b.OX t) B
  simp only[unC,ujk,if_true,J,q2,M,N,O,P]
  refine⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t
 obtain⟨a1,a2,a3,a4⟩:=wd t
 have e:=oo t
 have f:=ugV t b.hn r
 refine⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[sC t (pow_ne_zero _ r) (pow_ne_zero _ tn),tI t r,tI t tn]
 omega
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpTilt60
section UnitCpEven60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open aFr
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:aFr g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
lemma jmE (f:∂ h₁≠0)
 (U:g+ν≠0->deg (g+ν)<=m) (m0:0<=m)
 (td:4*deg T<=n) (w:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (low: ∃ b:Q,deg (ν+b^4)<4)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 aly true g h x y u z R T n d m:=by
 have o:deg (T*∂ h₁)<=(n/2+2*deg T)/4:=by
  have l:=hSZ R T ν h₁ n tn td w low (rt.symm.trans ah) f
  omega
 have v:=mul_ne_zero tn f
 have j (t:F):VG.even.DJ (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t (T*∂ h₁)):=by
  obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
  obtain⟨B,q,C,D,_,_⟩:=a
  have H:=(bxC b.ah).low f
  rw[sC t tn f]
  rw[rt,Xq t rn tn] at q H
  exact⟨by omega,by omega,by omega,by omega,(ord t R-ord t T)/2,by omega,by omega⟩
 by_cases k:mix g₁ h₁ x₁ u₁=0
 ·obtain⟨N,O,P⟩:=(s.vanish k).resolve_left (fun p=>f p.1)
  refine⟨.eb,_,1,uv2 (by simp),⟨rfl,v,one_ne_zero,o,by simp[Tag.limit,jO],?_,by simp⟩⟩
  intro t
  obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
  have W:=aCB s.gn N t
  have i:=aCB s.xn O t
  have q3:=aCB s.yn P t
  rw[b.ag.2] at W
  rw[b.ax.2] at i
  rw[b.ay.2] at q3
  refine⟨fun _=>j t,⟨a,?_⟩,by simp,by simp⟩
  obtain⟨B,q,C,D,_,_⟩:=a
  exact⟨by omega,by omega,by omega⟩
 have r:2*deg (g₁+h₁)=deg (g+h):=by
  rw[ag,ah,<-add_pow_char _ _ 2,El s.fn];rfl
 have M:2*deg (g₁+h₁)<=m+n/4-deg T:=by
  rw[r]
  have S:g+h=(g+ν)+(R+ν*T)/T:=by
   rw[rt,add_div,mul_div_cancel_right₀ _ tn,add_assoc,add_comm (R/T),<-add_assoc ν,
    CharTwo.add_self_eq_zero,zero_add]
  have A:g+h≠0:=by rw[ag,ah,<-add_pow_char _ _ 2];exact pow_ne_zero _ s.fn
  rw[S] at A ⊢
  refine aIF (fun b=>by have:=U b;omega) ?_ A
  intro b
  have c:R+ν*T≠0:=fun e=>b (by rw[e,zero_div])
  rw[ufz c tn]
  have:=w.resolve_left c
  omega
 have J:∂ h₁≠0->2*deg (∂ h₁)<=m+n/4-deg T:=by
  rw[EU tn f] at o
  omega
 have V:deg (mix g₁ h₁ x₁ u₁)<=(m+(n+2097152)/4-d)/2:=by
  have cc:=s.f2r _ _ M J r k
  omega
 refine⟨.ea,_,_,uv2 (by simp),⟨rfl,v,k,o,V,?_,by simp⟩⟩
 intro t
 obtain⟨a,b⟩:=s.bRZ ag ah ax ay au az t
 exact⟨fun _=>j t,⟨a,s.ceJ b k⟩,by simp,by simp⟩
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitCpEven60
section UnitCpCuts60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace KV
open ajb
local notation "∂" => rationalDerivative
local notation "deg" => jO
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open O5
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
lemma choose (r:aFr g h x y u z) (w:Bool)
 (e:h=R/T) (a:R≠0) (j:T≠0)
 (W:∂ ν≠0->deg (∂ ν)<=0)
 (M:g+ν≠0->deg (g+ν)<=m) (m0:0<=m)
 (N:4*deg T<=n) (P:R+ν*T=0\/4*deg (R+ν*T)<=n)
 (C: ∃ b:Q,deg (ν+b^4)<4) (D: ∃ b:Q,deg (ν+b^8)<8)
 (S:deg R=deg T+524288) (O:d=deg (g+h)+deg R):
 aly w g h x y u z R T n d m:=by
 have V:∂ g≠0->deg (∂ g)<=m:=by
  intro dg
  have eq:∂ g=∂ (g+ν)+∂ ν:=by
   rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at dg ⊢
  refine aIF ?_ (fun n=>(W n).trans m0) dg
  intro n
  refine le_trans (ujh _ n) ((sub_le_self _ (by decide:(0:ℤ)<=1)).trans (M ?_))
  intro z;apply n;rw[z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 by_cases J:∂ h=0
 case neg=>exact product r w e a j J W V S O N P
 by_cases dg:∂ g=0
 case neg=>exact ivb r w e a j J dg (V dg)
 by_cases U:∂ x=0
 case neg=>exact pure r dg J U w m0
 obtain⟨A,B,H,F,i,wa,s,k,l,p,q,o,v⟩:=r.lift dg J U
 cases w
 ·refine⟨.ns,1,1,uv2 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.FL,VG.cap,jO],
    by simp[Tag.limit,jO],?_,by simp⟩⟩
  intro t
  exact⟨by simp[Tag.zero],(s.bRZ k l p q o v t).1,by simp,by simp⟩
 by_cases f:∂ B=0
 case neg=>exact jmE s k l p q o v e a j f M m0 N P C S O
 by_cases b:∂ A=0
 case neg=>exact bRY s k l p q o v e a j f b M m0 C
 by_cases c:∂ H=0
 ·exact iWT s k l p q o v e a j f b c N P D S O M m0
 exact ag3 s k l p q o v e a j f b c N
def Tri (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
lemma triangle {a b c:Q} (d:a≠0) (e:b≠0) (f:c≠0) (g:a+b=c) (t:F):
 Tri (ord t a) (ord t b) (ord t c):=by
 obtain⟨p,q,r⟩:=u44 t d e f g
 exact⟨min_le_iff.mp r,min_le_iff.mp q,min_le_iff.mp p⟩
structure Loc (c:Tag) (K O L A G Y₀ R T V W:ℤ):Prop where
 atPlace:∃ x y u z:ℤ,
  2*x=K-2*A-4*R/\2*y=O+2*G-L-2*A-4*R/\u=O+2*G+T-A-2*R/\z=O+G+Y₀-A-R/\
  Tri x y 0/\Tri u z y/\aod c (G-Y₀) (R-T) x y u z R T V W
lemma ahE {k o l a b e p q v w:ℤ} {c:Tag}
 (h:Loc c k o l a b e p q v w) (d:c.zero=true):
 ∃ J W:ℤ,2*J=o-l+2*e-2*a/\2*W=k-2*a/\c.FL.DJ (b-e) J W p q v:=by
 obtain⟨x,y,u,z,r,s,_,_,_,_,t⟩:=h.atPlace
 exact⟨y-(b-e)+2*p,x+2*p,by omega,by omega,t.QZ d⟩
end KV
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open O5
def grade (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .pa =>6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w
 | .pb =>3*k+a-2*d+3*o+10*i-3*T+4*v
 | .qa =>4*k-3*l-a+13*i-2*R+4*H+2*w
 | .qb =>2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v
 | .lg =>k-l+5*i+yy+v
 | .ea =>2*k-l+a-z+6*i-R+2*H+v+2*w
 | .eb =>2*k-s+a+d-z+7*i+yy+2*v
 | .ag3 =>2*k-2*l+a-z+10*i-b+2*w
 | .ha =>21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w
 | .hb =>2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v
 | .four =>14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v
 | .aaD =>7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R
 | .np =>k+d+4*i+P+v
 | .nq =>7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w
 | .nr =>4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy)
 | .ns =>k-2*l+2*o-2*z+8*i+4*P
structure Cell (c:Tag) (o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ):Prop where
 data:asK o g a h y m k Q l R T θ g₁ f d s π₀ zd i e
 bs:0<=b/\b<=i
 g0:0<=g
 g1:0<=g₁
 node:e=1->y=(if 0<g then 1 else 0)/\f=(if 0<g₁ then 1 else 0)
 par:l%2=f
 s0:0<=s
 lI:b=1->a=0\/0 < m->m+1<=k+2*i
 h0:0<=H
 hc:H+i<=1
 hh:H<=e
 tp:0<=T+k+3*i
 ro: -π₀-1+e<=4*R
 one:b=1->a=1->k=-2->0<=R
 sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q
 sharper:0<g->m+i-e<=a+2*Q
 yr:0<=yy
 red:g=0\/yy=0
 ze:c.zero=true->g=g₁/\y=f/\l<=2*s-o/\(i=0->m=0->a=3->h=1->s=1->2<=k)/\(0<s->l=2*s-o)/\yy=zd
 nz:c.zero=false->d<=P/\0<=P+d/\(P+d)%2=0/\g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P
 raw:Loc c (k+4*H) o l a g yy R T v w
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma Cell.ke {c:Tag} (j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k%2=0:=by
 obtain⟨_,_,_,_,p,_⟩:=j.raw.atPlace
 omega
lemma Cell.tr {c:Tag} (j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k+4*H>=θ-l\/k+4*H>=2*a+4*R:=by
 obtain⟨_,_,_,_,p,q,_,_,⟨t,_⟩,_⟩:=j.raw.atPlace
 have f:=j.data.wronskian
 omega
lemma Cell.large {c:Tag} (j:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 l <=-o-2*min (yy+R) (g+T)/\(yy+R=g+T\/l=-o-2*min (yy+R) (g+T)):=by
 obtain⟨_,_,_,_,_,q,t,u,_,⟨r,s,w⟩,_⟩:=j.raw.atPlace
 omega
end
section
open O5
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
lemma lWv {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
 (∑ x∈set,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x) (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x) (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma lWu (c:Tag) (k l s a d o z i b yy P R H T v w j e f:ℤ)
 (r:0<=grade c k l s a d o z i b yy P R H T v w) (g:i<=j) (h:v<=e) (m:w<=f):
 0<=grade c k l s a d o z j b yy P R H T e f:=by
 cases c<;>simp only[grade] at *<;>omega
end
section
set_option maxHeartbeats 2800000
def m4M (t:VG) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .GW=>0<=28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28)
 | .eighth52=>0<=7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R
 | .root41=>0<=21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3)\/0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .bgU=>0<=2*k-2*l+a-z+10*p-b
 | .even=>0<=16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)\/0<=8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304)
 | .product=>0<=24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)\/0<=3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient=>0<=4*k-3*l-a+13*p-2*R+4*v\/0<=2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .a8j=>0<=k-l+5*p+y
def m6s (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0<=4*k+4*d+16*p+4*P+(B+4*R-4194304) \/
 0<=7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v \/
 0<=8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-6*b+2*P-2*R+(a+h-2*j+4*y) \/
 0<=k-2*l+2*j-2*z+8*p+4*P
lemma pay (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
 (f:0<=grade c k l s a d j z p b y P R v T
  (c.FL.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
 (zero:c.zero=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (n:R=T+524288) (g:2*D=e-2*o):
 (c.zero=true->m4M c.FL k l s a d j z p b y R v B u e o)/\(c.zero=false->m6s k l s a d j z p b y R v B h P):=by
 cases c<;>simp only[Tag.zero,Tag.FL,Tag.limit,grade,VG.cap,
   Bool.true_eq_false,Bool.false_eq_true,m4M,m6s,
   false_implies,true_implies,and_true,true_and] at *<;>omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCpCuts60
section UnitCpNative60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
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
local notation "deg" => jO
attribute [local irreducible] jF
private lemma nz (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
def ccO (t a c o j b e:ℤ):ℤ:=
 max (max (2*o+2*t-c-11) (4*o+4*c-4-4*j+8*b)) (max (4*o+4*t-8-4*a) (2*e-8388608))
lemma i1C {D:kA} {s:pX D} {p q:K[X]} {R T:E}
 (A:CQ s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W:E) (wn:W≠0)
 (J:ji q*Uy s q r=W^2*(ji (D.gj 2))^2)
 (gd:deg (ji A.G)=524288+(A.lU.den.natDegree:ℤ))
 (S:∂ W≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.lU.next
 let o:=j+2*(A.lU.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (Ec s)-wY)
 4*deg (∂ W)+4*a<=ccO t a c o j (deg (Hj A.lU.next)) (deg (ji q*Uy s q r)):=by
 intro a j o t c
 let m:=ji jF
 let b:=ji (D.gj 2)
 let f:=ji q
 let u:=Ec s
 let h:=ccO t a c o j (deg (Hj A.lU.next)) (deg (ji q*Uy s q r))
 have P:m≠0:=nz _ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega)
 have k:b≠0:=nz _ D.GV
 have N:f≠0:=nz _ qn
 have H:ji A.G≠0:=fun z=>N (by unfold f;rw[A.lU.wronskian,show aDT (C A.gamma) A.nu A.lU.num A.lU.den=A.G from rfl,z,zero_pow (by decide),mul_zero])
 have md:deg m=2097152:=by unfold m;rw[spatialDegree_algebraMap,UZ];rfl
 have n:deg b=a:=spatialDegree_algebraMap _
 have fd:deg f=1048576+o:=by
  change deg (ji q)=_
  rw[show ji q=A.lU.next*(ji A.G)^2 from A.lU.wronskian,EU A.lU.next_ne (pow_ne_zero _ H),El H]
  dsimp only[o,j]
  omega
 have wa:deg (ji q*Uy s q r)=2*deg W+2*a:=by
  rw[J,EU (pow_ne_zero _ wn) (pow_ne_zero _ k),El wn,El k,n];rfl
 have uq:deg u<=c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold u c
  omega
 let e:=m*(b*W)+f*u
 have sq:e^2=f*ji r:=by
  change f*((ji r+f*u^2)/m^2)=W^2*b^2 at J
  have w:f*(ji r+f*u^2)=W^2*b^2*m^2:=by
   rw[<-mul_div_assoc] at J
   exact(div_eq_iff (pow_ne_zero _ P)).mp J
  unfold e
  rw[add_pow_char _ _ 2]
  linear_combination -w+(f^2*u^2)*CharTwo.two_eq_zero (R:=E)
 have v:m*(b^2*W)=b*e+f*(b*u):=by
  unfold e
  linear_combination -(f*b*u)*CharTwo.two_eq_zero (R:=E)
 have g:=congrArg rationalDerivative v
 rw[TA,TA (b^2),uhJ,zero_mul,zero_add,ufR,TA f] at g
 have F:m*(b^2*∂ W)=∂ (b*e)+(∂ f*(b*u)+f*∂ (b*u))+∂ m*(b^2*W):=by
  rw[<-g]
  linear_combination -(∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have dn:=mul_ne_zero P (mul_ne_zero (pow_ne_zero 2 k) S)
 have x:deg (m*(b^2*∂ W))<=(h+4*a+8388608)/4:=by
  rw[F] at dn ⊢
  refine aIF (fun ne=>aIF ?_ (fun U=>aIF ?_ ?_ U) ne) ?_ dn
  ·intro d
   have B:b*e≠0:=by
    intro z
    exact d ((uh9 _).mpr ⟨0,by rw[z,zero_pow (by decide)]⟩)
   have V:=right_ne_zero_of_mul B
   have rn:ji r≠0:=right_ne_zero_of_mul (show f*ji r≠0 by rw[<-sq];exact pow_ne_zero _ V)
   have y:r≠0:=fun z=>rn (by rw[z,map_zero])
   have gr:=u2V s 1 0 r y r2
   change 2*(r.natDegree:ℤ)+c<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at gr
   have O:=congrArg jO sq
   rw[El V,EU N rn,fd,spatialDegree_algebraMap] at O
   have M:=ujh _ d
   rw[EU k V,n] at M
   have l:2*o+2*t-c-11<=h:=le_trans (le_max_left _ _) (le_max_left _ _)
   unfold t at l
   omega
  ·intro d
   have od:=A.nextOdd_ne
   have df:deg (∂ f)=2*deg (Hj A.lU.next)+2*deg (ji A.G):=by
    have i:f=A.lU.next*(ji A.G)^2:=A.lU.wronskian
    rw[i,TA,uhJ,mul_zero,add_zero]
    change deg ((Hj A.lU.next)^2*(ji A.G)^2)=_
    rw[EU (pow_ne_zero _ od) (pow_ne_zero _ H),El od,El H];rfl
   have B:=right_ne_zero_of_mul d
   rw[EU (left_ne_zero_of_mul d) B,df,EU k (right_ne_zero_of_mul B),n]
   have l:4*o+4*c-4-4*j+8*deg (Hj A.lU.next)<=h:=le_trans (le_max_right _ _) (le_max_left _ _)
   unfold o at l
   omega
  ·intro d
   have dc:∂ (b*u)=ji ((D.Pj 2).comp (Polynomial.X^2)):=us8 s 2
   rw[EU N (right_ne_zero_of_mul d),fd,dc,spatialDegree_algebraMap,ujX]
   have s2:=D.ulA 2
   change 2*(D.Pj 2).natDegree<=D.W_F-2*2*1048575 at s2
   have w:=D.hWF_lo
   change 5242875<=D.W_F+1 at w
   have l:4*o+4*t-8-4*a<=h:=le_trans (le_max_left _ _) (le_max_right _ _)
   unfold t at l
   omega
  ·intro d
   have dd:deg (∂ m)=0:=by unfold m;rw[ufU,ue4.1,spatialDegree_algebraMap,natDegree_C];rfl
   rw[EU (left_ne_zero_of_mul d) (right_ne_zero_of_mul d),dd,EU (pow_ne_zero _ k) wn,El k,n]
   have l:2*deg (ji q*Uy s q r)-8388608<=h:=le_trans (le_max_right _ _) (le_max_right _ _)
   omega
 rw[EU P (mul_ne_zero (pow_ne_zero 2 k) S),md,EU (pow_ne_zero _ k) S,El k,n] at x
 change 4*deg (∂ W)+4*a<=h
 omega
lemma iWM {D:kA} {s:pX D} {p q:K[X]} {R T:E}
 (A:CQ s p q R T) (m:q≠0) (r:K[X])
 (n:r^2=(D.gj 1*D.gj 0).derivative)
 (W b:E) (v:W≠0) (e:b≠0) (bd:deg b=2*deg R)
 (d:∂ b=0)
 (u:ji q*Uy s q r=W^2*(ji (D.gj 2))^2)
 (l:deg (ji A.G)=524288+(A.lU.den.natDegree:ℤ))
 (g:∂ (ext W/ext b)≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.lU.next
 let o:=j+2*(A.lU.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (Ec s)-wY)
 4*deg (∂ (ext W/ext b))+4*a+8*deg R<=ccO t a c o j (deg (Hj A.lU.next)) (deg (ji q*Uy s q r)):=by
 have k:∂ (ext W/ext b)=ext (∂ W/b):=by
  rw[<-map_div₀,uh8,uv7 W b e,d,mul_zero,add_zero]
  congr 1;field_simp
 rw[k] at g ⊢
 have f:∂ W≠0:=by
  intro z;apply g;rw[z,zero_div,map_zero]
 rw[uec jK _ (div_ne_zero f e),ufz f e,bd]
 have h:=i1C A m r n W v u l f
 dsimp only at h ⊢
 omega
lemma iOL {D:kA} {s:pX D} {p q:K[X]} {R T:E}
 (A:CQ s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W:E) (wn:W≠0)
 (O:ji q*Uy s q r=W^2*(ji (D.gj 2))^2)
 (gd:deg (ji A.G)=524288+(A.lU.den.natDegree:ℤ))
 (i:∂ W≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.lU.next
 let o:=j+2*(A.lU.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (Ec s)-wY)
 c<=0\/4*o+4*c-4-4*j+8*deg (Hj A.lU.next)<=max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (ji q*Uy s q r)-8388608) (4*deg (∂ W)+4*a)):=by
 intro a j o t c
 let m:=ji jF
 let b:=ji (D.gj 2)
 let f:=ji q
 let u:=Ec s
 let h:=max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (ji q*Uy s q r)-8388608) (4*deg (∂ W)+4*a))
 have V:m≠0:=nz _ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega)
 have g:b≠0:=nz _ D.GV
 have S:f≠0:=nz _ qn
 have B:ji A.G≠0:=fun z=>S (by unfold f;rw[A.lU.wronskian,show aDT (C A.gamma) A.nu A.lU.num A.lU.den=A.G from rfl,z,zero_pow (by decide),mul_zero])
 have md:deg m=2097152:=by unfold m;rw[spatialDegree_algebraMap,UZ];rfl
 have x:deg b=a:=spatialDegree_algebraMap _
 have fd:deg f=1048576+o:=by
  change deg (ji q)=_
  rw[show ji q=A.lU.next*(ji A.G)^2 from A.lU.wronskian,EU A.lU.next_ne (pow_ne_zero _ B),El B]
  dsimp only[o,j]
  omega
 have wb:deg (ji q*Uy s q r)=2*deg W+2*a:=by
  rw[O,EU (pow_ne_zero _ wn) (pow_ne_zero _ g),El wn,El g,x];rfl
 have uq:deg u<=c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold u c
  omega
 let e:=m*(b*W)+f*u
 have sq:e^2=f*ji r:=by
  change f*((ji r+f*u^2)/m^2)=W^2*b^2 at O
  have w:f*(ji r+f*u^2)=W^2*b^2*m^2:=by
   rw[<-mul_div_assoc] at O
   exact(div_eq_iff (pow_ne_zero _ V)).mp O
  unfold e
  rw[add_pow_char _ _ 2]
  linear_combination -w+(f^2*u^2)*CharTwo.two_eq_zero (R:=E)
 have J:m*(b^2*W)=b*e+f*(b*u):=by
  unfold e
  linear_combination -(f*b*u)*CharTwo.two_eq_zero (R:=E)
 have k:=congrArg rationalDerivative J
 rw[TA,TA (b^2),uhJ,zero_mul,zero_add,ufR,TA f] at k
 have wa:m*(b^2*∂ W)=∂ (b*e)+(∂ f*(b*u)+f*∂ (b*u))+∂ m*(b^2*W):=by
  rw[<-k]
  linear_combination -(∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have dn:=mul_ne_zero V (mul_ne_zero (pow_ne_zero 2 g) i)
 by_cases cs:c<=0
 ·exact Or.inl cs
 right
 have du:deg u=c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold c at cs;unfold u c;omega
 have un:u≠0:=by
  intro z
  rw[z,show jO (0:E)=0 by simp[jO]] at du
  omega
 have od:=A.nextOdd_ne
 have df:deg (∂ f)=2*deg (Hj A.lU.next)+2*deg (ji A.G):=by
  have l:f=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  rw[l,TA,uhJ,mul_zero,add_zero]
  change deg ((Hj A.lU.next)^2*(ji A.G)^2)=_
  rw[EU (pow_ne_zero _ od) (pow_ne_zero _ B),El od,El B];rfl
 have y:∂ f≠0:=by
  have l:f=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  rw[l,TA,uhJ,mul_zero,add_zero]
  exact mul_ne_zero (pow_ne_zero 2 od) (pow_ne_zero 2 B)
 have v:∂ f*(b*u)=∂ (b*e)+(f*∂ (b*u)+∂ m*(b^2*W))+m*(b^2*∂ W):=by
  rw[wa]
  linear_combination -(∂ (b*e)+f*∂ (b*u)+∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have M:deg (∂ f*(b*u))<=(h+4*a+8388608)/4:=by
  have ne:=mul_ne_zero y (mul_ne_zero g un)
  rw[v] at ne ⊢
  refine aIF (fun n=>aIF ?_ (fun w=>aIF ?_ ?_ w) n) ?_ ne
  ·intro d
   have en:b*e≠0:=by
    intro z
    exact d ((uh9 _).mpr ⟨0,by rw[z,zero_pow (by decide)]⟩)
   have F:=right_ne_zero_of_mul en
   have rn:ji r≠0:=right_ne_zero_of_mul (show f*ji r≠0 by rw[<-sq];exact pow_ne_zero _ F)
   have N:r≠0:=fun z=>rn (by rw[z,map_zero])
   have gr:=u2V s 1 0 r N r2
   change 2*(r.natDegree:ℤ)+c<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at gr
   have U:=congrArg jO sq
   rw[El F,EU S rn,fd,spatialDegree_algebraMap] at U
   have P:=ujh _ d
   rw[EU g F,x] at P
   have H:2*o+2*t-c-11<=h:=le_trans (le_max_left _ _) (le_max_left _ _)
   unfold t at H
   omega
  ·intro d
   have dc:∂ (b*u)=ji ((D.Pj 2).comp (Polynomial.X^2)):=us8 s 2
   rw[EU S (right_ne_zero_of_mul d),fd,dc,spatialDegree_algebraMap,ujX]
   have s2:=D.ulA 2
   change 2*(D.Pj 2).natDegree<=D.W_F-2*2*1048575 at s2
   have w:=D.hWF_lo
   change 5242875<=D.W_F+1 at w
   have H:4*o+4*t-8-4*a<=h:=le_trans (le_max_right _ _) (le_max_left _ _)
   unfold t at H
   omega
  ·intro d
   have dd:deg (∂ m)=0:=by unfold m;rw[ufU,ue4.1,spatialDegree_algebraMap,natDegree_C];rfl
   rw[EU (left_ne_zero_of_mul d) (right_ne_zero_of_mul d),dd,EU (pow_ne_zero _ g) wn,El g,x]
   have H:2*deg (ji q*Uy s q r)-8388608<=h:=le_trans (le_max_left _ _) (le_max_right _ _)
   omega
  ·intro _
   rw[EU V (mul_ne_zero (pow_ne_zero 2 g) i),md,EU (pow_ne_zero _ g) i,El g,x]
   have H:4*deg (∂ W)+4*a<=h:=le_trans (le_max_right _ _) (le_max_right _ _)
   omega
 rw[EU y (mul_ne_zero g un),df,EU g un,x,du] at M
 change 4*o+4*c-4-4*j+8*deg (Hj A.lU.next)<=h
 unfold o at *
 omega
lemma iHP {D:kA} {s:pX D} {p q:K[X]} {R T:E}
 (A:CQ s p q R T) (m:q≠0) (r:K[X])
 (n:r^2=(D.gj 1*D.gj 0).derivative)
 (W b:E) (v:W≠0) (e:b≠0) (bd:deg b=2*deg R)
 (d:∂ b=0)
 (u:ji q*Uy s q r=W^2*(ji (D.gj 2))^2)
 (l:deg (ji A.G)=524288+(A.lU.den.natDegree:ℤ))
 (g:∂ (ext W/ext b)≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.lU.next
 let o:=j+2*(A.lU.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (Ec s)-wY)
 c<=0\/4*o+4*c-4-4*j+8*deg (Hj A.lU.next)<=max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (ji q*Uy s q r)-8388608) (4*deg (∂ (ext W/ext b))+4*a+8*deg R)):=by
 have k:∂ (ext W/ext b)=ext (∂ W/b):=by
  rw[<-map_div₀,uh8,uv7 W b e,d,mul_zero,add_zero]
  congr 1;field_simp
 rw[k] at g ⊢
 have f:∂ W≠0:=by
  intro z;apply g;rw[z,zero_div,map_zero]
 rw[uec jK _ (div_ne_zero f e),ufz f e,bd]
 have h:=iOL A m r n W v u l f
 dsimp only at h ⊢
 omega
def cVu (t a c o j d e b:ℤ):Prop:=
 c<=0\/4*o+4*c-4-4*j+8*d<=max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*e-8388608) b)
def height {D:kA} {s:pX D}
 {p q:K[X]} {R T:E} (A:CQ s p q R T):ℤ:=
  (max A.lU.num.natDegree A.lU.den.natDegree:ℤ)-A.lU.den.natDegree
noncomputable def distance {D:kA} {s:pX D}
 {p q:K[X]} {R T:E} (A:CQ s p q R T):ℤ:=
  deg A.phi-(A.lU.den.natDegree:ℤ)+524288
def umA (c:Tag) (f:Bool) (d O e A a b R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=d-2*A-4*R/\2*y=O+2*a-e-2*A-4*R/\u=O+2*a+T-A-2*R/\z=O+a+b-A-R/\
  ujk c f (a-b) (R-T) x y u z V W
def ulN (c:Tag) (f active:Bool) (d O e A a b R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=d-2*A-4*R/\2*y=O+2*a-e-2*A-4*R/\u=O+2*a+T-A-2*R/\z=O+a+b-A-R/\
  unC c f active (a-b) (R-T) x y u z V U W
lemma cdV {active:Bool} {b O c A a e R T V U W:ℤ}
 (d:ulN .ha false active b O c A a e R T V U W):
 umA .ha false b O c A a e R T V W:=by
 obtain⟨x,y,u,z,h,j,g,k,f⟩:=d
 simp only[unC,Bool.false_eq_true,if_false] at f
 exact⟨x,y,u,z,h,j,g,k,f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩
def YGuard81 (a:Bool) (g x y u z v l D:ℤ):Prop:=
 let w:=v-g+z-y
 if a then
  -((y+u)%2)<=w/\(D<=w\/x-x%2-y<=w)/\(D+z-y<=w\/z-z%2-y<=w)/\
   z-y-g%2<=w/\(D-y<=w\/l+x-y<=w)
 else (y+u)%2=0/\l+x=D/\x-x%2-y<=D/\g%2=0
open ajb O5 in
lemma YV81 {g h x y u z v l:G} (q:aFr g h x y u z)
 (M:∂ h=0) (H:l≠0) (N:l=dl (x*u)) (J:∂ g≠0->v=∂ g)
 (du:dl u≠0) (t:L):
 YGuard81 (decide (∂ g≠0)) (ord t g) (ord t x) (ord t y) (ord t u)
  (ord t z) (ord t v) (ord t l) (ord t (dl u)):=by
 have p:Ge t (dl y) (ord t x-ord t x%2-ord t y):=by
  unfold dl
  rw[<-a88 q.base]
  exact cEF (bxC (q.OX t).ax) (q.OX t).ay
 have e:dl (y*u)=dl g*(h/(g+h)):=by
  have r:=q.mix₂
  rw[q.hf M,bHL q.xn q.un,bHL q.xn q.yn,add_assoc] at r
  have k:=add_left_cancel r
  rw[bHL q.yn q.un,k,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have s:dl (y*u)=(dl u+l*x)/y:=by
  rw[N,bHL q.yn q.un,bHL q.xn q.un]
  have xn:=q.xn
  have yn:=q.yn
  unfold dl
  rw[a88 q.base]
  have un:=q.un
  field_simp
  have D:x+y+1=0:=by rw[q.base,CharTwo.add_self_eq_zero]
  first | linear_combination ∂ u*D | linear_combination -∂ u*D | grind
 have d:At t (dl u) (ord t (dl u)):=⟨du,rfl⟩
 have m:=mul_ne_zero q.yn q.un
 by_cases c:∂ g=0
 ·have f:dl (y*u)=0:=by rw[e,(aZJ q.gn).mpr c,zero_mul]
  have C:=aCB m ((aZJ m).mp f) t
  rw[sC t q.yn q.un] at C
  have k:=f
  rw[bHL q.yn q.un] at k
  have j:dl y=dl u:=(eq_neg_of_add_eq_zero_left k).trans (CharTwo.neg_eq _)
  rw[j] at p
  rw[s,div_eq_zero_iff] at f
  have r:dl u=l*x:=(eq_neg_of_add_eq_zero_left (f.resolve_right q.yn)).trans (CharTwo.neg_eq _)
  have a:=congrArg (ord t) r
  rw[sC t H q.xn] at a
  rw[show decide (∂ g≠0)=false by simp[c]];simp only[YGuard81,Bool.false_eq_true,if_false]
  exact⟨C,a.symm,p.low du,aCB q.gn c t⟩
 have n:dl g≠0:=div_ne_zero c q.gn
 have o:dl (y*u)≠0:=by rw[e];exact mul_ne_zero n (div_ne_zero q.hn q.fn)
 have B:ord t (dl (y*u))=ord t v-ord t g+ord t z-ord t y:=by
  rw[J c,e,sC t n (div_ne_zero q.hn q.fn),Xq t q.hn q.fn]
  unfold dl
  rw[Xq t c q.gn,(q.f3m (q.OX t)).2.2]
  omega
 have A:dl (y*u)=(dl u*z+∂ z)/y:=by
  rw[bHL q.yn q.un,<-q.link]
  have un:=q.un
  have yn:=q.yn
  rw[<-q.link] at yn
  unfold dl
  rw[ufR]
  field_simp
  rw[add_mul]
  linear_combination ∂ u*CharTwo.add_self_eq_zero u
 have a:dl (y*u)=dl u+dl y:=by rw[bHL q.yn q.un,add_comm]
 have b:At t l (ord t l):=⟨H,rfl⟩
 rw[add_div] at s A
 rw[show decide (∂ g≠0)=true by simp[c]];simp only[YGuard81,if_true,<-B]
 refine⟨(blm ((q.OX t).ay.prod (q.OX t).au)).low o,ceH d.ge p a o,
  ceH ((d.prod (q.OX t).az).quot (q.OX t).ay).ge (cEF (bxC (q.OX t).az) (q.OX t).ay) A o,?_,
  ceH (d.quot (q.OX t).ay).ge ((b.prod (q.OX t).ax).quot (q.OX t).ay).ge s o⟩
 rw[B,J c]
 have w:=(bxC (q.OX t).ag).low c
 omega
def XGuard81 (a:Bool) (x u z o y p w:ℤ):Prop:=
 if a then
  -((u+o+y)%2)<=w/\(2*p-o-y<=w\/x-x%2-u<=w\/z-z%2-u<=w)/\(2*p-o-y<=w\/ -(u%2)<=w)
 else (u+o+y)%2=0/\(x-x%2-u<=2*p-o-y\/z-z%2-u<=2*p-o-y)/\-(u%2)<=2*p-o-y
open ajb O5 in
lemma XV81 {g h x y u z f a p:G} (q:aFr g h x y u z)
 (k:f≠0) (e:a≠0) (n:p≠0) (A:∂ (f*a)=p^2):
 ∃ (fl:Bool) (w:G),w≠0/\deg w<=0/\∀ t:L,
 XGuard81 fl (ord t x) (ord t u) (ord t z) (ord t f) (ord t a) (ord t p) (ord t w)/\
 (fl=false->dl u≠0/\ord t (dl u)=2*ord t p-ord t f-ord t a):=by
 have c:=mul_ne_zero k e
 have j:dl (f*a)≠0:=div_ne_zero (show ∂ (f*a)≠0 by rw[A];exact pow_ne_zero _ n) c
 have m (t:L):ord t (dl (f*a))=2*ord t p-ord t f-ord t a:=by
  unfold dl
  rw[A,Xq t (pow_ne_zero _ n) c,tI t n,sC t k e]
  omega
 have s (t:L):Ge t (dl u) (min (ord t x-ord t x%2-ord t u) (ord t z-ord t z%2-ord t u)):=by
  have J:∂ u=∂ x+∂ z:=by
   have b:u+(x+z)=1:=by rw[add_left_comm,q.link,q.base]
   rw[a88 b,ufR]
  have C:=bxC (show At t x (ord t x) from ⟨q.xn,rfl⟩)
  have D:=bxC (show At t z (ord t z) from ⟨q.zn,rfl⟩)
  have H:Ge t (∂ u) (min (ord t x-ord t x%2) (ord t z-ord t z%2)):=by
   rw[J];exact(C.aeE (min_le_left _ _)).add (D.aeE (min_le_right _ _))
  rw[min_sub_sub_right]
  exact cEF H (show At t u (ord t u) from ⟨q.un,rfl⟩)
 have d:=mul_ne_zero q.un c
 by_cases w:dl (u*(f*a))=0
 ·refine⟨false,1,one_ne_zero,by simp[jO],fun t=>?_⟩
  have l:=aCB d ((aZJ d).mp w) t
  rw[sC t q.un c,sC t k e] at l
  rw[bHL q.un c] at w
  have b:dl u=dl (f*a):=(eq_neg_of_add_eq_zero_left w).trans (CharTwo.neg_eq _)
  have o:=s t
  have r:=blm (show At t u (ord t u) from ⟨q.un,rfl⟩)
  rw[b] at o r
  refine⟨?_,fun _=>by rw[b];exact⟨j,m t⟩⟩
  simp only[XGuard81,if_false,Bool.false_eq_true,<-m t]
  exact⟨by omega,min_le_iff.mp (o.low j),r.low j⟩
 refine⟨true,_,w,buE _ d (mt (aZJ d).mpr w),fun t=>?_⟩
 have l:At t (u*(f*a)) (ord t u+ord t f+ord t a):=by
  exact⟨d,by rw[sC t q.un c,sC t k e,add_assoc]⟩
 have v:dl (u*(f*a))=dl (f*a)+dl u:=by rw[bHL q.un c,add_comm]
 have B:=Ge.aeE (At.ge (show At t (dl (f*a)) (ord t (dl (f*a))) from ⟨j,rfl⟩)) (m t).ge
 refine⟨?_,by simp⟩
 exact⟨(blm l).low w,(ceH B (s t) v w).imp_right min_le_iff.mp,
  ceH B (blm (show At t u (ord t u) from ⟨q.un,rfl⟩)) v w⟩
def Guard81 (g h:Bool) (e O f A a b R T V W c P d:ℤ):Prop:=
 let x:=(e-2*A-4*R)/2
 let y:=(O+2*a-f-2*A-4*R)/2
 let u:=O+2*a+T-A-2*R
 let z:=O+a+b-A-R
 XGuard81 g x u z O c P d/\(g=false->YGuard81 h (a-b) x y u z V W (2*P-O-c))
open ajb O5 in
lemma upgrade81 {k:Tag} {g h x y u z v l f a p:G} {n d:ℤ}
 (q:aFr g h x y u z) (r:eiv k g h x y u z v l n d)
 (D:f≠0) (s:a≠0) (O:k=.nq->p≠0) (C:∂ (f*a)=p^2)
 (N:l≠0) (c:k=.nq→∂ h=0/\l=dl (x*u)/\(∂ g≠0->v=∂ g)):
 ∃ (b act:Bool) (w:G),w≠0/\deg w<=bhG k b (n+2097152) d (deg y-deg x) (2*deg x) /\
  ∀ t:L,unC k b act (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w) /\
    (k=.nq->XGuard81 b (ord t x) (ord t u) (ord t z) (ord t f) (ord t a) (ord t p) (ord t w) /\
      (b=false->YGuard81 act (ord t g) (ord t x) (ord t y) (ord t u) (ord t z)
       (ord t v) (ord t l) (2*ord t p-ord t f-ord t a))):=by
 by_cases J:k=.nq
 ·subst k
  obtain⟨b,w,o,j,e⟩:=XV81 q D s (O rfl) C
  refine⟨b,decide (∂ g≠0),w,o,j,fun t=>⟨by simp[unC,ujk],fun _=>⟨(e t).1,?_⟩⟩⟩
  intro m
  obtain⟨B,d⟩:=(e t).2 m
  obtain⟨A,M,H⟩:=c rfl
  rw[<-d]
  exact YV81 q A N M H B t
 obtain⟨b,a,w,o,j,e⟩:=r
 exact⟨b,a,w,o,j,fun t=>⟨e t,fun h=>False.elim (J h)⟩⟩
structure Pass {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T) (r:K[X])
  (c:Tag) (v l:G):Prop where
 abl:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v<=c.FL.cap ((CQ.aea D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l<=c.limit (CQ.aea D s) (distance A) (height A)
 lc72:deg l<=slit72 c (c.limit (CQ.aea D s) (distance A) (height A))
  ((D.gj 2).natDegree+2*deg R-deg (PE p q r)/2) (height A+deg R-distance A)
 Sp:∀ x:L,Loc c (ord x (ext (PE p q r))) (ord x (ext A.lU.next))
  (-ord x (ext (Uy s q r))) (ord x (ext (ji (D.gj 2))))
  (ord x (ext (ji A.G))) (ord x (ext (ji A.lU.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0/\deg extra<=bhG c flag (CQ.aea D s) (distance A) ((deg (ji q*Uy s q r)-deg (PE p q r))/2) (deg (PE p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R) /\
  ∀ x:L,ulN c flag active (ord x (ext (PE p q r))) (ord x (ext A.lU.next))
  (-ord x (ext (Uy s q r))) (ord x (ext (ji (D.gj 2))))
  (ord x (ext (ji A.G))) (ord x (ext (ji A.lU.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra) /\
  (c=.nq->Guard81 flag active (ord x (ext (PE p q r))) (ord x (ext A.lU.next)) (-ord x (ext (Uy s q r)))
   (ord x (ext (ji (D.gj 2)))) (ord x (ext (ji A.G)))
   (ord x (ext (ji A.lU.den))) (ord x (ext R)) (ord x (ext T))
   (ord x v) (ord x l) (ord x (ext (ji A.Y))) (ord x (ext A.P)) (ord x extra))
 nr79:c=.nr->cVu ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (Ec s)-wY))
  (deg A.lU.next+2*(A.lU.den.natDegree:ℤ)) (deg A.lU.next)
  (deg (Hj A.lU.next)) (deg (ji q*Uy s q r))
  (4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (PE p q r)+2*deg (ji q*Uy s q r)-4*distance A)
 pb:c=.pb->2*deg v<=4*deg T+max
  (min (min (deg (PE p q r)-2) (deg (ji q*Uy s q r)-2)) (if (deg (PE p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R)%4=2 then deg (PE p q r)-2 else deg (PE p q r)-4)-2*(deg A.lU.next+2*(A.lU.den.natDegree:ℤ))-2*deg R)
  (2*height A) /\
  4*(deg v-deg R+1048576)<=max
   (ccO ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (Ec s)-wY))
     (deg A.lU.next+2*(A.lU.den.natDegree:ℤ)) (deg A.lU.next)
     (deg (Hj A.lU.next)) (deg (ji q*Uy s q r))-4*(deg A.lU.next+2*(A.lU.den.natDegree:ℤ)))
   (4*deg R+4*height A)
lemma native
  {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (y:R≠0) (O:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (tr:deg R=deg T+524288)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):∃ c v l,Pass A r c v l:=by
 let a:=ji (D.gj 2)
 let f:=A.lU.next
 let d:=ji A.lU.den
 let e:=ji A.G
 let c:=ji (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have H:a≠0:=nz _ D.GV
 have M:f≠0:=A.lU.next_ne
 have S:d≠0:=nz _ A.lU.abU
 have qe:ji q=f*e^2:=A.lU.wronskian
 have V:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.bQE r p0 p2 q2 r2 norm
 have gn:g≠0:=div_ne_zero V S
 have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero M pn) S) H
 have wr:=utn s p q r p2 q2 r2 R T norm
 have he:ji (C (jF.coeff 1))=c^4:=by
  unfold c
  rw[<-A.gamma_eq,map_pow,map_pow]
 have ue:Uy s q r=f*A.phi^2:=A.bsm r p2 q2 r2 norm
 rw[qe,ue,he] at wr
 have we:PE p q r=w^2*a^2:=by
  have wN:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[wN,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -wr-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have N:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have h (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain⟨td,rd⟩:=A.u2l O norm
 have tl:4*deg (ext T)<=CQ.aea D s-2097152:=by
  rwa [uec jK _ O]
 have rl:ext R+ext (ji A.nu)*ext T=0 \/
   4*deg (ext R+ext (ji A.nu)*ext T)<=CQ.aea D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases zero:R+ji A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 have eq:ext w=(ext (c*R))^2+ext g*ext J:=by unfold w;simp only[map_add,map_pow,map_mul]
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gu:ext g+ext (ji A.nu)≠0 ->
   deg (ext g+ext (ji A.nu))<=
    height A:=by
  unfold height
  rw[<-map_add]
  have wJ:g+ji A.nu=ji (C A.gamma*A.lU.num)/ji A.lU.den:=by
   unfold g e d
   simp only[CQ.G,aDT,map_add,map_mul]
   field_simp[show ji A.lU.den≠0 from S]
   linear_combination (ji A.nu*ji A.lU.den)*CharTwo.two_eq_zero (R:=E)
  rw[wJ]
  intro n
  have vn:=(_root_.map_ne_zero ext).mp n
  have nl:ji (C A.gamma*A.lU.num)≠0:=
   fun z=> vn (by rw[z,zero_div])
  rw[uec jK _ vn,ufz nl S,
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.lU.num)<=(C A.gamma).natDegree+A.lU.num.natDegree:=natDegree_mul_le
  rw[natDegree_C,zero_add] at m
  omega
 have wM (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,sC x (h _ cn) (h _ y)]
  unfold c
  rw[uiZ,zero_add]
 let U:=ji q*T/a
 let t:=f*e*d*R/a
 let b:=(c*R)^2
 have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn y)
 have uu:U≠0:=div_ne_zero (mul_ne_zero (nz _ qn) O) H
 have zz:t≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero M V) S) y) H
 have ph:A.phi=d*R+e*T:=rfl
 have split:U+t=g*J:=by
  unfold g J U t
  rw[qe,ph]
  field_simp
  ring
 have wt:g*t=U*(R/T):=by
  unfold g U t
  rw[qe]
  field_simp
 have gf:g+R/T=A.phi/(d*T):=by
  unfold g
  rw[ph]
  field_simp
  ring
 have dg:distance A=deg (ext g+ext (R/T))+deg (ext R):=by
  rw[<-map_add,gf,uec jK _ (div_ne_zero pn (mul_ne_zero S O)),
    ufz pn (mul_ne_zero S O),EU S O,
    uec jK _ y]
  unfold d
  rw[spatialDegree_algebraMap]
  unfold distance
  omega
 have F:=h _ bb
 have qu:aFr (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext t/ext b):=by
  refine⟨h _ gn,h _ (div_ne_zero y O),div_ne_zero (h _ N) F,
     div_ne_zero (h _ (mul_ne_zero gn jn)) F,div_ne_zero (h _ uu) F,
     div_ne_zero (h _ zz) F,?_,?_,?_⟩
  ·have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[<-add_div,<-map_add,wb,div_self F]
  ·rw[<-add_div,<-map_add,split]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext t),<-map_mul,wt,map_mul]
 have t' :deg (ext R)=deg (ext T)+524288:=by
  rw[uec jK _ y,uec jK _ O,tr]
 obtain⟨k,v,l,wE,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (h _ y) (h _ O)
  (ext_deriv (eCg A)) gu (by unfold height;omega) tl rl (dgO A) (flE A) t' dg
 have wL:k=.nq->ext A.P≠0:=by
  intro hk
  apply h
  intro e
  have he:=j.abl
  simp[hk,e,Tag.zero] at he
 have wG:ext (ji A.Y)≠0:=h _ (nz _ (uic A.lU.coprime).ne_zero)
 have wI:∂ (ext f*ext (ji A.Y))=(ext A.P)^2:=by
  rw[<-map_mul]
  change (Hj (ext (f*ji A.Y)))^2=_
  rw[uts]
  rfl
 obtain⟨wg,u,wc,wH,wd,wv⟩:=upgrade81 qu wE (h _ M) wG wL wI j.ln j.pb.1.1
 have vc:=j.vc
 have ed:deg e=524288+(A.lU.den.natDegree:ℤ):=by
  unfold e ji
  rw[spatialDegree_algebraMap,A.cuo bn qn q2 width]
  omega
 have gd:deg g=524288:=by
  unfold g
  rw[ufz V S]
  have wR:deg d=A.lU.den.natDegree:=by unfold d ji;rw[spatialDegree_algebraMap]
  omega
 have W:=j.lc
 have xd:deg (ext w/ext b)=deg (PE p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R:=by
  have cd:deg c=0:=by unfold c ji;rw[spatialDegree_algebraMap,natDegree_C];rfl
  have bd:deg b=2*deg R:=by
   unfold b
   rw[El (mul_ne_zero cn y),EU cn y,cd,zero_add]
   rfl
  have ad:deg a=(D.gj 2).natDegree:=by unfold a ji;rw[spatialDegree_algebraMap]
  rw[ufz (h _ N) F,uec jK _ N,uec jK _ bb,bd,
    we,EU (pow_ne_zero _ N) (pow_ne_zero _ H),El N,El H,ad]
  omega
 have qd:height A-deg (ext g)+deg (ext (R/T))-deg (ext g+ext (R/T))=height A+deg R-distance A:=by
  rw[uec jK _ gn,gd,uec jK _ (div_ne_zero y O),ufz y O]
  rw[uec jK _ y] at dg
  clear*-dg tr;omega
 rw[xd,qd,show -(deg (PE p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R)=
   ((D.gj 2).natDegree:ℤ)+2*deg R-deg (PE p q r)/2 by omega] at W
 have lc:deg l<=k.limit (CQ.aea D s) (distance A) (height A):=by
  rw[sub_add_cancel] at W
  exact W.trans (mFY _ _ _ _)
 rw[uec jK _ y,uec jK _ O] at vc
 rw[sub_add_cancel] at W wd
 have wh:deg (ext (g*J)/ext b)-deg (ext w/ext b)=((deg (ji q*Uy s q r)-deg (PE p q r))/2):=by
  have gJ:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  have wK:=mul_ne_zero gn jn
  rw[ufz (h _ wK) F,ufz (h _ N) F,uec jK _ wK,uec jK _ N,
    gJ,ufz (mul_ne_zero (mul_ne_zero M pn) V) H,EU (mul_ne_zero M pn) V,EU M pn,
    qe,ue,EU (mul_ne_zero M (pow_ne_zero _ V)) (mul_ne_zero M (pow_ne_zero _ pn)),
    EU M (pow_ne_zero _ V),EU M (pow_ne_zero _ pn),El V,El pn,
    we,EU (pow_ne_zero _ N) (pow_ne_zero _ H),El N,El H]
  omega
 have o:2*deg (ext w/ext b)=deg (PE p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R:=by
  have kw:deg (PE p q r)=2*deg w+2*deg a:=by
   rw[we,EU (pow_ne_zero _ N) (pow_ne_zero _ H),El N,El H];rfl
  clear*-kw xd
  omega
 rw[wh,o] at wd
 have wf (x:L):Loc k (ord x (ext (PE p q r))) (ord x (ext A.lU.next))
  (-ord x (ext (Uy s q r))) (ord x (ext (ji (D.gj 2))))
  (ord x (ext (ji A.G))) (ord x (ext (ji A.lU.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) /\
  ulN k wg u (ord x (ext (PE p q r))) (ord x (ext A.lU.next))
  (-ord x (ext (Uy s q r))) (ord x (ext (ji (D.gj 2))))
  (ord x (ext (ji A.G))) (ord x (ext (ji A.lU.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x wc) /\
  (k=.nq->Guard81 wg u (ord x (ext (PE p q r))) (ord x (ext A.lU.next)) (-ord x (ext (Uy s q r)))
   (ord x (ext (ji (D.gj 2)))) (ord x (ext (ji A.G)))
   (ord x (ext (ji A.lU.den))) (ord x (ext R)) (ord x (ext T))
   (ord x v) (ord x l) (ord x (ext (ji A.Y))) (ord x (ext A.P)) (ord x wc)):=by
  have uo:=congrArg (fun a=> ord x (ext a)) ue
  have wo:=congrArg (fun a=> ord x (ext a)) we
  simp only[map_mul,map_pow] at uo wo
  rw[sC x (h _ M) (pow_ne_zero _ (h _ pn)),tI x (h _ pn)] at uo
  rw[sC x (pow_ne_zero _ (h _ N)) (pow_ne_zero _ (h _ H)),tI x (h _ N),
   tI x (h _ H)] at wo
  have ge:ord x (ext g)=ord x (ext e)-ord x (ext d):=by
   unfold g
   rw[map_div₀,Xq x (h _ V) (h _ S)]
  have je:ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a):=by
   unfold J
   simp only[map_mul,map_div₀]
   rw[Xq x (mul_ne_zero (mul_ne_zero (h _ M) (h _ pn)) (h _ S)) (h _ H),
    sC x (mul_ne_zero (h _ M) (h _ pn)) (h _ S),sC x (h _ M) (h _ pn)]
  have bo:ord x (ext b)=2*ord x (ext R):=by
   unfold b
   rw[map_pow,tI x (h _ (mul_ne_zero cn y)),wM];rfl
  have Uo:ord x (ext U)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a):=by
   unfold U
   rw[qe,map_div₀,map_mul,map_mul,map_pow,Xq x
     (mul_ne_zero (mul_ne_zero (h _ M) (pow_ne_zero _ (h _ V))) (h _ O)) (h _ H),
     sC x (mul_ne_zero (h _ M) (pow_ne_zero _ (h _ V))) (h _ O),
     sC x (h _ M) (pow_ne_zero _ (h _ V)),tI x (h _ V)]
   rfl
  have Zo:ord x (ext t)=ord x (ext f)+ord x (ext e)+ord x (ext d)+ord x (ext R)-ord x (ext a):=by
   unfold t
   simp only[map_div₀,map_mul]
   rw[Xq x (mul_ne_zero (mul_ne_zero (mul_ne_zero (h _ M) (h _ V)) (h _ S)) (h _ y)) (h _ H),
     sC x (mul_ne_zero (mul_ne_zero (h _ M) (h _ V)) (h _ S)) (h _ y),
     sC x (mul_ne_zero (h _ M) (h _ V)) (h _ S),sC x (h _ M) (h _ V)]
  have wO:=triangle qu.xn qu.yn one_ne_zero qu.base x
  rw[ord_one] at wO
  have wP:=triangle qu.un qu.zn qu.yn qu.link x
  have i:=(wv x).1
  have ww:=j.DJ x
  rw[ge,map_div₀,Xq x (h _ y) (h _ O)] at ww i
  let xx:=ord x (ext w/ext b)
  let yy:=ord x (ext (g*J)/ext b)
  let wi:=ord x (ext U/ext b)
  let wj:=ord x (ext t/ext b)
  suffices wF:2*xx=ord x (ext (PE p q r))-2*ord x (ext a)-4*ord x (ext R) /\
    2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (Uy s q r)))-2*ord x (ext a)-4*ord x (ext R) /\
    wi=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R) /\
    wj=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R) by
   obtain⟨wk,wl,wm,wp⟩:=wF
   refine⟨⟨⟨xx,yy,wi,wj,wk,wl,wm,wp,wO,wP,ww⟩⟩,⟨xx,yy,wi,wj,wk,wl,wm,wp,i⟩,?_⟩
   have wr:=(wv x).2
   rw[ge] at wr
   dsimp only[Guard81]
   change _->XGuard81 wg ((ord x (ext (PE p q r))-2*ord x (ext a)-4*ord x (ext R))/2)
    (ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R))
    (ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R)) _ _ _ _ /\
     (_->YGuard81 u _ ((ord x (ext (PE p q r))-2*ord x (ext a)-4*ord x (ext R))/2)
      ((ord x (ext f)+2*ord x (ext e)-(-ord x (ext (Uy s q r)))-2*ord x (ext a)-4*ord x (ext R))/2)
      (ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R))
      (ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R)) _ _ _)
   rw[<-wk,<-wl,<-wm,<-wp,show 2*xx/2=xx by clear*-xx;omega,show 2*yy/2=yy by clear*-yy;omega]
   exact wr
  dsimp only[xx,yy,wi,wj]
  refine⟨?_,?_,?_,?_⟩
  ·rw[Xq x (h _ N) F,bo]
   omega
  ·rw[Xq x (h _ (mul_ne_zero gn jn)) F,bo,map_mul,sC x (h _ gn) (h _ jn),ge,je]
   omega
  ·rw[Xq x (h _ uu) F,bo,Uo]
  rw[Xq x (h _ zz) F,bo,Zo]
  ring
 have wD:k=.nr->cVu ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (Ec s)-wY))
  (deg A.lU.next+2*(A.lU.den.natDegree:ℤ)) (deg A.lU.next)
  (deg (Hj A.lU.next)) (deg (ji q*Uy s q r))
  (4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (PE p q r)+2*deg (ji q*Uy s q r)-4*distance A):=by
  intro hk
  obtain⟨S,wQ⟩:=j.pb.2 hk
  have bd:deg b=2*deg R:=by
   have cd:deg c=0:=by unfold c ji;rw[spatialDegree_algebraMap,natDegree_C];rfl
   unfold b;rw[El (mul_ne_zero cn y),EU cn y,cd,zero_add];rfl
  have wu:ji q*Uy s q r=(g*J)^2*a^2:=by
   have wC:g*J=f*A.phi*e/a:=by unfold g J;field_simp
   rw[qe,ue,wC]
   field_simp
   <;> ring
  have ws:=iHP A qn r r2 (g*J) b (mul_ne_zero gn jn) bb bd
   (uhJ (c*R)) wu ed S
  have ad:deg a=(D.gj 2).natDegree:=by unfold a ji;rw[spatialDegree_algebraMap]
  have yy:2*deg (ext (g*J)/ext b)=deg (ji q*Uy s q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R:=by
   have gj:=mul_ne_zero gn jn
   rw[ufz (h _ gj) F,uec jK _ gj,uec jK _ bb,bd,wu,
     EU (pow_ne_zero _ gj) (pow_ne_zero _ H),El gj,El H,ad]
   ring
  have wB:4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (PE p q r)+2*deg (ji q*Uy s q r)-4*distance A=
      4*deg (∂ (ext (g*J)/ext b))+4*((D.gj 2).natDegree:ℤ)+8*deg R:=by
   clear*-wQ o yy qd
   omega
  rw[wB]
  exact ws
 refine⟨k,v,l,⟨by rw[j.abl];simp,j.vn,j.ln,vc,lc,W,fun x=>(wf x).1,
   ⟨wg,u,wc,wH,wd,fun x=>(wf x).2⟩,wD,?_⟩⟩
 intro hk
 have B:2*(deg (ext (g*J)/ext b)-deg (ext w/ext b))<=deg (ji q*Uy s q r)-deg (PE p q r):=by
  rw[wh];omega
 rw[ufz (h _ N) F,uec jK _ N] at o B
 let hd:=ccO ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (Ec s)-wY))
   (deg A.lU.next+2*(A.lU.den.natDegree:ℤ)) (deg A.lU.next)
   (deg (Hj A.lU.next)) (deg (ji q*Uy s q r))
 have wx:deg a=(D.gj 2).natDegree:=by unfold a ji;rw[spatialDegree_algebraMap]
 have wq:deg b=2*deg R:=by
  have cd:deg c=0:=by unfold c ji;rw[spatialDegree_algebraMap,natDegree_C];rfl
  unfold b;rw[El (mul_ne_zero cn y),EU cn y,cd,zero_add];rfl
 have wy:deg (ext b)=2*deg R:=(uec jK _ bb).trans wq
 have wz:∂ (ext w/ext b)≠0->deg (∂ (ext w/ext b))<=(hd-4*deg a-8*deg R)/4:=by
  rw[a88 qu.base]
  intro S
  have wA:ji q*Uy s q r=(g*J)^2*a^2:=by
   have wC:g*J=f*A.phi*e/a:=by unfold g J;field_simp
   rw[qe,ue,wC]
   field_simp
   <;> ring
  have ws:=iWM A qn r r2 (g*J) b (mul_ne_zero gn jn) bb wq
    (uhJ (c*R)) wA ed S
  change 4*deg (∂ (ext (g*J)/ext b))+4*((D.gj 2).natDegree:ℤ)+8*deg R<=hd at ws
  clear*-ws wx;omega
 have wa:=j.pb.1.2 hk _ wz
 rw[uec jK _ O,ufz (h _ N) F,
    ufz (h _ uu) F,uec jK _ N,uec jK _ uu,
    uec jK _ gn,uec jK _ (div_ne_zero y O),
    ufz y O] at wa
 have ud:deg U=deg A.lU.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[ufz (mul_ne_zero (nz _ qn) O) H,EU (nz _ qn) O,congrArg jO qe,
   EU M (pow_ne_zero _ V),El V]
  rfl
 rw[we,EU (pow_ne_zero _ N) (pow_ne_zero _ H),El N,El H]
 rw[we,EU (pow_ne_zero _ N) (pow_ne_zero _ H),El N,El H] at o B
 constructor
 ·clear*-wa ed gd ud tr B o
  split <;> omega
 change 4*(deg v-deg R+1048576)<=max (hd-4*(deg A.lU.next+2*(A.lU.den.natDegree:ℤ))) (4*deg R+4*height A)
 clear*-wa ed gd ud tr wy
 omega
