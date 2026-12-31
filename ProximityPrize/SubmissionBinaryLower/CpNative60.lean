import ProximityPrize.SubmissionBinaryLower.FlatNative70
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
def At (x:F) (f:Q) (i:ℤ):Prop:=f≠0∧ord x f= i
def Ge (x:F) (f:Q) (i:ℤ):Prop:=f=0∨i≤ ord x f
theorem At.ge (v:At x f i):Ge x f i:=Or.inr v.2.ge
theorem Ge.low (v:Ge x f i) (a:f≠0):i≤ ord x f:=v.resolve_left a
theorem Ge.weak (v:Ge x f i) (ij:j≤ i):Ge x f j:=v.imp_right (le_trans ij)
theorem At.lo (v:At x f i) (ij:j≤ i):Ge x f j:=v.ge.weak ij
theorem At.up (v:At x f i) (a:Ge x f j):j≤ i:=by rw[←v.2];exact a.low v.1
theorem At.prod (v:At x f i) (w:At x g j):At x (f*g) (i+j):=
 ⟨mul_ne_zero v.1 w.1,by rw[ord_mul _ v.1 w.1,v.2,w.2]⟩
theorem At.quot (v:At x f i) (w:At x g j):At x (f/g) (i-j):=
 ⟨div_ne_zero v.1 w.1,by rw[ord_div _ v.1 w.1,v.2,w.2]⟩
theorem At.power (v:At x f i) (n:ℕ):At x (f^n) (n*i):=
 ⟨pow_ne_zero _ v.1,by rw[ord_pow _ v.1,v.2]⟩
theorem At.root (n:ℕ) (v:At x (f^n) i) (hn:0<n):n*ord x f= i∧f≠0:=by
 have ne:f≠0:=by intro h;exact v.1 (by rw[h,zero_pow (by omega)])
 exact ⟨(ord_pow x ne n).symm.trans v.2,ne⟩
theorem Ge.prod (v:Ge x f i) (w:Ge x g j):Ge x (f*g) (i+j):=by
 by_cases a:f*g=0
 ·exact Or.inl a
 have u:=left_ne_zero_of_mul a
 have t:=right_ne_zero_of_mul a
 right
 rw[ord_mul _ u t]
 exact add_le_add (v.low u) (w.low t)
theorem Ge.add (v:Ge x f i) (w:Ge x g i):Ge x (f+g) i:=by
 by_cases a:f+g=0
 ·exact Or.inl a
 exact Or.inr (by simpa using uhn x a v w)
theorem At.plus (v:At x f i) (w:Ge x g j) (lt:i< j):At x (f+g) i:=by
 by_cases z:g=0
 ·rwa [z,add_zero]
 have a:=uiJ x v.1 z ((v.2.trans_lt lt).trans_le (w.low z))
 exact ⟨a.1,a.2.trans v.2⟩
theorem Ge.raise (n:ℕ) (v:Ge x (f^n) i)
 (cond:∀ b:ℤ,i≤n*b→j≤b):Ge x f j:=by
 by_cases a:f=0
 ·exact Or.inl a
 exact Or.inr (cond _ (by rw[←ord_pow _ a];exact v.low (pow_ne_zero _ a)))
theorem Ge.diff (v:Ge x f i) (m:j≤ i-1∨j≤0∧0 ≤ i):Ge x (∂ f) j:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (uhJ (0:Q)))
 have d:=ugV x n a
 have t:=v.low n
 right
 omega
theorem At.even (v:At x f i) (d:Ge x (∂ f) i):i%2=0:=by
 by_contra bad
 have p:=uq2 x v.1 (by have:=v.2;omega)
 have l:=d.low p.1
 rw[p.2,v.2] at l
 omega
theorem Ge.cancel (v:Ge x (f+g) i) (w:Ge x g i):Ge x f i:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using v.add w
theorem Ge.left (v:Ge x (f*g) i) (w:At x g j):Ge x f (i-j):=by
 by_cases n:f=0
 ·exact Or.inl n
 have h:=v.low (mul_ne_zero n w.1)
 rw[ord_mul _ n w.1,w.2] at h
 exact Or.inr (by omega)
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
theorem dd (v:Q):∂ (∂ v)=0:=uhJ (rationalOdd v)
theorem dlprod {v w:Q} (a:v≠0) (b:w≠0):dl (v*w)=dl v+dl w:=by
 unfold dl
 rw[ugO]
 field_simp
theorem dld {v:Q} (a:v≠0):∂ (dl v)=dl v^2:=by
 unfold dl
 rw[uv7 _ _ a,dd,zero_mul,zero_add,div_pow,pow_two,pow_two]
theorem dlzero {v:Q} (a:v≠0):dl v=0↔∂ v=0:=by
 unfold dl;rw[div_eq_zero_iff];exact or_iff_left a
theorem d1:∂ (1:Q)=0:=(uh9 _).mpr ⟨1,by simp⟩
theorem dlextra {v w:Q} (h:v+w=1):∂ v=∂ w:=by
 have t:=congrArg rationalDerivative h
 rw[ufR,d1] at t
 exact (eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)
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
theorem line:y*g=u*(g+h):=by rw[←r.link,add_mul,r.ratio,mul_add]
theorem fn:g+h≠0:=by
 have hh:=mul_ne_zero r.yn r.gn
 rw[r.line] at hh
 exact right_ne_zero_of_mul hh
theorem hm:z*(g+h)=h*y:=by
 rw[mul_add,r.ratio,←r.link]
 ring
theorem xy:dl (x*y)=dl x/y:=by
 rw[dlprod r.xn r.yn]
 have a:=r.xn
 have b:=r.yn
 unfold dl
 rw[dlextra r.base]
 field_simp
 linear_combination ∂ y*r.base
theorem yx:dl (x*y)=dl y/x:=by
 rw[r.xy]
 unfold dl
 rw[dlextra r.base,div_right_comm]
theorem lu:dl u+dl (g+h)=dl y+dl g:=by
 rw[←dlprod r.un r.fn,←dlprod r.yn r.gn,r.line]
omit r in
noncomputable def mix (g h x u:Q):Q:=dl (x*u)+∂ h/(g+h)
theorem mix₂:mix g h x u=dl (x*y)+dl g*(h/(g+h)):=by
 rw[mix,dlprod r.xn r.un,dlprod r.xn r.yn,add_assoc,add_assoc]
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
theorem mix₃:mix g h x u=dl (x*u*h)+dl h*(g/(g+h)):=by
 rw[mix,dlprod (mul_ne_zero r.xn r.un) r.hn,add_assoc]
 congr 1
 have hn:=r.hn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ h*g
theorem mix₄:mix g h x u=dl (x*y*g)+∂ g/(g+h):=by
 rw[r.mix₂,dlprod (mul_ne_zero r.xn r.yn) r.gn,add_assoc]
 congr 1
 have gn:=r.gn
 have fn:=r.fn
 unfold dl
 field_simp
 linear_combination -CharTwo.two_eq_zero (R:=Q)*∂ g*g
theorem vanish (f:mix g h x u=0):
 (∂ h=0∧∂ (x*u)=0)∨(∂ g=0∧∂ x=0∧∂ y=0):=by
 have s:dl (x*u)=∂ h/(g+h):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 by_cases b:∂ h=0
 ·left
  rw[b,zero_div] at s
  exact ⟨b,(dlzero (mul_ne_zero r.xn r.un)).mp s⟩
 have dg:∂ g=0:=by
  have a:=congrArg rationalDerivative s
  rw[dld (mul_ne_zero r.xn r.un),s,div_pow,uv7 _ _ r.fn,dd,zero_mul,
   zero_add,ufR] at a
  have c:= (div_left_inj' (pow_ne_zero 2 r.fn)).mp a
  rw[pow_two] at c
  exact add_right_cancel (show ∂ g+∂ h=0+∂ h by rw[zero_add];exact (mul_left_cancel₀ b c).symm)
 right
 rw[r.mix₂,r.xy,(dlzero r.gn).mpr dg,zero_mul,add_zero] at f
 have dx:∂ x=0:=(dlzero r.xn).mp ((div_eq_zero_iff.mp f).resolve_right r.yn)
 exact ⟨dg,dx,(dlextra r.base).symm.trans dx⟩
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
theorem lowD (h:At q a i):Ge q (∂ a) (i-i%2):=by
 by_cases v:∂ a=0
 ·exact Or.inl v
 right
 rw[←h.2]
 exact ugV _ h.1 v
theorem gdiv (v:Ge q a i) (w:At q b j):Ge q (a/b) (i-j):=by
 by_cases u:a=0
 ·left;rw[u,zero_div]
 right;rw[ord_div _ u w.1,w.2];exact sub_le_sub (v.low u) le_rfl
theorem lowL (v:At q a i):Ge q (dl a) (-(i%2)):=
 (gdiv (lowD v) v).weak (by omega)
theorem lowSum (v:Ge q a i) (w:Ge q b j) (h:c=a+b) (cn:c≠0):
 i≤ord q c∨j≤ord q c:=by
 have l:=uhn q (show a+b≠0 by rwa [←h]) v w
 rw[←h] at l
 exact min_le_iff.mp l
structure MixOrd (g h x y u z t:ℤ):Prop where
 u₀: -((x+u)%2)≤t∨z-y-h%2≤t
 x₀: -(x%2)-y≤t∨z-y-g%2≤t
 y₀: -(y%2)-x≤t∨z-y-g%2≤t
 u₁: -((x+u+h)%2)≤t∨u-y-h%2≤t
 g₀: -((x+y+g)%2)≤t∨u-y-g%2≤t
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
theorem sOrders:At q (g+h) (m+j-k)∧At q (g+h) (n+j-l):=by
 have lh:= (v.ay.prod v.ag).2
 have hz:= (v.ah.prod v.ay).2
 rw[r.line,ord_mul q r.un r.fn,v.au.2] at lh
 rw[←r.hm,ord_mul q r.zn r.fn,v.az.2] at hz
 exact ⟨⟨r.fn,by omega⟩,⟨r.fn,by omega⟩⟩
theorem xyLow:Ge q (dl (x*y)) (-(i%2)-j)∧Ge q (dl (x*y)) (-(j%2)-i):=by
 constructor
 ·rw[r.xy];exact gdiv (lowL v.ax) v.ay
 ·rw[r.yx];exact gdiv (lowL v.ay) v.ax
theorem mixLow (cn:mix g h x u≠0):MixOrd m n i j k l (ord q (mix g h x u)):=by
 obtain ⟨gf,hf⟩:=r.sOrders v
 obtain ⟨a,b⟩:=r.xyLow v
 have hq:Ge q (dl g*(h/(g+h))) (l-j-m%2):=
  ((lowL v.ag).prod (v.ah.quot hf).ge).weak (by omega)
 refine ⟨?_,lowSum a hq r.mix₂ cn,lowSum b hq r.mix₂ cn,?_,?_⟩
 ·exact lowSum (lowL (v.ax.prod v.au)) ((gdiv (lowD v.ah) hf).weak (by omega)) rfl cn
 ·exact lowSum (lowL ((v.ax.prod v.au).prod v.ah))
    (((lowL v.ah).prod (v.ag.quot gf).ge).weak (by omega)) r.mix₃ cn
 ·exact lowSum (lowL ((v.ax.prod v.ay).prod v.ag))
    ((gdiv (lowD v.ag) gf).weak (by omega)) r.mix₄ cn
theorem mixG (f:mix g h x u=0) (t:∂ g≠0):
 m-l-i%2≤ord q (∂ g)∧m-l+j-i-j%2≤ord q (∂ g):=by
 have ss:= (r.sOrders v).2
 have b:At q (dl g*(h/(g+h))) (ord q (∂ g)-m+(n-(n+j-l))):=
  ((show At q (∂ g) (ord q (∂ g)) from ⟨t,rfl⟩).quot v.ag).prod (v.ah.quot ss)
 rw[r.mix₂] at f
 have e:dl (x*y)=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)
 have la:=r.xyLow v
 rw[e] at la
 have a:=b.up la.1
 have c:=b.up la.2
 omega
theorem uLow (un:∂ u≠0):
 let t:=ord q (dl u);
 -(k%2)≤t∧(i-i%2≤t+k∨l-l%2≤t+k)∧(j-j%2≤t+k∨l-l%2≤t+k):=by
 have ueq:∂ u=∂ y+∂ z:=by rw[←r.link,ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have q1:=lowSum (lowD v.ay) (lowD v.az) ueq un
 rw[←dlextra r.base] at ueq
 have q0:=lowSum (lowD v.ax) (lowD v.az) ueq un
 refine ⟨(lowL v.au).low (div_ne_zero un r.un),?_⟩
 unfold dl
 rw[ord_div q un r.un,v.au.2,sub_add_cancel]
 exact ⟨q0,q1⟩
theorem yLow (yn:∂ y≠0):
 let t:=ord q (dl y);
 -(j%2)≤t∧i-i%2-j≤t:=by
 refine ⟨(lowL v.ay).low (div_ne_zero yn r.yn),?_⟩
 unfold dl
 rw[ord_div q yn r.yn,v.ay.2]
 have lo:=lowD v.ax
 rw[dlextra r.base] at lo
 exact sub_le_sub (lo.low yn) le_rfl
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
private theorem sqinj {a b:Q} (e:a^2=b^2):a=b:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=>h.trans (CharTwo.neg_eq b))
private theorem snz {a b:Q} (e:a=b^2) (hn:a≠0):b≠0:=by
 intro h;rw[h,zero_pow (by decide)] at e;exact hn e
theorem ds (v w:Q):∂ (v*w^2)=∂ v*w^2:=by
 rw[ugO,uhJ,mul_zero,add_zero]
theorem dlmax (v:Q) (nz:v≠0) (nd:∂ v≠0):deg (dl v)≤0:=by
 unfold dl
 rw[ufz nd nz]
 have l:=ujh _ nd
 omega
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:Quad g h x y u z)
include r
theorem hf (flat:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,flat,zero_div,add_zero]
theorem both (dg:∂ g=0) (dh:∂ h=0):dl u=dl y:=by
 have e:=r.lu
 have a:∂ (g+h)=0:=by rw[ufR,dg,dh,zero_add]
 rwa [(dlzero r.fn).mpr a,(dlzero r.gn).mpr dg,add_zero,add_zero] at e
theorem lift (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x=0):
 ∃ g₁ h₁ x₁ y₁ u₁ z₁:Q,Quad g₁ h₁ x₁ y₁ u₁ z₁ ∧
  g=g₁^2∧h=h₁^2∧x=x₁^2∧y=y₁^2∧u=u₁^2∧z=z₁^2:=by
 have dy:∂ y=0:=(dlextra r.base).symm.trans dx
 have du:∂ u=0:=(dlzero r.un).mp ((r.both dg dh).trans ((dlzero r.yn).mpr dy))
 have dz:∂ z=0:=by rw[←r.link,ufR,du,zero_add] at dy;exact dy
 obtain ⟨g₁,ag⟩:=(uh9 g).mp dg
 obtain ⟨h₁,ah⟩:=(uh9 h).mp dh
 obtain ⟨x₁,ax⟩:=(uh9 x).mp dx
 obtain ⟨y₁,ay⟩:=(uh9 y).mp dy
 obtain ⟨u₁,au⟩:=(uh9 u).mp du
 obtain ⟨z₁,az⟩:=(uh9 z).mp dz
 refine ⟨g₁,h₁,x₁,y₁,u₁,z₁,⟨snz ag r.gn,snz ah r.hn,snz ax r.xn,snz ay r.yn,
  snz au r.un,snz az r.zn,sqinj ?_,sqinj ?_,sqinj ?_⟩,ag,ah,ax,ay,au,az⟩
 ·rw[add_pow_char _ _ 2,←ax,←ay,one_pow,r.base]
 ·rw[add_pow_char _ _ 2,←au,←az,←ay,r.link]
 ·rw[mul_pow,mul_pow,←az,←ag,←au,←ah,r.ratio]
theorem qdeg (rG:deg g=524288) (dY dU:ℤ)
  (yr:deg y=dY) (ur:deg u=dU):
 deg (g+h)=dY+524288-dU:=by
 have p:=congrArg spatialDegree r.line
 rw[uc8 r.yn r.gn,uc8 r.un r.fn,rG,yr,ur] at p
 omega
theorem mix_cap (m d:ℤ)
 (df:2*deg (g+h)≤m) (ch:∂ h≠0→2*deg (∂ h)≤m)
 (s:2*deg (g+h)=d) (mn:mix g h x u≠0):2*deg (mix g h x u)≤m-d:=by
 have ab:=mul_ne_zero r.xn r.un
 have low₁:dl (x*u)≠0→deg (dl (x*u))≤(m-d)/2:=by
  intro n
  have k:=dlmax _ ab (mt (dlzero ab).mpr n)
  omega
 have low₂:∂ h/(g+h)≠0→deg (∂ h/(g+h))≤(m-d)/2:=by
  intro n
  have a:∂ h≠0:=fun he=>n (by rw[he,zero_div])
  rw[ufz a r.fn]
  have h:=ch a
  omega
 have cap:=ucs.cap_add low₁ low₂ mn
 change deg (mix g h x u)≤(m-d)/2 at cap
 omega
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
def Tag.route:Tag→Route
 | .pa|.pb|.np => .product
 | .qa|.qb|.nr => .quotient
 | .ea|.eb => .even
 | .ha|.hb => .root41
 | .tilt => .tilt41
 | .four => .fourth
 | .eight => .eighth52
 | _ => .logarithm
def Tag.zero:Tag→Bool
 | .np|.nq|.nr|.ns=>false
 | _=>true
def Tag.limit (c:Tag) (b d m:ℤ):ℤ:=match c with
 | .ea => (m+b/4-d)/2
 | .eight => m+7
 | _ => 0
structure ULow (x y u z l:ℤ):Prop where
 a: -(u%2)≤l
 b:x-x%2≤l+u∨z-z%2≤l+u
 c:y-y%2≤l+u∨z-z%2≤l+u
structure GPay (g x y z v:ℤ):Prop where
 a:g-z-x%2≤v
 b:g-z+y-x-y%2≤v
structure Half (g h x y u z:ℤ):Prop where
 a:g%2=0
 b:h%2=0
 c:x%2=0
 d:y%2=0
 e:u%2=0
 f:z%2=0
def Tag.extra (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pa=>ULow x y u z l
 | .pb=>u%2=0∧(z=1→x≤1)
 | .qa|.nq=>h%2=0∧-((x+u)%2)≤l∧MixOrd g h x y u z l
 | .qb|.nr=>h%2=0∧(x+u)%2=0∧GPay g x y z v
 | .ea=>Half g h x y u z∧MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l
 | .eb=>Half g h x y u z∧g%4=0∧x%4=0∧y%4=0
 | .ha=>Half g h x y u z∧MixOrd (g/2) (h/2) (x/2) (y/2) (u/2) (z/2) l∧
   -((x/2+u/2)%2)≤l
 | .hb=>Half g h x y u z∧(x+u)%4=0∧GPay (g/2) (x/2) (y/2) (z/2) (v/2)
 | .tilt=>Half g h x y u z∧g%4=0∧h%4=0∧-((y/2)%2)≤l∧x/2-x/2%2-y/2≤l∧-((u/2)%2)≤l
 | .four|.eight=>u%2=0
 | .ns=>Half g h x y u z
 | _=>True
def Tag.extra666 (c:Tag) (g h x y u z v l:ℤ):Prop:=match c with
 | .pb=>u%2=0∧(z%2=1→x≤z)
 | _=>c.extra g h x y u z v l
structure Pick (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 old:c.zero=true→c.route.point g (y-g+2*R) (x+2*R) R T v
 extraData666:c.extra666 g h x y u z v l
 prod:c=.np→R+T-(R+T)%2≤v
 quo:c=.nr→g-g%2≤v
theorem Pick.new {c:Tag} {g h x y u z R T v l:ℤ}
 (p:Pick c g h x y u z R T v l):c.extra g h x y u z v l:=by
 have t:=p.extraData666
 cases c <;> first | exact t | skip
 change u%2=0∧(z%2=1→x≤z) at t
 change u%2=0∧(z=1→x≤1)
 exact ⟨t.1,fun hz=>hz ▸ t.2 (by omega)⟩
@[simp] def slit72 (c:Tag) (base left right:ℤ):ℤ:=
 match c with
 | .qa => min base (max left right)
 | _ => base
theorem uDaz (c:Tag) (base left right:ℤ):slit72 c base left right ≤ base:=by
 cases c <;> simp only[slit72] <;> first | exact min_le_left _ _ | exact le_rfl
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 same:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap (n/2+2*deg T) m (deg R)
 lc:deg l≤slit72 c (c.limit (n+2097152) d m) (-deg x) (m-deg g+deg h-deg (g+h))
 point:∀ t:F,Pick c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:(c=.pb→∀ β:ℤ,(∂ x≠0→deg (∂ x)≤β)→deg v≤2*deg T+max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g-deg u) (m+deg h-deg g)) ∧
  (c=.nr→∂ y≠0∧deg v=deg (∂ y)-deg y-deg x+deg g-deg h+deg (g+h))
def cap63 (c:Tag) (flag:Bool) (b d:ℤ):ℤ:=match c with
 | .pb => if flag then -1 else 0
 | .pa => if flag then max 0 ((b-4*d)/4) else 0
 | .four => if flag then max 0 ((b-4*d+28)/16) else 0
 | _ => 0
def capDiffZ78 (c:Tag) (flag:Bool) (b d δ x₂:ℤ):ℤ:=match c with
 | .pb => if flag then min (min (-1) (δ-1)) (if x₂%4=2 then -1 else -2) else 0
 | _ => cap63 c flag b d
theorem capDiffZ78_le (c:Tag) (flag:Bool) (b d δ x₂:ℤ):
 capDiffZ78 c flag b d δ x₂≤cap63 c flag b d:=by
 cases c <;> cases flag <;> simp [capDiffZ78,cap63] <;> omega
def ujk (c:Tag) (flag:Bool) (g h x y u z v w:ℤ):Prop:=match c with
 | .pa => if flag then MixOrd g h x y u z w else g%2=0 ∧ x%2=0 ∧ y%2=0
 | .eight => u%4=0 ∧ z%4=0
 | .four => u%4=0 ∧ z%4=0 ∧
    (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
     else g%8=0 ∧ x%8=0 ∧ y%8=0 ∧ ULow (x/4) (y/4) (u/4) (z/4) w)
 | .ha => if flag then ULow (x/2) (y/2) (u/2) (z/2) w
    else u%4=0 ∧ g-z+x-2*((x/2)%2)≤v ∧ g-z+y-2*((y/2)%2)≤v ∧ g-2*((z/2)%2)≤v
 | _ => True
def unC (c:Tag) (flag active:Bool) (g h x y u z v l w:ℤ):Prop:=match c with
 | .pb => if flag then -(x%2)≤w ∧ y-y%2-x≤w ∧ z-z%2-x≤w else x%2=0 ∧ y%2=0 ∧ z%2=0
 | .eight => u%4=0 ∧ z%4=0 ∧
    (if active then g-g%8≤l ∧
      (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
       else (x+u)%8=0 ∧ g-z-4*((x/4)%2)≤l ∧ g-z+y-x-4*((y/4)%2)≤l)
     else g%8=0)
 | .ha => if flag then ULow (x/2) (y/2) (u/2) (z/2) w
    else u%4=0 ∧ g-z+x-2*((x/2)%2)≤v ∧ g-z+y-2*((y/2)%2)≤v ∧
      g-2*((z/2)%2)≤v ∧ 2*l=v-g+z-x
 | _ => ujk c flag g h x y u z v w
def uAYH (c:Tag) (g h x y u z v l:Q) (n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0 ∧ deg w≤capDiffZ78 c flag (n+2097152) d (deg y-deg x) (2*deg x) ∧
  ∀ t:F,unC c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
theorem uv2 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}
 (ne:c≠.four ∧ c≠.eight ∧ c≠.ha ∧ c≠.pa ∧ c≠.pb):uAYH c g h x y u z v l n d:=by
 refine ⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [capDiffZ78,cap63,unC,ujk,spatialDegree]
def Chosen (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ):Prop:=
 ∃ c v l,uAYH c g h x y u z v l n d ∧ Choice enabled g h x y u z R T n d m c v l
variable {g h x y u z:FractionRing F[X]}
theorem Quad.here (r:Quad g h x y u z) (t:F):
 Orders t g h x y u z (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z):=
 ⟨⟨r.gn,rfl⟩,⟨r.hn,rfl⟩,⟨r.xn,rfl⟩,⟨r.yn,rfl⟩,⟨r.un,rfl⟩,⟨r.zn,rfl⟩⟩
theorem Quad.liftO {g₁ h₁ x₁ y₁ u₁ z₁:Q}
 (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (t:F):
 let m:=ord t g
 let n:=ord t h
 let i:=ord t x
 let j:=ord t y
 let k:=ord t u
 let l:=ord t z
 Half m n i j k l∧Orders t g₁ h₁ x₁ y₁ u₁ z₁ (m/2) (n/2) (i/2) (j/2) (k/2) (l/2):=by
 simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,
  ord_pow t s.yn,ord_pow t s.un,ord_pow t s.zn]
 constructor
 ·constructor<;>omega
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
theorem uBV4 (r:Quad g h x y u z) (rel:R*T=h*T^2) (tn:T≠0)
 (nh:∂ h≠0) (du:∂ u=0) (gc:∂ g≠0→deg (∂ g)≤m)
 (β:ℤ) (bd:∂ x≠0→deg (∂ x)≤β):
 deg (∂ (R*T))≤2*deg T+max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g-deg u) (m+deg h-deg g):=by
 have dz:=congrArg rationalDerivative r.link
 rw[ufR,du,zero_add,←dlextra r.base] at dz
 have dh:=congrArg rationalDerivative r.ratio
 rw[ugO,ugO,du,zero_mul,zero_add,dz] at dh
 have degz:=congrArg spatialDegree r.ratio
 rw[uc8 r.zn r.gn,uc8 r.un r.hn] at degz
 have step:deg (u*∂ h)≤max (min (min (min (deg x-1) (deg y-1)) (deg x-2+deg x%2)) β+deg g) (deg z+m):=by
  have ne:=mul_ne_zero r.un nh
  rw[←dh] at ne ⊢
  refine cap_add ?_ ?_ ne
  ·intro t
   have dx:=left_ne_zero_of_mul t
   rw[uc8 dx r.gn]
   have dx' :=ujh _ dx
   have eqxy:=dlextra r.base
   have dy':=ujh y (show ∂ y≠0 from eqxy ▸ dx)
   rw[←eqxy] at dy'
   have odd:rationalOdd x≠0:=by
    intro hz;apply dx;change (rationalOdd x)^2=0;rw[hz,zero_pow (by decide)]
   have sq:deg (∂ x)=2*deg (rationalOdd x):=by
    change deg ((rationalOdd x)^2)=_
    rw[udA odd];rfl
   have lo:=bd dx
   clear * - dx' dy' sq lo
   omega
  intro t
  have dg:=right_ne_zero_of_mul t
  rw[uc8 r.zn dg]
  have dg' :=gc dg
  omega
 rw[uc8 r.un nh] at step
 rw[rel,ds,uc8 nh (pow_ne_zero _ tn),udA tn]
 omega
theorem pbDiffC78 (r:Quad g h x y u z) (du:∂ u=0) (v l:Q) (n d:ℤ) :
 uAYH .pb g h x y u z v l n d:=by
 have dz:∂ z=∂ y:=by
  have p:=congrArg rationalDerivative r.link
  rw[ufR,du,zero_add] at p
  exact p
 by_cases dx:∂ x=0
 ·have dy:∂ y=0:=(dlextra r.base).symm.trans dx
  refine ⟨false,false,1,one_ne_zero,by simp [capDiffZ78,cap63,spatialDegree],?_⟩
  intro t
  exact ⟨flat_order r.xn dx t,flat_order r.yn dy t,flat_order r.zn (dz.trans dy) t⟩
 refine ⟨true,false,dl x,div_ne_zero dx r.xn,?_,?_⟩
 ·change deg (∂ x/x)≤min (min (-1) (deg y-deg x-1)) (if (2*deg x)%4=2 then -1 else -2)
  rw[ufz dx r.xn]
  have h₁:=ujh x dx
  have de:=dlextra r.base
  have dy:∂ y≠0:=de ▸ dx
  have h₂:=ujh y dy
  rw[←de] at h₂
  have nzOdd:rationalOdd x≠0:=by
   intro hz;apply dx;change (rationalOdd x)^2=0;rw[hz,zero_pow (by decide)]
  have dsq:deg (∂ x)=2*deg (rationalOdd x):=by
   change deg ((rationalOdd x)^2)=_
   rw[udA nzOdd];rfl
  split <;> omega
 ·intro t
  have h1:=lowD (r.here t).ay
  have h2:=lowD (r.here t).az
  rw[dz] at h2
  rw[←dlextra r.base] at h1 h2
  refine ⟨(lowL (r.here t).ax).low (div_ne_zero dx r.xn),?_⟩
  unfold dl
  rw[ord_div t dx r.xn]
  exact ⟨sub_le_sub (h1.low dx) le_rfl,sub_le_sub (h2.low dx) le_rfl⟩
theorem product (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (nh:∂ h≠0)
 (nb:∂ ν≠0→deg (∂ ν)≤0) (gc:∂ g≠0→deg (∂ g)≤m)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n):
 Chosen en g h x y u z R T n d m:=by
 have rel:R*T=h*T^2:=by rw[rt];field_simp
 have dn:∂ (R*T)≠0:=by rw[rel,ds];exact mul_ne_zero nh (pow_ne_zero _ tn)
 have cap:deg (∂ (R*T))≤(n/2+2*deg T)/2:=by
  have c:=uAki R T ν n tn nb td rd dn
  omega
 have lo (t:F):ord t R+ord t T-(ord t R+ord t T)%2≤ord t (∂ (R*T)):=by
  rw[←ord_mul t rn tn]
  exact ugV t (mul_ne_zero rn tn) dn
 cases en
 ·refine ⟨.np,_,1,uv2 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],trivial,fun _=>lo t,by simp⟩
 by_cases du:∂ u=0
 ·refine ⟨.pb,_,1,pbDiffC78 r du _ _ _ _,⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,⟨fun _=>uBV4 r rel tn nh du gc,by simp⟩⟩⟩
  intro t
  refine ⟨fun _=>lo t,⟨flat_order r.un du t,?_⟩,by simp,by simp⟩
  intro oz
  by_contra! big
  obtain ⟨ne,ordz⟩:=uiJ t r.zn r.xn big
  have dxz:∂ (z+x)=0:=by
   have eq:=congrArg rationalDerivative r.link
   rw[ufR,du,zero_add,←dlextra r.base] at eq
   rw[ufR,eq,←two_mul,CharTwo.two_eq_zero,zero_mul]
  have even:=flat_order ne dxz t
  rw[ordz] at even
  clear * - even oz;omega
 have aux : uAYH .pa g h x y u z (∂ (R*T)) (dl u) n d:=by
  by_cases mn:mix g h x u=0
  ·obtain ⟨dg,dx,dy⟩:=(r.vanish mn).resolve_left (fun t=>nh t.1)
   refine ⟨false,false,1,one_ne_zero,by simp[capDiffZ78,cap63,spatialDegree],?_⟩
   intro t
   exact ⟨flat_order r.gn dg t,flat_order r.xn dx t,flat_order r.yn dy t⟩
  refine ⟨true,false,_,mn,?_,fun t=>r.mixLow (r.here t) mn⟩
  have dh:4*deg (∂ h)≤n-4*deg T:=by
   rw[rel,ds,uc8 nh (pow_ne_zero _ tn),udA tn] at cap
   omega
  have hm:=r.mix_cap (max (2*deg (g+h)) (2*deg (∂ h))) (2*deg (g+h))
    (le_max_left _ _) (fun _=>le_max_right _ _) rfl mn
  simp only [capDiffZ78,cap63,if_true]
  omega
 refine ⟨.pa,_,_,aux,⟨rfl,dn,div_ne_zero du r.un,cap,dlmax _ r.un du,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b,c⟩:=r.uLow (r.here t) du
 exact ⟨fun _=>lo t,⟨a,b,c⟩,by simp,by simp⟩
theorem uDBM (r:Quad g h x y u z)
 (dh:∂ h=0) (ng:∂ g≠0) (gc:deg (∂ g)≤m) (mu:dl (x*u)≠0):
 deg (dl (x*u))≤max (-deg x) (m-deg g+deg h-deg (g+h)):=by
 have eq:dl (x*u)=dl y/x + dl g*(h/(g+h)):=by rw[←r.hf dh,r.mix₂,r.yx]
 rw[eq] at mu ⊢
 refine cap_add ?_ ?_ mu
 ·intro a
  have nd:dl y≠0:=fun z=>a (by rw[z,zero_div])
  have bd:=dlmax _ r.yn (mt (dlzero r.yn).mpr nd)
  rw[ufz nd r.xn]
  exact le_trans (by omega) (le_max_left _ _)
 intro _
 have nn:dl g≠0:=mt (dlzero r.gn).mp ng
 rw[uc8 nn (div_ne_zero r.hn r.fn),ufz r.hn r.fn]
 unfold dl
 rw[ufz ng r.gn]
 exact le_trans (by omega) (le_max_right _ _)

theorem nrMix79 (r:Quad g h x y u z) (mf:mix g h x u=0) (ng:∂ g≠0):
 ∂ y≠0 ∧ deg (∂ g)=deg (∂ y)-deg y-deg x+deg g-deg h+deg (g+h):=by
 rw[r.mix₂,r.yx] at mf
 have eq:dl y/x=dl g*(h/(g+h)):=(eq_neg_of_add_eq_zero_left mf).trans (CharTwo.neg_eq _)
 have tn:=mul_ne_zero (div_ne_zero ng r.gn) (div_ne_zero r.hn r.fn)
 unfold dl at eq
 have yn:∂ y≠0:=by
  intro q
  rw[q,zero_div,zero_div] at eq
  exact tn eq.symm
 have de:=congrArg spatialDegree eq
 rw[ufz (div_ne_zero yn r.yn) r.xn,ufz yn r.yn,
    uc8 (div_ne_zero ng r.gn) (div_ne_zero r.hn r.fn),ufz ng r.gn,ufz r.hn r.fn] at de
 exact ⟨yn,by omega⟩
theorem bothActive (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (dh:∂ h=0) (ng:∂ g≠0)
 (gc:deg (∂ g)≤m):
 Chosen en g h x y u z R T n d m:=by
 have hg (t:F):ord t g-(ord t g)%2≤ord t (∂ g):=ugV t r.gn ng
 have ph (t:F):ord t h%2=0:=flat_order r.hn dh t
 have pn (t:F):(ord t R+ord t T)%2=0:=by
  have w:=ph t
  rw[rt,ord_div t rn tn] at w
  omega
 by_cases mf:mix g h x u=0
 ·have nf:∂ (x*u)=0:=(dlzero (mul_ne_zero r.xn r.un)).mp ((r.hf dh).symm.trans mf)
  have low (t:F):(ord t x+ord t u)%2=0∧
    GPay (ord t g) (ord t x) (ord t y) (ord t z) (ord t (∂ g)):=by
   have a:=flat_order (mul_ne_zero r.xn r.un) nf t
   rw[ord_mul t r.xn r.un] at a
   obtain ⟨b,c⟩:=r.mixG (r.here t) mf ng
   exact ⟨a,b,c⟩
  cases en
  ·refine ⟨.nr,_,1,uv2 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,⟨by simp,fun _=>nrMix79 r mf ng⟩⟩⟩
   intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,fun _=>hg t⟩
  refine ⟨.qb,_,1,uv2 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
 have mu:dl (x*u)≠0:=(r.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
 have low (t:F): -((ord t x+ord t u)%2)≤ord t (dl (x*u)) ∧
   MixOrd (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine ⟨(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mf
 cases en
 ·refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],uc,?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,by simp⟩
 refine ⟨.qa,_,dl (x*u),uv2 (by simp),⟨rfl,ng,mu,gc,le_min uc (uDBM r dh ng gc mu),?_,by simp⟩⟩
 intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
theorem pure (r:Quad g h x y u z)
 (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x≠0) (en:Bool):
 Chosen en g h x y u z R T n d m:=by
 have yn:∂ y≠0:=(dlextra r.base) ▸ dx
 have nz:dl y≠0:=div_ne_zero yn r.yn
 have yl:=dlmax y r.yn yn
 cases en
 ·have eq:dl (x*u)=dl (x*y):=by rw[dlprod r.xn r.un,dlprod r.xn r.yn,r.both dg dh]
  have mn:mix g h x u≠0:=by rw[r.hf dh,eq,r.xy];exact div_ne_zero (div_ne_zero dx r.xn) r.yn
  have mu:dl (x*u)≠0:=(r.hf dh) ▸ mn
  have t0:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
  refine ⟨.nq,1,dl (x*u),uv2 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],t0,?_,by simp⟩⟩
  intro t
  refine ⟨by simp[Tag.zero],⟨flat_order r.hn dh t,(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩,by simp,by simp⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mn
 refine ⟨.lg,dl y,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,yl,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=r.yLow (r.here t) yn
 have eq:=flat_order r.gn dg t
 exact ⟨fun _=>⟨eq,by omega,by omega⟩,trivial,by simp,by simp⟩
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
theorem uDeD {g h x y u z:Q} (r:Quad g h x y u z)
    (dh:∂ h=0) (du:∂ u=0) (ng:∂ g≠0) (q:F):
 let gord:=ord q g
 let xord:=ord q x
 let yord:=ord q y
 let zord:=ord q z
 gord-zord+xord-xord%2≤ord q (∂ g) ∧ gord-zord+yord-yord%2≤ord q (∂ g) ∧ gord-zord%2≤ord q (∂ g) ∧
 ord q (dl (x*u))=ord q (∂ g)-gord+zord-xord:=by
 have ab:=congrArg rationalDerivative r.ratio
 rw[ugO,ugO,dh,du,zero_mul,mul_zero,add_zero] at ab
 have eq:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left ab).trans (CharTwo.neg_eq _)
 have zn:∂ z≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero r.zn ng)
 have yz:∂ y=∂ z:=by rw[←r.link,ufR,du,zero_add]
 have xz:∂ x=∂ z:=(dlextra r.base).trans yz
 have xo:=ugV q r.xn (xz ▸ zn)
 have yo:=ugV q r.yn (yz ▸ zn)
 have zo:=ugV q r.zn zn
 have dl79:ord q (dl (x*u))=ord q (∂ z)-ord q x:=by
  rw[dlprod r.xn r.un,(dlzero r.un).mpr du,add_zero]
  unfold dl
  rw[ord_div q (show ∂ x≠0 by rw[xz];exact zn) r.xn,xz]
 have pr:=congrArg (ord q) eq
 rw[ord_mul q zn r.gn,ord_mul q r.zn ng] at pr
 rw[xz] at xo
 rw[yz] at yo
 dsimp only
 omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private theorem uBlK {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤ u) (u0:0≤ u)
  (low: ∃ h:Q,deg (ν+h^4)<4) (ve:g=V^2) (dv: ∂ V≠0):
  deg ((∂ V)^2)≤ u+3:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl: ∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^2=(g+ν)+(ν+h^4):=by
  unfold L
  rw[add_pow_char _ _ 2,←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^2)≤ u+3:=by
  have n:=pow_ne_zero 2 ln
  rw[form] at n ⊢
  exact cap_add (fun z=> by have:=gu z;omega) (fun _=> by omega) n
 have bound:=ujh L (dl ▸ dv)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[udA dv]
 omega
theorem uBlJ {R T ν U:Q} {n:ℤ} (tn:T≠0)
  (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ue:R/T=U^4) (du: ∂ U≠0):
  deg ((∂ U)^4*T^2)≤(n/2+2*deg T)/2+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=U+h^2
 have dl: ∂ L=∂ U:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply du;rw[←dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^4=(R+ν*T)/T+(ν+h^8):=by
  have f:(R+ν*T)/T=R/T+ν:=by rw[add_div,mul_div_cancel_right₀ _ tn]
  unfold L
  rw[show (U+h^2)^4=U^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,←pow_mul,←ue,f,
   add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)≤ n/4-deg T+7:=by
  have nn:=pow_ne_zero 4 ln
  rw[form] at nn ⊢
  apply cap_add _ (fun _=> by omega) nn
  intro z
  have rn:R+ν*T≠0:=fun hh=>z (by rw[hh,zero_div])
  rw[ufz rn tn]
  have h:=rd.resolve_left rn
  omega
 have bound:=ujh L (dl ▸ du)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[uc8 (pow_ne_zero _ du) (pow_ne_zero _ tn),udA du,udA tn]
 omega
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
theorem flatH (dh:∂ h₁=0) (ng:∂ g₁≠0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m) (low: ∃ b:Q,deg (ν+b^4)<4):
 Chosen true g h x y u z R T n d m:=by
 have vc:=uBlK gu m0 low ag ng
 have nz:=pow_ne_zero 2 ng
 have old (t:F):Route.root41.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t ((∂ g₁)^2)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have a1:=a.a
  have a2:=a.b
  have a3:=a.c
  have a4:=flat_order s.hn dh t
  have b1:=b.ah.2
  rw[rt,ord_div t rn tn] at b1 a2
  have b2:=(lowD b.ag).low ng
  rw[ord_pow t ng]
  unfold Route.point
  refine ⟨by omega,by omega,by omega,?_⟩
  omega
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·have nf:∂ (x₁*u₁)=0:=(dlzero (mul_ne_zero s.xn s.un)).mp ((s.hf dh).symm.trans mf)
  refine ⟨.hb,_,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have c:=flat_order (mul_ne_zero s.xn s.un) nf t
  rw[ord_mul t s.xn s.un,b.ax.2,b.au.2] at c
  obtain ⟨d₁,d₂⟩:=s.mixG b mf ng
  refine ⟨fun _=>old t,⟨a,?_,?_⟩,by simp,by simp⟩
  ·have ax:=a.c;have au:=a.e;omega
  rw[ord_pow t ng]
  constructor<;>omega
 have mu:dl (x₁*u₁)≠0:=(s.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero s.xn s.un) (mt (dlzero (mul_ne_zero s.xn s.un)).mpr mu)
 refine ⟨.ha,_,dl (x₁*u₁),?_,⟨rfl,nz,mu,vc,uc,?_,by simp⟩⟩
 ·by_cases du:∂ u₁=0
  ·refine ⟨false,false,1,one_ne_zero,by simp[capDiffZ78,cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order s.un du t
   obtain ⟨a,b,c,dl79⟩:=uDeD s dh du ng t
   simp only[unC,ujk,Bool.false_eq_true,if_false,ag,ax,ay,az,au,ord_pow t s.gn,
      ord_pow t s.xn,ord_pow t s.yn,ord_pow t s.zn,ord_pow t s.un,ord_pow t ng]
   omega
  refine ⟨true,false,_,div_ne_zero du s.un,dlmax _ s.un du,?_⟩
  intro t
  obtain ⟨_,o⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a,b,c⟩:=s.uLow o du
  exact ⟨a,b,c⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 refine ⟨fun _=>old t,⟨a,?_,(lowL (b.ax.prod b.au)).low mu⟩,by simp,by simp⟩
 rw[←s.hf dh]
 exact s.mixLow b mf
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
private theorem uBlA {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤u) (u0:0≤u)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ve:g=V^4) (dv:∂ V≠0):
  deg ((∂ V)^4)≤u+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl:∂ L=∂ V:=by unfold L;rw[ufR,uhJ,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have form:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   ←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)≤u+7:=by
  have n:=pow_ne_zero 4 ln
  rw[form] at n ⊢
  exact cap_add (fun z=>by have:=gu z;omega) (fun _=>by omega) n
 have bound:=ujh L (dl ▸ dv)
 rw[dl] at bound
 rw[udA ln] at cap
 rw[udA dv]
 omega
include s ag ah ax ay au az rt rn tn
theorem tilt (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁≠0)
 (td:4*deg T≤n):
 Chosen true g h x y u z R T n d m:=by
 have dy:∂ y₁≠0:=(dlextra s.base) ▸ dx
 have ly:dl y₁≠0:=div_ne_zero dy s.yn
 have lu:dl u₁≠0:=by rw[s.both dg dh];exact ly
 have lc:=dlmax y₁ s.yn dy
 have vc:deg (T*dl y₁)≤(n/2+2*deg T)/4:=by
  rw[uc8 tn ly]
  omega
 refine ⟨.tilt,_,dl y₁,uv2 (by simp),⟨rfl,mul_ne_zero tn ly,ly,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 have t1:=flat_order s.gn dg t
 have t2:=flat_order s.hn dh t
 rw[b.ag.2] at t1
 rw[b.ah.2] at t2
 have gu:ord t g%4=0:=by have:=a.a;omega
 have hu:ord t h%4=0:=by have:=a.b;omega
 have hh:=hu
 rw[rt,ord_div t rn tn] at hh
 obtain ⟨o,p⟩:=s.yLow b dy
 have un: -((ord t u/2)%2)≤ord t (dl y₁):=by
  rw[←s.both dg dh]
  exact (lowL b.au).low lu
 refine ⟨?_,⟨a,gu,hu,o,p,un⟩,by simp,by simp⟩
 intro _
 have e:=a.c
 have f:=a.d
 rw[ord_mul t tn ly]
 exact ⟨by omega,hh,gu,ord t x/2,ord t y/2,by omega,by omega,by omega,by omega⟩
theorem lowBoth (dh:∂ h₁=0) (dg:∂ g₁=0) (dx:∂ x₁=0)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^8)<8) (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m):
 Chosen true g h x y u z R T n d m:=by
 obtain ⟨g₂,h₂,x₂,y₂,u₂,z₂,b,fg,fh,fx,fy,fu,fz⟩:=s.lift dg dh dx
 have eq:R/T=h₂^4:=by rw[←rt,ah,fh,←pow_mul]
 have oo (t:F):ord t R-ord t T=4*ord t h₂:=by
  rw[←ord_div t rn tn,eq,ord_pow t b.hn];rfl
 have old (t:F):ord t g%4=0∧ord t x%4=0∧ord t y%4=0∧ord t u%2=0:=by
  rw[ag,ax,ay,au,fg,fx,fy,ord_pow t (pow_ne_zero _ b.gn),ord_pow t (pow_ne_zero _ b.xn),
   ord_pow t (pow_ne_zero _ b.yn),ord_pow t b.gn,ord_pow t b.xn,ord_pow t b.yn,ord_pow t s.un]
  refine ⟨by omega,by omega,by omega,by omega⟩
 have half63 (t:F):
    ord t g=4*ord t g₂ ∧ ord t h=4*ord t h₂ ∧ ord t x=4*ord t x₂ ∧
    ord t y=4*ord t y₂ ∧ ord t u=4*ord t u₂ ∧ ord t z=4*ord t z₂:=by
  simp only[ag,ah,ax,ay,au,az,ord_pow t s.gn,ord_pow t s.hn,ord_pow t s.xn,ord_pow t s.yn,
    ord_pow t s.un,ord_pow t s.zn,fg,fh,fx,fy,fu,fz,ord_pow t b.gn,ord_pow t b.hn,
    ord_pow t b.xn,ord_pow t b.yn,ord_pow t b.un,ord_pow t b.zn,ord_pow t (pow_ne_zero _ b.gn),
    ord_pow t (pow_ne_zero _ b.hn),ord_pow t (pow_ne_zero _ b.xn),ord_pow t (pow_ne_zero _ b.yn),
    ord_pow t (pow_ne_zero _ b.un),ord_pow t (pow_ne_zero _ b.zn)]
  omega
 by_cases dz:∂ h₂=0
 ·have pick (l:Q) (t:F):Pick .eight (ord t g) (ord t h) (ord t x) (ord t y)
     (ord t u) (ord t z) (ord t R) (ord t T) (ord t R) (ord t l):=by
   obtain ⟨a1,a2,a3,a4⟩:=old t
   have e:=oo t
   have f:=flat_order b.hn dz t
   exact ⟨fun _=>⟨by omega,by omega,by omega,by omega,a1,by omega,by omega⟩,a4,by simp,by simp⟩
  by_cases g0:∂ g₂=0
  ·refine ⟨.eight,R,1,?_,⟨rfl,rn,one_ne_zero,le_rfl,?_,pick 1,by simp⟩⟩
   ·refine ⟨false,false,1,one_ne_zero,by simp[capDiffZ78,cap63,spatialDegree],?_⟩
    intro t
    have e:=half63 t
    have f:=flat_order b.gn g0 t
    simp only[unC,Bool.false_eq_true,if_false]
    omega
   simp only[slit72,Tag.limit,spatialDegree,map_one,RatFunc.intDegree_one]
   omega
  have eg:g=g₂^4:=by rw[ag,fg,←pow_mul]
  have bd:=uBlA gu m0 low eg g0
  refine ⟨.eight,R,(∂ g₂)^4,?_,⟨rfl,rn,pow_ne_zero _ g0,le_rfl,bd,pick _,by simp⟩⟩
  by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·have nf:∂ (x₂*u₂)=0:=(dlzero (mul_ne_zero b.xn b.un)).mp ((b.hf dz).symm.trans mf)
   refine ⟨false,true,1,one_ne_zero,by simp[capDiffZ78,cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order (mul_ne_zero b.xn b.un) nf t
   rw[ord_mul t b.xn b.un] at f
   obtain ⟨c₁,c₂⟩:=b.mixG (b.here t) mf g0
   have h₀:=ugV t b.gn g0
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   simp only[unC,Bool.false_eq_true,if_false,if_true,ord_pow t g0,q1,q3,q4,q5,q6]
   omega
  have mu:dl (x₂*u₂)≠0:=(b.hf dz) ▸ mf
  have lim:=dlmax _ (mul_ne_zero b.xn b.un) (mt (dlzero (mul_ne_zero b.xn b.un)).mpr mu)
  refine ⟨true,true,_,mu,lim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have h₀:=ugV t b.gn g0
  simp only[unC,if_true,ord_pow t g0,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw[←b.hf dz]
  convert b.mixLow (b.here t) mf using 1<;>first | omega | rfl
 have vc:=uBlJ tn td rd low eq dz
 have vn:=mul_ne_zero (pow_ne_zero 4 dz) (pow_ne_zero 2 tn)
 refine ⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 ·by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·obtain ⟨gflat,xflat,yflat⟩:=(b.vanish mf).resolve_left (fun a=> dz a.1)
   have du:∂ u₂≠0:=by
    intro d0
    have iz:∂ z₂=0:=by rw[←b.link,ufR,d0,zero_add] at yflat;exact yflat
    have t:=congrArg rationalDerivative b.ratio
    rw[ugO,ugO,iz,d0,gflat,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t
    exact mul_ne_zero b.un dz t.symm
   refine ⟨false,false,_,div_ne_zero du b.un,dlmax _ b.un du,?_⟩
   intro t
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   obtain ⟨a₁,a₂,a₃⟩:=b.uLow (b.here t) du
   have A:=flat_order b.gn gflat t
   have X₁:=flat_order b.xn xflat t
   have Y₁:=flat_order b.yn yflat t
   simp only[unC,ujk,Bool.false_eq_true,if_false,q1,q3,q4,q5,q6]
   refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:ULow (ord t x₂) (ord t y₂) (ord t u₂) (ord t z₂) (ord t (dl u₂)):=⟨a₁,a₂,a₃⟩
   convert l using 1<;> first | omega | rfl
  have hlim:deg (mix g₂ h₂ x₂ u₂)≤max 0 ((n+2097152-4*d+28)/16):=by
   have eqg:g+h=(g₂+h₂)^4:=by
    rw[ag,ah,fg,fh,←pow_mul,←pow_mul]
    exact (add_pow_char_pow _ _ 2 2).symm
   rw[eqg,udA b.fn] at dd
   have conv:=vc
   rw[uc8 (pow_ne_zero 4 dz) (pow_ne_zero 2 tn),
    udA dz,udA tn] at conv
   refine cap_add (fun e=>(dlmax _ (mul_ne_zero b.xn b.un)
     (mt (dlzero (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ mf
   intro _
   rw[ufz dz b.fn]
   omega
  refine ⟨true,false,_,mf,hlim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have e:=b.mixLow (b.here t) mf
  simp only[unC,ujk,if_true,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t
 obtain ⟨a1,a2,a3,a4⟩:=old t
 have e:=oo t
 have f:=ugV t b.hn dz
 refine ⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[ord_mul t (pow_ne_zero _ dz) (pow_ne_zero _ tn),ord_pow t dz,ord_pow t tn]
 omega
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
theorem highH (dh:∂ h₁≠0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^4)<4)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen true g h x y u z R T n d m:=by
 have vc:deg (T*∂ h₁)≤(n/2+2*deg T)/4:=by
  have l:=uBOO R T ν h₁ n tn td rd low (rt.symm.trans ah) dh
  omega
 have nz:=mul_ne_zero tn dh
 have old (t:F):Route.even.point (ord t g) (ord t y-ord t g+2*ord t R) (ord t x+2*ord t R)
    (ord t R) (ord t T) (ord t (T*∂ h₁)):=by
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  have b2:=(lowD b.ah).low dh
  rw[ord_mul t tn dh]
  rw[rt,ord_div t rn tn] at a2 b2
  exact ⟨by omega,by omega,by omega,by omega,(ord t R-ord t T)/2,by omega,by omega⟩
 by_cases mf:mix g₁ h₁ x₁ u₁=0
 ·obtain ⟨dg,dx,dy⟩:=(s.vanish mf).resolve_left (fun p=>dh p.1)
  refine ⟨.eb,_,1,uv2 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have q1:=flat_order s.gn dg t
  have q2:=flat_order s.xn dx t
  have q3:=flat_order s.yn dy t
  rw[b.ag.2] at q1
  rw[b.ax.2] at q2
  rw[b.ay.2] at q3
  refine ⟨fun _=>old t,⟨a,?_⟩,by simp,by simp⟩
  obtain ⟨a1,a2,a3,a4,_,_⟩:=a
  exact ⟨by omega,by omega,by omega⟩
 have fs:2*deg (g₁+h₁)=deg (g+h):=by
  rw[ag,ah,←add_pow_char _ _ 2,udA s.fn];rfl
 have df:2*deg (g₁+h₁)≤m+n/4-deg T:=by
  rw[fs]
  have eq:g+h=(g+ν)+(R+ν*T)/T:=by
   rw[rt,add_div,mul_div_cancel_right₀ _ tn,add_assoc,add_comm (R/T),←add_assoc ν,
    CharTwo.add_self_eq_zero,zero_add]
  have t0:g+h≠0:=by rw[ag,ah,←add_pow_char _ _ 2];exact pow_ne_zero _ s.fn
  rw[eq] at t0 ⊢
  refine cap_add (fun b=>by have:=gu b;omega) ?_ t0
  intro b
  have c:R+ν*T≠0:=fun e=>b (by rw[e,zero_div])
  rw[ufz c tn]
  have:=rd.resolve_left c
  omega
 have ch:∂ h₁≠0→2*deg (∂ h₁)≤m+n/4-deg T:=by
  rw[uc8 tn dh] at vc
  omega
 have lc:deg (mix g₁ h₁ x₁ u₁)≤(m+(n+2097152)/4-d)/2:=by
  have cc:=s.mix_cap _ _ df ch fs mf
  omega
 refine ⟨.ea,_,_,uv2 (by simp),⟨rfl,nz,mf,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 exact ⟨fun _=>old t,⟨a,s.mixLow b mf⟩,by simp,by simp⟩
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
theorem choose (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
 (nb:∂ ν≠0→deg (∂ ν)≤0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^4)<4) (low8: ∃ b:Q,deg (ν+b^8)<8)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen en g h x y u z R T n d m:=by
 have gc:∂ g≠0→deg (∂ g)≤m:=by
  intro dg
  have eq:∂ g=∂ (g+ν)+∂ ν:=by
   rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at dg ⊢
  refine cap_add ?_ (fun n=>(nb n).trans m0) dg
  intro n
  refine le_trans (ujh _ n) ((sub_le_self _ (by decide:(0:ℤ)≤1)).trans (gu ?_))
  intro z;apply n;rw[z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 by_cases dh:∂ h=0
 case neg=>exact product r en rt rn tn dh nb gc tr dd td rd
 by_cases dg:∂ g=0
 case neg=>exact bothActive r en rt rn tn dh dg (gc dg)
 by_cases dx:∂ x=0
 case neg=>exact pure r dg dh dx en
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=r.lift dg dh dx
 cases en
 ·refine ⟨.ns,1,1,uv2 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.route,Route.cap,spatialDegree],
    by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  exact ⟨by simp[Tag.zero],(s.liftO ag ah ax ay au az t).1,by simp,by simp⟩
 by_cases f:∂ h₁=0
 case neg=>exact highH s ag ah ax ay au az rt rn tn f gu m0 td rd low tr dd
 by_cases b:∂ g₁=0
 case neg=>exact flatH s ag ah ax ay au az rt rn tn f b gu m0 low
 by_cases c:∂ x₁=0
 ·exact lowBoth s ag ah ax ay au az rt rn tn f b c td rd low8 tr dd gu m0
 exact tilt s ag ah ax ay au az rt rn tn f b c td
def Tri (a b c:ℤ):Prop:=(a≥b∨a≥c)∧(b≥a∨b≥c)∧(c≥a∨c≥b)
theorem triangle {a b c:Q} (an:a≠0) (bn:b≠0) (cn:c≠0) (eq:a+b=c) (t:F):
 Tri (ord t a) (ord t b) (ord t c):=by
 obtain ⟨p,q,r⟩:=u44 t an bn cn eq
 exact ⟨min_le_iff.mp r,min_le_iff.mp q,min_le_iff.mp p⟩
structure Loc (c:Tag) (K O L A G Y₀ R T V W:ℤ):Prop where
 atPlace:∃ x y u z:ℤ,
   2*x=K-2*A-4*R∧2*y=O+2*G-L-2*A-4*R∧u=O+2*G+T-A-2*R∧z=O+G+Y₀-A-R∧
   Tri x y 0∧Tri u z y∧Pick c (G-Y₀) (R-T) x y u z R T V W
theorem loc_old {k o l a b e p q v w:ℤ} {c:Tag}
 (h:Loc c k o l a b e p q v w) (hh:c.zero=true):
 ∃ J W:ℤ,2*J=o-l+2*e-2*a∧2*W=k-2*a∧c.route.point (b-e) J W p q v:=by
 obtain ⟨x,y,u,z,r,s,_,_,_,_,t⟩:=h.atPlace
 exact ⟨y-(b-e)+2*p,x+2*p,by omega,by omega,t.old hh⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open ucs
def grade (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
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
 bs:0≤b∧b ≤ i
 g0:0≤g
 g1:0≤g₁
 node:e=1 → y=(if 0<g then 1 else 0)∧f=(if 0<g₁ then 1 else 0)
 par:l%2=f
 s0:0 ≤ s
 boost:b=1 → a=0∨0 < m → m+1≤k+2*i
 h0:0≤H
 hc:H+i≤1
 hh:H≤e
 tp:0≤T+k+3*i
 ro: -π₀-1+e≤4*R
 one:b=1 → a=1 → k =  -2 → 0≤R
 sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q
 sharper:0<g → m+i-e≤a+2*Q
 yr:0≤yy
 red:g=0∨yy=0
 ze:c.zero=true → g=g₁∧y=f∧l≤2*s-o∧(i=0 → m=0 → a=3 → h=1 → s=1 → 2≤k)∧(0<s → l=2*s-o)∧yy=zd
 nz:c.zero=false → d≤P∧0≤P+d∧(P+d)%2=0∧g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P
 raw:Loc c (k+4*H) o l a g yy R T v w
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem Cell.ke {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k%2=0:=by
 obtain ⟨_,_,_,_,p,_⟩:=h₀.raw.atPlace
 omega
theorem Cell.tr {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k+4*H≥θ-l∨k+4*H≥2*a+4*R:=by
 obtain ⟨_,_,_,_,p,q,_,_,⟨t,_⟩,_⟩:=h₀.raw.atPlace
 have f:=h₀.data.wronskian
 omega
theorem Cell.large {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 l ≤  -o-2*min (yy+R) (g+T)∧(yy+R=g+T∨l =  -o-2*min (yy+R) (g+T)):=by
 obtain ⟨_,_,_,_,_,q,t,u,_,⟨r,s,w⟩,_⟩:=h₀.raw.atPlace
 omega
end
section
open ucs
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem uCMo {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
 (∑ x∈set,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x) (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x) (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem uCMn (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
 (r:0≤grade c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
 0≤grade c k l s a d o z j b yy P R H T V₀ W₀:=by
 cases c<;>simp only[grade] at *<;>omega
end
section
set_option maxHeartbeats 2800000
def supplement (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth=>0≤28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28)
 | .eighth52=>0≤7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R
 | .root41=>0≤21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3)∨0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .tilt41=>0≤2*k-2*l+a-z+10*p-b
 | .even=>0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)∨0≤8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304)
 | .product=>0≤24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)∨0≤3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient=>0≤4*k-3*l-a+13*p-2*R+4*v∨0≤2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .logarithm=>0≤k-l+5*p+y
def persist (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-6*b+2*P-2*R+(a+h-2*j+4*y) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P
theorem pay (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
 (payoff:0≤grade c k l s a d j z p b y P R v T
  (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
 (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
 (c.zero=true→supplement c.route k l s a d j z p b y R v B u e o)∧(c.zero=false→persist k l s a d j z p b y R v B h P):=by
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
def highD671 (t a c o j fo e:ℤ):ℤ:=
 max (max (2*o+2*t-c-11) (4*o+4*c-4-4*j+8*fo)) (max (4*o+4*t-8-4*a) (2*e-8388608))
theorem yCap671 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W:E) (wn:W≠0)
 (we:planeMap q*ud5 s q r=W^2*(planeMap (D.gj 2))^2)
 (gd:deg (planeMap A.G)=524288+(A.layer.den.natDegree:ℤ))
 (nd:∂ W≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.layer.next
 let o:=j+2*(A.layer.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (planeValue s)-wY)
 4*deg (∂ W)+4*a≤highD671 t a c o j (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r)):=by
 intro a j o t c
 let m:=planeMap Ndom
 let b:=planeMap (D.gj 2)
 let f:=planeMap q
 let u:=planeValue s
 let h:=highD671 t a c o j (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r))
 have mn:m≠0:=nz _ (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega)
 have bn:b≠0:=nz _ D.ucc
 have fn:f≠0:=nz _ qn
 have gn:planeMap A.G≠0:=fun z=>fn (by unfold f;rw[A.layer.wronskian,show alphaG (C A.gamma) A.nu A.layer.num A.layer.den=A.G from rfl,z,zero_pow (by decide),mul_zero])
 have md:deg m=2097152:=by unfold m;rw[spatialDegree_algebraMap,udu];rfl
 have bd:deg b=a:=spatialDegree_algebraMap _
 have fd:deg f=1048576+o:=by
  change deg (planeMap q)=_
  rw[show planeMap q=A.layer.next*(planeMap A.G)^2 from A.layer.wronskian,uc8 A.layer.next_ne (pow_ne_zero _ gn),udA gn]
  dsimp only[o,j]
  omega
 have wdeg:deg (planeMap q*ud5 s q r)=2*deg W+2*a:=by
  rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ bn),udA wn,udA bn,bd];rfl
 have uq:deg u≤c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold u c
  omega
 let L₀:=m*(b*W)+f*u
 have sq:L₀^2=f*planeMap r:=by
  change f*((planeMap r+f*u^2)/m^2)=W^2*b^2 at we
  have w:f*(planeMap r+f*u^2)=W^2*b^2*m^2:=by
   rw[←mul_div_assoc] at we
   exact (div_eq_iff (pow_ne_zero _ mn)).mp we
  unfold L₀
  rw[add_pow_char _ _ 2]
  linear_combination -w+(f^2*u^2)*CharTwo.two_eq_zero (R:=E)
 have line:m*(b^2*W)=b*L₀+f*(b*u):=by
  unfold L₀
  linear_combination -(f*b*u)*CharTwo.two_eq_zero (R:=E)
 have dline:=congrArg rationalDerivative line
 rw[ugO,ugO (b^2),uhJ,zero_mul,zero_add,ufR,ugO f] at dline
 have way:m*(b^2*∂ W)=∂ (b*L₀)+(∂ f*(b*u)+f*∂ (b*u))+∂ m*(b^2*W):=by
  rw[←dline]
  linear_combination -(∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have dn:=mul_ne_zero mn (mul_ne_zero (pow_ne_zero 2 bn) nd)
 have main:deg (m*(b^2*∂ W))≤(h+4*a+8388608)/4:=by
  rw[way] at dn ⊢
  refine cap_add (fun ne=>cap_add ?_ (fun ne'=>cap_add ?_ ?_ ne') ne) ?_ dn
  ·intro d
   have en:b*L₀≠0:=by
    intro z
    exact d ((uh9 _).mpr ⟨0,by rw[z,zero_pow (by decide)]⟩)
   have nn:=right_ne_zero_of_mul en
   have rn:planeMap r≠0:=right_ne_zero_of_mul (show f*planeMap r≠0 by rw[←sq];exact pow_ne_zero _ nn)
   have rpol:r≠0:=fun z=>rn (by rw[z,map_zero])
   have gr:=u2V s 1 0 r rpol r2
   change 2*(r.natDegree:ℤ)+c≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at gr
   have gd0:=congrArg spatialDegree sq
   rw[udA nn,uc8 fn rn,fd,spatialDegree_algebraMap] at gd0
   have der:=ujh _ d
   rw[uc8 bn nn,bd] at der
   have le:2*o+2*t-c-11≤h:=le_trans (le_max_left _ _) (le_max_left _ _)
   unfold t at le
   omega
  ·intro d
   have od:=A.nextOdd_ne
   have df:deg (∂ f)=2*deg (rationalOdd A.layer.next)+2*deg (planeMap A.G):=by
    have qeq:f=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
    rw[qeq,ugO,uhJ,mul_zero,add_zero]
    change deg ((rationalOdd A.layer.next)^2*(planeMap A.G)^2)=_
    rw[uc8 (pow_ne_zero _ od) (pow_ne_zero _ gn),udA od,udA gn];rfl
   have en:=right_ne_zero_of_mul d
   rw[uc8 (left_ne_zero_of_mul d) en,df,uc8 bn (right_ne_zero_of_mul en),bd]
   have le:4*o+4*c-4-4*j+8*deg (rationalOdd A.layer.next)≤h:=le_trans (le_max_right _ _) (le_max_left _ _)
   unfold o at le
   omega
  ·intro d
   have dc:∂ (b*u)=planeMap ((D.Pj 2).comp (Polynomial.X^2)):=us8 s 2
   rw[uc8 fn (right_ne_zero_of_mul d),fd,dc,spatialDegree_algebraMap,ujX]
   have s2:=D.ulA 2
   change 2*(D.Pj 2).natDegree≤ D.W_F-2*2*1048575 at s2
   have w:=D.hWF_lo
   change 5242875≤D.W_F+1 at w
   have le:4*o+4*t-8-4*a≤h:=le_trans (le_max_left _ _) (le_max_right _ _)
   unfold t at le
   omega
  ·intro d
   have dd:deg (∂ m)=0:=by unfold m;rw[ufU,ue4.1,spatialDegree_algebraMap,natDegree_C];rfl
   rw[uc8 (left_ne_zero_of_mul d) (right_ne_zero_of_mul d),dd,uc8 (pow_ne_zero _ bn) wn,udA bn,bd]
   have le:2*deg (planeMap q*ud5 s q r)-8388608≤h:=le_trans (le_max_right _ _) (le_max_right _ _)
   omega
 rw[uc8 mn (mul_ne_zero (pow_ne_zero 2 bn) nd),md,uc8 (pow_ne_zero _ bn) nd,udA bn,bd] at main
 change 4*deg (∂ W)+4*a≤h
 omega
theorem link671 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W b:E) (wn:W≠0) (bn:b≠0) (bd:deg b=2*deg R)
 (flat:∂ b=0)
 (we:planeMap q*ud5 s q r=W^2*(planeMap (D.gj 2))^2)
 (gd:deg (planeMap A.G)=524288+(A.layer.den.natDegree:ℤ))
 (nd:∂ (ext W/ext b)≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.layer.next
 let o:=j+2*(A.layer.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (planeValue s)-wY)
 4*deg (∂ (ext W/ext b))+4*a+8*deg R≤highD671 t a c o j (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r)):=by
 have ew:∂ (ext W/ext b)=ext (∂ W/b):=by
  rw[←map_div₀,uh8,uv7 W b bn,flat,mul_zero,add_zero]
  congr 1;field_simp
 rw[ew] at nd ⊢
 have dw:∂ W≠0:=by
  intro z;apply nd;rw[z,zero_div,map_zero]
 rw[uec jK _ (div_ne_zero dw bn),ufz dw bn,bd]
 have h:=yCap671 A qn r r2 W wn we gd dw
 dsimp only at h ⊢
 omega
theorem revCap79 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W:E) (wn:W≠0)
 (we:planeMap q*ud5 s q r=W^2*(planeMap (D.gj 2))^2)
 (gd:deg (planeMap A.G)=524288+(A.layer.den.natDegree:ℤ))
 (nd:∂ W≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.layer.next
 let o:=j+2*(A.layer.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (planeValue s)-wY)
 c≤0∨4*o+4*c-4-4*j+8*deg (rationalOdd A.layer.next)≤max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (planeMap q*ud5 s q r)-8388608) (4*deg (∂ W)+4*a)):=by
 intro a j o t c
 let m:=planeMap Ndom
 let b:=planeMap (D.gj 2)
 let f:=planeMap q
 let u:=planeValue s
 let h:=max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (planeMap q*ud5 s q r)-8388608) (4*deg (∂ W)+4*a))
 have mn:m≠0:=nz _ (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega)
 have bn:b≠0:=nz _ D.ucc
 have fn:f≠0:=nz _ qn
 have gn:planeMap A.G≠0:=fun z=>fn (by unfold f;rw[A.layer.wronskian,show alphaG (C A.gamma) A.nu A.layer.num A.layer.den=A.G from rfl,z,zero_pow (by decide),mul_zero])
 have md:deg m=2097152:=by unfold m;rw[spatialDegree_algebraMap,udu];rfl
 have bd:deg b=a:=spatialDegree_algebraMap _
 have fd:deg f=1048576+o:=by
  change deg (planeMap q)=_
  rw[show planeMap q=A.layer.next*(planeMap A.G)^2 from A.layer.wronskian,uc8 A.layer.next_ne (pow_ne_zero _ gn),udA gn]
  dsimp only[o,j]
  omega
 have wdeg:deg (planeMap q*ud5 s q r)=2*deg W+2*a:=by
  rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ bn),udA wn,udA bn,bd];rfl
 have uq:deg u≤c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold u c
  omega
 let L₀:=m*(b*W)+f*u
 have sq:L₀^2=f*planeMap r:=by
  change f*((planeMap r+f*u^2)/m^2)=W^2*b^2 at we
  have w:f*(planeMap r+f*u^2)=W^2*b^2*m^2:=by
   rw[←mul_div_assoc] at we
   exact (div_eq_iff (pow_ne_zero _ mn)).mp we
  unfold L₀
  rw[add_pow_char _ _ 2]
  linear_combination -w+(f^2*u^2)*CharTwo.two_eq_zero (R:=E)
 have line:m*(b^2*W)=b*L₀+f*(b*u):=by
  unfold L₀
  linear_combination -(f*b*u)*CharTwo.two_eq_zero (R:=E)
 have dline:=congrArg rationalDerivative line
 rw[ugO,ugO (b^2),uhJ,zero_mul,zero_add,ufR,ugO f] at dline
 have way:m*(b^2*∂ W)=∂ (b*L₀)+(∂ f*(b*u)+f*∂ (b*u))+∂ m*(b^2*W):=by
  rw[←dline]
  linear_combination -(∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have dn:=mul_ne_zero mn (mul_ne_zero (pow_ne_zero 2 bn) nd)
 by_cases cs:c≤0
 ·exact Or.inl cs
 right
 have du:deg u=c+1048575:=by
  have w:(wY:ℤ)=1048575:=by decide
  unfold c at cs;unfold u c;omega
 have un:u≠0:=by
  intro z
  rw[z,show spatialDegree (0:E)=0 by simp[spatialDegree]] at du
  omega
 have od:=A.nextOdd_ne
 have df:deg (∂ f)=2*deg (rationalOdd A.layer.next)+2*deg (planeMap A.G):=by
  have qeq:f=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw[qeq,ugO,uhJ,mul_zero,add_zero]
  change deg ((rationalOdd A.layer.next)^2*(planeMap A.G)^2)=_
  rw[uc8 (pow_ne_zero _ od) (pow_ne_zero _ gn),udA od,udA gn];rfl
 have dfn:∂ f≠0:=by
  have qeq:f=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw[qeq,ugO,uhJ,mul_zero,add_zero]
  exact mul_ne_zero (pow_ne_zero 2 od) (pow_ne_zero 2 gn)
 have back:∂ f*(b*u)=∂ (b*L₀)+(f*∂ (b*u)+∂ m*(b^2*W))+m*(b^2*∂ W):=by
  rw[way]
  linear_combination -(∂ (b*L₀)+f*∂ (b*u)+∂ m*(b^2*W))*CharTwo.two_eq_zero (R:=E)
 have main:deg (∂ f*(b*u))≤(h+4*a+8388608)/4:=by
  have ne:=mul_ne_zero dfn (mul_ne_zero bn un)
  rw[back] at ne ⊢
  refine cap_add (fun n=>cap_add ?_ (fun w=>cap_add ?_ ?_ w) n) ?_ ne
  ·intro d
   have en:b*L₀≠0:=by
    intro z
    exact d ((uh9 _).mpr ⟨0,by rw[z,zero_pow (by decide)]⟩)
   have nn:=right_ne_zero_of_mul en
   have rn:planeMap r≠0:=right_ne_zero_of_mul (show f*planeMap r≠0 by rw[←sq];exact pow_ne_zero _ nn)
   have rpol:r≠0:=fun z=>rn (by rw[z,map_zero])
   have gr:=u2V s 1 0 r rpol r2
   change 2*(r.natDegree:ℤ)+c≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at gr
   have gd0:=congrArg spatialDegree sq
   rw[udA nn,uc8 fn rn,fd,spatialDegree_algebraMap] at gd0
   have der:=ujh _ d
   rw[uc8 bn nn,bd] at der
   have le:2*o+2*t-c-11≤h:=le_trans (le_max_left _ _) (le_max_left _ _)
   unfold t at le
   omega
  ·intro d
   have dc:∂ (b*u)=planeMap ((D.Pj 2).comp (Polynomial.X^2)):=us8 s 2
   rw[uc8 fn (right_ne_zero_of_mul d),fd,dc,spatialDegree_algebraMap,ujX]
   have s2:=D.ulA 2
   change 2*(D.Pj 2).natDegree≤ D.W_F-2*2*1048575 at s2
   have w:=D.hWF_lo
   change 5242875≤D.W_F+1 at w
   have le:4*o+4*t-8-4*a≤h:=le_trans (le_max_right _ _) (le_max_left _ _)
   unfold t at le
   omega
  ·intro d
   have dd:deg (∂ m)=0:=by unfold m;rw[ufU,ue4.1,spatialDegree_algebraMap,natDegree_C];rfl
   rw[uc8 (left_ne_zero_of_mul d) (right_ne_zero_of_mul d),dd,uc8 (pow_ne_zero _ bn) wn,udA bn,bd]
   have le:2*deg (planeMap q*ud5 s q r)-8388608≤h:=le_trans (le_max_left _ _) (le_max_right _ _)
   omega
  ·intro _
   rw[uc8 mn (mul_ne_zero (pow_ne_zero 2 bn) nd),md,uc8 (pow_ne_zero _ bn) nd,udA bn,bd]
   have le:4*deg (∂ W)+4*a≤h:=le_trans (le_max_right _ _) (le_max_right _ _)
   omega
 rw[uc8 dfn (mul_ne_zero bn un),df,uc8 bn un,bd,du] at main
 change 4*o+4*c-4-4*j+8*deg (rationalOdd A.layer.next)≤h
 unfold o at *
 omega
theorem revLink79 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T) (qn:q≠0) (r:K[X])
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (W b:E) (wn:W≠0) (bn:b≠0) (bd:deg b=2*deg R)
 (flat:∂ b=0)
 (we:planeMap q*ud5 s q r=W^2*(planeMap (D.gj 2))^2)
 (gd:deg (planeMap A.G)=524288+(A.layer.den.natDegree:ℤ))
 (nd:∂ (ext W/ext b)≠0):
 let a:=((D.gj 2).natDegree:ℤ)
 let j:=deg A.layer.next
 let o:=j+2*(A.layer.den.natDegree:ℤ)
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let c:=max 0 (deg (planeValue s)-wY)
 c≤0∨4*o+4*c-4-4*j+8*deg (rationalOdd A.layer.next)≤max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*deg (planeMap q*ud5 s q r)-8388608) (4*deg (∂ (ext W/ext b))+4*a+8*deg R)):=by
 have ew:∂ (ext W/ext b)=ext (∂ W/b):=by
  rw[←map_div₀,uh8,uv7 W b bn,flat,mul_zero,add_zero]
  congr 1;field_simp
 rw[ew] at nd ⊢
 have dw:∂ W≠0:=by
  intro z;apply nd;rw[z,zero_div,map_zero]
 rw[uec jK _ (div_ne_zero dw bn),ufz dw bn,bd]
 have h:=revCap79 A qn r r2 W wn we gd dw
 dsimp only at h ⊢
 omega
def nrDy79 (t a c o j fo e rhs:ℤ):Prop:=
 c≤0∨4*o+4*c-4-4*j+8*fo≤max (max (2*o+2*t-c-11) (4*o+4*t-8-4*a)) (max (2*e-8388608) rhs)
def height {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   (max A.layer.num.natDegree A.layer.den.natDegree:ℤ)-A.layer.den.natDegree
noncomputable def distance {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   deg A.phi-(A.layer.den.natDegree:ℤ)+524288
def umA (c:Tag) (flag:Bool) (K₇ O L₇ A G₇ Y₀ R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    ujk c flag (G₇-Y₀) (R-T) x y u z V W
def ulN (c:Tag) (flag active:Bool) (K₇ O L₇ A G₇ Y₀ R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    unC c flag active (G₇-Y₀) (R-T) x y u z V U W
theorem ulNha79 {active:Bool} {K₇ O L₇ A G₇ Y₀ R T V U W:ℤ}
 (d:ulN .ha false active K₇ O L₇ A G₇ Y₀ R T V U W):
 umA .ha false K₇ O L₇ A G₇ Y₀ R T V W:=by
 obtain ⟨x,y,u,z,hx,hy,hu,hz,f⟩:=d
 simp only[unC,Bool.false_eq_true,if_false] at f
 exact ⟨x,y,u,z,hx,hy,hu,hz,f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩
structure Pass {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T) (r:K[X])
  (c:Tag) (v l:G):Prop where
 same:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l≤c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)
 lc72:deg l≤slit72 c (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
  ((D.gj 2).natDegree+2*deg R-deg (udG p q r)/2) (height A+deg R-distance A)
 atSite:∀ x:L,Loc c (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0 ∧ deg extra≤capDiffZ78 c flag (NativeAlphaData.bound4 D s) (distance A) ((deg (planeMap q*ud5 s q r)-deg (udG p q r))/2) (deg (udG p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R) ∧
  ∀ x:L,ulN c flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra)
 nr79:c=.nr→nrDy79 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (planeValue s)-wY))
  (deg A.layer.next+2*(A.layer.den.natDegree:ℤ)) (deg A.layer.next)
  (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r))
  (4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (udG p q r)+2*deg (planeMap q*ud5 s q r)-4*distance A)
 pb:c=.pb→2*deg v≤4*deg T+max
  (min (min (deg (udG p q r)-2) (deg (planeMap q*ud5 s q r)-2)) (if (deg (udG p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R)%4=2 then deg (udG p q r)-2 else deg (udG p q r)-4)-2*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))-2*deg R)
  (2*height A) ∧
  4*(deg v-deg R+1048576)≤max
   (highD671 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (planeValue s)-wY))
     (deg A.layer.next+2*(A.layer.den.natDegree:ℤ)) (deg A.layer.next)
     (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r))-4*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ)))
   (4*deg R+4*height A)
theorem native
  {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (tr:deg R=deg T+524288)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<533486):∃ c v l,Pass A r c v l:=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.ucc
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have gn:g≠0:=div_ne_zero en dn
 have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
 have rel:=utn s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:ud5 s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:udG p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 have eq:ext w=(ext (c*R))^2+ext g*ext J:=by unfold w;simp only[map_add,map_pow,map_mul]
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gu:ext g+ext (planeMap A.nu)≠0 →
   deg (ext g+ext (planeMap A.nu))≤
    height A:=by
  unfold height
  rw[←map_add]
  have form:g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den:=by
   unfold g e d
   simp only[NativeAlphaData.G,alphaG,map_add,map_mul]
   field_simp[show planeMap A.layer.den≠0 from dn]
   linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
  rw[form]
  intro n
  have vn:=(_root_.map_ne_zero ext).mp n
  have nl:planeMap (C A.gamma*A.layer.num)≠0:=
   fun z=> vn (by rw[z,zero_div])
  rw[uec jK _ vn,ufz nl dn,
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.layer.num)≤(C A.gamma).natDegree+A.layer.num.natDegree:=natDegree_mul_le
  rw[natDegree_C,zero_add] at m
  omega
 have rord (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
  unfold c
  rw[uiZ,zero_add]
 let U:=planeMap q*T/a
 let Z₀:=f*e*d*R/a
 let b:=(c*R)^2
 have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn Rn)
 have uu:U≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
 have zz:Z₀≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have ph:A.phi=d*R+e*T:=rfl
 have split:U+Z₀=g*J:=by
  unfold g J U Z₀
  rw[qe,ph]
  field_simp
  ring
 have rel₂:g*Z₀=U*(R/T):=by
  unfold g U Z₀
  rw[qe]
  field_simp
 have gf:g+R/T=A.phi/(d*T):=by
  unfold g
  rw[ph]
  field_simp
  ring
 have dg:distance A=deg (ext g+ext (R/T))+deg (ext R):=by
  rw[←map_add,gf,uec jK _ (div_ne_zero pn (mul_ne_zero dn Tn)),
    ufz pn (mul_ne_zero dn Tn),uc8 dn Tn,
    uec jK _ Rn]
  unfold d
  rw[spatialDegree_algebraMap]
  unfold distance
  omega
 have eb:=ne _ bb
 have qu:Quad (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext Z₀/ext b):=by
  refine ⟨ne _ gn,ne _ (div_ne_zero Rn Tn),div_ne_zero (ne _ wn) eb,
     div_ne_zero (ne _ (mul_ne_zero gn jn)) eb,div_ne_zero (ne _ uu) eb,
     div_ne_zero (ne _ zz) eb,?_,?_,?_⟩
  ·have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[←add_div,←map_add,wb,div_self eb]
  ·rw[←add_div,←map_add,split]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext Z₀),←map_mul,rel₂,map_mul]
 have t' :deg (ext R)=deg (ext T)+524288:=by
  rw[uec jK _ Rn,uec jK _ Tn,tr]
 obtain ⟨k,v,l,⟨flag,active,extra,en63,lim63,info⟩,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (ne _ Rn) (ne _ Tn)
  (ext_deriv (nu_low A)) gu (by unfold height;omega) tl rl (uABQ A) (uAVp A) t' dg
 have vc:=j.vc
 have ed:deg e=524288+(A.layer.den.natDegree:ℤ):=by
  unfold e planeMap
  rw[spatialDegree_algebraMap,A.G_degree bn qn q2 width]
  omega
 have gd:deg g=524288:=by
  unfold g
  rw[ufz en dn]
  have ddeg:deg d=A.layer.den.natDegree:=by unfold d planeMap;rw[spatialDegree_algebraMap]
  omega
 have lc72:=j.lc
 have xd:deg (ext w/ext b)=deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R:=by
  have cd:deg c=0:=by unfold c planeMap;rw[spatialDegree_algebraMap,natDegree_C];rfl
  have bd:deg b=2*deg R:=by
   unfold b
   rw[udA (mul_ne_zero cn Rn),uc8 cn Rn,cd,zero_add]
   rfl
  have ad:deg a=(D.gj 2).natDegree:=by unfold a planeMap;rw[spatialDegree_algebraMap]
  rw[ufz (ne _ wn) eb,uec jK _ wn,uec jK _ bb,bd,
    we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an,ad]
  omega
 have qd:height A-deg (ext g)+deg (ext (R/T))-deg (ext g+ext (R/T))=height A+deg R-distance A:=by
  rw[uec jK _ gn,gd,uec jK _ (div_ne_zero Rn Tn),ufz Rn Tn]
  rw[uec jK _ Rn] at dg
  clear * - dg tr;omega
 rw[xd,qd,show -(deg (udG p q r)/2-((D.gj 2).natDegree:ℤ)-2*deg R)=
   ((D.gj 2).natDegree:ℤ)+2*deg R-deg (udG p q r)/2 by omega] at lc72
 have lc:deg l≤k.limit (NativeAlphaData.bound4 D s) (distance A) (height A):=by
  rw[sub_add_cancel] at lc72
  exact lc72.trans (uDaz _ _ _ _)
 rw[uec jK _ Rn,uec jK _ Tn] at vc
 rw[sub_add_cancel] at lc72 lim63
 have gapZ78:deg (ext (g*J)/ext b)-deg (ext w/ext b)=((deg (planeMap q*ud5 s q r)-deg (udG p q r))/2):=by
  have gJ:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  have neG:=mul_ne_zero gn jn
  rw[ufz (ne _ neG) eb,ufz (ne _ wn) eb,uec jK _ neG,uec jK _ wn,
    gJ,ufz (mul_ne_zero (mul_ne_zero fn pn) en) an,uc8 (mul_ne_zero fn pn) en,uc8 fn pn,
    qe,ue,uc8 (mul_ne_zero fn (pow_ne_zero _ en)) (mul_ne_zero fn (pow_ne_zero _ pn)),
    uc8 fn (pow_ne_zero _ en),uc8 fn (pow_ne_zero _ pn),udA en,udA pn,
    we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an]
  omega
 have twiceX78:2*deg (ext w/ext b)=deg (udG p q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R:=by
  have kw:deg (udG p q r)=2*deg w+2*deg a:=by
   rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an];rfl
  clear * - kw xd
  omega
 rw[gapZ78,twiceX78] at lim63
 have both63 (x:L):Loc k (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) ∧
  ulN k flag active (ord x (ext (udG p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (ud5 s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra):=by
  have uo:=congrArg (fun a=> ord x (ext a)) ue
  have wo:=congrArg (fun a=> ord x (ext a)) we
  simp only[map_mul,map_pow] at uo wo
  rw[ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw[ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ wn),
   ord_pow x (ne _ an)] at wo
  have ge:ord x (ext g)=ord x (ext e)-ord x (ext d):=by
   unfold g
   rw[map_div₀,ord_div x (ne _ en) (ne _ dn)]
  have je:ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a):=by
   unfold J
   simp only[map_mul,map_div₀]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn)) (ne _ an),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn),ord_mul x (ne _ fn) (ne _ pn)]
  have bo:ord x (ext b)=2*ord x (ext R):=by
   unfold b
   rw[map_pow,ord_pow x (ne _ (mul_ne_zero cn Rn)),rord];rfl
  have Uo:ord x (ext U)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a):=by
   unfold U
   rw[qe,map_div₀,map_mul,map_mul,map_pow,ord_div x
     (mul_ne_zero (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn)) (ne _ an),
     ord_mul x (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn),
     ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en)]
   rfl
  have Zo:ord x (ext Z₀)=ord x (ext f)+ord x (ext e)+ord x (ext d)+ord x (ext R)-ord x (ext a):=by
   unfold Z₀
   simp only[map_div₀,map_mul]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
     ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
     ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
  have tri:=triangle qu.xn qu.yn one_ne_zero qu.base x
  rw[ord_one] at tri
  have tri' :=triangle qu.un qu.zn qu.yn qu.link x
  have newSite:=info x
  have site:=j.point x
  rw[ge,map_div₀,ord_div x (ne _ Rn) (ne _ Tn)] at site newSite
  let xx:=ord x (ext w/ext b)
  let yy:=ord x (ext (g*J)/ext b)
  let uu63:=ord x (ext U/ext b)
  let zz63:=ord x (ext Z₀/ext b)
  suffices rel63:2*xx=ord x (ext (udG p q r))-2*ord x (ext a)-4*ord x (ext R) ∧
    2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (ud5 s q r)))-2*ord x (ext a)-4*ord x (ext R) ∧
    uu63=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R) ∧
    zz63=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R) by
   obtain ⟨a₁,a₂,a₃,a₄⟩:=rel63
   exact ⟨⟨⟨xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,tri,tri',site⟩⟩,xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,newSite⟩
  dsimp only[xx,yy,uu63,zz63]
  refine ⟨?_,?_,?_,?_⟩
  ·rw[ord_div x (ne _ wn) eb,bo]
   omega
  ·rw[ord_div x (ne _ (mul_ne_zero gn jn)) eb,bo,map_mul,ord_mul x (ne _ gn) (ne _ jn),ge,je]
   omega
  ·rw[ord_div x (ne _ uu) eb,bo,Uo]
  rw[ord_div x (ne _ zz) eb,bo,Zo]
  ring
 have fee79:k=.nr→nrDy79 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (planeValue s)-wY))
  (deg A.layer.next+2*(A.layer.den.natDegree:ℤ)) (deg A.layer.next)
  (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r))
  (4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (udG p q r)+2*deg (planeMap q*ud5 s q r)-4*distance A):=by
  intro hk
  obtain ⟨dn,pay⟩:=j.pb.2 hk
  have bd:deg b=2*deg R:=by
   have cd:deg c=0:=by unfold c planeMap;rw[spatialDegree_algebraMap,natDegree_C];rfl
   unfold b;rw[udA (mul_ne_zero cn Rn),uc8 cn Rn,cd,zero_add];rfl
  have eq79:planeMap q*ud5 s q r=(g*J)^2*a^2:=by
   have eqg:g*J=f*A.phi*e/a:=by unfold g J;field_simp
   rw[qe,ue,eqg]
   field_simp
   <;> ring
  have cap:=revLink79 A qn r r2 (g*J) b (mul_ne_zero gn jn) bb bd
   (uhJ (c*R)) eq79 ed dn
  have ad:deg a=(D.gj 2).natDegree:=by unfold a planeMap;rw[spatialDegree_algebraMap]
  have yy:2*deg (ext (g*J)/ext b)=deg (planeMap q*ud5 s q r)-2*((D.gj 2).natDegree:ℤ)-4*deg R:=by
   have gj:=mul_ne_zero gn jn
   rw[ufz (ne _ gj) eb,uec jK _ gj,uec jK _ bb,bd,eq79,
     uc8 (pow_ne_zero _ gj) (pow_ne_zero _ an),udA gj,udA an,ad]
   ring
  have eqfee:4*deg v-4*((D.gj 2).natDegree:ℤ)-4*deg R+2*deg (udG p q r)+2*deg (planeMap q*ud5 s q r)-4*distance A=
      4*deg (∂ (ext (g*J)/ext b))+4*((D.gj 2).natDegree:ℤ)+8*deg R:=by
   clear * - pay twiceX78 yy qd
   omega
  rw[eqfee]
  exact cap
 refine ⟨k,v,l,⟨by rw[j.same];simp,j.vn,j.ln,vc,lc,lc72,fun x=>(both63 x).1,
   ⟨flag,active,extra,en63,lim63,fun x=>(both63 x).2⟩,fee79,?_⟩⟩
 intro hk
 have gap2Z78:2*(deg (ext (g*J)/ext b)-deg (ext w/ext b))≤deg (planeMap q*ud5 s q r)-deg (udG p q r):=by
  rw[gapZ78];omega
 rw[ufz (ne _ wn) eb,uec jK _ wn] at twiceX78 gap2Z78
 let hd:=highD671 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (max 0 (deg (planeValue s)-wY))
   (deg A.layer.next+2*(A.layer.den.natDegree:ℤ)) (deg A.layer.next)
   (deg (rationalOdd A.layer.next)) (deg (planeMap q*ud5 s q r))
 have ad671:deg a=(D.gj 2).natDegree:=by unfold a planeMap;rw[spatialDegree_algebraMap]
 have bd671:deg b=2*deg R:=by
  have cd:deg c=0:=by unfold c planeMap;rw[spatialDegree_algebraMap,natDegree_C];rfl
  unfold b;rw[udA (mul_ne_zero cn Rn),uc8 cn Rn,cd,zero_add];rfl
 have bdext:deg (ext b)=2*deg R:=(uec jK _ bb).trans bd671
 have dx671:∂ (ext w/ext b)≠0→deg (∂ (ext w/ext b))≤(hd-4*deg a-8*deg R)/4:=by
  rw[dlextra qu.base]
  intro dn
  have eq671:planeMap q*ud5 s q r=(g*J)^2*a^2:=by
   have eqg:g*J=f*A.phi*e/a:=by unfold g J;field_simp
   rw[qe,ue,eqg]
   field_simp
   <;> ring
  have cap:=link671 A qn r r2 (g*J) b (mul_ne_zero gn jn) bb bd671
    (uhJ (c*R)) eq671 ed dn
  change 4*deg (∂ (ext (g*J)/ext b))+4*((D.gj 2).natDegree:ℤ)+8*deg R≤hd at cap
  clear * - cap ad671;omega
 have bound:=j.pb.1 hk _ dx671
 rw[uec jK _ Tn,ufz (ne _ wn) eb,
    ufz (ne _ uu) eb,uec jK _ wn,uec jK _ uu,
    uec jK _ gn,uec jK _ (div_ne_zero Rn Tn),
    ufz Rn Tn] at bound
 have ud:deg U=deg A.layer.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[ufz (mul_ne_zero (nz _ qn) Tn) an,uc8 (nz _ qn) Tn,congrArg spatialDegree qe,
   uc8 fn (pow_ne_zero _ en),udA en]
  rfl
 rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an]
 rw[we,uc8 (pow_ne_zero _ wn) (pow_ne_zero _ an),udA wn,udA an] at twiceX78 gap2Z78
 constructor
 ·clear * - bound ed gd ud tr gap2Z78 twiceX78
  split <;> omega
 change 4*(deg v-deg R+1048576)≤max (hd-4*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))) (4*deg R+4*height A)
 clear * - bound ed gd ud tr bdext
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpNative60
