import ProximityPrize.SubmissionBinaryLower.BetaKOne42

set_option Elab.async false
section Batch68CpNative60
set_option linter.all false

section UnitCpIdentity60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
 exact Or.inr (by simpa using general_ord_add_lower x a v w)
theorem At.plus (v:At x f i) (w:Ge x g j) (lt:i< j):At x (f+g) i:=by
 by_cases z:g=0
 ·rwa [z,add_zero]
 have a:=ord_add_of_lt x v.1 z ((v.2.trans_lt lt).trans_le (w.low z))
 exact ⟨a.1,a.2.trans v.2⟩
theorem Ge.raise (n:ℕ) (v:Ge x (f^n) i)
 (cond:∀ b:ℤ,i≤n*b→j≤b):Ge x f j:=by
 by_cases a:f=0
 ·exact Or.inl a
 exact Or.inr (cond _ (by rw[←ord_pow _ a];exact v.low (pow_ne_zero _ a)))
theorem Ge.diff (v:Ge x f i) (m:j≤ i-1∨j≤0∧0 ≤ i):Ge x (∂ f) j:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (rationalDerivative_square (0:Q)))
 have d:=rational_derivative_lower_order x n a
 have t:=v.low n
 right
 omega
theorem At.even (v:At x f i) (d:Ge x (∂ f) i):i%2=0:=by
 by_contra bad
 have p:=rational_derivative_odd_order x v.1 (by have:=v.2;omega)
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
theorem dd (v:Q):∂ (∂ v)=0:=rationalDerivative_square (rationalOdd v)
theorem dlprod {v w:Q} (a:v≠0) (b:w≠0):dl (v*w)=dl v+dl w:=by
 unfold dl
 rw[rationalDerivative_mul]
 field_simp
theorem dld {v:Q} (a:v≠0):∂ (dl v)=dl v^2:=by
 unfold dl
 rw[rationalDerivative_div _ _ a,dd,zero_mul,zero_add,div_pow,pow_two,pow_two]
theorem dlzero {v:Q} (a:v≠0):dl v=0↔∂ v=0:=by
 unfold dl;rw[div_eq_zero_iff];exact or_iff_left a
theorem d1:∂ (1:Q)=0:=(rational_derivative_eq_zero_iff_square _).mpr ⟨1,by simp⟩
theorem dlextra {v w:Q} (h:v+w=1):∂ v=∂ w:=by
 have t:=congrArg rationalDerivative h
 rw[rationalDerivative_add,d1] at t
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
 have t:dl (g+h)=∂ g/(g+h)+∂ h/(g+h):=by unfold dl;rw[rationalDerivative_add,add_div]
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
  rw[dld (mul_ne_zero r.xn r.un),s,div_pow,rationalDerivative_div _ _ r.fn,dd,zero_mul,
   zero_add,rationalDerivative_add] at a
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpIdentity60

section UnitCpOrder60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
 exact rational_derivative_lower_order _ h.1 v
theorem gdiv (v:Ge q a i) (w:At q b j):Ge q (a/b) (i-j):=by
 by_cases u:a=0
 ·left;rw[u,zero_div]
 right;rw[ord_div _ u w.1,w.2];exact sub_le_sub (v.low u) le_rfl
theorem lowL (v:At q a i):Ge q (dl a) (-(i%2)):=
 (gdiv (lowD v) v).weak (by omega)
theorem lowSum (v:Ge q a i) (w:Ge q b j) (h:c=a+b) (cn:c≠0):
 i≤ord q c∨j≤ord q c:=by
 have l:=general_ord_add_lower q (show a+b≠0 by rwa [←h]) v w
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
 have ueq:∂ u=∂ y+∂ z:=by rw[←r.link,rationalDerivative_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpOrder60

section UnitCpLift60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
 rw[rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero]
theorem dlmax (v:Q) (nz:v≠0) (nd:∂ v≠0):deg (dl v)≤0:=by
 unfold dl
 rw[spatialDegree_div nd nz]
 have l:=rational_derivative_spatial_degree_le _ nd
 omega
namespace Quad
variable {g h x y u z:FractionRing F[X]} {m n i j k l:ℤ}
variable (r:Quad g h x y u z)
include r
theorem hf (flat:∂ h=0):mix g h x u=dl (x*u):=by rw[mix,flat,zero_div,add_zero]
theorem both (dg:∂ g=0) (dh:∂ h=0):dl u=dl y:=by
 have e:=r.lu
 have a:∂ (g+h)=0:=by rw[rationalDerivative_add,dg,dh,zero_add]
 rwa [(dlzero r.fn).mpr a,(dlzero r.gn).mpr dg,add_zero,add_zero] at e
theorem lift (dg:∂ g=0) (dh:∂ h=0) (dx:∂ x=0):
 ∃ g₁ h₁ x₁ y₁ u₁ z₁:Q,Quad g₁ h₁ x₁ y₁ u₁ z₁ ∧
  g=g₁^2∧h=h₁^2∧x=x₁^2∧y=y₁^2∧u=u₁^2∧z=z₁^2:=by
 have dy:∂ y=0:=(dlextra r.base).symm.trans dx
 have du:∂ u=0:=(dlzero r.un).mp ((r.both dg dh).trans ((dlzero r.yn).mpr dy))
 have dz:∂ z=0:=by rw[←r.link,rationalDerivative_add,du,zero_add] at dy;exact dy
 obtain ⟨g₁,ag⟩:=(rational_derivative_eq_zero_iff_square g).mp dg
 obtain ⟨h₁,ah⟩:=(rational_derivative_eq_zero_iff_square h).mp dh
 obtain ⟨x₁,ax⟩:=(rational_derivative_eq_zero_iff_square x).mp dx
 obtain ⟨y₁,ay⟩:=(rational_derivative_eq_zero_iff_square y).mp dy
 obtain ⟨u₁,au⟩:=(rational_derivative_eq_zero_iff_square u).mp du
 obtain ⟨z₁,az⟩:=(rational_derivative_eq_zero_iff_square z).mp dz
 refine ⟨g₁,h₁,x₁,y₁,u₁,z₁,⟨snz ag r.gn,snz ah r.hn,snz ax r.xn,snz ay r.yn,
  snz au r.un,snz az r.zn,sqinj ?_,sqinj ?_,sqinj ?_⟩,ag,ah,ax,ay,au,az⟩
 ·rw[add_pow_char _ _ 2,←ax,←ay,one_pow,r.base]
 ·rw[add_pow_char _ _ 2,←au,←az,←ay,r.link]
 ·rw[mul_pow,mul_pow,←az,←ag,←au,←ah,r.ratio]
theorem qdeg (rG:deg g=524288) (dY dU:ℤ)
  (yr:deg y=dY) (ur:deg u=dU):
 deg (g+h)=dY+524288-dU:=by
 have p:=congrArg spatialDegree r.line
 rw[spatialDegree_mul r.yn r.gn,spatialDegree_mul r.un r.fn,rG,yr,ur] at p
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
  rw[spatialDegree_div a r.fn]
  have h:=ch a
  omega
 have cap:=Companion32.cap_add low₁ low₂ mn
 change deg (mix g h x u)≤(m-d)/2 at cap
 omega
end Quad
end Cp60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpLift60

section UnitCpSignal60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32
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
 | .pb=>u%2=0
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
structure Pick (c:Tag) (g h x y u z R T v l:ℤ):Prop where
 old:c.zero=true→c.route.point g (y-g+2*R) (x+2*R) R T v
 new:c.extra g h x y u z v l
 prod:c=.np→R+T-(R+T)%2≤v
 quo:c=.nr→g-g%2≤v
structure Choice (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ) (c:Tag) (v l:Q):Prop where
 same:c.zero=enabled
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap (n/2+2*deg T) m (deg R)
 lc:deg l≤c.limit (n+2097152) d m
 point:∀ t:F,Pick c (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z)
  (ord t R) (ord t T) (ord t v) (ord t l)
 pb:c=.pb→deg v≤2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g)
def cap63 (c:Tag) (flag:Bool) (b d:ℤ):ℤ:=match c with
 | .four => if flag then max 0 ((b-4*d+28)/16) else 0
 | _ => 0
def detail63 (c:Tag) (flag:Bool) (g h x y u z v w:ℤ):Prop:=match c with
 | .eight => u%4=0 ∧ z%4=0
 | .four => u%4=0 ∧ z%4=0 ∧
    (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
     else g%8=0 ∧ x%8=0 ∧ y%8=0 ∧ ULow (x/4) (y/4) (u/4) (z/4) w)
 | .ha => if flag then ULow (x/2) (y/2) (u/2) (z/2) w
    else u%4=0 ∧ g-z+x-2*((x/2)%2)≤v ∧ g-z+y-2*((y/2)%2)≤v ∧ g-2*((z/2)%2)≤v
 | _ => True
def detail64 (c:Tag) (flag active:Bool) (g h x y u z v l w:ℤ):Prop:=match c with
 | .eight => u%4=0 ∧ z%4=0 ∧
    (if active then g-g%8≤l ∧
      (if flag then MixOrd (g/4) (h/4) (x/4) (y/4) (u/4) (z/4) w
       else (x+u)%8=0 ∧ g-z-4*((x/4)%2)≤l ∧ g-z+y-x-4*((y/4)%2)≤l)
     else g%8=0)
 | _ => detail63 c flag g h x y u z v w
def Auxiliary63 (c:Tag) (g h x y u z v l:Q) (n d:ℤ):Prop:=
 ∃ (flag active:Bool) (w:Q),w≠0 ∧ deg w≤cap63 c flag (n+2097152) d ∧
  ∀ t:F,detail64 c flag active (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t v) (ord t l) (ord t w)
theorem plain63 {c:Tag} {g h x y u z v l:Q} {n d:ℤ}
 (ne:c≠.four ∧ c≠.eight ∧ c≠.ha):Auxiliary63 c g h x y u z v l n d:=by
 refine ⟨false,false,1,one_ne_zero,?_,?_⟩<;>cases c<;>simp_all [cap63,detail64,detail63,spatialDegree]
def Chosen (enabled:Bool) (g h x y u z R T:Q) (n d m:ℤ):Prop:=
 ∃ c v l,Auxiliary63 c g h x y u z v l n d ∧ Choice enabled g h x y u z R T n d m c v l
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpSignal60

section UnitCpFirst60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32 Quad
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
theorem bound64 (r:Quad g h x y u z) (rel:R*T=h*T^2) (tn:T≠0)
 (nh:∂ h≠0) (du:∂ u=0) (gc:∂ g≠0→deg (∂ g)≤m):
 deg (∂ (R*T))≤2*deg T+max (deg x+deg g-deg u) (m+deg h-deg g):=by
 have dz:=congrArg rationalDerivative r.link
 rw[rationalDerivative_add,du,zero_add,←dlextra r.base] at dz
 have dh:=congrArg rationalDerivative r.ratio
 rw[rationalDerivative_mul,rationalDerivative_mul,du,zero_mul,zero_add,dz] at dh
 have degz:=congrArg spatialDegree r.ratio
 rw[spatialDegree_mul r.zn r.gn,spatialDegree_mul r.un r.hn] at degz
 have step:deg (u*∂ h)≤max (deg x+deg g) (deg z+m):=by
  have ne:=mul_ne_zero r.un nh
  rw[←dh] at ne ⊢
  refine cap_add ?_ ?_ ne
  ·intro t
   have dx:=left_ne_zero_of_mul t
   rw[spatialDegree_mul dx r.gn]
   have dx' :=rational_derivative_spatial_degree_le _ dx
   omega
  intro t
  have dg:=right_ne_zero_of_mul t
  rw[spatialDegree_mul r.zn dg]
  have dg' :=gc dg
  omega
 rw[spatialDegree_mul r.un nh] at step
 rw[rel,ds,spatialDegree_mul nh (pow_ne_zero _ tn),spatialDegree_pow tn]
 omega
theorem product (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (nh:∂ h≠0)
 (nb:∂ ν≠0→deg (∂ ν)≤0) (gc:∂ g≠0→deg (∂ g)≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n):
 Chosen en g h x y u z R T n d m:=by
 have rel:R*T=h*T^2:=by rw[rt];field_simp
 have dn:∂ (R*T)≠0:=by rw[rel,ds];exact mul_ne_zero nh (pow_ne_zero _ tn)
 have cap:deg (∂ (R*T))≤(n/2+2*deg T)/2:=by
  have c:=product_degree39 R T ν n tn nb td rd dn
  omega
 have lo (t:F):ord t R+ord t T-(ord t R+ord t T)%2≤ord t (∂ (R*T)):=by
  rw[←ord_mul t rn tn]
  exact rational_derivative_lower_order t (mul_ne_zero rn tn) dn
 cases en
 ·refine ⟨.np,_,1,plain63 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],trivial,fun _=>lo t,by simp⟩
 by_cases du:∂ u=0
 ·refine ⟨.pb,_,1,plain63 (by simp),⟨rfl,dn,one_ne_zero,cap,by simp[Tag.limit,spatialDegree],?_,fun _=>bound64 r rel tn nh du gc⟩⟩
  intro t;exact ⟨fun _=>lo t,flat_order r.un du t,by simp,by simp⟩
 refine ⟨.pa,_,_,plain63 (by simp),⟨rfl,dn,div_ne_zero du r.un,cap,dlmax _ r.un du,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b,c⟩:=r.uLow (r.here t) du
 exact ⟨fun _=>lo t,⟨a,b,c⟩,by simp,by simp⟩
theorem bothActive (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0) (dh:∂ h=0) (ng:∂ g≠0)
 (gc:deg (∂ g)≤m):
 Chosen en g h x y u z R T n d m:=by
 have hg (t:F):ord t g-(ord t g)%2≤ord t (∂ g):=rational_derivative_lower_order t r.gn ng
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
  ·refine ⟨.nr,_,1,plain63 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
   intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,fun _=>hg t⟩
  refine ⟨.qb,_,1,plain63 (by simp),⟨rfl,ng,one_ne_zero,gc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t;exact ⟨fun _=>⟨pn t,hg t⟩,⟨ph t,low t⟩,by simp,by simp⟩
 have mu:dl (x*u)≠0:=(r.hf dh) ▸ mf
 have uc:=dlmax _ (mul_ne_zero r.xn r.un) (mt (dlzero (mul_ne_zero r.xn r.un)).mpr mu)
 have low (t:F): -((ord t x+ord t u)%2)≤ord t (dl (x*u)) ∧
   MixOrd (ord t g) (ord t h) (ord t x) (ord t y) (ord t u) (ord t z) (ord t (dl (x*u))):=by
  refine ⟨(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mf
 cases en
 ·refine ⟨.nq,1,dl (x*u),plain63 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],uc,?_,by simp⟩⟩
  intro t;exact ⟨by simp[Tag.zero],⟨ph t,low t⟩,by simp,by simp⟩
 refine ⟨.qa,_,dl (x*u),plain63 (by simp),⟨rfl,ng,mu,gc,uc,?_,by simp⟩⟩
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
  refine ⟨.nq,1,dl (x*u),plain63 (by simp),⟨rfl,one_ne_zero,mu,by simp[Tag.route,Route.cap,spatialDegree],t0,?_,by simp⟩⟩
  intro t
  refine ⟨by simp[Tag.zero],⟨flat_order r.hn dh t,(lowL ((r.here t).ax.prod (r.here t).au)).low mu,?_⟩,by simp,by simp⟩
  rw[←r.hf dh]
  exact r.mixLow (r.here t) mn
 refine ⟨.lg,dl y,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,yl,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=r.yLow (r.here t) yn
 have eq:=flat_order r.gn dg t
 exact ⟨fun _=>⟨eq,by omega,by omega⟩,trivial,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpFirst60

section UnitCpSecond60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
theorem stationary63 {g h x y u z:Q} (r:Quad g h x y u z)
    (dh:∂ h=0) (du:∂ u=0) (ng:∂ g≠0) (q:F):
 let gord:=ord q g
 let xord:=ord q x
 let yord:=ord q y
 let zord:=ord q z
 gord-zord+xord-xord%2≤ord q (∂ g) ∧ gord-zord+yord-yord%2≤ord q (∂ g) ∧ gord-zord%2≤ord q (∂ g):=by
 have ab:=congrArg rationalDerivative r.ratio
 rw[rationalDerivative_mul,rationalDerivative_mul,dh,du,zero_mul,mul_zero,add_zero] at ab
 have eq:∂ z*g=z*∂ g:=(eq_neg_of_add_eq_zero_left ab).trans (CharTwo.neg_eq _)
 have zn:∂ z≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero r.zn ng)
 have yz:∂ y=∂ z:=by rw[←r.link,rationalDerivative_add,du,zero_add]
 have xz:∂ x=∂ z:=(dlextra r.base).trans yz
 have xo:=rational_derivative_lower_order q r.xn (xz ▸ zn)
 have yo:=rational_derivative_lower_order q r.yn (yz ▸ zn)
 have zo:=rational_derivative_lower_order q r.zn zn
 have pr:=congrArg (ord q) eq
 rw[ord_mul q zn r.gn,ord_mul q r.zn ng] at pr
 rw[xz] at xo
 rw[yz] at yo
 dsimp only
 omega
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
private theorem derivative_root41 {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤ u) (u0:0≤ u)
  (low: ∃ h:Q,deg (ν+h^4)<4) (ve:g=V^2) (dv: ∂ V≠0):
  deg ((∂ V)^2)≤ u+3:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl: ∂ L=∂ V:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have form:L^2=(g+ν)+(ν+h^4):=by
  unfold L
  rw[add_pow_char _ _ 2,←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^2)≤ u+3:=by
  have n:=pow_ne_zero 2 ln
  rw[form] at n ⊢
  exact cap_add (fun z=> by have:=gu z;omega) (fun _=> by omega) n
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ dv)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_pow dv]
 omega
theorem derivative_ratio52 {R T ν U:Q} {n:ℤ} (tn:T≠0)
  (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ue:R/T=U^4) (du: ∂ U≠0):
  deg ((∂ U)^4*T^2)≤(n/2+2*deg T)/2+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=U+h^2
 have dl: ∂ L=∂ U:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply du;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rn tn]
  have h:=rd.resolve_left rn
  omega
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ du)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_mul (pow_ne_zero _ du) (pow_ne_zero _ tn),spatialDegree_pow du,spatialDegree_pow tn]
 omega
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
include s ag ah ax ay au az rt rn tn
theorem flatH (dh:∂ h₁=0) (ng:∂ g₁≠0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m) (low: ∃ b:Q,deg (ν+b^4)<4):
 Chosen true g h x y u z R T n d m:=by
 have vc:=derivative_root41 gu m0 low ag ng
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
  refine ⟨.hb,_,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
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
  ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order s.un du t
   obtain ⟨a,b,c⟩:=stationary63 s dh du ng t
   simp only[detail64,detail63,Bool.false_eq_true,if_false,ag,ax,ay,az,au,ord_pow t s.gn,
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpSecond60

section UnitCpTilt60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
open Quad
variable {g₁ h₁ x₁ y₁ u₁ z₁:FractionRing F[X]}
variable (s:Quad g₁ h₁ x₁ y₁ u₁ z₁)
 (ag:g=g₁^2) (ah:h=h₁^2) (ax:x=x₁^2) (ay:y=y₁^2) (au:u=u₁^2) (az:z=z₁^2)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
private theorem derivative64 {g ν V:Q} {u:ℤ}
  (gu:g+ν≠0→deg (g+ν)≤u) (u0:0≤u)
  (low: ∃ h:Q,deg (ν+h^8)<8) (ve:g=V^4) (dv:∂ V≠0):
  deg ((∂ V)^4)≤u+7:=by
 obtain ⟨h,hh⟩:=low
 let L:=V+h^2
 have dl:∂ L=∂ V:=by unfold L;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have ln:L≠0:=by
  intro z;apply dv;rw[←dl,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have form:L^4=(g+ν)+(ν+h^8):=by
  unfold L
  rw[show (V+h^2)^4=V^4+(h^2)^4 from add_pow_char_pow _ _ 2 2,
   ←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
 have cap:deg (L^4)≤u+7:=by
  have n:=pow_ne_zero 4 ln
  rw[form] at n ⊢
  exact cap_add (fun z=>by have:=gu z;omega) (fun _=>by omega) n
 have bound:=rational_derivative_spatial_degree_le L (dl ▸ dv)
 rw[dl] at bound
 rw[spatialDegree_pow ln] at cap
 rw[spatialDegree_pow dv]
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
  rw[spatialDegree_mul tn ly]
  omega
 refine ⟨.tilt,_,dl y₁,plain63 (by simp),⟨rfl,mul_ne_zero tn ly,ly,vc,lc,?_,by simp⟩⟩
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
   ·refine ⟨false,false,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
    intro t
    have e:=half63 t
    have f:=flat_order b.gn g0 t
    simp only[detail64,Bool.false_eq_true,if_false]
    omega
   simp only[Tag.limit,spatialDegree,map_one,RatFunc.intDegree_one]
   omega
  have eg:g=g₂^4:=by rw[ag,fg,←pow_mul]
  have bd:=derivative64 gu m0 low eg g0
  refine ⟨.eight,R,(∂ g₂)^4,?_,⟨rfl,rn,pow_ne_zero _ g0,le_rfl,bd,pick _,by simp⟩⟩
  by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·have nf:∂ (x₂*u₂)=0:=(dlzero (mul_ne_zero b.xn b.un)).mp ((b.hf dz).symm.trans mf)
   refine ⟨false,true,1,one_ne_zero,by simp[cap63,spatialDegree],?_⟩
   intro t
   have f:=flat_order (mul_ne_zero b.xn b.un) nf t
   rw[ord_mul t b.xn b.un] at f
   obtain ⟨c₁,c₂⟩:=b.mixG (b.here t) mf g0
   have h₀:=rational_derivative_lower_order t b.gn g0
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   simp only[detail64,Bool.false_eq_true,if_false,if_true,ord_pow t g0,q1,q3,q4,q5,q6]
   omega
  have mu:dl (x₂*u₂)≠0:=(b.hf dz) ▸ mf
  have lim:=dlmax _ (mul_ne_zero b.xn b.un) (mt (dlzero (mul_ne_zero b.xn b.un)).mpr mu)
  refine ⟨true,true,_,mu,lim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have h₀:=rational_derivative_lower_order t b.gn g0
  simp only[detail64,if_true,ord_pow t g0,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw[←b.hf dz]
  convert b.mixLow (b.here t) mf using 1<;>first | rfl | omega
 have vc:=derivative_ratio52 tn td rd low eq dz
 have vn:=mul_ne_zero (pow_ne_zero 4 dz) (pow_ne_zero 2 tn)
 refine ⟨.four,_,1,?_,⟨rfl,vn,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
 ·by_cases mf:mix g₂ h₂ x₂ u₂=0
  ·obtain ⟨gflat,xflat,yflat⟩:=(b.vanish mf).resolve_left (fun a=> dz a.1)
   have du:∂ u₂≠0:=by
    intro d0
    have iz:∂ z₂=0:=by rw[←b.link,rationalDerivative_add,d0,zero_add] at yflat;exact yflat
    have t:=congrArg rationalDerivative b.ratio
    rw[rationalDerivative_mul,rationalDerivative_mul,iz,d0,gflat,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at t
    exact mul_ne_zero b.un dz t.symm
   refine ⟨false,false,_,div_ne_zero du b.un,dlmax _ b.un du,?_⟩
   intro t
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
   obtain ⟨a₁,a₂,a₃⟩:=b.uLow (b.here t) du
   have A:=flat_order b.gn gflat t
   have X₁:=flat_order b.xn xflat t
   have Y₁:=flat_order b.yn yflat t
   simp only[detail64,detail63,Bool.false_eq_true,if_false,q1,q3,q4,q5,q6]
   refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
   have l:ULow (ord t x₂) (ord t y₂) (ord t u₂) (ord t z₂) (ord t (dl u₂)):=⟨a₁,a₂,a₃⟩
   convert l using 1<;> first | rfl | omega
  have hlim:deg (mix g₂ h₂ x₂ u₂)≤max 0 ((n+2097152-4*d+28)/16):=by
   have eqg:g+h=(g₂+h₂)^4:=by
    rw[ag,ah,fg,fh,←pow_mul,←pow_mul]
    exact (add_pow_char_pow _ _ 2 2).symm
   rw[eqg,spatialDegree_pow b.fn] at dd
   have conv:=vc
   rw[spatialDegree_mul (pow_ne_zero 4 dz) (pow_ne_zero 2 tn),
    spatialDegree_pow dz,spatialDegree_pow tn] at conv
   refine cap_add (fun e=>(dlmax _ (mul_ne_zero b.xn b.un)
     (mt (dlzero (mul_ne_zero b.xn b.un)).mpr e)).trans (le_max_left _ _)) ?_ mf
   intro _
   rw[spatialDegree_div dz b.fn]
   omega
  refine ⟨true,false,_,mf,hlim,?_⟩
  intro t
  obtain ⟨q1,q2,q3,q4,q5,q6⟩:=half63 t
  have e:=b.mixLow (b.here t) mf
  simp only[detail64,detail63,if_true,q1,q2,q3,q4,q5,q6]
  refine ⟨by omega,by omega,?_⟩
  convert e using 1<;>omega
 intro t
 obtain ⟨a1,a2,a3,a4⟩:=old t
 have e:=oo t
 have f:=rational_derivative_lower_order t b.hn dz
 refine ⟨fun _=>⟨by omega,by omega,by omega,?_,a1,by omega,by omega⟩,a4,by simp,by simp⟩
 rw[ord_mul t (pow_ne_zero _ dz) (pow_ne_zero _ tn),ord_pow t dz,ord_pow t tn]
 omega
end Cp60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpTilt60

section UnitCpEven60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32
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
  have l:=square_degree39 R T ν h₁ n tn td rd low (rt.symm.trans ah) dh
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
  refine ⟨.eb,_,1,plain63 (by simp),⟨rfl,nz,one_ne_zero,vc,by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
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
  rw[ag,ah,←add_pow_char _ _ 2,spatialDegree_pow s.fn];rfl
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
  rw[spatialDegree_div c tn]
  have:=rd.resolve_left c
  omega
 have ch:∂ h₁≠0→2*deg (∂ h₁)≤m+n/4-deg T:=by
  rw[spatialDegree_mul tn dh] at vc
  omega
 have lc:deg (mix g₁ h₁ x₁ u₁)≤(m+(n+2097152)/4-d)/2:=by
  have cc:=s.mix_cap _ _ df ch fs mf
  omega
 refine ⟨.ea,_,_,plain63 (by simp),⟨rfl,nz,mf,vc,lc,?_,by simp⟩⟩
 intro t
 obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
 exact ⟨fun _=>old t,⟨a,s.mixLow b mf⟩,by simp,by simp⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitCpEven60

section UnitCpCuts60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
open Companion32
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
   rw[rationalDerivative_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at dg ⊢
  refine cap_add ?_ (fun n=>(nb n).trans m0) dg
  intro n
  refine le_trans (rational_derivative_spatial_degree_le _ n) ((sub_le_self _ (by decide:(0:ℤ)≤1)).trans (gu ?_))
  intro z;apply n;rw[z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 by_cases dh:∂ h=0
 case neg=>exact product r en rt rn tn dh nb gc td rd
 by_cases dg:∂ g=0
 case neg=>exact bothActive r en rt rn tn dh dg (gc dg)
 by_cases dx:∂ x=0
 case neg=>exact pure r dg dh dx en
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=r.lift dg dh dx
 cases en
 ·refine ⟨.ns,1,1,plain63 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.route,Route.cap,spatialDegree],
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
 obtain ⟨p,q,r⟩:=ord_triangle_of_add t an bn cn eq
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open Companion32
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
open Companion32
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem grade_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
 (∑ x∈set,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x) (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x) (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem grade_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCpCuts60

section UnitCpNative60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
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
def height {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   (max A.layer.num.natDegree A.layer.den.natDegree:ℤ)-A.layer.den.natDegree
noncomputable def distance {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   deg A.phi-(A.layer.den.natDegree:ℤ)+524288
def BonusSite63 (c:Tag) (flag:Bool) (K₇ O L₇ A G₇ Y₀ R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    detail63 c flag (G₇-Y₀) (R-T) x y u z V W
def BonusSite64 (c:Tag) (flag active:Bool) (K₇ O L₇ A G₇ Y₀ R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    detail64 c flag active (G₇-Y₀) (R-T) x y u z V U W
structure Pass {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T) (r:K[X])
  (c:Tag) (v l:G):Prop where
 same:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l≤c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)
 atSite:∀ x:L,Loc c (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0 ∧ deg extra≤cap63 c flag (NativeAlphaData.bound4 D s) (distance A) ∧
  ∀ x:L,BonusSite64 c flag active (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra)
 pb:c=.pb→2*deg v≤4*deg T+max
  (deg (nativeDeterminantValue p q r)-2*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))-2*deg R)
  (2*height A)
theorem native
  {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (tr:deg R=deg T+524288)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261):∃ c v l,Pass A r c v l:=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.g2_ne_zero
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have gn:g≠0:=div_ne_zero en dn
 have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
 have rel:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:nativeShiftedQuotient s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:nativeDeterminantValue p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> native_determinant_nonzero s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [spatialDegree_extend jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[spatialDegree_extend jK _ zero]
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
  rw[spatialDegree_extend jK _ vn,spatialDegree_div nl dn,
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.layer.num)≤(C A.gamma).natDegree+A.layer.num.natDegree:=natDegree_mul_le
  rw[natDegree_C,zero_add] at m
  omega
 have rord (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
  unfold c
  rw[extended_constant_order,zero_add]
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
  rw[←map_add,gf,spatialDegree_extend jK _ (div_ne_zero pn (mul_ne_zero dn Tn)),
    spatialDegree_div pn (mul_ne_zero dn Tn),spatialDegree_mul dn Tn,
    spatialDegree_extend jK _ Rn]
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
  rw[spatialDegree_extend jK _ Rn,spatialDegree_extend jK _ Tn,tr]
 obtain ⟨k,v,l,⟨flag,active,extra,en63,lim63,info⟩,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (ne _ Rn) (ne _ Tn)
  (ext_deriv (nu_low A)) gu (by unfold height;omega) tl rl (nu_split39 A) (nu_split52 A) t' dg
 have vc:=j.vc
 have lc:=j.lc
 rw[spatialDegree_extend jK _ Rn,spatialDegree_extend jK _ Tn] at vc
 rw[sub_add_cancel] at lc lim63
 have both63 (x:L):Loc k (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) ∧
  BonusSite64 k flag active (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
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
  suffices rel63:2*xx=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)-4*ord x (ext R) ∧
    2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (nativeShiftedQuotient s q r)))-2*ord x (ext a)-4*ord x (ext R) ∧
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
 refine ⟨k,v,l,⟨by rw[j.same];simp,j.vn,j.ln,vc,lc,fun x=>(both63 x).1,
   ⟨flag,active,extra,en63,lim63,fun x=>(both63 x).2⟩,?_⟩⟩
 intro hk
 have bound:=j.pb hk
 rw[spatialDegree_extend jK _ Tn,spatialDegree_div (ne _ wn) eb,
    spatialDegree_div (ne _ uu) eb,spatialDegree_extend jK _ wn,spatialDegree_extend jK _ uu,
    spatialDegree_extend jK _ gn,spatialDegree_extend jK _ (div_ne_zero Rn Tn),
    spatialDegree_div Rn Tn] at bound
 have ed:deg e=524288+(A.layer.den.natDegree:ℤ):=by
  unfold e planeMap
  rw[spatialDegree_algebraMap,A.G_degree bn qn q2 width]
  omega
 have gd:deg g=524288:=by
  unfold g
  rw[spatialDegree_div en dn]
  have ddeg:deg d=A.layer.den.natDegree:=by unfold d planeMap;rw[spatialDegree_algebraMap]
  omega
 have ud:deg U=deg A.layer.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[spatialDegree_div (mul_ne_zero (nz _ qn) Tn) an,spatialDegree_mul (nz _ qn) Tn,congrArg spatialDegree qe,
   spatialDegree_mul fn (pow_ne_zero _ en),spatialDegree_pow en]
  rfl
 rw[we,spatialDegree_mul (pow_ne_zero _ wn) (pow_ne_zero _ an),spatialDegree_pow wn,spatialDegree_pow an]
 clear * - bound ed gd ud tr
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCpNative60
end Batch68CpNative60

section Batch68BetaInfinity48
set_option linter.all false

section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
open scoped Classical BigOperators
structure ExteriorPole where
 order:ℤ
 sourceOrder:ℤ
 leading:ℤ
 middle:ℤ
def tauTwoClass (j:Fin 5) (a H ρ m:ℤ):Prop:=
 match j.val with
 | 0=> a=2∧H=2∧ρ=0∧m=4
 | 1=> a=1∧H=1∧ρ=1∧m=3
 | 2=> a=0∧H=0∧ρ=2∧m=2
 | 3=> a=4∧H=0∧ρ=0∧m=4
 | _=> 6≤ a+H+2*ρ
section Native
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common
open B6407TerminalResultant
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
local notation "I" => BinaryIRSProfile.Index
structure PlaceInputs (D:KerD45Data) (p q r:Fld[X]):Prop where
 middle:D.gj 1≠0
 qNonzero:q≠0
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
abbrev Outside (x:L):=
 ∀ i:BinaryIRSProfile.Index,emb (BinaryIRSProfile.domain i)≠x
noncomputable def leadingOrder (D:KerD45Data) (x:L):ℤ:=
 ((D.gj 2).map emb).rootMultiplicity x
noncomputable def middleExteriorOrder (D:KerD45Data) (x:L):ℤ:=
 ((D.gj 1).map emb).rootMultiplicity x
noncomputable def ROrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=ord x (extend emb data.R)
structure TauTwoAssignment {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 5
 pole:L→ℤ
 fits: ∀ x∈sites,tauTwoClass (tag x) (leadingOrder D x) (middleExteriorOrder D x)
  (ROrder data x) (pole x)
noncomputable def nodeMiddle (D:KerD45Data) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)
end Native
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def nodeROrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
 ord (BinaryIRSProfile.domain i) data.R
noncomputable def nodeLeading (D:KerD45Data) (i:I):ℤ:=
 (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
noncomputable def nodeTau {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (i:I):ℤ:=
 data.d.rootMultiplicity (BinaryIRSProfile.domain i)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure NodeRootTotals where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 ROrder:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "emb" => algebraMap Fld L
def exteriorRootClass (c:Fin 3) (a H rho tau m:ℤ):Prop:=
 match c.val with
 | 0=> 2*tau≤ m+rho
 | 1=> 8*tau+H≤2*m+4*rho+a
 | _=> 8*tau≤4*rho+a
noncomputable def tauOrder {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.d.map emb).rootMultiplicity x
structure ExteriorRootAssignment {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (sites:Finset L) where
 tag:L→Fin 3
 m:L→ℤ
 positive: ∀ x∈sites,0< tauOrder data x
 shape: ∀ x∈sites,
  let a:=leadingOrder D x
  let H:=middleExteriorOrder D x
  let r:=ROrder data x
  let t:=tauOrder data x
  0≤ a∧0≤ H∧0≤ m x∧0≤ a+2*r∧m x≤2*(a+2*r)∧5*m x≤ a+H+8*t ∧
   exteriorRootClass (tag x) a H r t (m x)
structure ExteriorRootTotals where
 tau:ℤ
 count:ℤ
 leading:ℤ
 middle:ℤ
 planePole:ℤ
 ROrder:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407Table4Common B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 3200000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
noncomputable def betaRoots (data:NativeFlatBetaData S p q r):Finset L:=
 (data.d.map j).roots.toFinset
theorem mem_betaRoots (data:NativeFlatBetaData S p q r) (x:L):
  x∈betaRoots data↔0< tauOrder data x:=by
 have ne:=(Polynomial.map_ne_zero_iff (j).injective).mpr data.d_ne
 unfold betaRoots tauOrder
 rw[Multiset.mem_toFinset,mem_roots ne,←rootMultiplicity_pos ne]
 exact_mod_cast (Iff.rfl:(0<(data.d.map j).rootMultiplicity x)↔_)
theorem node_tau_mapped (data:NativeFlatBetaData S p q r) (i:I):
  tauOrder data (nativeDomainEmbedding i)=nodeTau data i:=by
 unfold tauOrder nodeTau
 rw[show nativeDomainEmbedding i=j (BinaryIRSProfile.domain i) from rfl]
 rw[←eq_rootMultiplicity_map (j).injective]
theorem node_rOrder_mapped (data:NativeFlatBetaData S p q r) (i:I):
  ROrder data (nativeDomainEmbedding i)=nodeROrder data i:=by
 exact ord_extend j _ _ data.R_ne
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2600000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
structure BigPoleTotals where
 count:ℤ
 leading:ℤ
 middle:ℤ
 pole:ℤ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "j" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
noncomputable def betaFirstDegree (data:NativeFlatBetaData S p q r):ℤ:=
 spatialDegree (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)
noncomputable def middleOrder (D:KerD45Data) (x:L):ℤ:=
 ord x (J ((D.gj 1).map j)/J (Ndom.map j))
noncomputable def sourceOrder (data:NativeFlatBetaData S p q r) (x:L):ℤ:=
 (data.source.map j).rootMultiplicity x
theorem tau_exact_degree (data:NativeFlatBetaData S p q r):
  ∑ x∈betaRoots data,tauOrder data x=(data.d.natDegree:ℤ):=by
 have h:=(native_beta_source_root_partition data).2.2.2
 simp only[tauOrder,←Nat.cast_sum,betaRoots,h]
end
section
open B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
theorem node_leading_mapped (D:KerD45Data) (i:I):
  leadingOrder D (nativeDomainEmbedding i)=nodeLeading D i:=by
 unfold leadingOrder nodeLeading
 change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
 rw[←eq_rootMultiplicity_map (jK).injective]
theorem node_middle_mapped (D:KerD45Data) (bn:D.gj 1≠0) (i:I):
  middleOrder D (nativeDomainEmbedding i)=nodeMiddle D i:=by
 have Mn:Ndom≠0:=fun z=> by have e:=locator_degree;rw[z,natDegree_zero] at e;omega
 have mapNe (t:Fld[X]) (tn:t≠0):planeMap t≠0:=by
  intro z
  exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
 have h:=div_ne_zero (mapNe _ bn) (mapNe _ Mn)
 unfold middleOrder nodeMiddle
 change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_
 rw[←extend_algebraMap jK (D.gj 1),←extend_algebraMap jK Ndom,←map_div₀]
 exact ord_extend jK _ _ h
theorem exterior_middle_eq (D:KerD45Data) (bn:D.gj 1≠0) (x:L) (out:Outside x):
  middleOrder D x=middleExteriorOrder D x:=by
 have unit:=map_locator_at x out
 have mn:Ndom.map jK≠0:=fun z=> unit (by rw[z,eval_zero])
 have bn':=(Polynomial.map_ne_zero_iff (jK).injective).mpr bn
 unfold middleOrder middleExteriorOrder
 rw[ord_fraction _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6407Table4Common B6407Table4K B6407Table4Common.KerD45Syzygy
open B6407ZeroP0TowerDegrees B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
theorem native_beta_table4B_signed_degree_links {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r) (p0:S.P0=0) (m21:S.M21≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let tbl:=mkKerD45KData S p0 m21
  q.natDegree+2*S.D2.natDegree=
   5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
  spatialDegree data.rootK+2097152=
   ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree:=by
 let tbl:=mkKerD45KData S p0 m21
 refine ⟨natDegree_q tbl q qn q2,?_⟩
 have d:=data.degree_rootK_Q2 p2 q2 r2
 have f:=congrArg natDegree tbl.hQ2_fac
 rw[natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
 have δ:=natDegree_comp_X_sq S.p
 change spatialDegree data.rootK+2097152=
  ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
 omega
end
section
open Polynomial B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
theorem native_beta_exact_level_data {D:KerD45Data} {S:KerD45Syzygy D}
  {p q r:K[X]} (data:NativeFlatBetaData S p q r):
  let f:=algebraMap K (AlgebraicClosure K)
  ∃ j:ℕ,∃ d₀ e₀:K[X],j≤18∧d₀≠0∧e₀≠0∧IsCoprime d₀ e₀ ∧
   data.d=d₀^(2^j)∧data.e=e₀^(2^j)∧(d₀*e₀).derivative≠0 ∧
   (d₀*e₀).derivative.natDegree≤ e₀.natDegree+data.source.natDegree/(2^(j+3)) ∧
   d₀.natDegree≤(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree ∧
   ∀ x:AlgebraicClosure K,((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x):=by
 dsimp only
 let Level (j:ℕ):Prop:= ∃ d e:K[X],data.d=d^(2^j)∧data.e=e^(2^j)
 have hasLevel:Level 0:=⟨data.d,data.e,by simp⟩
 have bound (j:ℕ) (h:Level j):j≤18:=by
  obtain ⟨d,e,df,ef⟩:=h
  have eq:=data.degree_d
  rw[df,ef,natDegree_pow,natDegree_pow] at eq
  have e₁:2^j∣(2^j)*d.natDegree:=dvd_mul_right _ _
  have e₂:2^j∣(2^j)*e.natDegree:=dvd_mul_right _ _
  have out:=Nat.dvd_sub e₁ e₂
  rw[show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at out
  have le:(2:ℕ)^j≤2^18:=Nat.le_of_dvd (by decide:0<262144) out
  by_contra! late
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) late)) le
 let j:=Nat.findGreatest Level 18
 have jh:j≤18:=Nat.findGreatest_le _
 obtain ⟨d₀,e₀,df,ef⟩:Level j:=Nat.findGreatest_spec (by decide:0≤18) hasLevel
 have pos:0<(2:ℕ)^j:=by positivity
 have dn:d₀≠0:=fun z=> data.d_ne (by rw[df,z,zero_pow (Nat.ne_of_gt pos)])
 have en:e₀≠0:=fun z=> data.e_ne (by rw[ef,z,zero_pow (Nat.ne_of_gt pos)])
 have dD:d₀∣data.d:=by rw[df];simpa only [pow_one] using (pow_dvd_pow d₀ pos)
 have eD:e₀∣data.e:=by rw[ef];simpa only [pow_one] using (pow_dvd_pow e₀ pos)
 have cop:=(data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
 have diff:(d₀*e₀).derivative≠0:=by
  intro z
  obtain ⟨da,ea⟩:=(derivative_mul_zero_iff_coprime cop).mp z
  obtain ⟨d₁,dR⟩:=(derivative_eq_zero_iff_sq _).mp da
  obtain ⟨e₁,eR⟩:=(derivative_eq_zero_iff_sq _).mp ea
  have next:Level (j+1):=by
   refine ⟨d₁,e₁,?_,?_⟩
   ·rw[df,dR,←pow_mul,pow_succ,Nat.mul_comm 2]
   ·rw[ef,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
  have impossible:j+1≤ j:=Nat.le_findGreatest (bound _ next) next
  omega
 have source:data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)):=by
  rw[data.source_form,df,ef,←pow_mul,←pow_mul,pow_add]<;>rfl
 obtain ⟨low,high,lo,hi,linear,split⟩:=native_locator_power_split (j+3) (by omega)
 have cap:=beta_level_derivative_cap (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ en linear split source
 let f:=algebraMap K (AlgebraicClosure K)
 have nz (p:K[X]) (pn:p≠0):p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr pn
 have mapDiff:((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f:=by
  rw[←Polynomial.map_mul,derivative_map]
 have roots:(d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset:=by
  ext x
  rw[Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (nz _ dn),mem_roots (nz _ data.d_ne)]
  change (d₀.map f).eval x=0↔(data.d.map f).eval x=0
  rw[df,Polynomial.map_pow,eval_pow]
  constructor
  ·intro z
   rw[z,zero_pow (Nat.ne_of_gt pos)]
  ·intro z
   by_contra h
   exact pow_ne_zero _ h z
 have budget:=beta_level_zero_excess_root_budget (d₀.map f) (e₀.map f) (nz _ dn) (nz _ en)
  (by rw[mapDiff];exact nz _ diff)
 rw[mapDiff,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at budget
 refine ⟨j,d₀,e₀,jh,dn,en,cop,df,ef,diff,cap,budget,?_⟩
 intro x
 change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x)
 rw[df,Polynomial.map_pow]
 generalize 2^j=n
 induction n with
 | zero=> rw[pow_zero,←map_one (C:AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (nz _ dn)) (nz _ dn)),ih,Nat.succ_mul]
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 2700000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
structure NativeRootLevel (data:NativeFlatBetaData S p q r) where
 j:ℕ
 d0:Fld[X]
 e0:Fld[X]
 level_bound:j≤18
 d_nonzero:d0≠0
 e_nonzero:e0≠0
 reduced:IsCoprime d0 e0
 numerator:data.d=d0^(2^j)
 denominator:data.e=e0^(2^j)
 derivative_nonzero:(d0*e0).derivative≠0
 derivative_cap:(d0*e0).derivative.natDegree≤ e0.natDegree+data.source.natDegree/(2^(j+3))
 root_budget:d0.natDegree≤(betaRoots data).card+(d0*e0).derivative.natDegree
 multiplicity: ∀ x:L,(data.d.map jK).rootMultiplicity x=2^j*((d0.map jK).rootMultiplicity x)
theorem native_root_level_exists (data:NativeFlatBetaData S p q r):Nonempty (NativeRootLevel data):=by
 obtain ⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩:=native_beta_exact_level_data data
 exact ⟨⟨j,d0,e0,bound,dn,en,red,ds,es,df,cap,rc,rm⟩⟩
namespace NativeRootLevel
variable {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data)
def order:ℕ:=2^F.j
theorem order_pos:0< F.order:=by unfold order;positivity
theorem root_order (x:L):
  tauOrder data x=(F.order:ℤ)*((F.d0.map jK).rootMultiplicity x:ℤ):=by
 have e:=F.multiplicity x
 unfold tauOrder order
 exact_mod_cast e
theorem order_divides (x:L):(F.order:ℤ)∣tauOrder data x:=
 ⟨(F.d0.map jK).rootMultiplicity x,F.root_order x⟩
theorem root_sum_excess:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))=
   (F.d0.natDegree:ℚ)-(betaRoots data).card:=by
 have gd:(data.d.natDegree:ℤ)=(F.order:ℤ)*F.d0.natDegree:=by
  have df:=F.numerator
  rw[df,natDegree_pow]
  simp only[order,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 have g:=congrArg (fun n:ℤ=>(n:ℚ)) (tau_exact_degree data)
 have gdq:=congrArg (fun n:ℤ=>(n:ℚ)) gd
 push_cast at g gdq
 have no:(F.order:ℚ)≠0:=by exact_mod_cast Nat.ne_of_gt F.order_pos
 rw[Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,g,gdq]
 field_simp
theorem derivative_excess_budget:
  (∑ x∈betaRoots data,((tauOrder data x:ℚ)/(F.order:ℚ)-1))≤
   (data.e.natDegree:ℚ)/(F.order:ℚ)+(data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
 rw[F.root_sum_excess]
 have cap:=F.derivative_cap
 have deg:=F.root_budget
 have divQ:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)≤
   (data.source.natDegree:ℚ)/(8*(F.order:ℚ)):=by
  have hp:(0:ℚ)<(F.order:ℚ):=by exact_mod_cast F.order_pos
  have op:(0:ℚ)<8*(F.order:ℚ):=mul_pos (by norm_num) hp
  apply (le_div_iff₀ op).2
  have w:=Nat.div_mul_le_self data.source.natDegree (2^(F.j+3))
  have f:(2^(F.j+3):ℕ)=8*F.order:=by unfold order;rw[pow_add];ring
  have fQ:((2^(F.j+3):ℕ):ℚ)=8*(F.order:ℚ):=by exact_mod_cast f
  have wQ:((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ)*
    ((2^(F.j+3):ℕ):ℚ)≤ data.source.natDegree:=by exact_mod_cast w
  simpa only [fQ] using wQ
 have eNat:data.e.natDegree=F.order*F.e0.natDegree:=by
  rw[F.denominator,natDegree_pow,order]
 have eQ:(data.e.natDegree:ℚ)/(F.order:ℚ)=F.e0.natDegree:=by
  rw[eNat,Nat.cast_mul]
  field_simp[show (F.order:ℚ)≠0 by exact_mod_cast Nat.ne_of_gt F.order_pos]
 have dQ:(F.d0.natDegree:ℚ)≤(betaRoots data).card+(F.d0*F.e0).derivative.natDegree:=by exact_mod_cast deg
 have cQ:((F.d0*F.e0).derivative.natDegree:ℚ)≤ F.e0.natDegree+
   ((data.source.natDegree/(2^(F.j+3)):ℕ):ℚ):=by exact_mod_cast cap
 linarith only[divQ,eQ,dQ,cQ]
end NativeRootLevel
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
section
def betaNodeIndicator (k:ℕ):ℤ:=
 if k=0 then 13 else if k=1 then 8 else if k=3 then -10 else 0
def betaD (a ρ τ:ℤ):ℤ:=8*a+20*ρ-8*τ
def betaNodeL (k:ℕ) (a ρ τ:ℤ):ℤ:=betaD a ρ τ+betaNodeIndicator k
end
section
def jointIndicator42 (k:ℕ):ℤ:=
 if k=0 then 7417000 else if k=1 then 3694412 else if k=3 then -3738644 else 0
def penalty47 (k:ℕ) (a:ℤ):=if k=2∧1≤ a then (25948:ℤ) else 0
theorem node_polar48 {k:ℕ} {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ y θ γ m):
  (τ=0∧a≤ betaD a ρ τ+betaNodePoleAllowance k) ∨
  (0<τ∧(a≤ betaD a ρ τ∨4*a≤ betaD a ρ τ+4*H+16-4*betaWronskianConstant k)):=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hh:=B.middle_lower
 unfold betaD
 by_cases z:τ=0
 ·have off:=B.off_numerator_pole z
  left;refine ⟨z,?_⟩
  unfold betaNodePoleAllowance at *
  split_ifs at *<;>omega
 have hm:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have alt:=B.third_term_alternative
 unfold betaContactConstant betaWronskianConstant at *
 split_ifs at *<;>omega
theorem ext_polar48 {a H ρ τ y θ γ m:ℤ} (B:BetaExteriorOrders a H ρ τ y θ γ m):
  a≤ betaD a ρ τ+3*y∨4*a≤ betaD a ρ τ+4*H:=by
 have hh:=B.middle_nonnegative
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 unfold betaD
 rcases B.minimum_alternative with h|h|h<;>omega
theorem k2_order42 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 2 a H ρ τ y θ γ m)
  (hard:betaD a ρ τ=0) (pos:0<τ):
  a+1≤ H∧m≤2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_high (by decide)
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hmin:=B.third_term_alternative
 have hy:y=1:=B.source_order.trans (ite_eq_left pos)
 norm_num[betaContactConstant,betaWronskianConstant] at hc hp hmin
 unfold betaD at hard
 rcases hmin with h|h|h<;>omega
theorem k1_limit42 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -8):
  0<τ∧m≤2*τ-ρ-1:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hγ:=B.determinant_order
 have hp:=B.plane_pole
 have ho:=B.off_numerator_pole
 norm_num[betaContactConstant,betaNodePoleAllowance] at hp ho
 unfold betaD at hard
 by_cases z:τ=0
 ·have:=ho z (by omega)
  omega
 omega
theorem ext_order42 {a H ρ τ y θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ y θ γ m) (hard:betaD a ρ τ=0)
  (pos:0<τ):a≤ H∧(8∣τ→ a%2=1→23≤ a):=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_nonnegative
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hy:=B.source_unit_at_denominator_root pos
 unfold betaD at hard
 have hm:2*τ-ρ≤ m:=by rcases B.minimum_alternative with h|h|h<;>omega
 have par:=B.leading_parity
 by_cases h:a< m
 ·have:=par h
  omega
 omega
theorem zero_two47 {a H ρ τ y θ γ m:ℤ} (B:BetaNodeOrders 2 a H ρ τ y θ γ m)
  (hard:betaD a ρ τ=0) (nt: ¬ 0<τ):a=0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_order
 have hp:=B.off_numerator_pole
 norm_num[betaNodePoleAllowance] at hp
 unfold betaD at hard
 by_contra n
 have h:=hp (by omega) (by omega)
 omega
theorem first_contact49 {a H ρ τ y θ γ m:ℤ}
  (B:BetaNodeOrders 1 a H ρ τ y θ γ m) (hard:betaD a ρ τ = -4):
  (τ=0→a=7→5≤ H)∧(τ=4→a=1→1≤ H):=by
 have wr:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hm:=B.third_term_alternative
 have hy:=B.source_order
 have hh:=B.middle_lower
 have lp:=B.leading_parity
 have mp:=B.middle_parity
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 unfold betaD at hard
 constructor<;>intro t a0<;>split_ifs at hy<;>omega
theorem ext_odd45 {a H ρ τ y θ γ m:ℤ}
  (B:BetaExteriorOrders a H ρ τ y θ γ m) (hard:betaD a ρ τ=0)
  (pos:0<τ) (odd:a%2=1):8*τ≤3*a∧a≤ H:=by
 have ha:=B.leading_nonnegative
 have hmid:=B.middle_nonnegative
 have hc:=B.middle_wronskian_contact
 have hw:=B.wronskian_order
 have hd:=B.determinant_order
 have hp:=B.plane_pole
 have hy:=B.source_unit_at_denominator_root pos
 unfold betaD at hard
 have hm:2*τ-ρ≤ m:=by rcases B.minimum_alternative with h|h|h<;>omega
 by_cases h:a< m
 ·have:=B.leading_parity h
  omega
 omega
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
section
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
end
section
open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 650000
set_option maxRecDepth 5400
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:Fld[X]}
open scoped Classical
theorem native_positive_at_three (data:NativeFlatBetaData s p q r)
  (G:PlaceInputs D p q r) (i:I) (h:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  nodeLeading D i=1∧0< nodeROrder data i:=by
 obtain ⟨gamma,g4,form⟩:=data.rootK_form
 have gn:gamma≠0:=fun z=> locator_structure.2.1 (by rw[←g4,z,zero_pow (by decide)])
 have ge:planeMap (C gamma)≠0:=fun z=> C_ne_zero.mpr gn
  (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
 have e:=beta_order_three_rational_row i h primitive G.middle p q r data.rootK
  (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero ge data.R_ne)
  G.pSquare G.qSquare G.rSquare data.determinant form
 obtain ⟨a,_,rho⟩:=e
 change 0< ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho
 rw[ord_mul _ ge data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
 rw[ord_algebraMap] at a
 exact ⟨a,rho⟩
end
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
theorem beta_infinity48 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  (data:NativeFlatBetaData S p q r) (G:PlaceInputs D p q r):
  ((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R≤(D.W_F:ℤ)-5242874-4 ∨
  3*((D.gj 2).natDegree:ℤ)+8*spatialDegree data.R+data.source.natDegree-
   8*(data.e.natDegree:ℤ)≤3*((D.W_F:ℤ)-5242874)-8:=by
 have nz (P:Fld[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective Fld[X] E) (by simpa using z))
 have an:=nz _ D.g2_ne_zero
 have bn:=nz _ G.middle
 have Mn:planeMap Ndom≠0:=nz _ (fun h=> by have hm:=locator_degree;rw[h,natDegree_zero] at hm;omega)
 have ys:=data.degree_source
 have Yn:planeMap data.source≠0:=nz _ (fun h=> by rw[h,natDegree_zero] at ys;omega)
 have dn:=nz _ data.d_ne
 have de:=data.degree_d
 let J:=planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap data.source*data.R^4/(planeMap data.d)^8
 have n₁:=mul_ne_zero an (pow_ne_zero 3 Mn)
 have n₂:=mul_ne_zero n₁ Yn
 have n₃:=mul_ne_zero n₂ (pow_ne_zero 4 data.R_ne)
 have Jn:J≠0:=div_ne_zero n₃ (pow_ne_zero 8 dn)
 have jd:spatialDegree J=((D.gj 2).natDegree:ℤ)+4194304+data.source.natDegree +
   4*spatialDegree data.R-8*data.e.natDegree:=by
  unfold J
  rw[spatialDegree_div n₃ (pow_ne_zero 8 dn),spatialDegree_mul n₂ (pow_ne_zero 4 data.R_ne),
   spatialDegree_mul n₁ Yn,spatialDegree_mul an (pow_ne_zero 3 Mn),spatialDegree_pow Mn,
   spatialDegree_pow data.R_ne,spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
  push_cast
  omega
 have hB:=D.natDegree_gj_le 1
 have hC:=D.natDegree_gj_le 0
 have wf:=D.hWF_lo
 norm_num[wY] at hB hC wf
 let T:=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2
 have quartic:J=T+planeMap (D.gj 0):=by
  change J=T+_
  rw[data.quartic_value]
  change J=T+(T+J)
  rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have bound:=spatialDegree_add_le (quartic ▸ Jn)
 rw[←quartic,spatialDegree_algebraMap] at bound
 rcases le_max_iff.mp bound with hT | hc
 ·by_cases Tz:T=0
  ·rw[Tz,zero_add] at quartic
   have h:=congrArg spatialDegree quartic
   rw[spatialDegree_algebraMap] at h
   left;omega
  have vn:planeValue S≠0:=by
   intro h
   apply Tz
   simp[T,h]
  have hn:=spatialDegree_add_le Tz
  rw[spatialDegree_mul an (pow_ne_zero 4 vn),spatialDegree_mul bn (pow_ne_zero 2 vn),
   spatialDegree_pow vn,spatialDegree_pow vn,spatialDegree_algebraMap,spatialDegree_algebraMap] at hn
  have hq:=data.degree_wronskian
  have hc:=data.degree_coefficient_source G.middle
  have hr:=congrArg spatialDegree data.centre
  rw[spatialDegree_mul (nz _ G.qNonzero) (pow_ne_zero 2 vn),spatialDegree_pow vn,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at hr
  have hd:=natDegree_derivative_le (D.gj 1*D.gj 0)
  rw[←G.rSquare,natDegree_pow] at hd
  have boundR:=hd.trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  norm_num only [Nat.cast_ofNat] at hn hr
  rcases le_max_iff.mp (hT.trans hn) with leftA | rightB
  ·left;omega
  ·right;omega
 ·left;omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end Batch68BetaInfinity48
