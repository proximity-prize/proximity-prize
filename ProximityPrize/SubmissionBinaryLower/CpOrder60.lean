import ProximityPrize.SubmissionBinaryLower.CpIdentity60
set_option linter.all false
set_option Elab.async false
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
