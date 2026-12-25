import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option linter.all false
set_option Elab.async false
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
