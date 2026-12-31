import ProximityPrize.SubmissionLower.Sky005
import ProximityPrize.SubmissionLower.JointMotion
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
namespace Iris71.Certificate
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
/- A moving level gives a linear bound on the quotient of the first two
residuals, for any nonnegative choice of tangent parameter. -/
section
variable{x y r R p a T L u v b:ℚ}

private theorem agm_pair(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]

private theorem agm_four{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
 linarith only[h₁,h₂]

def motionSlope(a T u:ℚ):ℚ:=T*(1+u^2)-2*u*a
def motionGK(a T u v b:ℚ):ℚ:=3*b*T-2*v*motionSlope a T u
def motionGW(a T L p u v b:ℚ):ℚ:=T*(1+b*(4*p-1))+4*v*u*(a-L)
def motionGC(a T u v b:ℚ):ℚ:=256*motionGK a T u v b*v^2*T^3
def motionHK(a T u v:ℚ):ℚ:=T-3*v*motionSlope a T u
def motionHW(a T L p u v:ℚ):ℚ:=T*p+6*v*u*(a-L)
def motionHC(a T u v:ℚ):ℚ:=256*motionHK a T u v*v^3*T^3

theorem motion_tangent(hT:0<T)(hu:0≤u)(hx:0<x)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  T*(r/x)≤ motionSlope a T u*x+2*u*(a-L):=by
 have h₁:=mul_le_mul_of_nonneg_left (le_max_right 0 (L-a*(1-x)))
  (show 0≤2*u*T*x by positivity)
 have h₂:=sq_nonneg (max 0 (L-a*(1-x))-u*T*x)
 rw[←mul_div_assoc,div_le_iff₀ hx]
 apply le_of_mul_le_mul_left _ hT
 unfold motionSlope
 linarith only[hcost,h₁,h₂]

/-- The pressure bound and the unit bound on y may be blended with any b in [0,1]. -/
theorem motionG_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0< motionGK a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*p)(hvol:x*R≤y*r^2)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionGW a T L p u v b∧motionGC a T u v b*R≤ motionGW a T L p u v b^4:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionGK a T u v b*x+T*y+2*(v*T*(r/x))≤ motionGW a T L p u v b:=by
  unfold motionGK motionGW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤ motionGK a T u v b*x+T*y+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^2:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionGC a T u v b*(x*y*(r/x)^2):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionGC;positivity)
  _=256*(motionGK a T u v b*x)*(T*y)*(v*T*(r/x))^2:=by unfold motionGC;ring
  _≤_:=(agm_four (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)

theorem motionH_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hk:0< motionHK a T u v)(hx:0<x)(hr₂:0≤r)
  (hcap:x≤p)(hvol:x^2*R≤r^3)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionHW a T L p u v∧motionHC a T u v*R≤ motionHW a T L p u v^4:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionHK a T u v*x+v*T*(r/x)+2*(v*T*(r/x))≤ motionHW a T L p u v:=by
  unfold motionHK motionHW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,mul_le_mul_of_nonneg_left hcap hT.le]
 have hpos:0≤ motionHK a T u v*x+v*T*(r/x)+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionHC a T u v*(x*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionHC;positivity)
  _=256*(motionHK a T u v*x)*(v*T*(r/x))*(v*T*(r/x))^2:=by unfold motionHC;ring
  _≤_:=(agm_four (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)
end

/- Exact signed integer form. All parameters except the rank strip use scale S. -/
def motionSlopeZ(S a T u:ℕ):ℤ:=(T:ℤ)*((S:ℤ)^2+(u:ℤ)^2)-2*(u:ℤ)*S*a
def motionGKZ(S a T u v b:ℕ):ℤ:=
 3*(b:ℤ)*T*(S:ℤ)^2-2*(v:ℤ)*motionSlopeZ S a T u
def motionGWZ(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+b*(4*(p:ℤ)-S))+4*(v:ℤ)*u*S*((a:ℤ)-L)
def motionHKZ(S a T u v:ℕ):ℤ:=
 (T:ℤ)*(S:ℤ)^3-3*(v:ℤ)*motionSlopeZ S a T u
def motionHWZ(S a T L p u v:ℕ):ℤ:=
 (p:ℤ)*T*(S:ℤ)^2+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionGTest(n S a T L p u v b i:ℕ):Bool:=
 let k:=motionGKZ S a T u v b
 let w:=motionGWZ S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^2*(T:ℤ)^3*(S:ℤ)^7*i))

def motionHTest(n S a T L p u v i:ℕ):Bool:=
 let k:=motionHKZ S a T u v
 let w:=motionHWZ S a T L p u v
 decide (0<T∧0<v∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^3*(T:ℤ)^3*(S:ℤ)^6*i))

section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}

private theorem cert_contra{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:strip n i<R)
  (hw:(w:ℚ)=W*(S:ℚ)^4)
  (hc:(c:ℚ)=C*(S:ℚ)^16)
  (ht:w<0∨w^4*n≤c*i)
  (hC:0<C)(h:0≤W∧C*R≤W^4):False:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 rcases ht with ht | ht
 · have hw':(w:ℚ)<0:=by exact_mod_cast ht
   rw[hw] at hw'
   exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
 · have htt:(w:ℚ)^4*(n:ℚ)≤(c:ℚ)*(i:ℚ):=by exact_mod_cast ht
   rw[hw,hc] at htt
   have hh:W^4*(n:ℚ)≤C*i:=by
    apply le_of_mul_le_mul_left _ (pow_pos hS' 16)
    linarith only[htt]
   have hi:=(div_lt_iff₀ hn').mp hr
   linarith only[hh,mul_lt_mul_of_pos_left hi hC,mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_mono{a T L:ℚ}(hL:L≤ m)
  (hcost:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionGTest.sound(hS:0<S)(hn:0<n)
  (htest:motionGTest n S a T L p u v b i=true)(hr:strip n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*rat S p)(hvol:x*R≤y*r^2)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionGTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (motionGKZ S a T u v b:ℚ) =
    motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold motionGKZ motionSlopeZ motionGK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionGK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(motionGKZ S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionG_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
  hcap hvol (cost_mono hL hcost)
 refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionGC;positivity) h
 · unfold motionGWZ motionGW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionGC
   change _=256*_*((v:ℚ)/S)^2*((T:ℚ)/S)^3*_
   field_simp

theorem motionHTest.sound(hS:0<S)(hn:0<n)
  (htest:motionHTest n S a T L p u v i=true)(hr:strip n i<R)
  (hx:0<x)(hr₂:0≤r)(hcap:x≤rat S p)(hvol:x^2*R≤r^3)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionHTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have heq:
   (motionHKZ S a T u v:ℚ) =
    motionHK (rat S a) (rat S T) (rat S u) (rat S v)*(S:ℚ)^4:=by
  unfold motionHKZ motionSlopeZ motionHK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionHK (rat S a) (rat S T) (rat S u) (rat S v):=by
  have hq:0<(motionHKZ S a T u v:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionH_le hT' (rat_nonneg S u) hv' keys hx hr₂ hcap hvol (cost_mono hL hcost)
 refine cert_contra hS hn hr ?_ ?_ htest (by unfold motionHC;positivity) h
 · unfold motionHWZ motionHW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionHC
   change _=256*_*((v:ℚ)/S)^3*((T:ℚ)/S)^3*_
   field_simp

end
end
section
variable{n S a T L p u v b i:ℕ}{R x y r m a₀:ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
section
variable{x y r R p a T L u v b:ℚ}

private theorem agm_five{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]

def motionJK(a T u v b:ℚ):ℚ:=4*b*T-3*v*motionSlope a T u
def motionJW(a T L p u v b:ℚ):ℚ:=T*(1+4*b*p)+6*v*u*(a-L)
def motionJC(a T u v b:ℚ):ℚ:=3125*motionJK a T u v b*v^3*T^4

theorem motionJ_le(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0< motionJK a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*p)(hvol:x^2*R≤y*r^3)
  (hcost:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤ motionJW a T L p u v b∧motionJC a T u v b*R≤ motionJW a T L p u v b^5:=by
 have htan:=motion_tangent hT hu hx hcost
 have hsum:motionJK a T u v b*x+T*y+3*(v*T*(r/x))≤ motionJW a T L p u v b:=by
  unfold motionJK motionJW
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤ motionJK a T u v b*x+T*y+3*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤ motionJC a T u v b*(x*y*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold motionJC;positivity)
  _=3125*(motionJK a T u v b*x)*(T*y)*(v*T*(r/x))^3:=by unfold motionJC;ring
  _≤_:=(agm_five (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)


end

def motionJKZ(S a T u v b:ℕ):ℤ:=
 4*(b:ℤ)*T*(S:ℤ)^2-3*(v:ℤ)*motionSlopeZ S a T u
def motionJWZ(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+4*(b:ℤ)*p)+6*(v:ℤ)*u*S*((a:ℤ)-L)

def motionJTest(n S a T L p u v b i:ℕ):Bool:=
 let k:=motionJKZ S a T u v b
 let w:=motionJWZ S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^5*n≤3125*k*(v:ℤ)^3*(T:ℤ)^4*(S:ℤ)^9*i))

section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}

private theorem cert_J_contra{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:strip n i<R)
  (hw:(w:ℚ)=W*(S:ℚ)^4)
  (hc:(c:ℚ)=C*(S:ℚ)^20)
  (ht:w<0∨w^5*n≤c*i)
  (hC:0<C)(h:0≤W∧C*R≤W^5):False:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 rcases ht with ht | ht
 · have hw':(w:ℚ)<0:=by exact_mod_cast ht
   rw[hw] at hw'
   exact not_lt_of_ge (mul_nonneg h.1 (by positivity)) hw'
 · have htt:(w:ℚ)^5*(n:ℚ)≤(c:ℚ)*(i:ℚ):=by exact_mod_cast ht
   rw[hw,hc] at htt
   have hh:W^5*(n:ℚ)≤C*i:=by
    apply le_of_mul_le_mul_left _ (pow_pos hS' 20)
    linarith only[htt]
   have hi:=(div_lt_iff₀ hn').mp hr
   linarith only[hh,mul_lt_mul_of_pos_left hi hC,mul_le_mul_of_nonneg_right h.2 hn'.le]

private theorem cost_J_mono{a T L:ℚ}(hL:L≤ m)
  (hcost:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans hcost

theorem motionJTest.sound(hS:0<S)(hn:0<n)
  (htest:motionJTest n S a T L p u v b i=true)(hr:strip n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*rat S p)(hvol:x^2*R≤y*r^3)
  (hcost:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[motionJTest,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (motionJKZ S a T u v b:ℚ) =
    motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold motionJKZ motionSlopeZ motionJK motionSlope rat
  push_cast
  field_simp
 have keys:0< motionJK (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(motionJKZ S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=motionJ_le hT' (rat_nonneg S u) hv' (rat_nonneg S b) hb' keys hx hy hr₂ hy1
  hcap hvol (cost_J_mono hL hcost)
 refine cert_J_contra hS hn hr ?_ ?_ htest (by unfold motionJC;positivity) h
 · unfold motionJWZ motionJW rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold motionJC
   change _=3125*_*((v:ℚ)/S)^3*((T:ℚ)/S)^4*_
   field_simp

variable{a₀:ℚ}


end
end
section
variable {n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:Residual4 R}{U:Residual3 R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
/-- A residual cap at the proposed row width. Taking p at least S
recovers the unconditional unit upper bound. -/
def jointLimit (n S t s b v r «X» p p₂ p₃ i : ℕ) : Bool :=
 decide (S≤p ∨
  ((s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤ 100*p+shadowSlope*«X») ∨
  (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p+shadowSlope*«X»)) ∨
  t ≤ «X» ∧ 0 < v ∧ capTest n S s b v r («X»-t) p p₂ p₃ i)

theorem jointLimit.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointLimit n S t s b v r «X» p p₂ p₃ i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
  P.r₁≤rat S p:=by
 have hS₀:0<S:=by omega
 unfold jointLimit at h
 rcases of_decide_eq_true h with hp | hshade | ⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 · exact shadowLimit hS hshade hSlope hw
 have htw:rat S t<w:=((rat_le hS₀).mpr ht).trans_lt hw
 exact(capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le

def jointGTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionGTest n S a T («X»-z) p u l f i

def jointHTest (n S t s b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionHTest n S a T («X»-z) p u l i

theorem jointGTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
  (hcost:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
   (rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointGTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 let y:=min 1 (4*P.r₁-3*U.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
 have hy₁:y≤1:=min_le_left ..
 have ha:3*U.r₁+y≤4*rat S p:=by
  have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have hvol:U.r₁*R≤y*U.r₂^2:=by
  calc
   U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
   _=y*(U.r₁*U.r₃):=by ring
   _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
 have hlt:=motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
  hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

theorem jointHTest.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hcost:(max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
   (rat S T)^2*(P.r₁^2-P.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointHTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 have hlt:=motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
  (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

end
end Iris71.Certificate
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:Residual4 R}{U:Residual3 R}
def jointJTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
  motionJTest n S a T («X»-z) p u l f i

theorem jointJTest.sound{V:Residual4 R}(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (hcost:(max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
   (rat S T)^2*(V.r₁^2-V.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[jointJTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(strip_nonneg n i).trans_lt hR
 have hcap:=jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
 have hy₁:y≤1:=min_le_left ..
 have ha:4*V.r₁+y≤1+4*rat S p:=by
  have hd:y≤1+4*P.r₁-4*V.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have h₁:=V.toResidual3.pos₁ hR₀
 have h₂:=V.toResidual3.pos₂ hR₀
 have h₃:=V.toResidual3.pos₃ hR₀
 have hvol:V.r₁^2*R≤y*V.r₂^3:=by
  calc
   _≤V.r₁^2*(y*V.r₄):=mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
   _=y*(V.r₁^2*V.r₄):=by ring
   _≤y*V.r₂^3:=by
    apply mul_le_mul_of_nonneg_left _ hy.le
    apply le_of_mul_le_mul_left _ h₂
    calc
     _=V.r₁^2*(V.r₂*V.r₄):=by ring
     _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
     _=(V.r₁*V.r₃)^2:=by ring
     _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
     _=_:=by ring
 have hlt:=motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]

def jointTest (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 if mode = 3 then jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i
 else if mode = 4 then jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i
 else jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i

theorem jointTest.sound{a₀ z₀:ℚ}
  (hn:0<n)(hS:S=100000000)(hs:0<s)(hb:0<b)(hr:0<r)
  (h : jointTest mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-shadowRate (rat S s)*(w-shadowEdge (rat S s)))
  (hQ:rat r v≤Q)(hR:strip n i<R)
  (hlink:Motion.Alignment P mode U)
  (ha:a₀≤rat S a)(hz:z₀≤rat S z)
  (hcost:(max 0 (w-z₀-a₀*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 have hc:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂):=by
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
   (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
   hcost
 cases hlink with
 | base V hv=>exact jointGTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
 | left=>exact jointHTest.sound hn hS hs hb hr h hP hSlope hQ hR hc
 | right V hv=>exact jointJTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc

end Iris71.Certificate
