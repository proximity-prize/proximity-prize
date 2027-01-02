import ProximityPrize.SubmissionLower.JointSources
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
namespace ahk.Certificate
section
/- A moving level gives a linear bound on the quotient of the first two
residuals, for any nonnegative choice of tangent parameter. -/
section
variable{x y r R p a T L u v b:ℚ}
private theorem nef(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]
private theorem nee{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (nef x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (nef (x+y) (2*z)) 2
 linarith only[h₁,h₂]
def ney(a T u:ℚ):ℚ:=T*(1+u^2)-2*u*a
def nej(a T u v b:ℚ):ℚ:=3*b*T-2*v*ney a T u
def nel(a T L p u v b:ℚ):ℚ:=T*(1+b*(4*p-1))+4*v*u*(a-L)
def nei(a T u v b:ℚ):ℚ:=256*nej a T u v b*v^2*T^3
def nep(a T u v:ℚ):ℚ:=T-3*v*ney a T u
def nes(a T L p u v:ℚ):ℚ:=T*p+6*v*u*(a-L)
def neo(a T u v:ℚ):ℚ:=256*nep a T u v*v^3*T^3
theorem neC(hT:0<T)(hu:0≤u)(hx:0<x)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  T*(r/x)≤ney a T u*x+2*u*(a-L):=by
 have h₁:=mul_le_mul_of_nonneg_left (le_max_right 0 (L-a*(1-x)))
  (show 0≤2*u*T*x by positivity)
 have h₂:=sq_nonneg (max 0 (L-a*(1-x))-u*T*x)
 rw[←mul_div_assoc,div_le_iff₀ hx]
 apply le_of_mul_le_mul_left _ hT
 unfold ney
 linarith only[ad3,h₁,h₂]
/-- The pressure bound and the unit bound on y may be blended with any b in [0,1]. -/
theorem nen(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0<nej a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*p)(hvol:x*R≤y*r^2)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤nel a T L p u v b∧nei a T u v b*R≤nel a T L p u v b^4:=by
 have htan:=neC hT hu hx ad3
 have hsum:nej a T u v b*x+T*y+2*(v*T*(r/x))≤nel a T L p u v b:=by
  unfold nej nel
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤nej a T u v b*x+T*y+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^2:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤nei a T u v b*(x*y*(r/x)^2):=
   mul_le_mul_of_nonneg_left hpr (by unfold nei;positivity)
  _=256*(nej a T u v b*x)*(T*y)*(v*T*(r/x))^2:=by unfold nei;ring
  _≤_:=(nee (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)
theorem nev(hT:0<T)(hu:0≤u)(hv:0<v)
  (hk:0<nep a T u v)(hx:0<x)(hr₂:0≤r)
  (hcap:x≤p)(hvol:x^2*R≤r^3)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤nes a T L p u v∧neo a T u v*R≤nes a T L p u v^4:=by
 have htan:=neC hT hu hx ad3
 have hsum:nep a T u v*x+v*T*(r/x)+2*(v*T*(r/x))≤nes a T L p u v:=by
  unfold nep nes
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,mul_le_mul_of_nonneg_left hcap hT.le]
 have hpos:0≤nep a T u v*x+v*T*(r/x)+2*(v*T*(r/x)):=by positivity
 have hpr:R≤x*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤neo a T u v*(x*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold neo;positivity)
  _=256*(nep a T u v*x)*(v*T*(r/x))*(v*T*(r/x))^2:=by unfold neo;ring
  _≤_:=(nee (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)
end
/- Exact signed integer form. All parameters except the rank strip use scale S. -/
def nez(S a T u:ℕ):ℤ:=(T:ℤ)*((S:ℤ)^2+(u:ℤ)^2)-2*(u:ℤ)*S*a
def nek(S a T u v b:ℕ):ℤ:=
 3*(b:ℤ)*T*(S:ℤ)^2-2*(v:ℤ)*nez S a T u
def nem(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+b*(4*(p:ℤ)-S))+4*(v:ℤ)*u*S*((a:ℤ)-L)
def ner(S a T u v:ℕ):ℤ:=
 (T:ℤ)*(S:ℤ)^3-3*(v:ℤ)*nez S a T u
def neu(S a T L p u v:ℕ):ℤ:=
 (p:ℤ)*T*(S:ℤ)^2+6*(v:ℤ)*u*S*((a:ℤ)-L)
def kBV(n S a T L p u v b i:ℕ):Bool:=
 let k:=nek S a T u v b
 let w:=nem S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^2*(T:ℤ)^3*(S:ℤ)^7*i))
def kBW(n S a T L p u v i:ℕ):Bool:=
 let k:=ner S a T u v
 let w:=neu S a T L p u v
 decide (0<T∧0<v∧0<k ∧
  (w<0∨w^4*n≤256*k*(v:ℤ)^3*(T:ℤ)^3*(S:ℤ)^6*i))
section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}
private theorem neh{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:aha n i<R)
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
  (ad3:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans ad3
theorem kBV.sound(hS:0<S)(hn:0<n)
  (htest:kBV n S a T L p u v b i=true)(hr:aha n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*rat S p)(hvol:x*R≤y*r^2)
  (ad3:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[kBV,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (nek S a T u v b:ℚ) =
    nej (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold nek nez nej ney rat
  push_cast
  field_simp
 have keys:0<nej (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(nek S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=nen hT' (hG6 S u) hv' (hG6 S b) hb' keys hx hy hr₂ hy1
  hcap hvol (cost_mono hL ad3)
 refine neh hS hn hr ?_ ?_ htest (by unfold nei;positivity) h
 · unfold nem nel rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold nei
   change _=256*_*((v:ℚ)/S)^2*((T:ℚ)/S)^3*_
   field_simp
theorem kBW.sound(hS:0<S)(hn:0<n)
  (htest:kBW n S a T L p u v i=true)(hr:aha n i<R)
  (hx:0<x)(hr₂:0≤r)(hcap:x≤rat S p)(hvol:x^2*R≤r^3)
  (ad3:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[kBW,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have heq:
   (ner S a T u v:ℚ) =
    nep (rat S a) (rat S T) (rat S u) (rat S v)*(S:ℚ)^4:=by
  unfold ner nez nep ney rat
  push_cast
  field_simp
 have keys:0<nep (rat S a) (rat S T) (rat S u) (rat S v):=by
  have hq:0<(ner S a T u v:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=nev hT' (hG6 S u) hv' keys hx hr₂ hcap hvol (cost_mono hL ad3)
 refine neh hS hn hr ?_ ?_ htest (by unfold neo;positivity) h
 · unfold neu nes rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold neo
   change _=256*_*((v:ℚ)/S)^3*((T:ℚ)/S)^3*_
   field_simp
end
end
section
variable{n S a T L p u v b i:ℕ}{R x y r m a₀:ℚ}
theorem kBV.neD(hS:0<S)(hn:0<n)
  (htest:kBV n S a T L p u v b i=true)(hr:aha n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:3*x+y≤4*rat S p)(hvol:x*R≤y*r^2)
  (hx1:x≤1)(ha:a₀≤rat S a)
  (ad3:(max 0 (m-a₀*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 refine kBV.sound hS hn htest hr hx hy hr₂ hy1 hcap hvol (le_trans ?_ ad3)
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
  (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2
theorem kBW.neD(hS:0<S)(hn:0<n)
  (htest:kBW n S a T L p u v i=true)(hr:aha n i<R)
  (hx:0<x)(hr₂:0≤r)(hcap:x≤rat S p)(hvol:x^2*R≤r^3)
  (hx1:x≤1)(ha:a₀≤rat S a)
  (ad3:(max 0 (m-a₀*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 refine kBW.sound hS hn htest hr hx hr₂ hcap hvol (le_trans ?_ ad3)
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
  (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2
end
end ahk.Certificate
end
section
namespace ahk.Certificate
section
variable{x y r R p a T L u v b:ℚ}
private theorem neE{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]
def neI(a T u v b:ℚ):ℚ:=4*b*T-3*v*ney a T u
def neK(a T L p u v b:ℚ):ℚ:=T*(1+4*b*p)+6*v*u*(a-L)
def neH(a T u v b:ℚ):ℚ:=3125*neI a T u v b*v^3*T^4
theorem neM(hT:0<T)(hu:0≤u)(hv:0<v)
  (hb:0≤b)(hb':b≤1)(hk:0<neI a T u v b)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*p)(hvol:x^2*R≤y*r^3)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r)):
  0≤neK a T L p u v b∧neH a T u v b*R≤neK a T L p u v b^5:=by
 have htan:=neC hT hu hx ad3
 have hsum:neI a T u v b*x+T*y+3*(v*T*(r/x))≤neK a T L p u v b:=by
  unfold neI neK
  linarith only[mul_le_mul_of_nonneg_left htan hv.le,
   mul_le_mul_of_nonneg_left hcap (show 0≤b*T by positivity),
   mul_le_mul_of_nonneg_left hy1 (show 0≤(1-b)*T from mul_nonneg (by linarith) hT.le)]
 have hpos:0≤neI a T u v b*x+T*y+3*(v*T*(r/x)):=by positivity
 have hpr:R≤x*y*(r/x)^3:=by field_simp;linarith only[hvol]
 refine⟨hpos.trans hsum,?_⟩
 calc
  _≤neH a T u v b*(x*y*(r/x)^3):=
   mul_le_mul_of_nonneg_left hpr (by unfold neH;positivity)
  _=3125*(neI a T u v b*x)*(T*y)*(v*T*(r/x))^3:=by unfold neH;ring
  _≤_:=(neE (by positivity) (by positivity) (by positivity)).trans
   (pow_le_pow_left₀ hpos hsum _)
end
def neJ(S a T u v b:ℕ):ℤ:=
 4*(b:ℤ)*T*(S:ℤ)^2-3*(v:ℤ)*nez S a T u
def neL(S a T L p u v b:ℕ):ℤ:=
 (T:ℤ)*S*((S:ℤ)^2+4*(b:ℤ)*p)+6*(v:ℤ)*u*S*((a:ℤ)-L)
def kvq(n S a T L p u v b i:ℕ):Bool:=
 let k:=neJ S a T u v b
 let w:=neL S a T L p u v b
 decide (0<T∧0<v∧b≤S∧0<k ∧
  (w<0∨w^5*n≤3125*k*(v:ℤ)^3*(T:ℤ)^4*(S:ℤ)^9*i))
section
variable{n S a T L p u v b i:ℕ}{R x y r m:ℚ}
private theorem neF{w c:ℤ}{W C:ℚ}(hS:0<S)(hn:0<n)
  (hr:aha n i<R)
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
private theorem neG{a T L:ℚ}(hL:L≤ m)
  (ad3:(max 0 (m-a*(1-x)))^2≤T^2*(x^2-r)):
  (max 0 (L-a*(1-x)))^2≤T^2*(x^2-r):=by
 exact(pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hL _)) 2).trans ad3
theorem kvq.sound(hS:0<S)(hn:0<n)
  (htest:kvq n S a T L p u v b i=true)(hr:aha n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*rat S p)(hvol:x^2*R≤y*r^3)
  (ad3:(max 0 (m-rat S a*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 simp only[kvq,decide_eq_true_eq] at htest
 obtain⟨hT,hv,hb,hk,htest⟩:=htest
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hT':0<rat S T:=by unfold rat;positivity
 have hv':0<rat S v:=by unfold rat;positivity
 have hb':rat S b≤1:=by
  unfold rat
  rw[div_le_iff₀ hS',one_mul]
  exact_mod_cast hb
 have heq:
   (neJ S a T u v b:ℚ) =
    neI (rat S a) (rat S T) (rat S u) (rat S v) (rat S b)*(S:ℚ)^4:=by
  unfold neJ nez neI ney rat
  push_cast
  field_simp
 have keys:0<neI (rat S a) (rat S T) (rat S u) (rat S v) (rat S b):=by
  have hq:0<(neJ S a T u v b:ℚ):=by exact_mod_cast hk
  rw[heq] at hq
  exact pos_of_mul_pos_left hq (by positivity)
 by_contra! hL
 have h:=neM hT' (hG6 S u) hv' (hG6 S b) hb' keys hx hy hr₂ hy1
  hcap hvol (neG hL ad3)
 refine neF hS hn hr ?_ ?_ htest (by unfold neH;positivity) h
 · unfold neL neK rat
   push_cast
   field_simp
 · push_cast
   rw[heq]
   unfold neH
   change _=3125*_*((v:ℚ)/S)^3*((T:ℚ)/S)^4*_
   field_simp
variable{a₀:ℚ}
theorem kvq.neD(hS:0<S)(hn:0<n)
  (htest:kvq n S a T L p u v b i=true)(hr:aha n i<R)
  (hx:0<x)(hy:0<y)(hr₂:0≤r)(hy1:y≤1)
  (hcap:4*x+y≤1+4*rat S p)(hvol:x^2*R≤y*r^3)
  (hx1:x≤1)(ha:a₀≤rat S a)
  (ad3:(max 0 (m-a₀*(1-x)))^2≤(rat S T)^2*(x^2-r)):
  m<rat S L:=by
 refine kvq.sound hS hn htest hr hx hy hr₂ hy1 hcap hvol (le_trans ?_ ad3)
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
  (sub_le_sub_left (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx1)) _)) 2
end
end ahk.Certificate
end
section
namespace ahk.Certificate
variable {n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:j3K R}{U:Residual3 R}
/-- A residual cap at the proposed row width. Taking p at least S
recovers the unconditional unit upper bound. -/
def kvo (n S t s b v r «X» p p₂ p₃ i : ℕ) : Bool :=
 decide (S≤p ∨
  ((s = kBX ∧ 100*S + kB0*(kBY+250100) ≤ 100*p+kB0*«X») ∨
  (s = kBY ∧ 100*S + kB0*(kB1+250100) ≤ 100*p+kB0*«X»)) ∨
  t ≤ «X» ∧ 0 < v ∧ kBU n S s b v r («X»-t) p p₂ p₃ i)
theorem kvo.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : kvo n S t s b v r «X» p p₂ p₃ i = true)
  (hP:rat S t<w→ P.kvr (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-kvt (rat S s)*(w-kvs (rat S s)))
  (hQ : rat r v ≤ Q) (hR : aha n i < R) (hw : rat S «X» < w) :
  P.r₁≤rat S p:=by
 have hS₀:0<S:=by omega
 unfold kvo at h
 rcases of_decide_eq_true h with hp | hshade | ⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 · exact kBZ hS hshade hSlope hw
 have htw:rat S t<w:=((hKl hS₀).mpr ht).trans_lt hw
 exact(kBU.sound hn hS hs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le
def kvl (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && kvo n S t s b v r «X» p p₂ p₃ i &&
  kBV n S a T («X»-z) p u l f i
def kvm (n S t s b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
 decide (z ≤ «X») && kvo n S t s b v r «X» p p₂ p₃ i &&
  kBW n S a T («X»-z) p u l i
theorem kvl.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : kvl n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.kvr (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-kvt (rat S s)*(w-kvs (rat S s)))
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
  (ad3:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
   (rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[kvl,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=kvo.sound hn hS hs hb hr hp hP hSlope hQ hR hw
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
 have hlt:=kBV.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
  hy₁ ha hvol ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
theorem kvm.sound(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : kvm n S t s b v r z a T «X» p p₂ p₃ u l i = true)
  (hP:rat S t<w→ P.kvr (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-kvt (rat S s)*(w-kvs (rat S s)))
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (ad3:(max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
   (rat S T)^2*(P.r₁^2-P.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[kvm,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=kvo.sound hn hS hs hb hr hp hP hSlope hQ hR hw
 have hlt:=kBW.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
  (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
end ahk.Certificate
end
section
namespace ahk.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:j3K R}{U:Residual3 R}
def kvn (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && kvo n S t s b v r «X» p p₂ p₃ i &&
  kvq n S a T («X»-z) p u l f i
theorem kvn.sound{V:j3K R}(hn:0<n)(hS:S=100000000)(hs:0<s)
  (hb:0<b)(hr:0<r)
  (h : kvn n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.kvr (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-kvt (rat S s)*(w-kvs (rat S s)))
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (ad3:(max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
   (rat S T)^2*(V.r₁^2-V.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[kvn,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=kvo.sound hn hS hs hb hr hp hP hSlope hQ hR hw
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
 have hlt:=kvq.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
def kvp (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 if mode = 3 then kvl n S t s b v r z a T «X» p p₂ p₃ u l f i
 else if mode = 4 then kvm n S t s b v r z a T «X» p p₂ p₃ u l i
 else kvn n S t s b v r z a T «X» p p₂ p₃ u l f i
theorem kvp.sound{a₀ z₀:ℚ}
  (hn:0<n)(hS:S=100000000)(hs:0<s)(hb:0<b)(hr:0<r)
  (h : kvp mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.kvr (w-rat S t) (rat S s) (rat S b) Q)
  (hSlope:P.r₁≤1-kvt (rat S s)*(w-kvs (rat S s)))
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:aeH.Alignment P mode U)
  (ha:a₀≤rat S a)(hz:z₀≤rat S z)
  (ad3:(max 0 (w-z₀-a₀*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 have hc:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂):=by
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
   (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
   ad3
 cases hlink with
 | base V hv=>exact kvl.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
 | left=>exact kvm.sound hn hS hs hb hr h hP hSlope hQ hR hc
 | right V hv=>exact kvn.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
end ahk.Certificate
end
section
namespace ahk.Certificate.a4x
/-- Variable-width plans within a group of rows. -/
def deck(offsets data i:ℕ):=
 let lo:=entry 24 offsets i
 let hi:=entry 24 offsets (i+1)
 (data >>> lo)%(1 <<< (hi-lo))
/-- The data for each batch of twelve successive strips use a common
start and bit width in each of the five fields. Strip ends are offsets
from the smallest possible end. The checker verifies the decoded data. -/
def blocks(p:ℕ):=p%1024
def aBV(p i:ℕ):=p >>> ((p >>> (10+16*(i/12)))%65536)
def abb(s:ℕ):=(s >>> 106)%128
def record(s i:ℕ):=s >>> (113+abb s*(i%12))
def uEj(s:ℕ):=(s >>> 10)%32
def uEk(s:ℕ):=(s >>> 18)%32
def uEl(s:ℕ):=(s >>> 48)%32
def uEm(s:ℕ):=(s >>> 80)%32
def uEn(s:ℕ):=(s >>> 101)%32
def stop(p i:ℕ):=
 if i=0 then 0 else
  let s:=aBV p (i-1)
  i+s%1024+record s (i-1)%(1 <<< uEj s)
def uEo(p i:ℕ):=
 let s:=aBV p i
 (s >>> 15)%8+(record s i >>> uEj s)%(1 <<< uEk s)
def tag(p i:ℕ):=min 3 (uEo p i)
def arg(p i:ℕ):=
 let s:=aBV p i
 let y:=record s i >>> (uEj s+uEk s)
 let w:=(s >>> 23)%(1 <<< 25)+y%(1 <<< uEl s)
 if uEo p i=3 then 4*w+1 else
  let z:=y >>> uEl s
  let a:=(s >>> 53)%(1 <<< 27)+z%(1 <<< uEm s)
  let k:=(s >>> 85)%(1 <<< 16)+(z >>> uEm s)%(1 <<< uEn s)
  4*(w+(a <<< 25)+(k <<< 52))+2
def width(q:ℕ):=if q%4=0 then (q >>> 2)%(1 <<< 32) else (q >>> 2)%(1 <<< 25)
structure Witness where
 p:ℕ
 p₂:ℕ
 p₃:ℕ
 u:ℕ
 v:ℕ
 f:ℕ
 extra:ℕ
def aa5(n d:ℕ):=(n+d/2)/d
/-- One Newton step followed by a downward correction. Only the integer
inequalities in jointTest are used to certify the result. -/
def uEi(x y:ℕ):ℕ:=
 let z:=(2*y+x/(y*y))/3
 if z*z*z>x then z-1 else z
def center(mode a T z x p p₂ p₃:ℕ):Witness:=
 let S:=100000000
 let g:=if mode=3 then 3 else 1
 let d:=if mode=3 then 4*p-S else p
 let L:=x-z
 let u:=min S (aa5 ((a*d+g*S*L-g*S*a)*S) (T*d))
 let pos:=d*T*(S*S+u*u)
 let neg:=d*2*a*u*S
 let base:=2*g*S*S*u
 let h:=pos+base*a-(neg+base*L)
 if mode=4 then
  let v:=min 4294967295 (max 1 (aa5 (S^3*d*T) (h+3*pos-3*neg)))
  ⟨p,p₂,p₃,u,v,0,0⟩
 else
  let n:=if mode=3 then 3 else 4
  let top:=g*S^4*T
  let v:=min 4294967295 (max 1 (aa5 top h))
  let k:=(n-1)*v
  let f:=min S (aa5 (top+k*pos-k*neg) (n*d*T*S*S))
  ⟨p,p₂,p₃,u,v,f,0⟩
def decode(s mode a T z i q:ℕ):Witness:=
 let S:=100000000
 let w:=width q
 if q%4=1 then
  let p:=min S ((100*S+kB0*((if s=kBY then kB1 else kBY)+250100)+99-kB0*w)/100)
  center mode a T z w p 0 0
 else if q%4=2 then
  let p:=(q >>> 27)%(1 <<< 27)
  let k:=q >>> 54
  let y:=uEi (p*p*i*S/1024) (k*2048)
  let v:=uEi (p*i*i*S*S/1048576) (y*y/p)
  center mode a T z w p y v
 else
  let v:=q >>> 2
  ⟨entry 32 v 1,entry 32 v 2,entry 32 v 3,entry 32 v 4,entry 32 v 5,entry 32 v 6,entry 32 v 7⟩
end ahk.Certificate.a4x
end
section
-- This file extends the segment checker of Sky002 with synchronized residual tests.
namespace ahk.Certificate
open Finset
namespace a4x
-- [ag1 esp_quinticrows_nat: runCheck]
private def ucj(n lim:ℕ)(test:ℕ→ℕ→ℕ→ℕ→Bool)
  (cost:ℕ→ℕ→ℕ→ℕ→ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→Bool
 | 0,l,_,_,acc=>Nat.beq l n && Nat.ble (Nat.add acc 1) lim
 | rem+1,l,hdr,args,acc=>
  let r:=Nat.land hdr 2047
  let t:=Nat.land (Nat.shiftRight hdr 11) 3
  let q:=Nat.land args 34359738367
  Nat.ble (Nat.add l 1) r && Nat.ble r n && test l r t q &&
  ucj n lim test cost rem r (Nat.shiftRight hdr 13) (Nat.shiftRight args 35)
   (Nat.add acc (cost l r t q))
def uci(n m p:ℕ)(test:ℕ→ℕ→ℕ→ℕ→Bool)
  (cost:ℕ→ℕ→ℕ→ℕ→ℕ):Bool:=
 let bl:=Nat.land p 15
 ucj n (Nat.mul n m) test cost bl 0
  (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0
theorem slP(p n:ℕ)(f:ℕ→ℚ):
  (∑i∈range n,segment (stop p i) (stop p (i+1)) f) =
   ∑j∈range (stop p n),f j:=by
 induction n with
 | zero=>simp[stop]
 | succ n ih=>rw[sum_range_succ,ih,segment];ring
private theorem uck{n lim s:ℕ}{test:ℕ→ℕ→ℕ→ℕ→Bool}
  {cost:ℕ→ℕ→ℕ→ℕ→ℕ}{f:ℕ→ℚ}(hs:0<s)
  (hblock:∀l r t q,l<r→ r≤n→test l r t q=true →
   segment l r f≤rat s (cost l r t q))
  (rem l hdr args acc:ℕ)
  (h:ucj n lim test cost rem l hdr args acc=true):
  (∑j∈range n,f j)-(∑j∈range l,f j)+rat s acc<rat s lim:=by
 induction rem generalizing l hdr args acc with
 | zero=>
  unfold ucj at h
  rw[Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  rcases h with ⟨rfl,hacc⟩
  rw[sub_self,zero_add]
  have hs':0<(s:ℚ):=by exact_mod_cast hs
  rw[rat,rat,div_lt_div_iff_of_pos_right hs']
  have hlt:acc<lim:=by change acc+1≤lim at hacc;omega
  exact_mod_cast hlt
 | succ rem ih=>
  unfold ucj at h
  dsimp only at h
  rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  rcases h with ⟨⟨⟨hlr,hrn⟩,htest⟩,hrec⟩
  have hlt:l<Nat.land hdr 2047:=by change l+1≤_ at hlr;omega
  have hih:=ih _ _ _ _ hrec
  have hseg:=hblock _ _ _ _ hlt hrn htest
  unfold segment at hseg
  have hadd:rat s (Nat.add acc (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367))) =
    rat s acc+rat s (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367)):=
   rat_add s acc _
  rw[hadd] at hih
  linarith only[hih,hseg]
theorem uci.sound{n m p s:ℕ}{test:ℕ→ℕ→ℕ→ℕ→Bool}
  {cost:ℕ→ℕ→ℕ→ℕ→ℕ}{f:ℕ→ℚ}(hs:0<s)
  (hblock:∀l r t q,l<r→ r≤n→test l r t q=true →
   segment l r f≤rat s (cost l r t q))
  (h:uci n m p test cost=true):
  ∑j∈range n,f j<(n:ℚ)*rat s m:=by
 unfold uci at h
 dsimp only at h
 have hres:=uck hs hblock _ 0 _ _ 0 h
 simp only[Finset.range_zero,Finset.sum_empty,sub_zero,rat,Nat.cast_zero,zero_div,add_zero] at hres ⊢
 have hm:((Nat.mul n m:ℕ):ℚ)/(s:ℚ)=(n:ℚ)*((m:ℚ)/(s:ℚ)):=by
  change ((n*m:ℕ):ℚ)/(s:ℚ)=_
  rw[Nat.cast_mul,mul_div_assoc]
 rwa[hm] at hres
def test(n S T₀ d mode s b v denom z a T u c D:ℕ)(P:ℕ→ℕ)
  (l r t q:ℕ):Bool:=
 if t=3 then
  let h:=decode s mode a T z l q
  kvp mode n S T₀ s b v denom z (a+h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
 else ub4 d S a T u c D P l r t q
def cost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
 if t = 3 then min (diff «X» l r) ((r-l)*width q)
 else ub3 S z a T D R P «X» l r t q
def check (n S M T₀ d mode s b v denom z a T u c D aXv : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
 uci n M aXv (test n S T₀ d mode s b v denom z a T u c D P) (cost S z a T D R P «X»)
variable{ι κ:Type*}{I:Finset ι}{weight t N:ι→ℚ}
variable {n S M T₀ mode s b v denom z a T u c D aXv : ℕ} {R P «X» : ℕ → ℕ}
variable{F:aeH}{Q W:ℚ}{L:aeP (rat S M)}
theorem check.sound
  (H:F.kBs κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
  (hX : hJ7 L n S «X») (hR : Roots n S F.dim R P)
  (hS:S=100000000)(hs:0<s)(hb:0<b)(hr:0<denom)
  (hQ:rat denom v≤Q)(hRate:kCo F W (rat S a) (rat S T))
  (h : check n S M T₀ F.dim mode s b v denom z a T u c D aXv R P «X» = true) :
  kC4 I weight t W (rat S z):=by
 intro J hJ hp hw
 by_contra! hz
 have h₁:=fun i hi=>H.nonneg i (hJ hi)
 have h₂:=fun i hi=>H.agx i (hJ hi)
 have hv:azm L F.dim (mean J weight t) (rat S a) (rat S T):=
  fun i hi hiR=>(H.source.axa J hJ hp i hi hiR).agu hRate h₁ hw h₂
 have hm:=slg hv hz.le
 apply(L.skS (hG6 _ _) hR.count).not_gt
 apply uci.sound hR.scale _ h
 intro l r k q hlr hbound ht
 unfold test at ht
 unfold cost
 by_cases hk:k=3
 · rw[ite_eq_left hk] at ht ⊢
   rw[hKn hR.scale]
   refine le_min (hX.segment hlr.le hbound) ?_
   calc
    _≤ segment l r (fun _=>rat S (width q)):=by
     apply slM hlr.le
     intro j hlj _
     apply L.skH
     refine⟨hG6 _ _,?_⟩
     intro i hi hji
     have hli:aha n l<L.R i:=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
     have hiR:=(hKq n l).trans_lt hli
     obtain⟨U,V,hP,hSlope,hal,hfixed⟩:=H.axa J hJ hp i hi hiR
     have hc:=hfixed.agu hRate h₁ hw h₂
     exact kvp.sound hR.count hS hs hb hr ht hP hSlope hQ hli hal
      ((hKl hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
    _=_:=by rw[slK,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
 rw[ite_eq_right hk] at ht ⊢
  -- [ag1 esp_quinticrows_nat: twoPaneMove]
 unfold ub4 at ht
 unfold ub3
 rcases k with _ | _ | k
 · exact hX.segment hlr.le hbound
 · exact(ubW hR hm F.good hRate.scale (hG6 _ _) hlr hbound
    (skK.sound F.good hR.scale ht)).trans (skJ.sound hR.scale hlr.le)
 · exact(ubN hR hm F.good hRate.scale (hG6 _ _) hlr hbound
    (skt.sound F.good hR.scale ht)).trans (nyR.sound hR.scale hlr.le)
end a4x
def rqU.uEg(J:rqU)(n S M T₀ TE d mode s b v denom:ℕ)(C:hJJ)
  (R P «X» : ℕ → ℕ) : Bool :=
 J.toRows.check T₀ TE fun i=>
  C.check S (J.w i) (J.a i) (J.T i) &&
  a4x.check n S M T₀ d mode s b v denom (J.z (i+1)) (J.a i) (J.T i)
   (J.u i) (J.c i) (J.D i) (J.aXv i) R P «X»
theorem rqU.uEh{ι κ:Type*}{I:Finset ι}{weight t N:ι→ℚ}
  {J:rqU}{n S M T₀ TE mode s b v denom:ℕ}{L:aeP (rat S M)}
  {F : aeH} {Q : ℚ} {C : hJJ} {R P «X» : ℕ → ℕ}
  (H:F.kBs κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
  (hX : hJ7 L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
  (hS:S=100000000)(hs:0<s)(hb:0<b)(hr:0<denom)(hQ:rat denom v≤Q)
  (h : J.uEg n S M T₀ TE F.dim mode s b v denom C R P «X» = true) :
  J.toRows.dcu S T₀ TE I weight t:=by
 apply Rows.ready hR.scale h
 intro j _ hj
 rw[Bool.and_eq_true] at hj
 exact a4x.check.sound H hX hR hS hs hb hr hQ (hJJ.check.sound hR.scale hC hj.1) hj.2
end ahk.Certificate
end
