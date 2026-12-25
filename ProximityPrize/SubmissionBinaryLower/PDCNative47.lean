import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
def PayC47 (n o r a b c q:ℤ):Prop:=
 let t0:=n+(0-n)%8
 let t1:=n+(1-n)%8
 let t2:=n+(2-n)%8
 let t3:=n+(3-n)%8
 let t4:=n+(4-n)%8
 let t5:=n+(5-n)%8
 let t6:=n+(6-n)%8
 let t7:=n+(7-n)%8
 o≤ t1∧o≤ t3∧o≤ t5∧o≤ t7∧o≤1 ∧
 r≤ t0∧r≤ t2∧r≤ t4∧r≤ t6 ∧
 a≤2*o+t4∧a≤2*r+t6∧b≤2*o+t3∧b≤2*r+t5∧b≤2*r+1 ∧
 c≤2*o+t2∧c≤2*r+t4 ∧
 q≤ t6+t0+3*a∧q≤2*t7+3*a∧q≤ t6+t3+3*b∧q≤ t7+t2+3*b ∧
 q≤ t1+t3+3*c∧q≤2*t2+3*c
theorem lowerTerm47 (p:Place F) (L x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:Gpoly x0 x1 x2 x3 x6 x7=0)
  (zt:oddG47 x0 x1 x2 x3 x6 x7=0)
  {n o r a b c q h:ℤ} (pay:PayC47 n o r a b c q)
  (l0:p.lb L h) (pu:p.lb u 1)
  (h0:p.lb x0 (n+(0-n)%8))
  (h1:p.lb x1 (n+(1-n)%8))
  (h2:p.lb x2 (n+(2-n)%8))
  (h3:p.lb x3 (n+(3-n)%8))
  (h4:p.lb x4 (n+(4-n)%8))
  (h5:p.lb x5 (n+(5-n)%8))
  (h6:p.lb x6 (n+(6-n)%8))
  (h7:p.lb x7 (n+(7-n)%8)):
  p.lb (L*((VP45 x0 x1 x2 x3 x4 x5 x6 x7 u)^3/((x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2)^2)) (h+q):=by
 obtain ⟨_,_,hk,hl,hr⟩:=components47 x0 x1 x2 x3 x6 x7 z zt
 have shift:=shiftVP47 x0 x1 x2 x3 x4 x5 x6 x7 u z zt
 dsimp only at shift
 have X:(x2+x3+x6+x7)*x3+(x3+x7)*(x2+x3)=x6*x3+x7*x2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3^2+x3*x7)
 have Y:(x1+x3)*x3+(x2+x3)^2=x1*x3+x2^2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x3^2+x2*x3)
 rw[X] at hl
 rw[Y] at hr
 obtain ⟨o1,o3,o5,o7,ou,r0,r2,r4,r6,a1,a2,b1,b2,b3,c1,c2,q1,q2,q3,q4,q5,q6⟩:=pay
 have P:=(((((h1.weaken o1).add (h3.weaken o3)).add (h5.weaken o5)).add
  (h7.weaken o7)).add (pu.weaken ou)).power 2 (by decide)
 have R:=((((h0.weaken r0).add (h2.weaken r2)).add (h4.weaken r4)).add
  (h6.weaken r6)).power 2 (by decide)
 have A:=((P.mul h4).weaken a1).add ((R.mul h6).weaken a2)
 have B:=((P.mul h3).weaken b1).add ((R.mul ((h5.weaken
   (m:=b-2*r) (by omega)).add (pu.weaken (by omega)))).weaken (by omega:b≤_))
 have C:=((P.mul h2).weaken c1).add ((R.mul h4).weaken c2)
 rw[shift]
 refine triple47 p _ _ _ _ _ _ _ _ _ _ _ _ hk hl hr ?_ ?_ ?_
 ·have m:=((h6.mul h0).weaken (m:=q-3*a) (by omega)).add
   ((h7.power 2 (by decide)).weaken (by omega))
  exact l0.mul ((m.mul (A.power 3 (by decide))).weaken (by omega))
 ·have m:=((h6.mul h3).weaken (m:=q-3*b) (by omega)).add
   ((h7.mul h2).weaken (by omega))
  exact l0.mul ((m.mul (B.power 3 (by decide))).weaken (by omega))
 ·have m:=((h1.mul h3).weaken (m:=q-3*c) (by omega)).add
   ((h2.power 2 (by decide)).weaken (by omega))
  exact l0.mul ((m.mul (C.power 3 (by decide))).weaken (by omega))
def SimpleC47 (b ν T:ℤ):Prop:=
 (-15+11*min 0 b≤T)∧(b=0 → -10≤ T)∧(b=1 → -3≤ T)∧(b=2→0≤ T) ∧
 (b=3 → -13≤ T)∧(b=4 → -2≤ T)∧(b=5 → -3≤ T)∧(b=6 → -12≤ T)∧(b=7 → -9≤ T) ∧
 (b=0→(1≤ν → -10≤T)∧(2≤ν → -2≤T)∧(3≤ν→6≤T)∧(4≤ν→30≤T))
theorem simpleC47 (s:Coeff F) (u A:F) (p:Place F) (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (an:A≠0) (ao:p.ord A=0) (nn:jetC47 s u A≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0) {f:F}
  (fn:f≠0) (fp:f+1≠0) (hf:g s u=u/f):
  SimpleC47 (p.ord f) (p.ord (f+1)) (p.ord (jetC47 s u A)):=by
 have gp:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 obtain ⟨z,zt⟩:=zeroG47 s u hu ns zero
 have pay {n o r a b c q:ℤ} (lb:p.lb (g s u+u) n) (price:PayC47 n o r a b c q):
   -15-11*p.ord (g s u)+q≤p.ord (jetC47 s u A):=by
  rw[← shift_g] at lb
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=lowerCoordP45 p (plusOne s) u hu us lb
  simp only[plusOne] at h0 h1 h2 h3 h4 h5 h6 h7
  have sc:p.lb (scale47 s u A) (-15-11*p.ord (g s u)):=by
   right
   unfold scale47
   rw[p.div (pow_ne_zero 24 an) (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)),
    p.mul (pow_ne_zero 15 hu) (pow_ne_zero 11 hg),p.pow an,p.pow hu,p.pow hg,us,ao]
   omega
  exact (lowerTerm47 p (scale47 s u A) _ _ _ _ _ _ _ _ _ z zt price sc
   (Or.inr us.ge) h0 h1 h2 h3 h4 h5 h6 h7).resolve_left nn
 have near {n:ℤ} (b:p.ord f=0) (v:n≤1+p.ord (f+1)):p.lb (g s u+u) n:=by
  right
  rw[show g s u +u=u*(f+1)/f by rw[hf];field_simp;ring,
   p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
  omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun b=> ⟨?_,?_,?_,?_⟩⟩
 ·let d:=min (p.ord (g s u)) 1
  have ld:d≤ p.ord (g s u):=min_le_left _ _
  have od:d≤1:=min_le_right _ _
  have pr:PayC47 d d d (3*d) (3*d) (3*d) (11*d):=by
   unfold PayC47
   exact ⟨by omega,by omega,by omega,by omega,od,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  have h:=pay (Place.lb.add (Or.inr ld) (Or.inr (by omega))) pr
  unfold d at h
  omega
 ·intro hb
  have pr:PayC47 (1) (1) (2) (6) (5) (4) (16):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (0) (1) (0) (6) (1) (4) (12):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-1) (-1) (0) (2) (1) (0) (4):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-2) (-1) (-2) (-6) (-3) (0) (-20):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-3) (-3) (-2) (-6) (-7) (-4) (-20):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-4) (-3) (-4) (-10) (-11) (-12) (-32):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-5) (-5) (-4) (-14) (-15) (-12) (-52):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (-6) (-5) (-6) (-14) (-15) (-16) (-60):=by unfold PayC47;decide
  have h:=pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:PayC47 (2) (1) (2) (6) (5) (4) (16):=by unfold PayC47;decide
  have h:=pay (near b (by omega)) pr
  omega
 ·intro hb
  have pr:PayC47 (3) (1) (4) (6) (5) (12) (24):=by unfold PayC47;decide
  have h:=pay (near b (by omega)) pr
  omega
 ·intro hb
  have pr:PayC47 (4) (1) (4) (6) (9) (12) (32):=by unfold PayC47;decide
  have h:=pay (near b (by omega)) pr
  omega
 ·intro hb
  have pr:PayC47 (5) (1) (6) (14) (13) (12) (56):=by unfold PayC47;decide
  have h:=pay (near b (by omega)) pr
  omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
def Trial.TableC47 (m z b ν T:ℤ):Prop:=
 (m=0→z=0→(if b≤0 then 11*b else -9*b)≤T) ∧
 (m=0→0< z→2*min 0 b≤T) ∧
 (m=1→Trial.SimpleC47 b ν T) ∧
 (2≤ m→5*ν-6≤T)
namespace Native
open Trial
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Hasse (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem global_jetC47 (p:Place E)
  (src: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty: ∀ a:F[X],p.ord (φ a) = -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0)
  (ns: ∀ z:E,z^2≠φ J/φ e) (zero:tri45 s (φ J/φ e)=0)
  (ha:φ ((J*e).derivative)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (cap: ∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (jetC47 s u A) (-24*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 have xn:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have xt:p.ord (φ X) = -1:=by rw[infty,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,infty]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.Wronskian J e] at ha ⊢
 have uo:p.ord (φ J/φ e) ≤0:=by rw[p.div hJ he,infty,infty];omega
 apply globalC47 s (φ J/φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
  (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg ns zero ha uo hz (by omega)
 ·exact Or.inr (infty e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
theorem finite_jetC47 (p:Place E)
  (src: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (place: ∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns: ∀ z:E,z^2≠φ J/φ e)
  (hg:g s (φ J/φ e)≠0) (cop:p.ord (φ J)=1→p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f)
  (zero:tri45 s (φ J/φ e)=0):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  jetC47 s u A≠0→TableC47 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (jetC47 s u A)):=by
 dsimp only
 intro hn
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
  exact ⟨fun h=> by omega,fun h=> by omega,fun _=>
   simpleC47 s (φ J/φ e) _ p (div_ne_zero hJ he) us hg ha av hn ns zero fn fp hf,fun h=> by omega⟩
 classical
 have xn:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have xt:p.ord (φ (X-C x))=1:=by
  rw[place,rootMultiplicity_X_sub_C];simp
 have regular (a:F[X]):0≤p.ord (φ a):=by rw[place];exact Int.natCast_nonneg _
 have den:p.lb (φ e) 0:=Or.inr (regular _)
 have jd:=p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
 have ed:=p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
 have base:p.lb (φ J) 0:=Or.inr (regular _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
  (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Wronskian]
  exact Or.inr (le_refl _)
 have mt:=p.mul hJ he
 rw[← map_mul] at mt
 have hd:=(p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at hd
 have low:=hd.resolve_left ha
 have z0:=regular e
 have am:p.ord (φ J)-1≤p.ord (φ ((J*e).derivative)):=by omega
 have fh:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf]
  exact div_div_cancel₀ (div_ne_zero hJ he)
 rw[←N.Wronskian] at ha am
 have a0:=regular ((J*e).derivative)
 rw[←N.Wronskian] at a0
 rw[←N.Wronskian] at hn ⊢
 let u:=φ J/φ e
 let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
 have hc:=N.translated_coordinate src x
 have heq:φ e*u=φ J:=mul_div_cancel₀ _ he
 have un:=div_ne_zero hJ he
 have av:p.lb A 0:=Or.inr a0
 have B:=b.weaken (m:=0) (by decide)
 have C':=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div hJ he
 have go:=p.div un hg
 rw[fh] at go
 refine ⟨?_,?_,fun h=> False.elim (hm h),?_⟩
 ·intro j0 e0
  have us:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  exact (ordinaryC47 s u d (φ J) (φ e) p hc xn xt heq un du hg ns us zero ha av B C' D den os).resolve_left hn
 ·intro j0 ep
  have q:=(poleC47 s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha ep rfl
   (by unfold u;omega) av B C' D).resolve_left hn
  rw[fh] at q
  exact q
 ·intro hm2
  exact (multipleC47 s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end
section
open Polynomial B6407NativePlace Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Trial.ExtraC47 (J e:F[X]) (f:E) (H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0∧4*H*spatialDegree v≤24*(8*Z+Y)+8*max 0 δ ∧
  ∀ x:F,TableC47 (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
theorem Trial.native_certificateC47 (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (cop: ∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree) (gate:Zero45 J e f) (res: ¬ZeroE45 J e f):
  ExtraC47 J e f H Z Y (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain ⟨d,N⟩:=native_exists F
 have hx: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.ratio_nonzero J e (hx e he) ha
 obtain ⟨s,hs',gzero⟩:=gate
 have hs:u/f=g s u:=hs'.symm
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have cap' (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 by_cases z:jetP45 s u A=0
 ·exact False.elim (res ⟨s,hs.symm,gzero,z⟩)
 have tzero:tri45 s u=0:=by
  change jet45 s u A=0 at gzero
  unfold jet45 at gzero
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp gzero).resolve_right (pow_ne_zero 3 hg))).resolve_left (pow_ne_zero 21 hn)
 have raw:rawP45 s u≠0:=by
  intro x
  apply z
  unfold jetP45
  rw[x,mul_zero,zero_div]
 have cn:=jetC47_nonzero s u A un hg hn ns tzero raw
 refine ⟨jetC47 s u A,cn,?_,?_⟩
 ·have q1:=N.global_jetC47 (infinity F) rational_square_parity ip s J e
   (hx J hJ) (hx e he) hg ns tzero hn P hp deg cap'
  have high: -24*P+2*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
    ≤ -spatialDegree (jetC47 s u A):=q1.resolve_left cn
  have uf:u/g s u=f:=by rw[←hs];exact div_div_cancel₀ un
  have us:(infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ):=by
   unfold u
   rw[(infinity F).div (hx J hJ) (hx e he),ip,ip];omega
  rw[uf,us] at high
  change -24*P+2*min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
   ≤ -spatialDegree (jetC47 s u A) at high
  rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
  ·rw[min_eq_left v] at high
   linarith only[mul_le_mul_of_nonneg_left high hh.le,cost,
    le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  ·rw[min_eq_right v] at high
   linarith only[mul_le_mul_of_nonneg_left high hh.le,cost,
    le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
 ·intro x
  rw[←ep x J,←ep x e]
  exact N.finite_jetC47 (finite x) rational_square_parity x (ep x)
   s J e (hx J hJ) (hx e he) hn du ns hg (fun t=> by rw[ep];rw[ep] at t;exact cop x t)
   f fn f1 hs.symm tzero cn
