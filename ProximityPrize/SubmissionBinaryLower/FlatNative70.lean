import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem uBAL {D:ubN} (bn:D.gj 1≠0)
   (On:rationalOdd (udN D)≠0)
   (od:rationalDerivative (rationalOdd (udN D))=0)
   (x:L):0≤ord x (ext (rationalOdd (udN D))) ∧
    ord x (ext (planeMap (D.gj 2)))≤2*ord x (ext (rationalOdd (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 -- The locator has only simple zeros. Differentiation can remove
 -- one further copy of a zero of the leading coefficient.
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1≤ord x (ext (udN D)):=by
  rw[udN,map_div₀,ord_div x (en70 cn) (en70 Mn),
   map_mul,map_mul,ord_mul x (en70 (nz _ D.ucc)) (en70 (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:rationalDerivative (ext (udN D))=(ext (rationalOdd (udN D)))^2:=by
  rw[uh8,←map_pow];rfl
 have up:=ugV x (en70 bn') (e.symm ▸ pow_ne_zero 2 (en70 On))
 rw[e,ord_pow x (en70 On)] at up
 have ev:=even70 x On od
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
private theorem flat75site (a p r l:ℤ) (ha:0≤a) (ho:l=0∨l=1) (hp:-3*l≤p)
   (hf:2*max 0 (-(a+2*r))≤a-a%2+2*l) : 0≤ r+p-(r+p)%2+4*l+a:=by omega

theorem flat75 (d:Data) (D:ubN) (sites:∀x:L,Data.Site d x (uem D x) (ucY D x))
    (kd:rationalDerivative d.k=0)
    {H:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0)
    (low:4*(spatialDegree d.P+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree d.a) +
        max (spatialDegree H-spatialDegree d.a-6291456) (7+4*spatialDegree d.T) < 0) :
    rationalDerivative (d.R*d.T)=0:=by
 by_contra nt
 have n:rationalDerivative (d.R*d.P)≠0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,zero_mul,zero_add]
  exact mul_ne_zero d.kn nt
 let S:=support (ext (rationalDerivative (d.R*d.P))) ∪ support (ext d.a)
 have sd:=ujZ _ n S Finset.subset_union_left
 have sa:=ujZ _ d.an S Finset.subset_union_right
 have ol:=umP D S
 have row (x:L) (_:x∈S) :
    0≤ord x (ext (rationalDerivative (d.R*d.P))) +4*ucY D x + ord x (ext d.a) := by
  have up:=ugV x (en70 (mul_ne_zero d.rn d.pn)) (by rw[uh8];exact en70 n)
  rw[uh8,map_mul,ord_mul x (en70 d.rn) (en70 d.pn)] at up
  have h:=(sites x).fj
  have p:=(sites x).ht
  have ha:=(sites x).ha
  have u:=(sites x).lo
  exact (flat75site _ _ _ _ ha u p h).trans (add_le_add_left (add_le_add_left up _) _)
 have sl:=Finset.sum_le_sum row
 simp only[Finset.sum_const_zero,Finset.sum_add_distrib,←Finset.mul_sum,sd,sa] at sl
 obtain ⟨l,g,lp,ls,_,de⟩:=uA9n
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let Q:=planeMap g
 let zeta75:=d.R+Q^2*d.T
 have dz:rationalDerivative (zeta75*d.P)=rationalDerivative (d.R*d.P):=by
  unfold zeta75
  rw[add_mul,show Q^2*d.T*d.P=d.k*(Q*d.T)^2 by unfold Data.P;ring,ufR,ugO d.k,kd,uhJ]
  ring
 have zn:zeta75≠0:=by intro h;rw[h,zero_mul,umm] at dz;exact n dz.symm
 have dg:=ujh (zeta75*d.P) (by rw[dz];exact n)
 rw[dz,uc8 zn d.pn] at dg
 let M:=planeMap Ndom
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*(d.R^4+M*d.T^4):=by rw[norm];unfold M;ring
 have wn:d.R^4+M*d.T^4≠0:=by intro e;exact div_ne_zero hn d.an (by rw[form,e,mul_zero])
 have dw:=congrArg spatialDegree form
 have mn:M≠0:=Mn
 rw[ufz hn d.an,uc8 (pow_ne_zero 3 mn) wn,udA mn,ds] at dw
 have e:zeta75^4=(d.R^4+M*d.T^4)+planeMap l*d.T^4:=by
  have eq:M=planeMap l+Q^8:=by unfold M Q;rw[de,map_add,map_pow]
  unfold zeta75
  rw[show 4=(2:ℕ)^2 by decide,add_pow_char_pow _ _ 2,mul_pow,←pow_mul,eq]
  norm_num
  linear_combination -(planeMap l*d.T^4)*CharTwo.two_eq_zero (R:=E)
 have eq:=ukm (show (d.R^4+M*d.T^4)+planeMap l*d.T^4≠0 by rw[←e];exact pow_ne_zero _ zn)
 rw[←e,udA zn,uc8 ln (pow_ne_zero _ d.tn),udA d.tn,spatialDegree_algebraMap] at eq
 clear * - dw dg sl ol low eq ls
 omega


set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
open uACv

def FlatGate75 (t a k T l ε:ℤ) :=
 4*(k+T+4*l+a)+max (t+4*ε-a-2097156) (7+4*T)<0


namespace Data
variable (d:Data)
private theorem eo75 {b D:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (eq:D^2=d.Q*d.o)
    (nd:rationalDerivative D≠0):
    4*spatialDegree (rationalDerivative D)≤
    max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=D+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative D:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>nd (by rw[←hd,e,umm])
 have he:h^4=d.lam*b*d.o^2+planeMap low*d.o^4:=by
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,eq,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,
    bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=ukm (he ▸ pow_ne_zero 4 hn : d.lam*b*d.o^2+planeMap low*d.o^4≠0)
 rw[←he,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,d.ld,spatialDegree_algebraMap] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega

theorem apLink75 {g D c:E} (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k) :
    rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R) ∧
    rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P:=by
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply sqeq
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[ck,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,ugO D,ugO d.Q,ugO (g*d.R^2),ugO g,uhJ,qd,gd,fl]
  ring
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 rw[ugO] at fr
 rw[ugO,ugO d.a d.R]
 linear_combination d.a*fr-(d.a*d.P*rationalDerivative d.R)*CharTwo.two_eq_zero (R:=E)

theorem apUpper75 {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (np:rationalDerivative (d.a*d.P)≠0):
    4*(spatialDegree (rationalDerivative (d.a*d.P))+spatialDegree d.R-spatialDegree d.P)≤
    max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
        (2*spatialDegree d.k-4*spatialDegree d.R):=by
 obtain ⟨D,hD⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨first,second⟩:=d.apLink75 gl qd gd kd fl hD.symm hc.symm
 have nr:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero np d.rn;rw[second,z,zero_mul]
 have dg:=congrArg spatialDegree second
 rw[uc8 np d.rn,uc8 nr d.pn] at dg
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 have sg:=congrArg spatialDegree gl
 rw[udA gn,d.ld] at sg
 have sc:=congrArg spatialDegree hc
 rw[udA cn] at sc
 have ex:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[first,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ff:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) nr
 have sd:=congrArg spatialDegree ex
 rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.rn)) nr,uc8 gn (pow_ne_zero _ d.rn),udA d.rn] at sd
 by_cases z:rationalDerivative D=0
 ·rw[z,zero_mul,add_zero] at sd ex
  have g1:=ujh _ (show rationalDerivative (c*d.R)≠0 by rw[←ex];exact ff)
  rw[uc8 cn d.rn] at g1
  clear * - g1 dg sg sc sd
  omega
 have g2:=d.eo75 bg bn hD.symm z
 by_cases y:rationalDerivative (c*d.R)=0
 ·rw[y,zero_add,uc8 z (pow_ne_zero _ d.rn),udA d.rn] at sd
  clear * - g2 dg sg sc sd
  omega
 have g1:=ujh _ y
 rw[uc8 cn d.rn] at g1
 have bnd:=ukm (show rationalDerivative (c*d.R)+rationalDerivative D*d.R^2≠0 by rw[←ex];exact ff)
 rw[uc8 z (pow_ne_zero _ d.rn),udA d.rn] at bnd
 clear * - g2 dg sg sc sd g1 bnd
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


set_option maxHeartbeats 3000000
namespace Data
def LowSite75 (a k p v r i l j:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 0≤a ∧ -3*l≤p ∧ -2*l≤k ∧ k%2=0 ∧ v%2=0 ∧
 (l=0∨l=1) ∧ (i=0∨i=1) ∧ i≤l ∧
 (j=0∨j=1) ∧ (l=0∨j=0) ∧ 4*j-3*l≤p ∧
 i+8*j≤2*v+8*l+a ∧ 2*f≤a-a%2+2*l ∧ 4*j-4*l≤v+f ∧
 (i=1→a=1→v= -4→0≤r) ∧
 (i=1→v< -4→ -2≤v+f) ∧ 2*f≤k+4 ∧ (a+p)%2=0 ∧ (p+r)%2=0

theorem lowE75 {a k p v r i l j e c:ℤ}
    (h:LowSite75 a k p v r i l j) (ck:2*c=k)
    (ee:0≤e) (de:c+r-(c+r)%2≤2*r+e):
    0≤69*a-83*(a%2)+180*v+14*p-222*i+1000*l-720*j+21*e:=by
 unfold LowSite75 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 let b:=a/2
 let y:=4*j-4*l-v
 have bj:0≤b:=by unfold b;omega
 have yf:y≤max 0 (-(a+2*r)):=by unfold y;omega
 have yb:y≤b+l:=by unfold b;omega
 have ye:y%2=0:=by unfold y;omega
 have ey2:0<y→3*y+2*b-6≤2*e:=by
  intro pos
  have ab:2*b≤a:=by unfold b;omega
  clear * - yf kr ab pos de ck
  omega
 have gap:0≤138*b-180*y+21*e+224*l-222*i:=by
  by_cases pos:0<y
  swap
  ·clear * - pos bj ee il ll;omega
  have ey3:=ey2 pos
  by_cases ge:b≥y+1
  ·clear * - ge ey3 pos il ll;omega
  rcases ll with ll1|ll1
  ·have be:b=y:=by clear * - ge yb ll1;omega
   have hy:2*y≤e:=by
    by_cases big:6≤y
    ·clear * - ey3 be big;omega
    have ab:2*b≤a:=by unfold b;omega
    have qr:(a+r)%2=0:=by omega
    have low:0≤c:=by omega
    have h4:y=2∨y=4:=by omega
    rcases h4 with h|h
    ·have hr:r≤ -4:=by clear * - qr ab yf be h;omega
     clear * - de low hr h;omega
    have hr:r≤ -6:=by clear * - ab yf be h;omega
    have hc:c≥2:=by omega
    clear * - de hc hr h;omega
   clear * - be hy il ii ll1;omega
  have ii0:i=0:=by
   have vv:v< -4:=by unfold y at pos;clear * - pos lj ll1;omega
   by_contra bad
   have hh:=fr (by omega) vv
   clear * - hh pos ge fj yb ll1 lj
   unfold b y at *
   omega
  clear * - ey3 ii0 ll1 yb pos;omega
 unfold b y at gap
 have px:a%2≤p+4*l:=by
  clear * - pj ll jj ap
  by_cases z:p=0
  ·omega
  omega
 clear * - gap px
 omega

theorem lowW75 {a k p v r i l j w g c:ℤ}
    (h:LowSite75 a k p v r i l j) (ck:2*c=k) (cs:(c+r)%2=0)
    (eq:2*w=r+k-p) (de:w-w%2≤g):
    0≤a-a%2-k+2*p+4*l-2*j+2*g:=by
 unfold LowSite75 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 have ur:a-a%2+r+l≥0:=by clear * - a0 ll fj;omega
 have uu:a-a%2+p+r+4*l-2*j≥0:=by omega
 have ueven:(a-a%2+p+r+4*l-2*j)%2=0:=by omega
 by_cases pos:a-a%2+p+r+4*l-2*j≥2
 ·clear * - pos ck eq de;omega
 have zero:a-a%2+p+r+4*l-2*j=0:=by omega
 have bb:(l=0∧p=0∧r=0) ∨ (l=1∧p= -3∧r= -1):=by
  clear * - a0 ll fj pj jj zero ap rp ur
  omega
 rcases bb with ⟨h,hp,hr⟩|⟨h,hp,hr⟩ <;> clear * - hp hr eq de ck cs zero <;> omega

theorem lowF75 {a k p v r i l j w c:ℤ}
    (h:LowSite75 a k p v r i l j) (ck:2*c=k) (cs:(c+r)%2=0)
    (eq:2*w=r+k-p) (de:w%2=0):
    0≤5*a-5*(a%2)+7*v+2*p+2*r-8*i+36*l-15*j:=by
 unfold LowSite75 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 have ep:(p+r)%4=0:=by clear * - ck cs eq de;omega
 let b:=a/2
 have b0:0≤b:=by unfold b;omega
 have g0: -3*b-1-l≤2*r:=by unfold b;omega
 have g1:4*j-4*l-b≤v:=by unfold b;omega
 have ar:0≤a%2:=by omega
 have goal:0≤10*b+7*v+2*(p+r)-8*i+36*l-15*j:=by
  by_cases az:l=0
  ·clear * - pj g0 g1 az il ii jj ep ev rp
   omega
  have ll1:l=1:=by omega
  have jj1:j=0:=by omega
  rcases ii with ii1|ii1
  ·clear * - ii1 ll1 jj1 g0 g1 pl
   omega
  by_cases vv:v< -4
  ·have f1:=fr ii1 vv
   have g2:-3-b≤v:=by unfold b;omega
   clear * - ll1 jj1 ii1 g0 g2 pl ev
   omega
  by_cases bb:1≤b
  ·clear * - bb ll1 jj1 ii1 g0 vv pl ev
   omega
  have aa:a≤1:=by unfold b at bb;omega
  have h:r≥0 ∨ v≥ -2:=by omega
  clear * - h pl ll1 jj1 ii1 g0 vv ep b0
  omega
 unfold b at goal
 clear * - goal
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

open uACv
set_option maxHeartbeats 750000
set_option maxRecDepth 560
theorem strong75 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (x:L) :
  let f:=max 0 (-ord x (ext (ukS S p q)))
  let k:=ord x (ext (udG p q r))
  let u:=ord x (ext (ud5 S q r))
  (2*f≤k+4 ∧ f≤1+ord x (ext (planeMap q))) ∧ (uem D x=1→k+u< -4→ -2≤k+u+f):=by
 dsimp only
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0≤ ord x P:=by dsimp only[P]; rw[ucj]; positivity
 have Q0:0≤ ord x Q:=by dsimp only[Q]; rw[ucj]; positivity
 have B0:0≤ ord x B:=by dsimp only[B]; rw[ucj]; positivity
 have Pv:0≤ ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0≤ ord x (B^2*v):=umt S 1 0 r r2 x
 have Lder:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=Lder.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (rationalDerivative M)=0:=by rw[Lder,uiZ]
 have me1:ord x M≤1:=by have h:=ugV x mN md;clear * - h unit;omega
 let m:=max 0 (-ord x v)
 have kBound:m-2≤ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  unfold m
  clear * - h me1
  omega
 have ma:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   clear * - Q0
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  clear * - Q0 Qv
  unfold m
  omega
 constructor
 ·change 2*max 0 (-ord x J)≤ord x k+4 ∧ max 0 (-ord x J)≤1+ord x Q
  by_cases jn:J=0
  ·rw[jn,uli];clear * - ma kBound Q0;omega
  have lo2: -m≤2*ord x (M*J):=by
   have qv:Q*v=0∨-(m/2)≤ord x (Q*v):=by
    by_cases z:v=0
    ·left;rw[z,mul_zero]
    right
    rw[ord_mul x qN z]
    clear * - mq
    unfold m at *
    omega
   have ll:=uhn x (show Q*v+P≠0 by rw[←line];exact mul_ne_zero mN jn) qv
     (.inr (show -(m/2)≤ord x P by clear * - P0 ma;omega))
   rw[←line] at ll
   clear * - ll
   omega
  rw[ord_mul x mN jn] at lo2
  clear * - ma mq kBound lo2 me1
  omega
 intro one small
 have low1:ucY D x=1:=by
  have h:=(u0v D x).2
  have l:ucY D x=0∨ucY D x=1:=by unfold ucY;split<;>simp
  clear * - h l one
  omega
 have hxLow:x∈uxJ D:=by
  by_contra h
  unfold ucY at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have uq:Q*v^2=0∨max (-2*m) (min 0 (1+ord x J)-m)≤ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0∨1+ord x J≤ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear * - b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[←quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[←quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change ord x k+ord x U< -4 at small
 change -2≤ord x k+ord x U+max 0 (-ord x J)
 have mp:0<m:=by clear * - ma kBound small u; omega
 have pos:0<m→ext (planeValue S+planeMap (C 0))≠0 ∧
   ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
  intro hm
  rw[map_zero,map_zero,add_zero,low1]
  change v≠0∧ord x v=_
  unfold m at hm ⊢
  constructor
  ·intro z;rw[z,uli] at hm;omega
  omega
 have d:=uAjD S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one (.inr mp)
 have vn:0≤udQ D x:=by unfold udQ;split<;>omega
 change m+1≤ord x k-4*udQ D x+2*ucY D x at d
 clear * - d vn u low1 mp small
 omega

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
theorem wUpper75 {H w:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0) (ws:w^2=d.R/d.T) (wd:rationalDerivative w≠0):
    8*spatialDegree (rationalDerivative w) ≤
    max (spatialDegree H-spatialDegree d.a-6291456-4*spatialDegree d.T) 15:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 4 (by decide)
 change l.natDegree<16 at ls
 change Ndom=l+g^16 at de
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^8+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(planeMap g)^2
 have hd:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[←hd,z,umm])
 have eq:h^8=w^8+M+planeMap l:=by
  have eq1:M=planeMap l+(planeMap g)^16:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  linear_combination -planeMap l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^8+M+planeMap l≠0 by rw[←eq];exact pow_ne_zero _ hz)
 rw[←eq,udA hz,spatialDegree_algebraMap] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega

theorem eLink75 {D c:E} (cs:c^2=d.k)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0) :
   2*spatialDegree (rationalDerivative D)≤spatialDegree d.k-2*spatialDegree d.R:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have h:=ujh (c*d.R) (by rw[link];exact mul_ne_zero dn (pow_ne_zero _ d.rn))
 rw[link,uc8 dn (pow_ne_zero _ d.rn),udA d.rn,uc8 cn d.rn] at h
 have eq:=congrArg spatialDegree cs
 rw[udA cn] at eq
 omega

theorem eAt75 {D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0)
   {x:L} {i l:ℤ} (s:d.Site x i l):
   let e:=atX x (rationalDerivative D)
   let b:=atX x c+atX x d.R
   0≤e ∧ b-b%2≤2*atX x d.R+e:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have nn:D≠0:=by intro z;apply dn;rw[z,umm]
 have da:=congrArg (fun v=>ord x (ext v)) ds
 rw[map_pow,map_mul,ord_pow x (en70 nn),ord_mul x (en70 d.qn) (en70 d.onz)] at da
 have dr:=ugV x (en70 nn) (by rw[uh8];exact en70 dn)
 rw[uh8] at dr
 have mr:=mul_ne_zero dn (pow_ne_zero 2 d.rn)
 have tr:=ugV x (en70 (mul_ne_zero cn d.rn)) (by rw[uh8,link];exact en70 mr)
 rw[uh8,link,map_mul (ext) c,map_mul (ext) (rationalDerivative D),map_pow,
   ord_mul x (en70 cn) (en70 d.rn),ord_mul x (en70 dn) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn)] at tr
 have hq:=s.hq
 have ho:=s.ho
 norm_num only[Nat.cast_ofNat] at tr da
 dsimp only[atX] at hq ho ⊢
 omega
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
def Strong75 (a k v r q i l:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 (2*f≤k+4 ∧ f≤1+q) ∧
 (i=1→v< -4→ -2≤v+f) ∧ (l=1→0<f→ -3≤v+f)

theorem apLsite75 {g D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
    (qd:rationalDerivative d.Q=0) (gl:g^2=d.lam)
    (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R))
    (bridge:rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P)
    (dn:rationalDerivative (d.a*d.P)≠0)
    {x:L} {i l j:ℤ} (s:d.Site x i l)
    (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (lj:l=0∨j=0)
    (hi:Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l) :
    -5*atX x d.V-28*l+4*i+20*j≤2*atX x (rationalDerivative (d.a*d.P)):=by
 have lo:=s.lo;have il:=s.sub;have one:=s.one;have p:=s.ht;have ha:=s.ha
 have hv:=s.hv;have vv:=s.ev;have v0:=s.v0;have fj:=s.fj
 have base:=ugV x (en70 (mul_ne_zero d.an d.pn)) (by rw[uh8];exact en70 dn)
 rw[uh8,map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at base
 let m:=4*j-4*l-atX x d.V
 by_cases mp:0<m
 swap
 ·unfold m at mp
  clear * - mp lj lo il one p ha hv vv base credit
  unfold atX at *
  rcases credit with z|⟨z,_,pt,_⟩ <;> omega
 let r:=atX x d.R
 let f:=max 0 (-(atX x d.a+2*r))
 obtain ⟨⟨hk,hq⟩,ii,li⟩:=hi
 have strong:m+l+i≤f:=by
  unfold m at *
  unfold f r
  clear * - mp credit lj lo il v0 one ii li
  rcases credit with z|⟨z,_,_,hh⟩ <;> omega
 have even:m%2=0:=by unfold m;omega
 have aa:2*m+2*i≤atX x d.a:=by unfold f at strong;unfold r at strong;clear * - fj strong;omega
 have rr:2*r≤ -3*m-3*i-l:=by
  unfold f at strong
  clear * - aa lo one strong mp
  omega
 have cN:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dN:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←ds,z,zero_pow (by decide)]
 have gN:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have qr:=even70 x d.qn qd
 have oe:=even70 x d.onz d.od
 have qo:m≤atX x d.Q ∧ m≤atX x d.o:=by
  have keep:=s.keep71
  unfold f r at strong
  change atX x d.Q%2=0 at qr
  change atX x d.o%2=0 at oe
  clear * - aa keep hq strong qr oe lo one even
  omega
 have dh:m≤ord x (ext D):=by
  have h:=congrArg (fun y=>ord x (ext y)) ds
  rw[map_pow,map_mul,ord_pow x (en70 dN),ord_mul x (en70 d.qn) (en70 d.onz)] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold atX at qo
  omega
 have ch: -1≤ord x (ext c):=by
  have h:=congrArg (fun y=>ord x (ext y)) cs
  rw[map_pow,ord_pow x (en70 cN)] at h
  norm_num only [Nat.cast_ofNat] at h
  have lb:=s.hk
  unfold atX at lb
  omega
 have gn:ord x (ext g)=0:=by
  have h:=congrArg (fun y=>ord x (ext y)) gl
  rw[map_pow,ord_pow x (en70 gN),d.lo] at h
  omega
 have rN:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero dn d.rn;rw[bridge,z,zero_mul]
 have id:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[link,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have lhs:=en70 (mul_ne_zero (mul_ne_zero gN (pow_ne_zero 2 d.rn)) rN)
 have res:m+2*r≤ord x (ext (g*d.R^2*rationalDerivative (d.a*d.R))):=by
  rw[id,map_add]
  rw[←min_self (m+2*r)]
  apply uhn x (by rw[←map_add,←id];exact lhs)
  ·by_cases z:rationalDerivative (c*d.R)=0
   ·left;rw[z,map_zero]
   right
   have h:=ugV x (en70 (mul_ne_zero cN d.rn)) (by rw[uh8];exact en70 z)
   rw[uh8,map_mul,ord_mul x (en70 cN) (en70 d.rn)] at h
   clear * - ch h rr mp even one lo
   unfold r at *
   unfold atX at *
   omega
  ·by_cases z:rationalDerivative D=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=ugV x (en70 dN) (by rw[uh8];exact en70 z)
   rw[uh8] at h
   rw[map_mul,map_pow,ord_mul x (en70 z) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn)]
   norm_num only [Nat.cast_ofNat]
   unfold r at *
   unfold atX at *
   clear * - h dh even
   omega
 rw[map_mul,map_mul,map_pow,ord_mul x (mul_ne_zero (en70 gN) (pow_ne_zero _ (en70 d.rn))) (en70 rN),
   ord_mul x (en70 gN) (pow_ne_zero _ (en70 d.rn)),ord_pow x (en70 d.rn),gn] at res
 norm_num only [Nat.cast_ofNat] at res
 have h:=congrArg (fun y=>ord x (ext y)) bridge
 rw[map_mul,map_mul,ord_mul x (en70 dn) (en70 d.rn),ord_mul x (en70 rN) (en70 d.pn)] at h
 clear * - h res rr p il lo one
 unfold m r at *
 unfold atX at *
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


def LowEnd75 (a k p v r l i j z T t ε:ℤ):Prop:=
 0≤2*(69*a-83*z+180*v+14*p-222*i+1000*l-720*j)+21*(k-2*r) ∨
 0≤4*(a-z-k+2*p+4*l-2*j)+max (t+4*ε-a-2097156-4*T) 15 ∨
 0≤5*a-5*z+7*v+2*p+2*r-8*i+36*l-15*j

theorem disjoint75 (D:ubN) (x:L):ucY D x=0 ∨ uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain ⟨i,hi,ei⟩:=Finset.mem_map.mp l
  obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp z
  have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ei.trans ej.symm))
  have il:D.k i<2:=(Finset.mem_filter.mp hi).2
  have jj:D.k j=3:=(Finset.mem_filter.mp hj).2
  rw[eq] at il
  omega
 exact .inl (if_neg l)
namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i≤3)
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd
set_option maxHeartbeats 2700000
theorem apLow75 (np:rationalDerivative (d.a*d.P)≠0):
 -5*spatialDegree d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)≤2*spatialDegree (rationalDerivative (d.a*d.P)):=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨link,bridge⟩:=d.apLink75 gl qd gd kd fl he.symm hc.symm
 let s:=ui8 D∪(uqV D∪(support (ext d.V)∪support (ext (rationalDerivative (d.a*d.P)))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sp:=ujZ _ np s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr h)))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.apLsite75 hc.symm he.symm qd gl link bridge np
      (sites x) (credits x) (disjoint75 D x) (extra x))
 simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sv,oi,sj] at ch
 linarith only[ch,ol]

theorem low75 {H:E} (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H≤t+4194300+4*ε)
    (ad:d.a=planeMap (D.gj 2))
    (np:rationalDerivative (d.a*d.P)=0):
    LowEnd75 (spatialDegree d.a) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V)
       (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
       (spatialDegree d.T) t ε:=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 obtain ⟨link,bridge⟩:=d.apLink75 gl qd gd kd fl he.symm hc.symm
 rw[np,zero_mul] at bridge
 have arn: rationalDerivative (d.a*d.R)=0:=(mul_eq_zero.mp bridge.symm).resolve_right d.pn
 rw[arn,mul_zero,add_zero] at link
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨w,hw⟩:=(uh9 _).mp wr
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[hw,z,zero_pow (by decide)]
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext (rationalDerivative e))∪
      support (ext (rationalDerivative w))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd: (∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod] <;> omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have ck (x:L):2*atX x c=atX x d.k:=by
  unfold atX;rw[hc,map_pow,ord_pow x (en70 cn)];norm_num
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 have site (x:L):LowSite75 (atX x d.a) (atX x d.k) (atX x d.P) (atX x d.V)
    (atX x d.R) (uem D x) (ucY D x) (uk3 D x):=by
  have u:=sites x
  have p1:=even70 x (mul_ne_zero d.an d.pn) np
  have p2:=even70 x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at p1
  rw[map_mul,ord_mul x (en70 d.rn) (en70 d.pn),add_comm] at p2
  obtain ⟨⟨kr,_⟩,uu,_⟩:=extra x
  have jj:=credits x
  have lj:=disjoint75 D x
  refine ⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p1,p2⟩
  ·exact jj.imp_right And.left
  ·have ht:=u.ht;clear * - ht jj;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear * - hv fj ll il jj lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear * - v0 ll jj;omega
 unfold LowEnd75
 by_cases dn:rationalDerivative e≠0
 ·left
  have se:=ujZ _ dn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>lowE75 (site x) (ck x)
     (d.eAt75 hc.symm he.symm link dn (sites x)).1 (d.eAt75 hc.symm he.symm link dn (sites x)).2)
  simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se] at ch
  linarith only[ch,ol,d.eLink75 hc.symm link dn]
 right
 have dn0:=not_ne_iff.mp dn
 rw[dn0,zero_mul] at link
 have cs (x:L):(atX x c+atX x d.R)%2=0:=by
  have hh:=even70 x (mul_ne_zero cn d.rn) link
  rw[map_mul,ord_mul x (en70 cn) (en70 d.rn)] at hh
  exact hh
 have we (x:L):2*atX x w=atX x d.R+atX x d.k-atX x d.P:=by
  have h:=congrArg (fun y=>ord x (ext y)) hw
  rw[map_div₀,map_pow,ord_pow x (en70 wn),ord_div x (en70 d.rn) (en70 d.tn)] at h
  unfold atX
  rw[Data.P,map_mul,ord_mul x (en70 d.kn) (en70 d.tn)]
  norm_num only[Nat.cast_ofNat] at h
  clear * - h
  omega
 by_cases wd:rationalDerivative w≠0
 ·left
  have sw:=ujZ _ wd s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h))))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>lowW75 (site x) (ck x) (cs x) (we x)
      (show atX x w-atX x w%2≤atX x (rationalDerivative w) from by
       unfold atX
       rw[←uh8]
       apply ugV x (en70 wn)
       rw[uh8]
       exact en70 wd))
  simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,sw] at ch
  have wg:=d.wUpper75 norm hn hw.symm wd
  clear * - ch ol wg hd
  omega
 right
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>lowF75 (site x) (ck x) (cs x) (we x) (even70 x wn (not_ne_iff.mp wd)))
 simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj] at ch
 linarith only[ch,ol]
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

def Limit75 (a o k u r T b l i j z t ε:ℤ):Prop:=
 let p:=k+T
 let v:=k+u
 LowEnd75 a k p v r l i j z T t ε ∨
 ((2*k-4*r≤2*(t+o) ∧ b≤2*t ∧ 7+2*o≤2*t) →
   (-5*v-28*l+4*i+20*j+2*r≤2*p+t+o ∧ ¬ CGate75 a o p v r l i j (t+o)))

namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i≤3)
 (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd

set_option maxHeartbeats 3200000
theorem limit75 {b H:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
    (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H≤t+4194300+4*ε) (ad:d.a=planeMap (D.gj 2)):
    Limit75 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
     (spatialDegree d.R) (spatialDegree d.T) (spatialDegree b) ((D.n0+D.n1:ℕ):ℤ)
     D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree t ε:=by
 unfold Limit75
 dsimp only
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un
 rw[←dp,←dv]
 by_cases np:rationalDerivative (d.a*d.P)=0
 ·exact .inl (d.low75 D sites cap credits extra kd qd fl gl gd hn norm t ε hd ad np)
 right
 rintro ⟨h1,h2,h3⟩
 have up (h:rationalDerivative (d.a*d.P)≠0):
     2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R≤2*spatialDegree d.P+(t+spatialDegree d.o):=by
  have H1:=d.apUpper75 bg bn gl qd gd kd fl h
  clear * - h1 h2 h3 H1
  omega
 have lo:=d.apLow75 D sites cap credits extra kd qd fl gl gd
 refine ⟨by linarith only [lo np,up np],?_⟩
 intro gt
 apply np
 apply Cflat75 d D sites cap credits (fun x=>(extra x).1.1) kd qd fl gl (t+spatialDegree d.o)
 ·simpa only [Nat.cast_add] using gt
 ·exact up
 ·exact lo
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

theorem uCZr {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i≤3) (Rn:R≠0)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  Bound ((D.gj 2).natDegree) (spatialDegree (rationalOdd (udN D)))
    (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
    (spatialDegree R) (spatialDegree T) (D.n0+D.n1) D.n1 (spatialDegree (udN D)) (uby.denominator (D.gj 2)).natDegree D.n3 ∧
    (FlatGate75 ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (spatialDegree (udG p q r))
       (spatialDegree T) ((D.n0+D.n1:ℕ):ℤ) (max 0 (spatialDegree (planeValue s)-wY)) →
     Limit75 (D.gj 2).natDegree (spatialDegree (rationalOdd (udN D)))
      (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
      (spatialDegree R) (spatialDegree T) (spatialDegree (udN D))
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
      ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY))):=by
 have bn:D.gj 1≠0:=fun z=> p0 (uAVd s z)
 have bN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let a:=planeMap (D.gj 2)
 let o:=rationalOdd (udN D)
 let lam:=planeMap (C (Ndom.coeff 1))
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.ucc
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qd':rationalDerivative Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:rationalDerivative o=0:=by
  change rationalDerivative (Q*o)=0 at prod
  rw[ugO,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=u4w s p q r p2 q2 r2 R T norm
 have kd':rationalDerivative k=0:=by
  change rationalDerivative k=umN D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:rationalDerivative u=0:=by
  rw[rel,ufR,ugO,ugO,od,qd',
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=> uiZ x _,ld,
  rel,utn s p q r p2 q2 r2 R T norm,od⟩
 have vd:rationalDerivative d.V=0:=by
  change rationalDerivative (k*u)=0
  rw[ugO,kd',ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=u0r s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(planeMap (C γ)^2)^2=lam:=by
  unfold lam
  rw[←γ4,map_pow,map_pow];ring
 have sites (x:L):Data.Site d x (uem D x) (ucY D x) ∧
    (uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤Data.atX x d.k ∧ 4-3*ucY D x≤Data.atX x d.P ∧
     4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R))):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=en70 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (en70 an) (pow_ne_zero _ (mul_ne_zero nn (en70 Rn))),
    ord_pow x (mul_ne_zero nn (en70 Rn)),ord_mul x nn (en70 Rn),uiZ]
   simp
  have fj:2*max 0 (-J)≤A-A%2+2*l:=uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v0: -4*l≤Zk+max 0 (-J)+U:=(uAis s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x≤Zk+3*l:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  have lo:l=0∨l=1:=by unfold l ucY;split<;>simp
  have io:i=0∨i=1:=by unfold i uem;split<;>simp
  have il:i≤l:=(u0v D x).2
  have ha:0≤A:=by unfold A a;rw[ucj];positivity
  have hq:0≤ord x (ext Q):=by unfold Q;rw[ucj];positivity
  have th:0≤uk3 D x:=by unfold uk3;split<;>omega
  have ek:Zk%2=0:=even70 x kn kd'
  have one (h:i=1):1≤2*Zk+2*U+8+A ∧ (A=1→ Zk+U= -4→ Zk= -2):=by
   have l1:l=1:=by clear * - il h lo;omega
   exact uAvF s p0 p q r qn p2 q2 r2 x l1 h R T norm cap (by change 2*max 0 (-J)≤A+2;clear * - fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have tr1:uk3 D x=1:=if_pos tr
    have trb:4≤Zk+max 0 (-J)+U:=uAsC s p0 bn p q r qn p2 q2 r2 cap primitive x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l≤Zk;clear * - t0 tr1;omega
    ·rw[d.atP];change 4-3*l≤Zk+ord x (ext T);clear * - t0 tr1;omega
    ·rw[d.atV];change 4≤Zk+U+max 0 (-(A+2*B));clear * - ja trb;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(uBAL bn On od x).1,(uBAL bn On od x).2,ek,even70 x d.vn vd,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l≤Zk;clear * - lo ek t0 th;omega
  ·rw[d.atP];change -3*l≤Zk+ord x (ext T);clear * - t0 th;omega
  ·rw[d.atV];change i≤2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear * - i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3≤Zk+(-J)+U:=uA9j s p0 p q r qn p2 q2 r2 x l1 jp
     clear * - i0 l1 h fj;omega
    clear * - i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   clear * - h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l≤Zk+U+max 0 (-(A+2*B));clear * - ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact uDG4 (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2 a1 v4)
 have ht:=d.uCMF D rfl (fun x=>(sites x).1) cap (fun x=>(sites x).2) (uAit q q2) bN gl
 change Bound (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 refine ⟨ht,?_⟩
 intro g
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue s)
 have mn:M≠0:=Mn
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) an mn Tn mDn mU norm).1
 have h:=uA9p s HN
 change spatialDegree H≤ ((D.W_F:ℤ)-5242874)+4194300+4*max 0 (spatialDegree (planeValue s)-wY) at h
 have fl:rationalDerivative (d.R*d.T)=0:=by
  apply flat75 d D (fun x=> (sites x).1) kd' norm HN
  rw[Data.P,uc8 d.kn d.tn]
  change 4*(spatialDegree (udG p q r)+spatialDegree T+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree (planeMap (D.gj 2)))+
    max (spatialDegree H-spatialDegree (planeMap (D.gj 2))-6291456) (7+4*spatialDegree T)<0
  rw[spatialDegree_algebraMap]
  unfold FlatGate75 at g
  clear * - g h
  omega
 have extra (x:L):Data.Strong75 (Data.atX x d.a) (Data.atX x d.k) (Data.atX x d.V) (Data.atX x d.R)
       (Data.atX x d.Q) (uem D x) (ucY D x):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=en70 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (en70 an) (pow_ne_zero _ (mul_ne_zero nn (en70 Rn))),
    ord_pow x (mul_ne_zero nn (en70 Rn)),ord_mul x nn (en70 Rn),uiZ]
   simp
  have hi:=strong75 s p0 p q r qn p2 q2 r2 R T norm x
  unfold Data.Strong75
  dsimp only
  rw[d.atV]
  change ((2*max 0 (-(A+2*B))≤Zk+4 ∧ max 0 (-(A+2*B))≤1+ord x (ext Q)) ∧
    (uem D x=1→Zk+U< -4→ -2≤Zk+U+max 0 (-(A+2*B))) ∧
    (ucY D x=1→0<max 0 (-(A+2*B))→ -3≤Zk+U+max 0 (-(A+2*B))))
  rw[←ja]
  refine ⟨hi.1,hi.2,?_⟩
  intro lo lt
  have jn:J<0:=by clear * - lt;omega
  have ge: -3≤Zk+ -J+U:=uA9j s p0 p q r qn p2 q2 r2 x lo jn
  clear * - ge
  omega
 have lim:=d.limit75 D (fun x=>(sites x).1) cap (fun x=>(sites x).2) extra kd' qd' fl gl (uhJ _)
    (uAit q q2) bN HN norm ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY)) h rfl
 change Limit75 (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ _ at lim
 rw[spatialDegree_algebraMap] at lim
 exact lim

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
