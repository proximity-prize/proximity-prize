import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
open B6407ExteriorNative
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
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
private theorem triple72 (x y z:E) (hn:x+y+z≠0):
 spatialDegree (x+y+z)≤max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact (spatialDegree_add_le hn).trans (max_le_max (spatialDegree_add_le c) le_rfl)

namespace Data
variable (d:Data)
theorem parity72 {a o v p r w i l:ℤ}
  (lo:l=0∨l=1) (one:i=0∨i=1) (sub:i≤l)
  (ha:0≤a) (ho:0≤o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l≤p) (hv:i≤2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (v0:-4*l≤v+max 0 (-(a+2*r)))
  (reg:i=1→a=1→v= -4→0≤r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)≤2*w)
  (keep:a≤2*o+2) :
  (4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)+2*(a%2-i)≤2*(w-w%2)) ∧
  ((w-o)%4=0→0≤5*a-2*o-7*v+12*p+3*r-12*i+12*l-6*(a%2)) ∧
  (∀ j:ℤ,2*j=w-o → 0≤-a+o-v+6*p-6*r+6*l+3*(a%2)+6*(j-j%2)):=by
 have pa:a%2=p%2:=by clear * - rel eo;omega
 have pw:w%2=(r+p)%2:=by clear * - deg ev;omega
 have cap:a+a%2≤4*(a+r)+2*l:=by clear * - fj;omega
 have ar:0≤a+r:=by clear * - cap lo ha;omega
 have edge:0≤p+2*l+a%2:=by clear * - pa ht lo;omega
 constructor
 ·have aux:0≤3*(a+r)+2*p+7*l-2*i-a%2-w%2:=by
   by_cases good:1≤a+r
   ·clear * - good sub ht lo;omega
   have e:r= -a:=by clear * - good ar;omega
   have h:w%2=0:=by clear * - pw e pa;omega
   by_cases u:i=0
   ·clear * - h ar ht lo u pa;omega
   by_cases q:p= -3*l
   ·have aa:a=1:=by clear * - q one u lo sub pa cap e ha;omega
    have rr:=reg (by clear * - u one;omega) aa (by clear * - rel ho hv aa one u sub lo q;omega)
    clear * - aa e rr;omega
   clear * - ht q h sub lo ar;omega
  clear * - aux deg
  omega
 constructor
 ·intro h
  let X0:=a+r+2*p-v-4*i+4*l-2*(a%2)
  have div:X0%4=0:=by clear * - h deg rel X0;unfold X0;omega
  have aux:0≤X0:=by
   by_contra ng
   have bad:X0= -4∧l=1∧i=1∧p= -3∧a%2=1:=by
    clear * - cap rel keep div ng ht sub lo X0
    unfold X0 at *
    omega
   obtain ⟨eq,b,c,d,e⟩:=bad
   have av:a=1∧v= -4∧r= -1:=by
    clear * - eq b c d e cap rel keep ww deg ha X0
    unfold X0 at *
    omega
   have h0:=reg c av.1 av.2.1
   exact (by clear * - h0 av;omega)
  unfold X0 at aux
  clear * - rel aux
  omega
 intro j eq
 have wx:w%2=0:=by clear * - eq eo;omega
 have parity:(a+r)%2=0:=by clear * - wx pw pa;omega
 have aux:0≤a+r+p+2*l+a%2-2*(j%2):=by
  by_cases good:2≤a+r
  ·clear * - good edge;omega
  have e:r= -a:=by clear * - good ar parity;omega
  by_cases gap:2≤p+2*l+a%2
  ·clear * - gap ar;omega
  have t:p+2*l+a%2=0:=by clear * - gap edge pa;omega
  have zero:v= -4*l:=by
   clear * - e lo cap ha ho rel hv one t ev ww deg
   rcases lo with c|c <;> by_cases q:a%2=0 <;> omega
  clear * - eq e t rel deg zero
  omega
 clear * - aux eq rel deg
 omega

theorem descend72 (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  (4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)+2*(atX x d.a%2-i)≤
   2*(atX x d.root-atX x d.root%2)) ∧
  ((atX x d.root-atX x d.o)%4=0→
   0≤5*atX x d.a-2*atX x d.o-7*atX x d.V+12*atX x d.P+3*atX x d.R-12*i+12*l-6*(atX x d.a%2)) ∧
  (∀ j:ℤ,2*j=atX x d.root-atX x d.o →
   0≤-atX x d.a+atX x d.o-atX x d.V+6*atX x d.P-6*atX x d.R+6*l+3*(atX x d.a%2)+6*(j-j%2)):=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[←gl,e];simp)
 have gx:=en70 gn;have ax:=en70 d.an;have vx:=en70 d.vn;have px:=en70 d.pn
 have ox:=en70 d.onz;have rx:=en70 d.rn;have lx:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[←gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[←map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) ox,
     ord_div x (mul_ne_zero (mul_ne_zero gx ax) vx) px,
     ord_mul x (mul_ne_zero gx ax) vx,ord_mul x gx ax,go] at ww
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px) vx,
     ord_mul x (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px,
     ord_mul x (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx),
     ord_mul x lx (pow_ne_zero _ ax),ord_pow x ax,ord_pow x rx,d.lo]
  norm_num
 refine parity72 s.lo s.one s.sub s.ha s.ho (even70 x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h ?_ s.keep71
 have hq:=s.hq;have ho:=s.ho
 clear * - ww hq ho
 unfold atX at *
 omega

theorem ramified72 (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam) (z:rationalDerivative d.root≠0):
   4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)+2*(atX x d.a%2-i)≤
     2*atX x (rationalDerivative d.root):=by
 apply (d.descend72 x s dn nn gl).1.trans
 apply mul_le_mul_of_nonneg_left _ (by decide)
 unfold atX
 rw[←rationalDerivative_extend]
 apply rational_derivative_lower_order x (en70 d.nzroot)
 rw[rationalDerivative_extend]
 exact en70 z

theorem descended_degree72 {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   {σ:E} (hy:d.root/d.o=σ^2) (z:rationalDerivative σ≠0):
  8*spatialDegree (rationalDerivative σ)+4*spatialDegree d.o ≤
   max (max (spatialDegree b+2*spatialDegree d.o) (15+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=native_locator_power_split 4 (by decide)
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=σ+m^2
 have hd:rationalDerivative h=rationalDerivative σ:=by
  unfold h
  rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have hn:h≠0:=fun e=>z (by rw[←hd,e,general_derivative_zero])
 have eq:h^8*d.o^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  have zq:(σ^2)^2*d.o^2=d.root^2:=by rw[←hy,←mul_pow,div_mul_cancel₀ _ d.onz]
  have zt:σ^8*d.o^4=d.lam*b*d.o^2+planeMap Ndom*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
   rw[show σ^8*d.o^4=((σ^2)^2*d.o^2)^2 by ring,zq,sp,add_pow_char _ _ 2,
    div_pow,mul_pow,mul_pow,mul_pow,gl,bg]
   ring
  change Ndom=low+high^16 at de
  rw[de,map_add,map_pow] at zt
  have ah:h^8=σ^8+m^16:=by
   unfold h
   rw[show (8:ℕ)=2*2*2 by rfl,pow_mul,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2]
   ring
  rw[ah]
  unfold m
  linear_combination zt+((planeMap high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=triple72 _ _ _ (eq ▸ mul_ne_zero (pow_ne_zero 8 hn) (pow_ne_zero _ d.onz))
 rw[←eq,spatialDegree_mul (pow_ne_zero _ hn) (pow_ne_zero _ d.onz),
    spatialDegree_pow hn,spatialDegree_pow d.onz,
    spatialDegree_mul (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    spatialDegree_mul d.ln bn,spatialDegree_pow d.onz,spatialDegree_mul ln (pow_ne_zero _ d.onz),
    spatialDegree_pow d.onz,spatialDegree_algebraMap,
    spatialDegree_div (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    spatialDegree_mul (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    spatialDegree_mul d.ln (pow_ne_zero _ d.an),spatialDegree_pow d.an,spatialDegree_pow d.vn,
    spatialDegree_pow d.pn,d.ld] at hh
 have db:=rational_derivative_spatial_degree_le h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega

end Data
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
