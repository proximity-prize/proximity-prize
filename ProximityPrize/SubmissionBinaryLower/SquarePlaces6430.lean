import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option linter.all false
set_option Elab.async false
section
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
private theorem uBPf (x y z:E) (hn:x+y+z≠0):
 spatialDegree (x+y+z)≤max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact (ukm hn).trans (max_le_max (ukm c) le_rfl)

namespace Data
variable (d:Data)
theorem uBlL {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  4*spatialDegree (rationalDerivative d.root) ≤
   max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=d.root+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative d.root:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>z (by rw[←hd,e,umm])
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=uBPf _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[←eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega

theorem uCNR {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   {y₀:E} (ys:d.root*d.o=y₀^2) (z:rationalDerivative y₀≠0):
  8*spatialDegree (rationalDerivative y₀)-4*spatialDegree d.o ≤
   max (max (spatialDegree b+2*spatialDegree d.o) (15+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change Ndom=low+high^16 at de
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=(planeMap high)^2
 let h:=d.root+m^2*d.o
 let U:=y₀+m*d.o
 have hd:rationalDerivative U=rationalDerivative y₀:=by
  unfold U m
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have un:U≠0:=fun e=>z (by rw[←hd,e,umm])
 have uu:h*d.o=U^2:=by
  unfold h U
  rw[add_pow_char _ _ 2,add_mul,ys,mul_pow]
  ring
 have hn:h≠0:=fun e=>pow_ne_zero 2 un (by rw[←uu,e,zero_mul])
 have ss:=congrArg spatialDegree uu
 rw[uc8 hn d.onz,udA un] at ss
 norm_num at ss
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=uBPf _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[←eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh U (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls ss
 omega

theorem nlim (nn:d.num=0):
   2*spatialDegree d.o+4*spatialDegree d.V=2*spatialDegree d.a+6*spatialDegree d.P:=by
 unfold num at nn
 have e:=eq_neg_of_add_eq_zero_left nn
 have z:=congrArg spatialDegree e
 dsimp only[spatialDegree] at z
 rw[map_neg,RatFunc.intDegree_neg] at z
 change spatialDegree (d.o^2*d.V^4)=spatialDegree (d.lam*d.a^2*d.P^6) at z
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num at z;exact z

theorem nup (nn:d.num≠0):
   spatialDegree d.num≤max (2*spatialDegree d.o+4*spatialDegree d.V)
     (2*spatialDegree d.a+6*spatialDegree d.P):=by
 unfold num at nn
 have z:=ukm nn
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z

theorem dbig (h:2*spatialDegree d.P<spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V):
   d.den≠0 ∧ spatialDegree d.den=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
 have he:spatialDegree (d.o*d.R^2*d.V)=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
  rw[uc8 (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    uc8 d.onz (pow_ne_zero _ d.rn),udA d.rn]
  norm_num
 rw[←he] at h ⊢
 exact usV (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[udA d.pn];norm_num;exact h)
end Data

namespace Data
variable (d:Data)
private theorem uDH6 {a o p v r i l j w y:ℤ} (lo:l=0∨l=1)
  (sub:i≤l) (ha:0≤a) (ho:0≤o) (hp:-3*l≤p) (eo:o%2=0)
  (eq:o+2*v=a+3*p) (credit:j=0∨j=1 ∧ 4-3*l≤p)
  (h:w=2*a+3*r+p-v) (ww:0≤2*w ∨ a+v-p≤2*w)
  (even:w%2=0) (dy:2*y=w+o):
  a+p-v+r-l+j≤y-y%2:=by
 have h1:0≤y:=by rcases ww with hh|hh <;> omega
 have h2:0≤p+3*l-3*j:=by rcases credit with rfl|⟨rfl,_⟩ <;> omega
 have h3:2*(y+p)=3*(a+r+2*p-v):=by omega
 have h4:3*(y%2)≤y+p+3*l-3*j:=by
  have hcase:y%2=0∨y%2=1:=by omega
  have dv:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear * - h1 h2 hcase dv
  omega
 omega
private theorem uDCM {a o p v r i l w:ℤ}
  (sub:i≤l) (ha:0≤a) (eo:o%2=0) (ev:v%2=0)
  (eq:o+2*v=a+3*p) (h:w=2*a+3*r+p-v)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (lo:l=0∨l=1):
  p+r+i-v-l≤w-w%2:=by
 have hw:w%2=(a+r)%2:=by omega
 have hn:0≤a+r:=by omega
 have hx:w%2≤2*(a+r):=by rw[hw];omega
 omega
theorem uAlO (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  atX x d.o+2*atX x d.V=atX x d.a+3*atX x d.P ∧
  atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V ∧
  (0≤2*atX x d.root ∨ atX x d.a+atX x d.V-atX x d.P≤2*atX x d.root):=by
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
 have hq:=s.hq
 have ho:=s.ho
 refine ⟨rel,h,?_⟩
 clear * - ww hq ho
 unfold atX at *
 norm_num at ww
 omega
theorem uD2D (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  atX x d.a%2+4*j≤atX x d.P+4*l:=by
 have eo:atX x d.o%2=0:=even70 x d.onz d.od
 have eq:=(d.uAlO x s dn nn gl).1
 have lo:=s.lo
 have hp:=s.ht
 clear * - lo hp eo eq credit
 rcases credit with rfl|⟨rfl,_,_,_⟩ <;> omega
theorem uCNN (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   (z:rationalDerivative d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  atX x d.a+atX x d.P-atX x d.V+atX x d.R-l+j≤atX x y₀-atX x y₀%2:=by
 obtain ⟨eq,h,ww⟩:=d.uAlO x s dn nn gl
 have ox:=en70 d.onz
 have dy:2*atX x y₀=atX x d.root+atX x d.o:=by
  unfold atX
  rw[←ord_mul x (en70 d.nzroot) ox,←map_mul,ys,map_pow,ord_pow x (en70 yn)]
  norm_num
 exact uDH6 s.lo s.sub s.ha s.ho s.ht (even70 x d.onz d.od) eq
  (credit.imp_right fun hh=>⟨hh.1,hh.2.2.1⟩) h ww (even70 x d.nzroot z) dy
theorem uBlB (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  atX x d.P+atX x d.R+i-atX x d.V-l≤atX x (rationalDerivative d.root):=by
 obtain ⟨eq,h,_⟩:=d.uAlO x s dn nn gl
 apply le_trans (uDCM s.sub s.ha (even70 x d.onz d.od) s.ev eq h s.fj s.lo)
 unfold atX
 rw[←uh8]
 apply ugV x (en70 d.nzroot)
 rw[uh8]
 exact en70 z
end Data
def Bound (a o k u r t l i b z j:ℤ):Prop:=
 let p:=k+t
 let v:=k+u
 let dd:=o+2*r+v
 let x:=2*o+4*v
 let y:=2*a+6*p
 dd≤2*p ∨
  dd≤max x y+v-2*i+16*l-16*j ∨
  (x=y ∧ z+4*j≤p+4*l ∧
   ((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)≤r ∨
    8*(a+p-v+r-l+j)-4*o ≤
       max (max (b+2*o) (15+4*o)) (2*(a+v-p))) ∨
    4*(p+r+i-v-l)≤
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))

namespace Data
variable (d:Data)
theorem uCMF (D:ubN) (ad:d.a=planeMap (D.gj 2))
   (sites:∀x:L,Site d x (uem D x) (ucY D x))
   (cap:∀i,D.k i≤3)
   (credits:∀x:L,uk3 D x=0 ∨ uk3 D x=1 ∧
     4-3*ucY D x≤atX x d.k ∧ 4-3*ucY D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3:=by
 obtain ⟨y₀,half⟩:∃y₀:E,rationalDerivative d.root=0→d.root*d.o=y₀^2:=by
  by_cases z:rationalDerivative d.root=0
  ·obtain ⟨y₀,hy⟩:=(uh9 (d.root*d.o)).mp (by
    rw[ugO,z,d.od,zero_mul,mul_zero,add_zero])
   exact ⟨y₀,fun _=>hy⟩
  exact ⟨0,fun h=>False.elim (z h)⟩
 let s:=ui8 D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(uqV D∪support (ext (rationalDerivative y₀))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 rw[Nat.cast_add] at ol
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un
 unfold Bound
 dsimp only
 rw[←dp,←dv]
 by_cases h:spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V≤2*spatialDegree d.P
 ·exact .inl h
 right
 obtain ⟨dn,hd⟩:=d.dbig (lt_of_not_ge h)
 have sj:=u8w D cap s (by
  intro x hx
  simp only[s,Finset.mem_union]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 by_cases nn:d.num=0
 ·right
  refine ⟨d.nlim nn,?_,?_⟩
  ·have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x hx
    simp only [s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
   have odd: (∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
    rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw[ucj];omega
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.uD2D x (sites x) dn nn gl _ (credits x))
   simp only[atX,Finset.sum_add_distrib,←Finset.mul_sum,sp,odd,sj] at ch
   linarith only[ch,ol]
  have sr:=ujZ _ d.rn s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
  by_cases z:rationalDerivative d.root=0
  ·left
   have ys:=half z
   have yn:y₀≠0:=fun e=>mul_ne_zero d.nzroot d.onz (by rw[ys,e,zero_pow (by decide)])
   by_cases zh:rationalDerivative y₀=0
   ·left
    have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.uDIJ x (sites x) dn nn gl z yn ys).1 (even70 x yn zh))
    simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sr,sv] at ch
    linarith only[ch,ol]
   right
   have sd:=ujZ _ zh s (by
    intro x hx
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>((d.uCNN x (sites x) dn nn gl _ (credits x) z yn ys).trans
     (show atX x y₀-atX x y₀%2≤atX x (rationalDerivative y₀) from by
       unfold atX
       rw[←uh8]
       apply ugV x (en70 yn)
       rw[uh8]
       exact en70 zh)))
   simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
   apply le_trans _ (d.uCNR bg bn dn nn gl ys zh)
   linarith only[ch,ol]
  right
  have sd:=ujZ _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.uBlB x (sites x) dn nn gl z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
  apply le_trans _ (d.uBlL bg bn dn nn gl z)
  linarith only[ch,ol]
 left
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have sh:=ujZ _ hn s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (sites x) dn hn _ (credits x))
 simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sa,oi,sv,sh,sj] at ch
 have top:=d.nup nn
 rw[d.cancel,uc8 hn dn,hd] at top
 linarith only[ch,ol,top]
end Data

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
section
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
set_option maxHeartbeats 650000
open uACv
private theorem uyd (z:K[X]) (h:z≠0) : ext (planeMap z)≠0:=en70 (nz _ h)
theorem uCEF {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i≤3)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<331268001+1053*(D.n3:ℤ)):
  R≠0 ∧ 4*spatialDegree R=2097152+4*spatialDegree T ∧
  524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let k:=udG p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 have aN:=nz _ D.ucc
 have mn:M≠0:=Mn
 have Md:=ue4.2.1
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=> div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=uA9p S HN
 change spatialDegree H≤ t+4194300+4*ε at h
 have hT:=uA9Z S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 have hT3:=uA9a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 change -spatialDegree T+4*(D.n3:ℤ)≤ spatialDegree k+3*l at hT3
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have kcap':=u4z S kN p2 q2 r2
 change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at kcap'
 have kcap:spatialDegree k+ε+5≤2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at A
 change 5242875≤ D.W_F+1 at wf
 have acap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have dw:=congrArg spatialDegree form
 rw[ufz HN aN,uc8 (pow_ne_zero _ mn) wn,udA mn] at dw
 dsimp only[a,M] at dw
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at dw
 have dU:spatialDegree U=2097152+4*spatialDegree T:=by
  unfold U
  rw[uc8 mn (pow_ne_zero _ Tn),udA Tn]
  dsimp only[M]
  rw[spatialDegree_algebraMap,udu]
  rfl
 have dominant (b:spatialDegree U≤ spatialDegree w):False:=by
  have hLower:((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T≤ spatialDegree H:=by omega
  change 1000*t+1360*l<331268001+1053*(D.n3:ℤ) at gate
  have v0:0≤(D.n3:ℤ):=by positivity
  have l0:0≤ l:=by unfold l;positivity
  clear * - hT3 kcap h hLower acap gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have same:4*spatialDegree R=2097152+4*spatialDegree T:=by
  by_contra h
  have p:spatialDegree (R^4)≠spatialDegree U:=by
   rw[udA Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(usV (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change spatialDegree U≤ spatialDegree (R^4+U)
   rw[d]
  ·have d:=(usV UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change spatialDegree U≤ spatialDegree (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine ⟨Rn,same,?_⟩
 change 524288+4*(D.n3:ℤ)≤ spatialDegree R+spatialDegree k+3*l
 omega
private theorem uAS8 (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0∨s≤2*ord x p) (rB:r=0∨s≤ ord x q+ord x r):
  s-2*ord x M≤ ord x k:=by
 have pb:p^2=0∨s≤ ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0∨s≤ ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
 omega
theorem uDG4 {D:ubN} {s:ubh D} {p q:K[X]} {R:E}
  (γ0:K) (gn0:γ0≠0)
  (lin:planeMap q*planeValue s+planeMap p=planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:uem D x=1)
  (a:ord x (ext (planeMap (D.gj 2)))=1)
  (k:ord x (ext (udG p q r))= -2):
  0≤ord x (ext R):=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=uyd _ (fun h=> by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let V:=ext (planeValue s+planeMap z)
 let Q:=ext (planeMap q)
 have q0:0≤ord x Q:=by unfold Q;rw[ucj];positivity
 have qn':=uyd _ qn
 have fit:Q*V=0∨1≤ ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[ord_mul x qn' zero]
  change 1≤ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=uAVf s j one p q r p2 q2 r2 x ix zero
  change P=0∨1≤2*ord x P+ord x V at hp
  change _=0∨1≤2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=uAS8 x qn' mn kn (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1≤2*ord x P;omega))
   (hr.imp_right (by intro w;change 1≤ ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0∨1≤ ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have vanish:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr vanish
  unfold P
  rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (planeMap (C γ0))
 have gn:γ≠0:=uyd _ (C_ne_zero.mpr gn0)
 have go:ord x γ=0:=uiZ x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  have lin1:planeMap q*(planeValue s+planeMap z)+planeMap (p+q*z)=
     planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,lin]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext lin1
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
 rw[eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
  ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
 clear * - w a go loc
 omega

theorem uAvF {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (low1:ucY D x=1)
  (one:uem D x=1)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i≤3)
  (al:2*max 0 (-ord x (ext (ukS S p q)))≤ord x (ext (planeMap (D.gj 2)))+2) :
  1≤2*ord x (ext (udG p q r))+2*ord x (ext (ud5 S q r))+
   8+ord x (ext (planeMap (D.gj 2))) ∧
   (ord x (ext (planeMap (D.gj 2)))=1 →
    ord x (ext (udG p q r))+ord x (ext (ud5 S q r))= -4 →
    ord x (ext (udG p q r))= -2):=by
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
 have hxLow:x∈uxJ D:=by
  by_contra h
  unfold ucY at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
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
 have kBound:max 0 (-ord x v)-2≤ ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (planeMap (D.gj 2)))
 have an:0≤a:=by unfold a;rw[ucj];positivity
 change 2*max 0 (-ord x J)≤a+2 at al
 change 1≤2*ord x k+2*ord x U+8+a ∧ (a=1→ ord x k+ord x U= -4→ ord x k= -2)
 have ma:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  unfold m
  omega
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
 change m-2≤ ord x k at kBound
 by_cases c:a=0∨0<m
 ·have pos:0<m→ext (planeValue S+planeMap (C 0))≠0 ∧
    ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,low1]
   change v≠0∧ord x v=_
   unfold m at hm ⊢
   constructor
   ·intro z;rw[z,uli] at hm;omega
   omega
  have d:=uAjD S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one c
  have vn:0≤udQ D x:=by unfold udQ;split<;>omega
  change m+1≤ord x k-4*udQ D x+2*ucY D x at d
  clear * - al an ma low1 u d vn
  omega
 clear * - ma c u an kBound
 omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
section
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
    (spatialDegree R) (spatialDegree T) (D.n0+D.n1) D.n1 (spatialDegree (udN D)) (uby.denominator (D.gj 2)).natDegree D.n3:=by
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
 exact ht

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 770000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem uAvD {F:Type*} [Field F] [CharP F 2] (p:F[X]) (pn:p≠0):
  ((uby.denominator p).natDegree:ℤ)≤(p.natDegree:ℤ):=by
 have dv:uby.denominator p ∣ p:=by
  let g:=EuclideanDomain.gcd p p.derivative
  have gd:g∣p:=EuclideanDomain.gcd_dvd_left _ _
  have gn:=ne_zero_of_dvd_ne_zero pn gd
  exact ⟨g,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' gn gd).symm⟩
 exact Int.ofNat_le.mpr (Polynomial.natDegree_le_of_dvd dv pn)
private theorem uCED (D:ubN)
  (aCap:((D.gj 2).natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<331268001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤316483000+1197*(D.n3:ℤ))
  (pr:292100*1000000≤1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
    -1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 have za:z≤((D.gj 2).natDegree:ℤ):=uAvD _ D.ucc
 change ((D.gj 2).natDegree:ℤ)≤t at aCap
 unfold ujH
 by_cases heavy73:295622*1000000≤1000000*t+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*z+22780*(ucu.nativeExceptional D:ℤ)
 ·iterate 9 right
  exact Or.inl (Or.inl heavy73)
 push Not at heavy73
 iterate 16 right
 left
 refine ⟨?_,pr⟩
 intro actual73
 change 1000*t+1360*l<331268001+1053*(D.n3:ℤ) at gateI
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 have n0:0≤(D.n0:ℤ):=by positivity
 have n1:0≤(D.n1:ℤ):=by positivity
 have n3:0≤(D.n3:ℤ):=by positivity
 change 0≤1790421374-t-3288*z-2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)
 linarith only[heavy73,actual73,za,aCap,n0,n1,n3]
set_option maxHeartbeats 4200000 in
open uxW in
private theorem uCEO (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (same:4*ρ=2097152+4*T) (loss:(1048576+φ)-e= -u)
  (bc:b≤2*t-2) (ep:0≤ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<285101*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<283146*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<283206*1000000)
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<292833*1000000)
  (bd:Bound a φ k u ρ T l n1 b z v)
  (p:l=n0+n1) (n0p:0≤ n0) (n1p:0≤ n1) (vp:0≤ v) (zp:0≤ z)
  (za:z≤a) (aCap:a≤ t) (ecap:0≤ε) (kcap:k+ε+5≤2*t)
  (phiCap:2*φ+ε+3≤2*t) (Rlo:524288+4*v≤ρ+k+3*l)
  (pole:2*a+4*ρ≤ max k e)
  (cmp:e≤φ+t-4∨e≤2*φ+2*ε-2)
  (comb:2097152+2*φ+8*v+z≤2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1≤2*e+2*k+8*l+a):
  292100*1000000≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z ∨
   (ex+3*v≤275570 → ut2.uARE t n0 n1 v ex z):=by
 rcases le_max_iff.mp pole with h|h
 ·rcases cmp with h1|h1<;>(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more])
 rcases cmp with h1|h1
 ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more])
 unfold Bound at bd
 dsimp only at bd
 rcases bd with w|w|⟨eq,odd71,(w|w)|w⟩
 ·(left; linarith only[p,n0p,n1p,zp,aCap,kcap,phiCap,Rlo,h,h1,comb,w,same,loss])
 ·rcases max_choice (2*φ+4*(k+u)) (2*a+6*(k+T)) with f|f
  ·rw[f] at w
   (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,w,same,loss])
  rw[f] at w
  by_cases ok:292100*1000000≤1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z
  ·exact .inl ok
  right
  intro ec
  have neg:=lt_of_not_ge ok
  unfold ut2.uARE
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
   linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18]
 ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,w])
 ·rcases le_max_iff.mp w with r1|r1
  ·rcases le_max_iff.mp r1 with r2|r2
   ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,r2])
   (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,r2])
  (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,r1])
 ·rcases le_max_iff.mp w with b1|b1
  ·rcases le_max_iff.mp b1 with b2|b2
   ·(left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,b2])
   (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,b2])
  (left; linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,odd71,same,loss,bc,b1])
theorem uCEK {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<522963)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<331268001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤316483000+1197*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 have bn:D.gj 1≠0:=fun z=> p0 (uAVd s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have aCap:a≤ t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have ⟨Rn,same,Rlo⟩:=uxW.uCEF s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have loss:(1048576+φ)-e= -spatialDegree (ud5 s q r):=by
  unfold e E₀
  rw[uc8 (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have rcap:=uAGm s r r2
 have cmp:=uAGp s q r qn uN qdeg rcap
 have polar:=uCaS s p q r p2 q2 r2 R T Rn norm
 let u:=ud5 s q r
 let a₀:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Kd) ∪ support (ext u)) ∪
   (support (ext a₀) ∪ (lead ∪ (uqV D∪ui8 D)))
 have ks:=ujZ Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
 have us:=ujZ u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
 have ca:support (ext a₀)⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have co:lead ∪ (uqV D∪ui8 D)⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have three:=u8w D cap set ((Finset.subset_union_left.trans Finset.subset_union_right).trans co)
 have one:=urE D set ((Finset.subset_union_right.trans Finset.subset_union_right).trans co)
 have slots:=umP D set
 have asum:=ujZ a₀ (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a₀))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a₀] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a₀)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a₀]
  rw[ucj];omega
 have row (x:L) (_:x∈set):
   8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*ucY D x+ord x (ext a₀):=by
  let J:=ext (ukS s p q)
  let i:=ucY D x
  have al:2*max 0 (-ord x J)≤ ord x (ext a₀)-odd x+2*i:=
   uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have aa:0≤ ord x (ext a₀):=by unfold a₀;rw[ucj];positivity
  have ii:i=0∨i=1:=by unfold i ucY;split<;>simp
  change 8*uk3 D x+odd x≤2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext a₀)
  by_cases tr:x∈uqV D
  ·have ht:uk3 D x=1:=if_pos tr
   have h:4≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
    uAsC s p0 bn p q r qn p2 q2 r2 cap primitive x tr
   clear * - al ii ht h
   omega
  have ht:uk3 D x=0:=if_neg tr
  have h: -4*i≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
   (uAis s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  rcases ii with i0|i1
  ·clear * - al h i0 ht
   omega
  by_cases jp:ord x J<0
  ·have h': -3≤ ord x (ext Kd)+(-ord x J)+ord x (ext u):=
    uA9j s p0 p q r qn p2 q2 r2 x i1 jp
   clear * - al h' i1 jp ht
   omega
  ·clear * - h aa ht jp i1
   unfold odd at *
   omega
 have row1 (x:L) (hx:x∈set):
   8*uk3 D x+uem D x≤2*ord x (ext Kd)+2*ord x (ext u)+
    8*ucY D x+ord x (ext a₀):=by
  by_cases is1:uem D x=1
  swap
  ·have h:=row x hx
   unfold odd at h
   clear * - h is1
   have z:uem D x=0:=by
    unfold uem at is1 ⊢
    by_cases v:x∈ui8 D
    ·rw[if_pos v] at is1;exact (is1 rfl).elim
    exact if_neg v
   omega
  have i:ucY D x=1:=by
   have h:=(u0v D x).2
   rw[is1] at h
   clear * - h
   unfold ucY at h ⊢
   by_cases v:x∈uxJ D
   ·exact if_pos v
   rw[if_neg v] at h;omega
  have zero:uk3 D x=0:=by
   clear * - is1
   unfold uem at is1
   unfold uk3
   split
   ·rename_i tr
    obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp tr
    obtain ⟨h,hh,eh⟩:=Finset.mem_map.mp (show x∈ui8 D from by by_contra h;rw[if_neg h] at is1;omega)
    have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ej.trans eh.symm))
    have t: D.k j=3:=(Finset.mem_filter.mp hj).2
    have s1:D.k h=1:=(Finset.mem_filter.mp hh).2
    rw[eq] at t
    omega
   rfl
  have al:=uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v:=(uxW.uAvF s p0 p q r qn p2 q2 r2 x i is1 R T norm cap (by clear * - al i;dsimp only at al;omega)).1
  rw[zero,is1,i]
  exact (by simpa only [mul_zero,zero_add,mul_one,Kd,u,a₀] using v)
 have sum1:=Finset.sum_le_sum row1
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',one,three] at sum1
 change 8*(D.n3:ℤ)+(D.n1:ℤ)≤2*k+2*spatialDegree u+8*(∑ x∈set,ucY D x)+a at sum1
 have summed:=Finset.sum_le_sum row
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',osum,three] at summed
 change 8*(D.n3:ℤ)+z≤2*k+2*spatialDegree u+8*(∑ x∈set,ucY D x)+a at summed
 have combo:2097152+2*φ+8*(D.n3:ℤ)+z≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,ucY D x)≤l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  linarith only[summed,slots,loss]
 have combo1:2097152+2*φ+8*(D.n3:ℤ)+D.n1≤2*e+2*k+8*l+a:=by
  change (∑ x∈set,ucY D x)≤l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  linarith only[sum1,slots,loss]
 by_contra no
 have y:1000000*t+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-1124016*(D.n3:ℤ)-98910*z+
    129*(ucu.nativeExceptional D:ℤ)<285101*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 6 right
  exact .inl bad
 have x5:1000000*t+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-1125920*(D.n3:ℤ)-108072*z+117*(ucu.nativeExceptional D:ℤ)<283146*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 5 right
  exact .inl bad
 have x8:1000000*t+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-1113172*(D.n3:ℤ)-105408*z+125*(ucu.nativeExceptional D:ℤ)<283206*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 8 right
  exact .inl bad
 have x18:1000000*t+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-1118652*(D.n3:ℤ)-76475*z+30003*(ucu.nativeExceptional D:ℤ)<292833*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 9 right
  exact .inl bad
 have bound:=uxW.uCZr s p0 p q r qn p2 q2 r2 On qd prod R T Tn norm cap Rn primitive
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 rw[←lval] at bound
 have pr:=uCEO t a k e φ ε z D.n3 l D.n0 D.n1 ρ _ _ _ _ same loss
  (uAGe bn) (by exact Int.ofNat_nonneg _) y x5 x8 x18 bound lval
  (by positivity) (by positivity) (by positivity) (by unfold z;positivity)
  (uAvD _ D.ucc) aCap (le_max_left _ _) kcap phiCap Rlo' polar cmp combo combo1
 rcases pr with pr|ridge
 ·exact no (uCED D aCap gateI short39 pr)
 apply no
 unfold ujH
 iterate 16 right
 right
 exact ridge
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section GenericOddOrder
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem uBTe (x:F) {f:E} (fn:f≠0) (hodd:ord x f % 2≠0):
  rationalOdd f≠0∧ord x (rationalOdd f)=ord x f/2:=by
 let U:=rationalOdd f
 let ev:=rationalEven f
 have un:U≠0:=by
  intro z
  have hf:f=ev^2:=by
   have h:=utC f
   change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
   rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at h
   exact h
  have evn:ev≠0:=fun e=> fn (by rw[hf,e,zero_pow (by decide:(2:ℕ)≠0)])
  have ho:ord x f=2*ord x ev:=by rw[hf,ord_pow x evn 2];norm_num
  omega
 refine ⟨un, ?_⟩
 let s:F:=(frobeniusEquiv F 2).symm x
 have hs:s^2=x:=by
  have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
  rw[frobenius_def] at h
  exact h
 let E₁:E:=ev+ι (Polynomial.C s)*U
 let Xx:F[X]:=Polynomial.X-Polynomial.C x
 have hXx_ne:Xx≠0:=Polynomial.X_sub_C_ne_zero x
 have hXx_ord:ord x (ι Xx)=1:=by
  rw[ord_algebraMap]
  change (Polynomial.rootMultiplicity x (Polynomial.X-Polynomial.C x):ℤ)=1
  rw[Polynomial.rootMultiplicity_X_sub_C]
  simp
 have hιXx_ne:ι Xx≠0:=fun z=> hXx_ne
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 let T₁:E:=ι Xx*U^2
 have hT₁_ne:T₁≠0:=mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
 have hT₁_ord:ord x T₁=1+2*ord x U:=by
  rw[ord_mul x hιXx_ne (pow_ne_zero 2 un),hXx_ord,ord_pow x un 2];norm_num
 have hX_split:(Polynomial.X:F[X])=Xx+Polynomial.C s^2:=by
  dsimp only[Xx]
  rw[← Polynomial.C_pow,hs]
  ring
 have hf_eq:f=E₁^2+T₁:=by
  have h:=utC f
  change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
  rw[hX_split,map_add,map_pow] at h
  have hsq:E₁^2=ev^2+(ι (Polynomial.C s))^2*U^2:=by
   dsimp only[E₁]
   rw[add_pow_char _ _ 2,mul_pow]
  dsimp only[T₁]
  linear_combination h-hsq
 change ord x U=ord x f/2
 by_cases hE:E₁=0
 ·have hft:f=T₁:=by rw[hf_eq,hE,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  rw[hft,hT₁_ord]
  omega
 ·have hE2_ne:E₁^2≠0:=pow_ne_zero 2 hE
  have hE2_ord:ord x (E₁^2)=2*ord x E₁:=by rw[ord_pow x hE 2];norm_num
  rcases lt_or_gt_of_ne (show ord x (E₁^2)≠ord x T₁ by omega) with hlt | hgt
  ·have ha:=(uiJ x hE2_ne hT₁_ne hlt).2
   rw[← hf_eq,hE2_ord] at ha
   omega
  ·have ha:=(uiJ x hT₁_ne hE2_ne hgt).2
   rw[add_comm,← hf_eq,hT₁_ord] at ha
   omega
theorem uBTf (x:F) {f V P Q yn yd nu gamma G:E}
  (fn:f≠0) (pn:P≠0) (qn:Q≠0) (gn:gamma≠0) (Gn:G≠0)
  (g0:ord x gamma=0) (dy:0≤ord x yd)
  (Peq:P=rationalOdd f*yn^2+V*yd^2)
  (Qeq:Q=gamma^2*V+nu^2*rationalOdd f)
  (Geq:G=gamma*yn+nu*yd)
  (hodd:ord x f % 2≠0):
  min (ord x P) (ord x Q)≤ord x f/2+2*ord x G:=by
 obtain ⟨un,hu⟩:=uBTe x fn hodd
 have hid:rationalOdd f*G^2=gamma^2*P+yd^2*Q:=by
  rw[Peq,Qeq,Geq,add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination -(gamma^2*V*yd^2)*CharTwo.two_eq_zero (R:=E)
 have hUG_ne:rationalOdd f*G^2≠0:=mul_ne_zero un (pow_ne_zero 2 Gn)
 have h1:gamma^2*P=0∨ord x P≤ord x (gamma^2*P):=by
  right
  rw[ord_mul x (pow_ne_zero 2 gn) pn,ord_pow x gn,g0]
  omega
 have h2:yd^2*Q=0∨ord x Q≤ord x (yd^2*Q):=by
  by_cases hyn:yd=0
  ·left;rw[hyn,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
  ·right
   rw[ord_mul x (pow_ne_zero 2 hyn) qn,ord_pow x hyn]
   omega
 have hlo:=uhn x (hid ▸ hUG_ne) h1 h2
 rw[← hid,ord_mul x un (pow_ne_zero 2 Gn),ord_pow x Gn,hu] at hlo
 exact hlo
end GenericOddOrder
section Scalar311
end Scalar311
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem uCaP {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (qn:q≠0) (Cn:A.discriminant≠0) (x:L)
  (hodd:ord x (ext A.layer.next) % 2≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
   ord x (ext A.layer.next)/2+2*ord x (ext (planeMap A.G)):=by
 let V:=rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
 let f:=ext A.layer.next
 let v:=ext V
 let γ:=ext (planeMap (C A.gamma))
 let y:=ext (planeMap A.layer.num)
 let d:=ext (planeMap A.layer.den)
 let nu:=ext (planeMap A.nu)
 let g:=ext (planeMap A.G)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 obtain ⟨pn,Qn,_,_,_,_⟩:=A.uAtW Cn x
 have gn:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have go:ord x γ=0:=uiZ x _
 have dy:0≤ord x d:=by rw[ucj];positivity
 have qN:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have hGdef:A.G=C A.gamma*A.layer.num+A.nu*A.layer.den:=by
  unfold NativeAlphaData.G alphaG;exact add_comm _ _
 have Gn:g≠0:=by
  intro z
  have hq:ext (planeMap q)=f*g^2:=by
   have hw:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   simpa only [f,g,map_mul,map_pow] using congrArg ext hw
  rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at hq
  exact qN hq
 have Peq:ext A.P=rationalOdd f*y^2+v*d^2:=by
  have h:A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2:=
   uAVt _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
  rw[← uts]
 have Qeq:ext A.Q=γ^2*v+nu^2*rationalOdd f:=by
  have h:A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next:=
   uADl A.loc A.layer.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change γ^2*v+nu^2*ext (rationalOdd A.layer.next)=_
  rw[← uts]
 have Geq:g=γ*y+nu*d:=by
  simpa only [g,γ,y,nu,d,map_add,map_mul] using congrArg (fun u=> ext (planeMap u)) hGdef
 exact uBTf x fn pn Qn gn Gn go dy Peq Qeq Geq hodd
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem uBOQ {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (bn:b≠0) (me:ord x M=e) (site:i=0∨i=1) (cs:c=0∨c=1)
  (a0:0≤ ord x a) (bH : -i≤ ord x b-e)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0≤ m) (mC:m+4*c≤2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c≤ ord x k)
  (uC : -ord x u≤ max 0 (2*m-ord x Q)+2*i)
  (deep:0< m → V≠0∧ord x V=e-i-m)
  (bd:rationalDerivative (b*V)=0∨2*(e-i)≤ ord x (rationalDerivative (b*V))) :
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
 have h:6*c≤ ord x k+ord x u+ord x Q+4*i:=by
  clear * - mC kC uC m0 cs; omega
 have h₃:6*c≤ ord x u+3*ord x Q+2*i:=by
  clear * - mC uC m0 cs; omega
 have impossible (ii:i=0) (ao:ord x a%2=1) (mm:m=2*ord x Q) (mp:0< m):False:=by
  obtain ⟨vn,vo⟩:=deep mp
  have bv:ord x (b*V)=2*e-ord x a:=by
   rw[ord_mul x bn vn]
   linarith only[ii,mm,vo,ab,me]
  obtain ⟨nd,od⟩:=uq2 x (mul_ne_zero bn vn)
   (by clear * - ao bv; omega)
  have cb:=bd.resolve_left nd
  clear * - cb od ii a0 bv; omega
 have outside:¬ (i=0∧ord x a%2=1∧m=2*ord x Q∧0< m):=fun h => impossible h.1 h.2.1 h.2.2.1 h.2.2.2
 refine ⟨h,?_,h₃,?_⟩
 ·clear * - mC kC uC m0 cs site h ab me a0 bH outside; omega
 ·clear * - mC uC m0 cs site h₃ ab me a0 bH outside; omega
theorem uBOR {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  let i:=ucY D x
  let c:=udQ D x
  6*c≤ ord x k+ord x u+ord x Q+4*i ∧
   5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
   6*c≤ ord x u+3*ord x Q+2*i ∧
   5*c+ord x a%2≤ ord x u+3*ord x Q+3*i:=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let i₀:=ucY D x
 let c₀:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ udQ; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*udG p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*ud5 s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[ucj]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0∨e=1) (credit:c₀=0) :
   6*c₀≤ ord x k+ord x u+ord x Q₀+4*i₀ ∧
   5*c₀+ord x a%2≤ ord x k+ord x u+ord x Q₀+5*i₀ ∧
   6*c₀≤ ord x u+3*ord x Q₀+2*i₀ ∧
   5*c₀+ord x a%2≤ ord x u+3*ord x Q₀+3*i₀:=by
  have Pv:0≤ord x (P₀ ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0≤ord x (Q₀ ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0≤ord x (B₀ ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uAZb (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have bd:=u1m s 1 x
  rw[credit,low]
  exact uBOQ (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=v) x e m e 0
   bN me site (Or.inl rfl) a0 (by linarith only[b0]) abOrd m0
   (by simpa using mC) (by simpa using kC) uC
   (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw[sub_self,mul_zero]; exact bd))
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2≤D.k j
  ·have low:i₀=0:=by
    unfold i₀ ucY
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have bad:=(Finset.mem_filter.mp mi).2
    rw[ij] at bad; omega
   let y:=D.y j
   let yy:=ext (planeMap (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
   have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
   have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
   have credit:c₀=(if D.k j=3 then 1 else 0):=cr
   have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
   have co:=uADj s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
     (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
     (shiftedV y≠0 → ord x (shiftedV y)≤0 →
      (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
      1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
       (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[credit]; exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uADn (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[ix,ucj,← eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (cap j)
   have bd':rationalDerivative (b*shiftedV y)=0∨2*(1-i₀)≤ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[low,← map_mul,uh8,ix]
    have d:(2:ℤ)≤↑(2*D.k j-2:ℕ):=by omega
    exact uqD _ _ 2 (bd.imp_right (d.trans ·))
   exact uBOQ (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=shiftedV y) x 1 m i₀ c₀
    bN me (Or.inl low) cs a0 (by rw[low]; linarith only[b1]) abOrd m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) bd'
  ·have low:i₀=1:=by
    unfold i₀ ucY
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:c₀=0:=by rw[show c₀=udQ D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 ·have me:ord x M=0:=usX x loc
  have low:i₀=0:=by
   unfold i₀ ucY
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
end
end
end
