import ProximityPrize.SubmissionBinaryLower.FlatPivot70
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
private theorem uBPf (x y z:E) (hn:x+y+z≠0):
 spatialDegree (x+y+z)<=max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact (ukm hn).trans (max_le_max (ukm c) le_rfl)
namespace Data
variable (d:Data)
theorem uBlL {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  4*spatialDegree (rationalDerivative d.root) <=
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
  8*spatialDegree (rationalDerivative y₀)-4*spatialDegree d.o <=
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
   spatialDegree d.num<=max (2*spatialDegree d.o+4*spatialDegree d.V)
     (2*spatialDegree d.a+6*spatialDegree d.P):=by
 unfold num at nn
 have z:=ukm nn
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z
theorem dbig (h:2*spatialDegree d.P<spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V):
   d.den≠0 /\ spatialDegree d.den=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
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
private theorem uDH6 {a o p v r i l j w y:ℤ} (lo:l=0\/l=1)
  (sub:i<=l) (ha:0<=a) (ho:0<=o) (hp:-3*l<=p) (eo:o%2=0)
  (eq:o+2*v=a+3*p) (credit:j=0\/j=1 /\ 4-3*l<=p)
  (h:w=2*a+3*r+p-v) (ww:0<=2*w \/ a+v-p<=2*w)
  (even:w%2=0) (dy:2*y=w+o):
  a+p-v+r-l+j<=y-y%2:=by
 have h1:0<=y:=by rcases ww with hh|hh <;> omega
 have h2:0<=p+3*l-3*j:=by rcases credit with rfl|⟨rfl,_⟩ <;> omega
 have h3:2*(y+p)=3*(a+r+2*p-v):=by omega
 have h4:3*(y%2)<=y+p+3*l-3*j:=by
  have hcase:y%2=0\/y%2=1:=by omega
  have dv:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear * - h1 h2 hcase dv
  omega
 omega
private theorem uDCM {a o p v r i l w:ℤ}
  (sub:i<=l) (ha:0<=a) (eo:o%2=0) (ev:v%2=0)
  (eq:o+2*v=a+3*p) (h:w=2*a+3*r+p-v)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (lo:l=0\/l=1):
  p+r+i-v-l<=w-w%2:=by
 have hw:w%2=(a+r)%2:=by omega
 have hn:0<=a+r:=by omega
 have hx:w%2<=2*(a+r):=by rw[hw];omega
 omega
theorem uAlO (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  atX x d.o+2*atX x d.V=atX x d.a+3*atX x d.P /\
  atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V /\
  (0<=2*atX x d.root \/ atX x d.a+atX x d.V-atX x d.P<=2*atX x d.root):=by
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
   (j:ℤ) (credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  atX x d.a%2+4*j<=atX x d.P+4*l:=by
 have eo:atX x d.o%2=0:=even70 x d.onz d.od
 have eq:=(d.uAlO x s dn nn gl).1
 have lo:=s.lo
 have hp:=s.ht
 clear * - lo hp eo eq credit
 rcases credit with rfl|⟨rfl,_,_,_⟩ <;> omega
theorem uCNN (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   (z:rationalDerivative d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  atX x d.a+atX x d.P-atX x d.V+atX x d.R-l+j<=atX x y₀-atX x y₀%2:=by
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
  atX x d.P+atX x d.R+i-atX x d.V-l<=atX x (rationalDerivative d.root):=by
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
 dd<=2*p \/
  dd<=max x y+v-2*i+16*l-16*j \/
  (x=y /\ z+4*j<=p+4*l /\
   ((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r \/
    8*(a+p-v+r-l+j)-4*o <=
       max (max (b+2*o) (15+4*o)) (2*(a+v-p))) \/
    4*(p+r+i-v-l)<=
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))
namespace Data
variable (d:Data)
theorem uCMF (D:ubN) (ad:d.a=planeMap (D.gj 2))
   (sites:∀x:L,Site d x (uem D x) (ucY D x))
   (cap:∀i,D.k i≤3)
   (credits:∀x:L,uk3 D x=0 \/ uk3 D x=1 /\
     4-3*ucY D x<=atX x d.k /\ 4-3*ucY D x<=atX x d.P /\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3:=by
 obtain ⟨y₀,half⟩:∃y₀:E,rationalDerivative d.root=0->d.root*d.o=y₀^2:=by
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
 by_cases h:spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V<=2*spatialDegree d.P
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
     (show atX x y₀-atX x y₀%2<=atX x (rationalDerivative y₀) from by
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
