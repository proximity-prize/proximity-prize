import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false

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
private theorem triple70 (x y z:E) (hn:x+y+z≠0):
 spatialDegree (x+y+z)≤max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact (spatialDegree_add_le hn).trans (max_le_max (spatialDegree_add_le c) le_rfl)

namespace Data
variable (d:Data)
theorem derivative_top {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  4*spatialDegree (rationalDerivative d.root) ≤
   max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=native_locator_eighth_split
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=d.root+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative d.root:=by
  unfold h
  rw[rationalDerivative_add,rationalDerivative_mul,rationalDerivative_square,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>z (by rw[←hd,e,general_derivative_zero])
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=triple70 _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[←eq,spatialDegree_pow hn,spatialDegree_mul (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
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

theorem half_top72 {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   {y₀:E} (ys:d.root*d.o=y₀^2) (z:rationalDerivative y₀≠0):
  8*spatialDegree (rationalDerivative y₀)-4*spatialDegree d.o ≤
   max (max (spatialDegree b+2*spatialDegree d.o) (15+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=native_locator_power_split 4 (by decide)
 change low.natDegree<16 at ls
 change Ndom=low+high^16 at de
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=(planeMap high)^2
 let h:=d.root+m^2*d.o
 let U:=y₀+m*d.o
 have hd:rationalDerivative U=rationalDerivative y₀:=by
  unfold U m
  rw[rationalDerivative_add,rationalDerivative_mul,rationalDerivative_square,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have un:U≠0:=fun e=>z (by rw[←hd,e,general_derivative_zero])
 have uu:h*d.o=U^2:=by
  unfold h U
  rw[add_pow_char _ _ 2,add_mul,ys,mul_pow]
  ring
 have hn:h≠0:=fun e=>pow_ne_zero 2 un (by rw[←uu,e,zero_mul])
 have ss:=congrArg spatialDegree uu
 rw[spatialDegree_mul hn d.onz,spatialDegree_pow un] at ss
 norm_num at ss
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=triple70 _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[←eq,spatialDegree_pow hn,spatialDegree_mul (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    spatialDegree_mul d.ln bn,spatialDegree_pow d.onz,spatialDegree_mul ln (pow_ne_zero _ d.onz),
    spatialDegree_pow d.onz,spatialDegree_algebraMap,
    spatialDegree_div (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    spatialDegree_mul (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    spatialDegree_mul d.ln (pow_ne_zero _ d.an),spatialDegree_pow d.an,spatialDegree_pow d.vn,
    spatialDegree_pow d.pn,d.ld] at hh
 have db:=rational_derivative_spatial_degree_le U (by rwa[hd])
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
 rw[spatialDegree_mul (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),spatialDegree_pow d.onz,
  spatialDegree_pow d.vn,spatialDegree_mul (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  spatialDegree_mul d.ln (pow_ne_zero _ d.an),spatialDegree_pow d.an,spatialDegree_pow d.pn,d.ld] at z
 norm_num at z;exact z

theorem nup (nn:d.num≠0):
   spatialDegree d.num≤max (2*spatialDegree d.o+4*spatialDegree d.V)
     (2*spatialDegree d.a+6*spatialDegree d.P):=by
 unfold num at nn
 have z:=spatialDegree_add_le nn
 rw[spatialDegree_mul (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),spatialDegree_pow d.onz,
  spatialDegree_pow d.vn,spatialDegree_mul (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  spatialDegree_mul d.ln (pow_ne_zero _ d.an),spatialDegree_pow d.an,spatialDegree_pow d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z

theorem dbig (h:2*spatialDegree d.P<spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V):
   d.den≠0 ∧ spatialDegree d.den=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
 have he:spatialDegree (d.o*d.R^2*d.V)=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
  rw[spatialDegree_mul (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    spatialDegree_mul d.onz (pow_ne_zero _ d.rn),spatialDegree_pow d.rn]
  norm_num
 rw[←he] at h ⊢
 exact spatialDegree_add_of_lt (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[spatialDegree_pow d.pn];norm_num;exact h)
end Data
def Bound (a o k u r t l i b z j:ℤ):Prop:=
 let p:=k+t
 let v:=k+u
 let dd:=o+2*r+v
 let x:=2*o+4*v
 let y:=2*a+6*p
 dd≤2*p ∨
  dd≤max x y+v-2*i+16*l-16*j ∨
  (x=y ∧ z≤p+4*l ∧
   ((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)≤r ∨
    8*(2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i))-4*o ≤
       max (max (b+2*o) (15+4*o)) (2*(a+v-p))) ∨
    2*(4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i))≤
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))

namespace Data
variable (d:Data)
theorem global_bound (D:KerD45Data) (ad:d.a=planeMap (D.gj 2))
   (sites:∀x:L,Site d x (orderOneCredit D x) (squarePolarAllowance D x))
   (cap:∀i,D.k i≤3)
   (credits:∀x:L,threeSiteIndicator D x=0 ∨ threeSiteIndicator D x=1 ∧
     4-3*squarePolarAllowance D x≤atX x d.k ∧ 4-3*squarePolarAllowance D x≤atX x d.P ∧
     4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree D.n3:=by
 obtain ⟨y₀,half⟩:∃y₀:E,rationalDerivative d.root=0→d.root*d.o=y₀^2:=by
  by_cases z:rationalDerivative d.root=0
  ·obtain ⟨y₀,hy⟩:=(rational_derivative_eq_zero_iff_square (d.root*d.o)).mp (by
    rw[rationalDerivative_mul,z,d.od,zero_mul,mul_zero,add_zero])
   exact ⟨y₀,fun _=>hy⟩
  exact ⟨0,fun h=>False.elim (z h)⟩
 let s:=orderOneSites D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(threePolarNodes D∪support (ext (rationalDerivative y₀))))))))))
 have oi:=sum_one_credit D s Finset.subset_union_left
 have ol:=sum_allowance_le D s
 rw[Nat.cast_add] at ol
 have sa:=sum_extension _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have sp:=sum_extension _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sv:=sum_extension _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=spatialDegree_mul d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=spatialDegree_mul d.kn d.un
 unfold Bound
 dsimp only
 rw[←dp,←dv]
 by_cases h:spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V≤2*spatialDegree d.P
 ·exact .inl h
 right
 obtain ⟨dn,hd⟩:=d.dbig (lt_of_not_ge h)
 by_cases nn:d.num=0
 ·right
  refine ⟨d.nlim nn,?_,?_⟩
  ·have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x hx
    simp only [s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
   have odd: (∑ x∈s,ord x (ext d.a)%2)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
    rw[ad,reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s cover,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw[extended_polynomial_order];omega
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.local_root x (sites x) dn nn gl).1)
   simp only[atX,Finset.sum_add_distrib,←Finset.mul_sum,sp,odd] at ch
   linarith only[ch,ol]
  by_cases z:rationalDerivative d.root=0
  ·left
   have ys:=half z
   have yn:y₀≠0:=fun e=>mul_ne_zero d.nzroot d.onz (by rw[ys,e,zero_pow (by decide)])
   by_cases zh:rationalDerivative y₀=0
   ·left
    have sr:=sum_extension _ d.rn s
     (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
    have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.root_bounds72 x (sites x) dn nn gl z yn ys).1 (even70 x yn zh))
    simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sr,sv] at ch
    linarith only[ch,ol]
   right
   have sd:=sum_extension _ zh s (by
    intro x hx
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>((d.root_bounds72 x (sites x) dn nn gl z yn ys).2.trans
     (show atX x y₀-atX x y₀%2≤atX x (rationalDerivative y₀) from by
       unfold atX
       rw[←rationalDerivative_extend]
       apply rational_derivative_lower_order x (en70 yn)
       rw[rationalDerivative_extend]
       exact en70 zh)))
   simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd] at ch
   apply le_trans _ (d.half_top72 bg bn dn nn gl ys zh)
   linarith only[ch,ol]
  right
  have sd:=sum_extension _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.ramified x (sites x) dn nn gl z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd] at ch
  apply le_trans _ (d.derivative_top bg bn dn nn gl z)
  linarith only[ch,ol]
 left
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have sh:=sum_extension _ hn s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have sj:=sum_threeSiteIndicator_eq D cap s (by
  intro x hx
  simp only[s,Finset.mem_union]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (sites x) dn hn _ (credits x))
 simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sa,oi,sv,sh,sj] at ch
 have top:=d.nup nn
 rw[d.cancel,spatialDegree_mul hn dn,hd] at top
 linarith only[ch,ol,top]
end Data

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
