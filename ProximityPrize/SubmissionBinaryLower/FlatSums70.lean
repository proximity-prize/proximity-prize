import ProximityPrize.SubmissionBinaryLower.FlatSimple72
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
def Bound (a o k u r t l i b z:ℤ):Prop:=
 let p:=k+t
 let v:=k+u
 let dd:=o+2*r+v
 let x:=2*o+4*v
 let y:=2*a+6*p
 dd≤2*p ∨
  dd≤max x y+v-2*i+16*l ∨
  (x=y ∧ z≤p+4*l ∧
   ((2*i-2*(l-i)-a-2*(p+3*l)≤r ∧
       (0≤5*a-2*o-7*v+12*p+3*r-12*i+12*l-6*z ∨
         ∃ D:ℤ,0≤-a+o-v+6*p-6*r+6*l+3*z+6*D ∧
           8*D+4*o≤max (max (b+2*o) (15+4*o)) (2*(a+v-p)))) ∨
    (2*(4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i))≤
      max (max (b+2*o) (7+4*o)) (2*(a+v-p)) ∧
     2*(4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)+2*(z-i))≤
      max (max (b+2*o) (7+4*o)) (2*(a+v-p)))))

namespace Data
variable (d:Data)
theorem global_bound (D:KerD45Data) (ad:d.a=planeMap (D.gj 2))
   (sites:∀x:L,Site d x (orderOneCredit D x) (squarePolarAllowance D x))
   {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:=by
 obtain ⟨σ,hY⟩:∃ σ:E,rationalDerivative d.root=0 → d.root/d.o=σ^2:=by
  by_cases z:rationalDerivative d.root=0
  ·obtain ⟨σ,h⟩:=(rational_derivative_eq_zero_iff_square (d.root/d.o)).mp (by
    rw[rationalDerivative_div _ _ d.onz,z,d.od,zero_mul,mul_zero,add_zero,zero_div])
   exact ⟨σ,fun _=>h⟩
  exact ⟨0,fun h=>(z h).elim⟩
 let s:=orderOneSites D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.o)∪support (ext (rationalDerivative σ))))))))))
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
  have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
   intro x hx
   simp only [s,Finset.mem_union]
   exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have odd: (∑ x∈s,ord x (ext d.a)%2)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
   rw[ad,reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s cover,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   rw[extended_polynomial_order];omega
  refine ⟨d.nlim nn,?_,?_⟩
  ·have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.local_root x (sites x) dn nn gl).1)
   simp only[atX,Finset.sum_add_distrib,←Finset.mul_sum,sp,odd] at ch
   linarith only[ch,ol]
  by_cases z:rationalDerivative d.root=0
  ·left
   have sr:=sum_extension _ d.rn s
    (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.simple x (sites x) dn nn gl z)
   simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sr] at ch
   refine ⟨by linarith only[ch,ol],?_⟩
   have yn:σ≠0:=fun eq=>(div_ne_zero d.nzroot d.onz) ((hY z).trans (by simp[eq]))
   have sy:=sum_extension _ d.onz s
    (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
   have ee (x:L):2*atX x σ=atX x d.root-atX x d.o:=by
    have e:=congrArg (fun u=>atX x u) (hY z)
    unfold atX at *
    rw[map_div₀,map_pow,ord_div x (en70 d.nzroot) (en70 d.onz),ord_pow x (en70 yn)] at e
    simpa using e.symm
   by_cases yd:rationalDerivative σ=0
   ·left
    have point (x:L) (_:x∈s):=
     (d.descend72 x (sites x) dn nn gl).2.1 (by
      have ev:atX x σ%2=0:=even70 x yn yd
      have eq:=ee x
      clear * - ev eq
      omega)
    have hsum:=Finset.sum_le_sum point
    simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      sp,sa,oi,sv,sr,sy,odd,Finset.sum_const_zero] at hsum
    linarith only[hsum,ol]
   right
   refine ⟨_,?_,d.descended_degree72 bg bn dn nn gl (hY z) yd⟩
   have sd:=sum_extension _ yd s
    (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have point (x:L) (_:x∈s):
     0≤-atX x d.a+atX x d.o-atX x d.V+6*atX x d.P-6*atX x d.R+6*squarePolarAllowance D x+
       3*(atX x d.a%2)+6*atX x (rationalDerivative σ):=by
    have x0:=(d.descend72 x (sites x) dn nn gl).2.2 _ (ee x)
    have x1:atX x σ-atX x σ%2≤atX x (rationalDerivative σ):=by
     unfold atX
     rw[←rationalDerivative_extend]
     apply rational_derivative_lower_order x (en70 yn)
     rw[rationalDerivative_extend]
     exact en70 yd
    linarith only[x0,x1]
   have hsum:=Finset.sum_le_sum point
   simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
     sp,sa,oi,sv,sr,sy,odd,sd,Finset.sum_const_zero] at hsum
   linarith only[hsum,ol]
  right
  have sd:=sum_extension _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.ramified x (sites x) dn nn gl z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd] at ch
  have extra:=Finset.sum_le_sum (s:=s) (fun x _=>d.ramified72 x (sites x) dn nn gl z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sa,oi,sv,sd,odd] at extra
  constructor
  ·apply le_trans _ (d.derivative_top bg bn dn nn gl z)
   linarith only[ch,ol]
  apply le_trans _ (d.derivative_top bg bn dn nn gl z)
  linarith only[extra,ol]
 left
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have sh:=sum_extension _ hn s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (sites x) dn hn)
 simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sa,oi,sv,sh] at ch
 have top:=d.nup nn
 rw[d.cancel,spatialDegree_mul hn dn,hd] at top
 linarith only[ch,ol,top]
end Data

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
