import ProximityPrize.SubmissionLower.BrunnMass18
import ProximityPrize.SubmissionLower.AnglePrefix18
import ProximityPrize.SubmissionLower.BrCut18
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Layers Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
def sizeR(φ:A₄ →ₐ[E] Φ)(a w r:ℕ):=finrank E (Angle18.tailView φ a w (r+1))
def volumeR(b u A W R:ℕ):=
 let h:=2*W-3*R
 let c:=3*b+18-4*u
 volume b u A W-h^2*((u-6)*(18*A-6*W)+c*h)
def slopeR(b u A W R a w r:ℕ):=
 let h:=2*W-3*R
 let c:=3*b+18-4*u
 slope b u A W a w-(h^2*(u-6)*(6*a-2*w)+h*(2*w-3*r)*((u-6)*(12*A-4*W)+c*h))
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Contact Koala73.Geometry Koala73.Loom Layers
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
namespace RQuasi
open Slope18
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {a b u w A W m n r:ℕ}
def adjust(a w r:ℤ):=
 27*(24*a*r-16*a*w-8*a+6*r^2-16*r*w+28*r+8*w^2-16*w-11)
def part(a w h:ℤ):=
  (3*h^4-24*h^3*a+8*h^3*w+48*a*w^3-22*w^4)
  + (-20*h^3-72*h^2*a+24*h^2*w+504*a*w^2-188*w^3)
  + (-108*h^2+144*h*a-48*h*w+1584*a*w-264*w^2)
  + (144*h+1728*a+720*w+1728)
def target(a w r e f:ℤ):=
 part a w (2*w-3*r)+f*adjust a w r+54*e*(-4*a+2*w-3)
private theorem raw_split(a w r:ℕ)(hr:w≤2*r):
  raw 2 a w (r+1) =
   chunk 1 a w 0 1 2 1 (r/2+1:ℕ)+chunk 1 a w 1 1 2 1 ((r+1)/2:ℕ) -
   chunk 1 a w (w/2+1:ℕ) (2-w%2:ℕ) 1 2 (r-w/2:ℕ):=by
 unfold raw Slope18.lower
 norm_num[batch,strand]
 congr 1<;>omega
theorem raw_target(a w r:ℕ)(hr:w≤2*r):
  12*raw 2 a w (r+1)=target a w r (w%2:ℕ) (r%2:ℕ):=by
 rw[raw_split a w r hr]
 generalize hw:w/2=u
 generalize hx:w%2=v
 generalize hp:r/2=i
 generalize hq:r%2=j
 rw[show(r+1)/2=i+j by omega,Nat.cast_sub (show u≤r by omega),
   Nat.cast_sub (show v≤2 by omega)]
 rcases (show v=0∨v=1 by omega) with h|h <;>
  rcases (show j=0∨j=1 by omega) with z|z <;>
  rw[show w=2*u+v by omega,show r=2*i+j by omega,h,z] <;>
  push_cast<;>unfold target part adjust chunk polynomialSum<;>dsimp only<;>ring
theorem strip_exact(ha:w≤a)(hr:w≤2*r)(hw:3*r≤2*w):
  1728*((Angle18.strip a w (r+1)).card:ℤ) =
   target a w r (w%2:ℕ) (r%2:ℕ):=by
 rw[←raw_target a w r hr,raw_eq (Or.inl rfl) ha (by omega)]
 have he:Angle18.strip a w (r+1)=Slope18.strip 2 a w (r+1):=by
  ext x
  simp only[Angle18.strip,mem_filter,Angle18.tail_eq,Slope18.strip,grade]
 rw[he]
 ring
open Census Biv
theorem size_exact(hp:principal φ H)(hn:H≠0)
  (hR:Angle18.width H=4)
  (ha:w+H.totalDegree≤a)(hu:idx H≤w)(hx:8+w≤2*r)(ht:3*r+2*idx H≤2*w):
  1728*(sizeR φ a w r:ℤ) =
   target a w r (w%2:ℕ) (r%2:ℕ) -
   target (a-H.totalDegree:ℤ) (w-idx H:ℤ) (r-4:ℤ)
    ((w-idx H)%2:ℕ) (r%2:ℕ):=by
 have hc:=Angle18.tail_rank_sum hp hn (by omega:H.totalDegree≤a) hu (r+1)
 rw[hR,show r+1-4=r-4+1 by omega] at hc
 have h₁:=strip_exact (a:=a) (w:=w) (r:=r) (by omega) (by omega) (by omega)
 have h₂:=strip_exact (a:=a-H.totalDegree) (w:=w-idx H) (r:=r-4)
  (by omega) (by omega) (by omega)
 rw[show(r-4)%2=r%2 by omega,Nat.cast_sub (show H.totalDegree≤a by omega),
  Nat.cast_sub hu,Nat.cast_sub (show 4≤r by omega)] at h₂
 rw[Nat.cast_ofNat] at h₂
 rw[←h₁,←h₂]
 unfold sizeR
 omega
end RQuasi
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Contact Koala73.Geometry Koala73.Loom Layers
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
namespace RQuasi
def lin(A W H a w h e f:ℤ):ℤ:=
 -1296*A*e-1296*A*f*h-1296*A*f-144*A*h^3-432*A*h^2+864*A*h+288*A*w^3+3024*A*w^2+9504*A*w+10368*A-1296*H*a*f-432*H*a*h^2-864*H*a*h+864*H*a+216*H*f*h+432*H*f*w-1512*H*f+72*H*h^3+144*H*h^2*w-360*H*h^2+288*H*h*w-1296*H*h-288*H*w+864*H+864*W*a*w^2+6048*W*a*w+9504*W*a+648*W*e+432*W*f*h+432*W*f+48*W*h^3+144*W*h^2-288*W*h-528*W*w^3-3384*W*w^2-3168*W*w+4320*W
def quad(A W H a w h e f:ℤ):ℤ:=
 -7776*A*H*f-2592*A*H*h^2-5184*A*H*h+5184*A*H+5184*A*W*w^2+36288*A*W*w+57024*A*W-2592*H^2*a*h-2592*H^2*a+648*H^2*f+648*H^2*h^2+864*H^2*h*w-2160*H^2*h+864*H^2*w-3888*H^2+2592*H*W*f+864*H*W*h^2+1728*H*W*h-1728*H*W+5184*W^2*a*w+18144*W^2*a-4752*W^2*w^2-20304*W^2*w-9504*W^2
def cub(A W H a w h e f:ℤ):ℤ:=
 -15552*A*H^2*h-15552*A*H^2+31104*A*W^2*w+108864*A*W^2-5184*H^3*a+2592*H^3*h+1728*H^3*w-4320*H^3+5184*H^2*W*h+5184*H^2*W+10368*W^3*a-19008*W^3*w-40608*W^3
def four(A W H a w h e f:ℤ):ℤ:=
 -31104*A*H^3+62208*A*W^3+3888*H^4+10368*H^3*W-28512*W^4
theorem power(A W R a w r e f n:ℤ):
  let H:=2*W-3*R
  let h:=2*w-3*r
  target (6*A*n+a) (6*W*n+w) (6*R*n+r) e f =
   four A W H a w h e f*n^4+cub A W H a w h e f*n^3+quad A W H a w h e f*n^2 +
    lin A W H a w h e f*n+target a w r e f:=by
 dsimp only
 unfold target part adjust lin quad cub four
 ring
def vol(b u A W H:ℤ):=
 18*u*A*W^2+6*b*W^3-11*u*W^3 -
  H^2*((u-6)*(18*A-6*W)+(3*b+18-4*u)*H)
def slopeZ(b u A W H a w h:ℤ):=
 6*u*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w -
  (H^2*(u-6)*(6*a-2*w)+H*h*((u-6)*(12*A-4*W)+(3*b+18-4*u)*H))
def baseQuad(b u A W H:ℤ):=quad A W H 0 0 0 0 0-quad A W H (-b) (-u) (12-2*u) 0 0
theorem cub_sub(A W H a w h b u e y f:ℤ):
  cub A W H a w h e f-cub A W H (a-b) (w-u) (h-(2*u-12)) y f=1728*vol b u A W H:=by
 unfold cub vol
 ring
theorem quad_sub(A W H a w h b u e y f:ℤ):
  quad A W H a w h e f-quad A W H (a-b) (w-u) (h-(2*u-12)) y f =
    baseQuad b u A W H+864*slopeZ b u A W H a w h:=by
 unfold baseQuad quad slopeZ
 ring
end RQuasi
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Contact Koala73.Geometry Koala73.Loom Layers
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
namespace RQuasi
open Census
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {a b u w A W m n r R:ℕ}
def lead(A W R a w r b u e y f:ℤ):=
 lin A W (2*W-3*R) a w (2*w-3*r) e f -
  lin A W (2*W-3*R) (a-b) (w-u) (2*w-3*r-(2*u-12)) y f
def tail(a w r b u e y f:ℤ):=
 target a w r e f-target (a-b) (w-u) (r-4) y f
theorem shifted(A W R a w r b u e y f n:ℤ):
  target (6*A*n+a) (6*W*n+w) (6*R*n+r) e f -
  target (6*A*n+a-b) (6*W*n+w-u) (6*R*n+r-4) y f =
    1728*vol b u A W (2*W-3*R)*n^3 +
    (baseQuad b u A W (2*W-3*R)+864*slopeZ b u A W (2*W-3*R) a w (2*w-3*r))*n^2 +
    lead A W R a w r b u e y f*n+tail a w r b u e y f:=by
 rw[add_sub_assoc (6*A*n) a b,add_sub_assoc (6*W*n) w u,add_sub_assoc (6*R*n) r 4,
  power,power]
 rw[show 2*(w-u)-3*(r-4)=2*w-3*r-(2*u-12) by ring]
 rw[←cub_sub A W (2*W-3*R) a w (2*w-3*r) b u e y f,
   ←quad_sub A W (2*W-3*R) a w (2*w-3*r) b u e y f]
 unfold lead tail four
 ring
theorem main_formula(hp:principal φ H)(hn:H≠0)(hR:Angle18.width H=4)
  (a w r:ℕ)(hW:0<W)(hA:W<A)(hu:W<2*R)(hv:3*R<2*W)
  (hN:16+idx H+w+H.totalDegree+r≤n):
  let e:ℤ:=(w%2:ℕ)
  let y:ℤ:=((w+idx H)%2:ℕ)
  let f:ℤ:=(r%2:ℕ)
  let u:ℤ:=idx H
  let b:ℤ:=H.totalDegree
  let v:ℤ:=2*(W:ℤ)-3*R
  let h:ℤ:=2*(w:ℤ)-3*r
  1728*(sizeR φ (6*A*n+a) (6*W*n+w) (6*R*n+r):ℤ) =
    1728*vol b u A W v*n^3 +
    (baseQuad b u A W v+864*slopeZ b u A W v a w h)*n^2 +
    lead A W R a w r b u e y f*n+tail a w r b u e y f:=by
 have hw:n≤W*n:=Nat.le_mul_of_pos_left _ hW
 have ha:W*n+n≤A*n:=by rw[←Nat.succ_mul];exact Nat.mul_le_mul_right _ hA
 have hr:W*n+n≤2*(R*n):=by
  rw[←Nat.succ_mul,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hu
 have ht:3*(R*n)+n≤2*(W*n):=by
  rw[←Nat.mul_assoc,←Nat.succ_mul,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hv
 have he:=size_exact hp hn hR (a:=6*A*n+a) (w:=6*W*n+w) (r:=6*R*n+r)
  (by simp only[Nat.mul_assoc];omega)
  (by simp only[Nat.mul_assoc];omega)
  (by simp only[Nat.mul_assoc];omega)
  (by simp only[Nat.mul_assoc];omega)
 rw[show(6*W*n+w)%2=w%2 by rw[Nat.mul_assoc];omega,
  show(6*R*n+r)%2=r%2 by rw[Nat.mul_assoc];omega,
  show(6*W*n+w-idx H)%2=(w+idx H)%2 by rw[Nat.mul_assoc];omega] at he
 push_cast at he
 rw[he]
 exact shifted ..
end RQuasi
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Contact Koala73.Geometry Koala73.Loom Layers
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
namespace RQuasi
open Census
private theorem linear_error(F:ℕ→ℤ)(N:ℕ)(d e z y:ℤ)
  (h:∀n,N≤n→ |F n-z*n-y| ≤ d*n+e):
  ∃C:ℕ, ∀n:ℕ, |F n| ≤ (C:ℤ)*(n+1):=by
 let c:= |d|+|e|+|z|+|y|
 have hc:0≤c:=by unfold c;positivity
 have hi (n:ℕ) (hn:N≤n): |F n| ≤ c*(n+1):=by
  calc
   |F n| = |(F n-z*n-y)+z*n+y| := by congr 1;ring
   _≤ |F n-z*n-y| + |z*n| + |y| := by
    apply(abs_add_le ..).trans
    gcongr
    exact abs_add_le ..
   _≤d*n+e + |z| *n+|y| := by
    rw[abs_mul,abs_of_nonneg (Int.natCast_nonneg n)]
    gcongr
    exact h n hn
   _=(d+|z|)*n+(e+|y|):=by ring
   _≤c*n+c:=by
    have h₁:d+|z| ≤ c:=by unfold c;linarith only[le_abs_self d,abs_nonneg e,abs_nonneg y]
    have h₂:e+|y| ≤ c:=by unfold c;linarith only[le_abs_self e,abs_nonneg d,abs_nonneg z]
    gcongr
   _=c*(n+1):=by ring
 let low:=(range N).sup (fun i=>(F i).natAbs)
 refine⟨c.natAbs+low,fun n=> ?_⟩
 by_cases hn:N≤n
 · exact(hi n hn).trans <| mul_le_mul_of_nonneg_right (by omega) (by omega)
 · have hh:(F n).natAbs≤low:=Finset.le_sup (f:=fun i=>(F i).natAbs)
     (mem_range.mpr (show n<N by omega))
   exact(show |F n| ≤ (↑(c.natAbs+low):ℤ) by rw[←Int.natCast_natAbs];omega).trans <|
    le_mul_of_one_le_right (by positivity) (by omega)
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {a b u w A W m n r R:ℕ}
private theorem uniform(hp:principal φ H)(hn:H≠0)(hR:Angle18.width H=4)
  (a w r:ℕ)(hW:0<W)(hA:W<A)(hu:W<2*R)(hv:3*R<2*W):
  ∃C:ℕ, ∀n:ℕ,
   |1728*(sizeR φ (6*A*n+a) (6*W*n+w) (6*R*n+r):ℤ) -
    1728*vol H.totalDegree (idx H) A W (2*(W:ℤ)-3*R)*n^3 -
    (baseQuad H.totalDegree (idx H) A W (2*(W:ℤ)-3*R) +
    864*slopeZ H.totalDegree (idx H) A W (2*(W:ℤ)-3*R) a w (2*(w:ℤ)-3*r))*n^2| ≤
     (C:ℤ)*(n+1):=by
 let z:=lead A W R a w r H.totalDegree (idx H) (w%2:ℕ) ((w+idx H)%2:ℕ) (r%2:ℕ)
 let y:=tail a w r H.totalDegree (idx H) (w%2:ℕ) ((w+idx H)%2:ℕ) (r%2:ℕ)
 apply linear_error _ (16+idx H+w+H.totalDegree+r) 0 0 z y
 intro n hN
 have hh:=main_formula hp hn hR a w r hW hA hu hv hN
 dsimp only at hh
 rw[hh]
 unfold z y
 rw[zero_mul,add_zero]
 exact abs_nonpos_iff.mpr (by ring)
private theorem transfer(v s q:ℤ)(x y c d n:ℕ)
  (hs: |1728*(x:ℤ)-1728*v*n^3-q*n^2| ≤ (c:ℤ)*(n+1))
  (ht: |1728*(y:ℤ)-1728*v*n^3-(q+864*s)*n^2| ≤ (d:ℤ)*(n+1)):
  v.toNat*n^3≤x+(c+d+q.natAbs)*(n+1)^2 ∧
  2*y≤2*x+s.toNat*n^2+(c+d+q.natAbs)*(n+1):=by
 let m:=c+d+q.natAbs
 have h₁:=(abs_le.mp hs).1
 have h₂:=(abs_le.mp ht).2
 constructor
 · by_cases hv:v≤0
   · rw[Int.toNat_eq_zero.mpr hv,zero_mul]
     exact Nat.zero_le _
   have h₃: -q*(n:ℤ)^2≤q.natAbs*(n:ℤ)^2:=by
    apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
   have h₄:(c:ℤ)*(n+1)+q.natAbs*(n:ℤ)^2≤1728*(m:ℤ)*(n+1)^2:=by
    calc
     _≤(c:ℤ)*((n:ℤ)+1)^2+q.natAbs*((n:ℤ)+1)^2:=by
      have hn:(n:ℤ)+1≤((n:ℤ)+1)^2:=by nlinarith
      gcongr
      all_goals omega
     _=((c:ℤ)+q.natAbs)*((n:ℤ)+1)^2:=by ring
     _≤_:=mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have he:(v.toNat:ℤ)*(n:ℤ)^3≤x+(m:ℤ)*(n+1)^2:=by
    rw[Int.toNat_of_nonneg (by omega:0≤v)]
    linarith only[h₁,h₃,h₄]
   exact_mod_cast he
 · have h₃:((c:ℤ)+d)*(n+1)≤864*(m:ℤ)*(n+1):=by
    apply mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have h₄:s*(n:ℤ)^2≤ s.toNat*(n:ℤ)^2:=by
    apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
   have he:2*(y:ℤ)≤2*x+(s.toNat:ℤ)*n^2+(m:ℤ)*(n+1):=by
    linarith only[h₁,h₂,h₃,h₄]
   exact_mod_cast he
private theorem vol_nat(hidx:6≤u)(hdeg:u≤b)(hlim:u≤18)
  (hA:W<A)(hv:3*R<2*W):
  (vol b u A W (2*(W:ℤ)-3*R)).toNat=volumeR b u A W R:=by
 have he (x y:ℕ):((x:ℤ)-y).toNat=x-y:=by omega
 unfold vol volumeR
 rw[←volume_z b u hA.le]
 dsimp only
 rw[←he]
 push_cast [Nat.cast_sub (show 3*R≤2*W by omega),Nat.cast_sub hidx,
  Nat.cast_sub (show 6*W≤18*A by omega),Nat.cast_sub (show 4*u≤3*b+18 by omega)]
 rfl
private theorem slope_nat(hidx:6≤u)(hdeg:u≤b)(hlim:u≤18)
  (hA:W<A)(hv:3*R<2*W)(ha:w≤a)(hr:3*r≤2*w):
  (slopeZ b u A W (2*(W:ℤ)-3*R) a w (2*(w:ℤ)-3*r)).toNat=slopeR b u A W R a w r:=by
 have he (x y:ℕ):((x:ℤ)-y).toNat=x-y:=by omega
 unfold slopeZ slopeR
 rw[←slope_z b u a w hA.le]
 dsimp only
 rw[←he]
 push_cast [Nat.cast_sub (show 3*R≤2*W by omega),Nat.cast_sub hidx,Nat.cast_sub hr,
  Nat.cast_sub (show 2*w≤6*a by omega),Nat.cast_sub (show 4*W≤12*A by omega),
  Nat.cast_sub (show 4*u≤3*b+18 by omega)]
 rfl
end RQuasi
open Census RQuasi
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
theorem growthR(hp:principal φ H)(hn:H≠0)(hidx:6≤ idx H)
  (hdeg:idx H≤H.totalDegree)(hlim:idx H≤18)(hR:Angle18.width H=4)
  (A W R a w r:ℕ)(hW:0<W)(hA:W<A)(hu:W<2*R)(hv:3*R<2*W)
  (ha:w≤a)(hr:3*r≤2*w):
  ∃C:ℕ, ∀n:ℕ,
   volumeR H.totalDegree (idx H) A W R*n^3≤ sizeR φ (6*A*n) (6*W*n) (6*R*n)+C*(n+1)^2 ∧
   2*sizeR φ (6*A*n+a) (6*W*n+w) (6*R*n+r)≤2*sizeR φ (6*A*n) (6*W*n) (6*R*n) +
    slopeR H.totalDegree (idx H) A W R a w r*n^2+C*(n+1):=by
 obtain⟨c,hc⟩:=RQuasi.uniform hp hn hR 0 0 0 hW hA hu hv
 obtain⟨d,hd⟩:=RQuasi.uniform hp hn hR a w r hW hA hu hv
 have hz:slopeZ H.totalDegree (idx H) A W (2*(W:ℤ)-3*R) 0 0 0=0:=by simp[slopeZ]
 simp only[Nat.add_zero,Nat.cast_zero,mul_zero,sub_zero,hz,add_zero] at hc
 refine⟨c+d+(RQuasi.baseQuad H.totalDegree (idx H) A W (2*(W:ℤ)-3*R)).natAbs,fun n=> ?_⟩
 rw[←vol_nat hidx hdeg hlim hA hv,←slope_nat hidx hdeg hlim hA hv ha hr]
 exact transfer _ _ _ _ _ c d n (hc n) (hd n)
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
abbrev faceR(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (a w t:ℕ):=Angle18.tailView φ a w (t+1)
theorem boxedR(ha:H.totalDegree≤a)(hw:idx H≤w)(ht:Angle18.width H≤t):
  φ H∈faceR φ a w t:=by
 refine⟨H,?_,rfl⟩
 by_cases h:H=0
 · rw[h];exact Submodule.zero_mem _
 exact(Angle18.tail_iff h).mpr ⟨ha,hw,Nat.lt_succ_of_le ht⟩
theorem open_faceR{x:Φ}(hx:x∈faceR φ a w t):
  ∃P,φ P=x∧P.totalDegree≤a∧idx P≤w∧Angle18.width P≤t:=by
 obtain⟨P,hP,hx⟩:=hx
 refine⟨P,hx,?_⟩
 by_cases h:P=0
 · rw[h];simp[idx,Angle18.width,MvPolynomial.weightedTotalDegree]
 obtain⟨ha,hw,ht⟩:=(Angle18.tail_iff h).mp hP
 exact⟨ha,hw,Nat.le_of_lt_succ ht⟩
theorem faceR_mono(ha:a≤a')(hw:w≤w')(ht:t≤t'):
  faceR φ a w t≤faceR φ a' w' t':=by
 intro x hx
 obtain⟨P,rfl,hP,hQ,hR⟩:=open_faceR hx
 exact boxedR (hP.trans ha) (hQ.trans hw) (hR.trans ht)
theorem faceR_mult(x:Φ)(hx:x∈faceR φ a w t)(y:Φ)(hy:y∈faceR φ a' w' t'):
  x*y∈faceR φ (a+a') (w+w') (t+t'):=by
 obtain⟨P,rfl,hP,hQ,hT⟩:=open_faceR hx
 obtain⟨R,rfl,hR,hS,hU⟩:=open_faceR hy
 rw[←map_mul]
 by_cases hp:P=0
 · simp[hp]
 by_cases hr:R=0
 · simp[hr]
 apply boxedR
 · rw[MvPolynomial.totalDegree_mul_of_isDomain hp hr]
   exact Nat.add_le_add hP hR
 · rw[idx,weight_mul _ hp hr]
   exact Nat.add_le_add hQ hS
 rw[Angle18.width,weight_mul _ hp hr]
 exact Nat.add_le_add hT hU
theorem faceR_ne:faceR φ a w t≠ ⊥ := by
 have h:φ 1∈faceR φ a w t:=boxedR (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])
  (by simp[Angle18.width,MvPolynomial.weightedTotalDegree])
 intro hh
 simpa[hh] using h
theorem small_width(h:idx H≤3):Angle18.width H≤2:=by
 rw[Angle18.width,MvPolynomial.weightedTotalDegree]
 refine Finset.sup_le fun p hp=> ?_
 have hq:Contact.ord p≤3:=(Finset.le_sup (f:=Contact.ord) hp).trans h
 change Angle18.tail p≤2
 rw[Angle18.tail_eq]
 rw[Contact.ord_eq] at hq
 omega
theorem face_inR:face φ a w≤faceR φ a w w:=by
 intro x hx
 obtain⟨P,rfl,hP,hQ⟩:=open_face hx
 exact boxedR hP hQ ((Angle18.width_bound P).trans hQ)
theorem face_fromR:faceR φ a w t≤face φ a w:=by
 intro x hx
 obtain⟨P,rfl,hP,hQ,_⟩:=open_faceR hx
 exact boxed hP hQ
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.BM18
variable{x:Fin 4→E}{A W j n c t v t' ν:ℕ}
def LimitR(b u d j m a w t r:ℕ):Prop:=
 ∀A W ν:ℕ,0<W→ W<A→ W<2*ν→3*ν<2*W →
  216*r*volumeR b u A W ν^2≤(slopeR b u A W ν (a+3) (w+3) (t+2)-m*gain d j A W)^3
def dueR(b u a w t m A W ν:ℕ):=
 slopeR b u A W ν (a+3) (w+3) (t+2)-m*gain 5 2 A W
def auxR(b u a w t m ν:ℕ):=
 let W:=30000
 let v:=volumeR b u W W ν
 let p:=dueR b u a w t m W W ν
 let Δv:=volumeR b u (2*W) W ν-v
 let Δp:=dueR b u a w t m (2*W) W ν-p
 W+max 15000 ((if Δp=0 then 0xde0b6b3a7640000 else 2*W*p/Δp)-3*W*v/Δv)
def singleR(b u a w t m ν:ℕ):=
 let A:=auxR b u a w t m ν
 (dueR b u a w t m A 30000 ν)^3/(216*volumeR b u A 30000 ν^2)
def cutR(b u a w t m:ℕ):=
 min (singleR b u a w t m 15001) (min (singleR b u a w t m 15500)
  (min (singleR b u a w t m 16000) (min (singleR b u a w t m 16500) (singleR b u a w t m 17000))))
def bAtom {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
theorem bAtom_eq {α : Type} (x : ℕ) (f : ℕ → α) : bAtom x f = f x := rfl
def minF (a b : ℕ) : ℕ := bAtom a fun a => bAtom b fun b => bif Nat.ble a b then a else b
def maxF (a b : ℕ) : ℕ := bAtom a fun a => bAtom b fun b => bif Nat.ble a b then b else a
theorem minF_eq (a b : ℕ) : minF a b = min a b := by
 unfold minF; repeat rw [bAtom_eq]
 by_cases h : a ≤ b
 · rw [Nat.ble_eq.mpr h, min_eq_left h]; rfl
 · have hf : Nat.ble a b = false := by cases hq : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hq) h
   rw [hf, min_eq_right (Nat.le_of_not_ge h)]; rfl
theorem maxF_eq (a b : ℕ) : maxF a b = max a b := by
 unfold maxF; repeat rw [bAtom_eq]
 by_cases h : a ≤ b
 · rw [Nat.ble_eq.mpr h, max_eq_right h]; rfl
 · have hf : Nat.ble a b = false := by cases hq : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hq) h
   rw [hf, max_eq_left (Nat.le_of_not_ge h)]; rfl
def volumeRF (b u A W R : ℕ) : ℕ :=
 bAtom (Nat.sub (Nat.mul 2 W) (Nat.mul 3 R)) fun h =>
 bAtom (Nat.sub (Nat.add (Nat.mul 3 b) 18) (Nat.mul 4 u)) fun c =>
 bAtom (Nat.mul W W) fun W2 =>
 Nat.sub (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 18 u) A) W2) (Nat.mul (Nat.mul 6 b) (Nat.mul W2 W)))
   (Nat.mul (Nat.mul 11 u) (Nat.mul W2 W)))
  (Nat.mul (Nat.mul h h) (Nat.add (Nat.mul (Nat.sub u 6) (Nat.sub (Nat.mul 18 A) (Nat.mul 6 W))) (Nat.mul c h)))
def slopeRF (b u A W R a w r : ℕ) : ℕ :=
 bAtom (Nat.sub (Nat.mul 2 W) (Nat.mul 3 R)) fun h =>
 bAtom (Nat.sub (Nat.add (Nat.mul 3 b) 18) (Nat.mul 4 u)) fun c =>
 bAtom (Nat.mul W W) fun W2 =>
 Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 u) W2) a)
   (Nat.mul (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 u) A) W) (Nat.mul (Nat.mul 6 b) W2)) (Nat.mul (Nat.mul 11 u) W2)) w))
  (Nat.add (Nat.mul (Nat.mul (Nat.mul h h) (Nat.sub u 6)) (Nat.sub (Nat.mul 6 a) (Nat.mul 2 w)))
   (Nat.mul (Nat.mul h (Nat.sub (Nat.mul 2 w) (Nat.mul 3 r)))
    (Nat.add (Nat.mul (Nat.sub u 6) (Nat.sub (Nat.mul 12 A) (Nat.mul 4 W))) (Nat.mul c h))))
def gainF (d j A W : ℕ) : ℕ :=
 Nat.mul 9 (Nat.add (Nat.mul (Nat.mul 2 d) (Nat.mul W W)) (Nat.mul (Nat.mul j W) (Nat.sub (Nat.mul 4 A) (Nat.mul 3 W))))
def dueRF (b u a w t m A W ν : ℕ) : ℕ :=
 Nat.sub (slopeRF b u A W ν (Nat.add a 3) (Nat.add w 3) (Nat.add t 2)) (Nat.mul m (gainF 5 2 A W))
def auxRF (b u a w t m ν : ℕ) : ℕ :=
 bAtom (volumeRF b u 30000 30000 ν) fun v =>
 bAtom (dueRF b u a w t m 30000 30000 ν) fun p =>
 bAtom (volumeRF b u 60000 30000 ν - v) fun Δv =>
 bAtom (dueRF b u a w t m 60000 30000 ν - p) fun Δp =>
 Nat.add 30000 (maxF 15000 (Nat.sub (bif Nat.beq Δp 0 then 0xde0b6b3a7640000 else Nat.div (Nat.mul 60000 p) Δp) (Nat.div (Nat.mul 90000 v) Δv)))
def singleRF (b u a w t m ν : ℕ) : ℕ :=
 bAtom (auxRF b u a w t m ν) fun A =>
 bAtom (dueRF b u a w t m A 30000 ν) fun d =>
 bAtom (volumeRF b u A 30000 ν) fun vol =>
 Nat.div (Nat.mul (Nat.mul d d) d) (Nat.mul 216 (Nat.mul vol vol))
def cutRF (b u a w t m : ℕ) : ℕ :=
 minF (singleRF b u a w t m 15001) (minF (singleRF b u a w t m 15500)
  (minF (singleRF b u a w t m 16000) (minF (singleRF b u a w t m 16500) (singleRF b u a w t m 17000))))
theorem volumeRF_eq (b u A W R : ℕ) : volumeRF b u A W R = volumeR b u A W R := by
 unfold volumeRF volumeR volume; repeat rw [bAtom_eq]
 congr 1
 · congr 1
   · congr 1
     · change 18 * u * A * (W * W) = 18 * u * A * W ^ 2; ring
     · change 6 * b * (W * W * W) = 6 * b * W ^ 3; ring
   · change 11 * u * (W * W * W) = 11 * u * W ^ 3; ring
 · congr 1; change (2 * W - 3 * R) * (2 * W - 3 * R) = (2 * W - 3 * R) ^ 2; ring
theorem slopeRF_eq (b u A W R a w r : ℕ) : slopeRF b u A W R a w r = slopeR b u A W R a w r := by
 unfold slopeRF slopeR slope; repeat rw [bAtom_eq]
 congr 1
 · congr 1
   · change 6 * u * (W * W) * a = 6 * u * W ^ 2 * a; ring
   · congr 1; congr 1
     · congr 1; change 6 * b * (W * W) = 6 * b * W ^ 2; ring
     · change 11 * u * (W * W) = 11 * u * W ^ 2; ring
 · congr 1; congr 1; congr 1; change (2 * W - 3 * R) * (2 * W - 3 * R) = (2 * W - 3 * R) ^ 2; ring
theorem gainF_eq (d j A W : ℕ) : gainF d j A W = gain d j A W := by
 unfold gainF gain; congr 1; congr 1; change 2 * d * (W * W) = 2 * d * W ^ 2; ring
theorem dueRF_eq (b u a w t m A W ν : ℕ) : dueRF b u a w t m A W ν = dueR b u a w t m A W ν := by
 unfold dueRF dueR; rw [slopeRF_eq, gainF_eq]; rfl
theorem auxRF_eq (b u a w t m ν : ℕ) : auxRF b u a w t m ν = auxR b u a w t m ν := by
 have h (W v v2 p p2 : ℕ) :
   W + max 15000 ((bif Nat.beq (p2 - p) 0 then 0xde0b6b3a7640000 else 2 * W * p / (p2 - p)) - 3 * W * v / (v2 - v)) =
   W + max 15000 ((if p2 - p = 0 then 0xde0b6b3a7640000 else 2 * W * p / (p2 - p)) - 3 * W * v / (v2 - v)) := by
  generalize p2 - p = dp
  by_cases hdp : dp = 0
  · rw [Nat.beq_eq.mpr hdp, if_pos hdp]; rfl
  · have hb : Nat.beq dp 0 = false := by rw [Bool.eq_false_iff]; intro hx; exact hdp (Nat.beq_eq.mp hx)
    rw [hb, if_neg hdp]; rfl
 unfold auxRF auxR; dsimp only; repeat rw [bAtom_eq]
 rw [maxF_eq]
 rw [volumeRF_eq, volumeRF_eq, dueRF_eq, dueRF_eq]
 have h60 : (60000 : ℕ) = 2 * 30000 := by decide +kernel
 have h90 : (90000 : ℕ) = 3 * 30000 := by decide +kernel
 rw [h60, h90]
 exact h 30000 _ _ _ _
theorem singleRF_eq (b u a w t m ν : ℕ) : singleRF b u a w t m ν = singleR b u a w t m ν := by
 unfold singleRF singleR; dsimp only; repeat rw [bAtom_eq]
 rw [auxRF_eq, dueRF_eq, volumeRF_eq]
 generalize auxR b u a w t m ν = A
 generalize dueR b u a w t m A 30000 ν = d
 generalize volumeR b u A 30000 ν = vol
 change (d * d * d) / (216 * (vol * vol)) = d ^ 3 / (216 * vol ^ 2)
 congr 1
 · ring
 · ring
theorem cutRF_eq (b u a w t m : ℕ) : cutRF b u a w t m = cutR b u a w t m := by
 unfold cutRF cutR; simp only [minF_eq, singleRF_eq]
example:cutR 18 7 460928 203995 115256 1=0x2b74cc86387bb0:=by decide+kernel
example:cutR 18 7 460928 203995 115256 237991=0:=by decide+kernel
end Aster71.Banner.Brunn18
end
end
