import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Exact leading terms for four-variable degree and weight boxes modulo one relation. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Layers Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
def volume(b u A W:ℕ):=18*u*A*W^2+6*b*W^3-11*u*W^3
def slope(b u A W a w:ℕ):=
 6*u*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w
def size(φ:A₄ →ₐ[E] Φ)(a w:ℕ):=finrank E (tailView φ a w (w+1))
theorem strip_size(a w r:ℕ)(hr:w<r):(strip a w r).card=sizeBox a w:=by
 unfold strip sizeBox
 rw[filter_eq_self.mpr]
 intro x hx
 have hh:=(entry.mp hx).2.1
 rw[ord_eq] at hh
 rw[tail_eq]
 omega
theorem size_add(hp:principal φ H)(hn:H≠0)
  (hb:H.totalDegree≤a)(hu:idx H≤w):
  size φ a w+sizeBox (a-H.totalDegree) (w-idx H)=sizeBox a w:=by
 have hw:=width_bound H
 have he:=tail_rank_sum hp hn hb hu (w+1)
 rwa[strip_size _ _ _ (by omega),strip_size _ _ _ (by omega)] at he
private theorem fast3(n:ℕ):
  6*chooseFast 3 n=(n+1)*(n+2)*(n+3):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+3) 3
 have hh:=rise_fast 3 n
 unfold rise at hh
 rw[show chooseFast 3 n=(n+3).choose 3 from by exact_mod_cast hh,
  ←show Nat.factorial 3=6 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_zero,show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,Nat.sub_zero]
 ring
private theorem fast4(n:ℕ):
  24*chooseFast 4 n=(n+1)*(n+2)*(n+3)*(n+4):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+4) 4
 have hh:=rise_fast 4 n
 unfold rise at hh
 rw[show chooseFast 4 n=(n+4).choose 4 from by exact_mod_cast hh,
  ←show Nat.factorial 4=24 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_succ,Nat.descFactorial_zero,show n+4-3=n+1 by omega,
  show n+4-2=n+2 by omega,show n+4-1=n+3 by omega,Nat.sub_zero]
 ring
def main0(w:ℕ):=24*w^3+252*w^2+792*w
def main1(w:ℕ):=11*w^4+118*w^3+384*w^2
private theorem basis3(q r s t:ℕ):
  unsigned (shortTune 3 [(r,0),(s,0),(t,0)] (q+4)) =
  chooseFast 3 (q+4)*r+(chooseFast 3 (q+3)*s+chooseFast 3 (q+2)*t):=by
 rw[shortTune_eq]
 simp only[tune,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),quiet,unsigned,blend,amplify,add_zero,mul_zero,Nat.sub_zero]
private theorem basis4(q r s t u:ℕ):
  unsigned (shortTune 4 [(r,0),(s,0),(t,0),(u,0)] (q+4)) =
  chooseFast 4 (q+4)*r+(chooseFast 4 (q+3)*s+(chooseFast 4 (q+2)*t+chooseFast 4 (q+1)*u)):=by
 rw[shortTune_eq]
 simp only[tune,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,show q+2-1=q+1 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),ite_eq_right (show q+1≠0 by omega),
  quiet,unsigned,blend,amplify,add_zero,mul_zero,Nat.sub_zero]
private theorem row0(q:ℕ):
  864*momentN 0 (6*(q+4)+0)=main0 (6*(q+4)+0)+864 ∧
  864*momentN 1 (6*(q+4)+0)+27=main1 (6*(q+4)+0)+432*(6*(q+4)+0)+27:=by
 have hd:(6*(q+4)+0)/6=q+4:=by omega
 have hm:(6*(q+4)+0)%6=0:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 144*fast3 (q+4)+2736*fast3 (q+3)+2304*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 0*fast4 (q+4)+2340*fast4 (q+3)+8820*fast4 (q+2)+3096*fast4 (q+1)
private theorem row1(q:ℕ):
  864*momentN 0 (6*(q+4)+1)=main0 (6*(q+4)+1)+660 ∧
  864*momentN 1 (6*(q+4)+1)+27=main1 (6*(q+4)+1)+346*(6*(q+4)+1)+32:=by
 have hd:(6*(q+4)+1)/6=q+4:=by omega
 have hm:(6*(q+4)+1)%6=1:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 288*fast3 (q+4)+3312*fast3 (q+3)+1584*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 36*fast4 (q+4)+3492*fast4 (q+3)+8784*fast4 (q+2)+1944*fast4 (q+1)
private theorem row2(q:ℕ):
  864*momentN 0 (6*(q+4)+2)=main0 (6*(q+4)+2)+672 ∧
  864*momentN 1 (6*(q+4)+2)+27=main1 (6*(q+4)+2)+368*(6*(q+4)+2)+91:=by
 have hd:(6*(q+4)+2)/6=q+4:=by omega
 have hm:(6*(q+4)+2)%6=2:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 576*fast3 (q+4)+3600*fast3 (q+3)+1008*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 144*fast4 (q+4)+4824*fast4 (q+3)+8172*fast4 (q+2)+1116*fast4 (q+1)
private theorem row3(q:ℕ):
  864*momentN 0 (6*(q+4)+3)=main0 (6*(q+4)+3)+756 ∧
  864*momentN 1 (6*(q+4)+3)+27=main1 (6*(q+4)+3)+378*(6*(q+4)+3)+0:=by
 have hd:(6*(q+4)+3)/6=q+4:=by omega
 have hm:(6*(q+4)+3)%6=3:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 1008*fast3 (q+4)+3600*fast3 (q+3)+576*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 360*fast4 (q+4)+6228*fast4 (q+3)+7092*fast4 (q+2)+576*fast4 (q+1)
private theorem row4(q:ℕ):
  864*momentN 0 (6*(q+4)+4)=main0 (6*(q+4)+4)+768 ∧
  864*momentN 1 (6*(q+4)+4)+27=main1 (6*(q+4)+4)+400*(6*(q+4)+4)+59:=by
 have hd:(6*(q+4)+4)/6=q+4:=by omega
 have hm:(6*(q+4)+4)%6=4:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 1584*fast3 (q+4)+3312*fast3 (q+3)+288*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 756*fast4 (q+4)+7488*fast4 (q+3)+5760*fast4 (q+2)+252*fast4 (q+1)
private theorem row5(q:ℕ):
  864*momentN 0 (6*(q+4)+5)=main0 (6*(q+4)+5)+564 ∧
  864*momentN 1 (6*(q+4)+5)+27=main1 (6*(q+4)+5)+314*(6*(q+4)+5)+64:=by
 have hd:(6*(q+4)+5)/6=q+4:=by omega
 have hm:(6*(q+4)+5)%6=5:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 2304*fast3 (q+4)+2736*fast3 (q+3)+144*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 1368*fast4 (q+4)+8496*fast4 (q+3)+4284*fast4 (q+2)+108*fast4 (q+1)
private theorem moment_bounds(hw:24≤w):
  main0 w≤864*momentN 0 w∧864*momentN 0 w≤ main0 w+864 ∧
  main1 w≤864*momentN 1 w+27∧864*momentN 1 w≤main1 w+432*w+100:=by
 obtain⟨q,r,hr,rfl⟩:∃q r:ℕ,r<6∧w=6*(q+4)+r:=
  ⟨w/6-4,w%6,by omega,by omega⟩
 interval_cases r
 · have h:=row0 q
   omega
 · have h:=row1 q
   omega
 · have h:=row2 q
   omega
 · have h:=row3 q
   omega
 · have h:=row4 q
   omega
 · have h:=row5 q
   omega
def whole(a w:ℤ):ℤ:=
 (a+1)*(24*w^3+252*w^2+792*w)-(11*w^4+118*w^3+384*w^2)
theorem box_approx(ha:w≤a)(hw:24≤w):
  |864*(sizeBox a w:ℤ)-whole a w| ≤ 1000*((a:ℤ)+1):=by
 have he:sizeBox a w+momentN 1 w=(a+1)*momentN 0 w:=by
  rw[size_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(prefix_le hx).trans ha
  rw[pow_one,pow_zero,mul_one]
  omega
 obtain⟨h₀,h₁,h₂,h₃⟩:=moment_bounds hw
 have h4:=Nat.mul_le_mul_left (a+1) h₀
 have h5:=Nat.mul_le_mul_left (a+1) h₁
 rw[Nat.mul_left_comm (a+1) 864,←he,Nat.mul_add] at h4 h5
 rw[Nat.mul_add (a+1) (main0 w)] at h5
 have h6:whole a w=((a:ℤ)+1)*main0 w-main1 w:=by simp[whole,main0,main1]
 rw[h6,abs_le]
 rw[←Nat.cast_one (R:=ℤ), ←Nat.cast_add, ←Nat.cast_mul]
 omega
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Layers Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
private def lin(A W a w:ℤ):ℤ:=
 6*A*(24*w^3+252*w^2+792*w)+6*W*((a+1)*(72*w^2+504*w+792)-44*w^3-354*w^2-768*w)
private def quad(A W a w:ℤ):ℤ:=
 36*A*W*(72*w^2+504*w+792)+36*W^2*((a+1)*(72*w+252)-66*w^2-354*w-384)
private def cub(A W a w:ℤ):ℤ:=
 216*A*W^2*(72*w+252)+216*W^3*(24*(a+1)-44*w-118)
private def baseQuad(b u A W:ℤ):ℤ:=quad A W 0 0-quad A W (-b) (-u)
private theorem expand(A W a w n:ℤ):
  whole (6*A*n+a) (6*W*n+w) =
   1296*W^3*(24*A-11*W)*n^4+cub A W a w*n^3+quad A W a w*n^2 +
    lin A W a w*n+whole a w:=by
 unfold whole cub quad lin
 ring
theorem volume_z(b u:ℕ)(hA:W≤A):
  (volume b u A W:ℤ)=18*(u:ℤ)*A*W^2+6*b*W^3-11*u*W^3:=by
 have hc:11*u*W^3≤18*u*A*W^2+6*b*W^3:=by
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw[show 11*u*W^3=11*u*W*W^2 by ring]
  gcongr
  all_goals omega
 unfold volume
 rw[Nat.cast_sub hc]
 push_cast
 rfl
theorem slope_z(b u a w:ℕ)(hA:W≤A):
  (slope b u A W a w:ℤ) =
   6*(u:ℤ)*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w:=by
 have hc:11*u*W^2≤12*u*A*W+6*b*W^2:=by
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw[show 11*u*W^2=11*u*W*W by ring]
  gcongr
  all_goals omega
 unfold slope
 push_cast [Nat.cast_sub hc]
 rfl
private theorem expand_difference(a b u w n:ℕ)(hA:W≤A):
  whole (6*(A:ℤ)*n+a) (6*W*n+w)-whole (6*A*n+a-b) (6*W*n+w-u) =
   864*volume b u A W*n^3 +
   (baseQuad b u A W+432*slope b u A W a w)*n^2 +
   (lin A W a w-lin A W (a-b) (w-u))*n+(whole a w-whole (a-b) (w-u)):=by
 rw[add_sub_assoc (6*(A:ℤ)*n) a b,add_sub_assoc (6*(W:ℤ)*n) w u,
  expand,expand,volume_z _ _ hA,slope_z _ _ _ _ hA]
 have h1:cub A W a w-cub A W (a-b) (w-u) =
   864*(18*(u:ℤ)*A*W^2+6*b*W^3-11*u*W^3):=by
  unfold cub
  ring
 have h2:quad A W a w-quad A W (a-b) (w-u) =
   baseQuad b u A W+432*(6*(u:ℤ)*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w):=by
  unfold baseQuad quad
  ring
 rw[←h1,←h2]
 ring
private theorem discrepancy(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (ha:w+H.totalDegree≤a)(hw:24+idx H≤w):
  |864*(size φ a w:ℤ)-(whole a w-whole ((a:ℤ)-H.totalDegree) ((w:ℤ)-idx H))| ≤
   2000*((a:ℤ)+1):=by
 have h0:=abs_le.mp (box_approx (a:=a) (w:=w) (by omega) (by omega))
 have h1:=abs_le.mp (box_approx (a:=a-H.totalDegree) (w:=w-idx H) (by omega) (by omega))
 rw[Nat.cast_sub (show H.totalDegree≤a by omega),Nat.cast_sub (show idx H≤w by omega)] at h1
 have h2:=size_add hp hn (show H.totalDegree≤a by omega) (show idx H≤w by omega)
 rw[abs_le]
 omega
private theorem main_bound(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A)(hN:24+idx H+w+H.totalDegree≤n):
  |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (baseQuad H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2
   - (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))*n
   - (whole a w-whole (a-H.totalDegree) (w-idx H))| ≤
    2000*(6*(A:ℤ)*n+a+1):=by
 have hw:n≤W*n:=Nat.le_mul_of_pos_left _ hW
 have ha:W*n+n≤A*n:=by
  rw[←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hA
 have h:=discrepancy hp hn (6*A*n+a) (6*W*n+w)
  (by simp only[mul_assoc];omega) (by simp only[mul_assoc];omega)
 push_cast at h
 rw[expand_difference _ _ _ _ _ hA.le] at h
 rwa[sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_add_eq_sub_sub] at h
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
private theorem uniform_error(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ, |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (baseQuad H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2| ≤
    (C:ℤ)*(n+1):=by
 apply linear_error _ (24+idx H+w+H.totalDegree) (12000*A) (2000*((a:ℤ)+1))
  (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))
  (whole a w-whole (a-H.totalDegree) (w-idx H))
 intro n hN
 exact(main_bound hp hn a w hW hA hN).trans_eq (by ring)
private theorem compare_error(v s t r c d n:ℕ)(q:ℤ)
  (hs: |864*(s:ℤ)-864*v*n^3-q*n^2| ≤ (c:ℤ)*(n+1))
  (ht: |864*(t:ℤ)-864*v*n^3-(q+432*r)*n^2| ≤ (d:ℤ)*(n+1)):
  v*n^3≤ s+(c+d+q.natAbs)*(n+1)^2 ∧
  2*t≤2*s+r*n^2+(c+d+q.natAbs)*(n+1):=by
 let m:=c+d+q.natAbs
 have h₁:=(abs_le.mp hs).1
 have h₂:=(abs_le.mp ht).2
 constructor
 · have h₃: -q*(n:ℤ)^2≤q.natAbs*(n:ℤ)^2:=by
    apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
   have h₄:(c:ℤ)*(n+1)+q.natAbs*(n:ℤ)^2≤864*(m:ℤ)*(n+1)^2:=by
    calc
     _≤(c:ℤ)*((n:ℤ)+1)^2+q.natAbs*((n:ℤ)+1)^2:=by
      have hn:(n:ℤ)+1≤((n:ℤ)+1)^2:=by nlinarith
      gcongr
      all_goals omega
     _=((c:ℤ)+q.natAbs)*((n:ℤ)+1)^2:=by ring
     _≤_:=mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have he:(v:ℤ)*n^3≤ s+(m:ℤ)*(n+1)^2:=by
    linarith only[h₁,h₃,h₄]
   exact_mod_cast he
 · have h₃:((c:ℤ)+d)*(n+1)≤432*(m:ℤ)*(n+1):=by
    apply mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have he:2*(t:ℤ)≤2*s+(r:ℤ)*n^2+(m:ℤ)*(n+1):=by
    linarith only[h₁,h₂,h₃]
   exact_mod_cast he
/-- The cubic term of the rank and the quadratic term of its translated difference. -/
theorem growth(hp:principal φ H)(hn:H≠0)(A W a w:ℕ)(hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ,
   volume H.totalDegree (idx H) A W*n^3≤ size φ (6*A*n) (6*W*n)+C*(n+1)^2 ∧
   2*size φ (6*A*n+a) (6*W*n+w)≤2*size φ (6*A*n) (6*W*n) +
    slope H.totalDegree (idx H) A W a w*n^2+C*(n+1):=by
 obtain⟨c,hc⟩:=uniform_error hp hn 0 0 hW hA
 obtain⟨d,hd⟩:=uniform_error hp hn a w hW hA
 have hz:slope H.totalDegree (idx H) A W 0 0=0:=by simp[slope]
 simp only[Nat.add_zero,hz,Nat.cast_zero,mul_zero,add_zero] at hc
 exact⟨c+d+(baseQuad H.totalDegree (idx H) A W).natAbs,
  fun n=>compare_error _ _ _ _ c d n _ (hc n) (hd n)⟩
end Aster71.Banner.Brunn18
end
end
