import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.JetFacet
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section DoubleGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

open DoubleCut

variable {Z₀ J M : ℕ}

theorem pair_total (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈roofC φ l a b Z₀ J M n) (i : ℕ) :
    Ribbon φ (fun _ => 1) (f.coeff i) (copies h f) a := by
  apply ribbon_factor hφ hh hf _ i
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (strip_memC.mp (tail_memC.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩


theorem pair_cap (hp : h∈roofC φ r a b Z₀ J M (n+1)) :
    cloud E h≤sheet φ (DoubleCut.rate M) (DoubleCut.rate M) n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap (DoubleCut.rate M) n P := fun x hx =>
    Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hP x hx)).2.2.2.2
  exact ⟨P,hv,hv,he⟩

theorem pair_guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : 6*n < 6*l*(k+1))
    (hh : h≠0) (hr : h∈roofC φ r a b Z₀ J M (n+1))
    (hM : M=2 ∨ M=3) (hW : spanIndex M H=2*M) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (pair_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have h₂ : DoubleCut.rate M 2=2 := by rcases hM with rfl|rfl <;> decide
  have h₃ : DoubleCut.rate M 3=M := by rcases hM with rfl|rfl <;> decide
  have hc : Cut φ 2 (DoubleCut.rate M) (2*M) :=
    make_cut (by decide) (by omega) (by omega) (Koala73.Loom.cap_equiv.mp hW.le)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (pair_cap hr) i) (trans_block hx hi)
  rw [h₂,h₃,mul_comm _ (2*M)] at hw
  have he := Nat.le_of_mul_le_mul_left hw (by omega)
  have := (Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*copies h f ≤ 6*n by
    rw [mul_assoc];omega)
  exact hu.not_ge this
end Aster71.Plane
end
end
end DoubleGuard

section BevelRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {L δ i' h' k' : ℕ}

structure WindowFit (a w z q₀ : ℕ) : Prop where
  cap : Clipped.Fits a w z
  large : 2*z+2≤q₀
  small : 2*q₀≤w
  short : w≤2*q₀+z

def fitD (a w z q₀ : ℕ) :=
  fitsTest a w z && decide (2*z+2≤q₀ ∧ 2*q₀≤w ∧ w≤2*q₀+z)

theorem fitD_sound (h : fitD a w z q₀=true) : WindowFit a w z q₀ := by
  simp only [fitD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fits_sound h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def countD (a w z q₀ r₀ b u t : ℕ) :=
  DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def rowSeries (f : ℕ → ℕ) (w u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => f (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := max r (stop w u q j)
    Contact.loop (fun n =>
      let t := r+n
      f t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      rowSeries f w u q s j y xs

theorem rowSeries_eq (f : ℕ → ℕ) (hq : 0<q) (hr : r≤w+1) (i x : ℕ) (xs : List Node) :
    rowSeries f w u q r i x xs =
      ∑ t ∈ Ico r (w+1),f t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    have hi : r≤max r (stop w u q j) := le_max_left _ _
    have he : stop w u q j≤w+1 := min_le_left ..
    have hs : max r (stop w u q j)≤w+1 := max_le hr he
    rw [rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn; omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hb,ht⟩ := mem_Ico.mp ht
      have hj := (le_max_right r (stop w u q j)).trans hb
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

end Aster71.Swell
end
end BevelRows
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelQuartic
/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Cubic(n:ℕ)(f:ℕ→ℤ):Prop:=
 ∃A B C D:ℤ, ∀k<n,f k=A+B*(k:ℤ)+C*(k:ℤ)^2+D*(k:ℤ)^3
theorem Cubic.zero{f:ℕ→ℤ}(h:∀k<n,f k=0):Cubic n f:=by
 exact⟨0,0,0,0,fun k hk=>by rw[h k hk];ring⟩
theorem Cubic.sub{f g:ℕ→ℤ}(hf:Cubic n f)(hg:Cubic n g):
  Cubic n (fun k=>f k-g k):=by
 obtain⟨a,b,c,d,hf⟩:=hf
 obtain⟨e,h,i,j,hg⟩:=hg
 exact⟨a-e,b-h,c-i,d-j,fun k hk=>by dsimp only;rw[hf k hk,hg k hk];ring⟩
def newtonSum(n a b c d e:ℤ):=
 120*n*a+60*n*(n-1)*(b-a)+20*n*(n-1)*(n-2)*(c-2*b+a) +
  5*n*(n-1)*(n-2)*(n-3)*(d-3*c+3*b-a) +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(e-4*d+6*c-4*b+a)
theorem newton_eval(a b c d e:ℤ)(n:ℕ):
  let f:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
  120*(∑k∈range n,f k)=newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4):=by
 dsimp only
 induction n with
 | zero=>simp[newtonSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold newtonSum
  push_cast
  ring
def quadrature(f:ℕ→ℤ)(n:ℕ):=
 newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4)
theorem quadrature_eq{f:ℕ→ℤ}(hf:Cubic n f)(x y:ℤ):
  120*(∑k∈range n,f k*(x+y*(k:ℤ))) =
   quadrature (fun k=>f k*(x+y*(k:ℤ))) n:=by
 by_cases h:n≤4
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,quadrature,newtonSum]<;>push_cast<;>ring
 obtain⟨a,b,c,d,hf⟩:=hf
 let g:=fun k:ℕ=>a*x+(a*y+b*x)*(k:ℤ)+(b*y+c*x)*(k:ℤ)^2+(c*y+d*x)*(k:ℤ)^3+(d*y)*(k:ℤ)^4
 have he (k:ℕ) (hk:k<n):f k*(x+y*(k:ℤ))=g k:=by
  rw[hf k hk]
  unfold g
  ring
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold quadrature
 dsimp only
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
 exact newton_eval _ _ _ _ _ n
def many(n h r:ℕ):=(n+h-1-r)/h
theorem within(hh:0<h)(hr:r<h):
  k<many n h r↔r+h*k<n:=by
 unfold many
 rw[←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
 omega
theorem residue_sum(f:ℕ→ℤ)(hh:0<h)(n:ℕ):
  (∑k∈range n,f k) =
   ∑r∈range h,∑k∈range (many n h r),f (r+h*k):=by
 rw[sum_sigma']
 symm
 refine sum_bij (fun z _=>z.1+h*z.2) ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨r,k⟩ hk
   rw[mem_sigma,mem_range,mem_range] at hk
   exact mem_range.mpr ((within hh hk.1).mp hk.2)
 · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
   simp only[mem_sigma,mem_range] at hk hj
   change r+h*k=s+h*j at he
   have hs:=congrArg (·%h) he
   rw[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
    Nat.mod_eq_of_lt hj.1] at hs
   subst s
   exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
 · intro k hk
   have hr:k%h<h:=Nat.mod_lt _ hh
   have he:=Nat.mod_add_div k h
   refine⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((within hh hr).mpr ?_)⟩,he⟩
   rw[he]
   exact mem_range.mp hk
end Aster71.Swell
end
end BevelQuartic
section BevelGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Series(f:ℕ→ℤ)(h i j:ℕ):=
 ∀r<h,Cubic (many (j-i) h r) (fun k=>f (i+r+h*k))
theorem Series.sub{f g:ℕ→ℤ}(hf:Series f h i j)(hg:Series g h i j):
  Series (fun k=>f k-g k) h i j:=fun r hr=>(hf r hr).sub (hg r hr)
def iSum(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | k+1=>iSum f k+f k
theorem iSum_eq(f:ℕ→ℤ)(n:ℕ):iSum f n= ∑k∈range n,f k:=by
 induction n with
 | zero=>simp[iSum]
 | succ n ih=>rw[iSum,ih,sum_range_succ]
def gridSum(f:ℕ→ℤ)(h i j:ℕ)(A B:ℤ):=
 iSum (fun r=>
  quadrature (fun k=>let t:=i+r+h*k;f t*(A+B*t)) (many (j-i) h r)) h
theorem grid_eq{f:ℕ→ℤ}(hh:0<h)(hf:Series f h i j)(A B:ℤ):
  120*(∑t∈Ico i j,f t*(A+B*t))=gridSum f h i j A B:=by
 rw[sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 have he (k:ℕ):A+B*(↑(i+(r+h*k)):ℤ)=A+B*(↑(i+r):ℤ)+B*h*k:=by push_cast;ring
 have hv:=quadrature_eq (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
 dsimp only at hv ⊢
 simp_rw [←add_assoc i r]
 simp_rw [←add_assoc i r] at he
 simp_rw [he]
 exact hv
def LinearOn(n:ℕ)(f:ℕ→ℕ):Prop:=
 ∃a b:ℤ, ∀k<n,(f k:ℤ)=a+b*k
theorem LinearOn.integrate{f g t:ℕ→ℕ}(hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>DoubleCut.integrated (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*c*a+9*c+7+3*e*a-e^2-3*e*c-3*a^2
 let B:=6*(c*b+d*a)+9*d+3*(e*b+x*a)-2*e*x-3*(e*d+x*c)-6*a*b
 let C:=6*d*b+3*x*b-x^2-3*x*d-3*b^2
 refine⟨e*A,x*A+e*B,x*B+e*C,x*C,fun k hk=> ?_⟩
 dsimp only[DoubleCut.integrated,A,B,C]
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem LinearOn.triple{f g t:ℕ→ℕ}(hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>3*(f k:ℤ)*g k*t k):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 refine⟨3*a*c*e,3*(b*c*e+a*d*e+a*c*x),3*(b*d*e+a*d*x+b*c*x),3*b*d*x,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem Cubic.congr{f g:ℕ→ℤ}(hf:Cubic n f)(h:∀k<n,g k=f k):Cubic n g:=by
 obtain⟨a,b,c,d,hf⟩:=hf
 exact⟨a,b,c,d,fun k hk=>(h k hk).trans (hf k hk)⟩
end Aster71.Swell
end
end BevelGrid
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Polynomial
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
variable{f g:ℕ→ℤ}
/-- A polynomial description is required only on the indicated finite progression. -/
def SeriesFit(n d:ℕ)(f:ℕ→ℤ):Prop:=
 ∃P:Polynomial ℤ,P.natDegree≤d∧ ∀k<n,f k=P.eval (k:ℤ)
theorem fixed(x:ℤ):SeriesFit n 0 (fun _=>x):=
 ⟨C x,by simp,fun k _=>by simp⟩
theorem LinearOn.fits{v:ℕ→ℕ}(hv:LinearOn n v):
  SeriesFit n 1 (fun i=>(v i:ℤ)):=by
 obtain⟨a,b,hv⟩:=hv
 refine⟨C a+C b*Polynomial.X,(natDegree_add_le _ _).trans (max_le (by simp)
  (natDegree_mul_le.trans (by simp))),fun i hi=> ?_⟩
 dsimp only;simp only[hv i hi,eval_add,eval_mul,eval_C,eval_X]
theorem SeriesFit.add(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (max a b) (fun i=>f i+g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_add]⟩
theorem SeriesFit.sub(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (max a b) (fun i=>f i-g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p-q,(natDegree_sub_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_sub]⟩
theorem SeriesFit.mul(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (a+b) (fun i=>f i*g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_mul]⟩
theorem SeriesFit.sq(h:SeriesFit n a f):SeriesFit n (a+a) (fun i=>f i^2):=by
 simpa only[pow_two] using h.mul h
theorem SeriesFit.congr(h:SeriesFit n a f)(he:∀k<n,g k=f k):SeriesFit n a g:=by
 obtain⟨p,hp,ep⟩:=h
 exact⟨p,hp,fun k hk=>(he k hk).trans (ep k hk)⟩
theorem SeriesFit.cubic(h:SeriesFit n 3 f):Cubic n f:=by
 obtain⟨p,hp,ep⟩:=h
 refine⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,fun k hk=> ?_⟩
 rw[ep k hk,eval_eq_sum_range' (show p.natDegree<4 from Nat.lt_succ_of_le hp)]
 simp[sum_range_succ]
def newton6(n a b c d e f:ℤ):=
 6*newtonSum n a b c d e +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)*(f-5*e+10*d-10*c+5*b-a)
def sample6(f:ℕ→ℤ)(n:ℕ):=
 newton6 n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
theorem sum6(a b c d e x:ℤ)(n:ℕ):
  let g:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4+x*(k:ℤ)^5
  720*(∑k∈range n,g k)=sample6 g n:=by
 dsimp only
 induction n with
 | zero=>simp[sample6,newton6,newtonSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold sample6 newton6 newtonSum
  push_cast
  ring
theorem sample6_eq(hf:SeriesFit n 5 f):
  720*(∑k∈range n,f k)=sample6 f n:=by
 by_cases h:n≤5
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,sample6,newton6,newtonSum]<;>push_cast<;>ring
 obtain⟨p,hp,ep⟩:=hf
 let g:=fun k:ℕ=>p.coeff 0+p.coeff 1*(k:ℤ)+p.coeff 2*(k:ℤ)^2+
  p.coeff 3*(k:ℤ)^3+p.coeff 4*(k:ℤ)^4+p.coeff 5*(k:ℤ)^5
 have he (k:ℕ) (hk:k<n):f k=g k:=by
  rw[ep k hk,eval_eq_sum_range' (show p.natDegree<6 from Nat.lt_succ_of_le hp)]
  simp[sum_range_succ,g]
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold sample6
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega),he 5 (by omega)]
 exact sum6 _ _ _ _ _ _ n
def fifthPanel(f:ℕ→ℤ)(i j:ℕ):=
 iSum (fun r=>sample6 (fun k=>f (i+r+2*k)) (many (j-i) 2 r)) 2
theorem fifthPanel_eq(h:∀r<2,SeriesFit (many (j-i) 2 r) 5 (fun k=>f (i+r+2*k))):
  fifthPanel f i j=720*(∑t∈Ico i j,f t):=by
 rw[sum_Ico_eq_sum_range,residue_sum _ (by decide:0<2),mul_sum,fifthPanel,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 simp_rw [←add_assoc i r]
 exact(sample6_eq (h r (mem_range.mp hr))).symm
end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelRate
/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
structure RowPlan where
 eval:ℕ→ℤ
 stride:ℕ
 valid:ℕ→ℕ→Bool
 breaks:List ℕ
namespace RowPlan
variable{P:RowPlan}{g R:ℕ→ℕ}{A B:ℤ}{ks:List ℕ}
structure Sound(P:RowPlan) (g:ℕ→ℕ):Prop where
 pos:0<P.stride
 clear:∀t,P.eval t=6*(g t:ℤ)
 series:∀i j,P.valid i j=true→ Series P.eval P.stride i j
def leaf(P:RowPlan)(i j:ℕ)(A B:ℤ)(d:ℕ):=
 (gridSum P.eval P.stride i j A B).toNat/(720*d)
theorem leaf_sound(h:P.Sound g)(hc:P.valid i j=true)(hd:0<d)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤P.leaf i j A B d:=by
 apply(Nat.le_div_iff_mul_le (by omega:0<720*d)).mpr
 apply Int.ofNat_le.mp
 rw[Int.toNat_of_nonneg]<;>rw[←grid_eq h.pos (h.series i j hc)]
 · rw[Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
   refine sum_le_sum fun t ht'=> ?_
   rw[h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
   have hx:=mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
   linear_combination 720*hx
 · refine mul_nonneg (by decide) (sum_nonneg fun t ht'=> ?_)
   rw[h.clear]
   exact mul_nonneg (by positivity) ((by positivity:(0:ℤ)≤R t*(d:ℤ)).trans (ht t ht'))
def add:Option ℕ→Option ℕ→Option ℕ
 | some x,some y=>some (x+y)
 | _,_=>none
theorem add_some{p q:Option ℕ}(h:add p q=some c):
  ∃a b,p=some a∧q=some b∧c=a+b:=by
 cases p<;>cases q<;>simp[add] at *
 exact h.symm
def splitSum(P:RowPlan)(j:ℕ)(A B:ℤ)(d:ℕ):ℕ→ List ℕ→Option ℕ
 | i,[]=>if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
 | i,k::ks=>
  if i=j then some 0 else
  if P.valid i j then some (P.leaf i j A B d) else
  if i<k∧k<j then
   if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
  else P.splitSum j A B d i ks
theorem split_sound(h:P.Sound g)(hd:0<d)(hh:P.splitSum j A B d i ks=some c)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤c:=by
 induction ks generalizing i c with
 | nil=>
  rw[splitSum] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact leaf_sound h ‹_› hd ht
  contradiction
 | cons k ks ih=>
  rw[splitSum] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact leaf_sound h ‹_› hd ht
  split at hh
  · rename_i hv
    split at hh
    · rename_i hk
      obtain⟨b,hb,rfl⟩:=Option.map_eq_some_iff.mp hh
      rw[←sum_Ico_consecutive _ hv.1.le hv.2.le]
      refine add_le_add (leaf_sound h hk hd ?_) (ih hb ?_) <;>
       intro t h₁<;>apply ht<;>rw[mem_Ico] at *<;>omega
    contradiction
  exact ih hh ht
end RowPlan
end Aster71.Swell
end
end BevelRate
section BevelMarch
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
namespace RowPlan
variable{P:RowPlan}{g R:ℕ→ℕ}{xs:List Node}
def constantSum(P:RowPlan)(s t x:ℕ):=P.splitSum t x 0 1 s P.breaks
theorem constant_sound(h:P.Sound g)(hh:P.constantSum s t x=some c):
  (∑k∈Ico s t,g k*x)≤c:=by
 refine split_sound h (by decide:0<1) hh (R:=fun _=>x) ?_
 intro k hk
 simp
def chordSum(P:RowPlan)(s t i x j y:ℕ):=
 let a:=min t (max s i)
 let d:=j-i
 let b:=y-x
 add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*d-(i:ℤ)*b) b d a P.breaks)
theorem chord_sound(h:P.Sound g)(hs:s≤t)(hi:i<j)
  (hh:P.chordSum s t i x j y=some c):
  (∑k∈Ico s t,g k*(x+(k-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s i)
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (split_sound h (by omega:0<j-i) hn ?_)
 · refine le_trans (le_of_eq ?_) (constant_sound h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   try dsimp only[a] at hk
   simp[show k-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤k:=by dsimp only[a] at hk;omega
 have hb:(↑((k-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(k-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((k-i)*(y-x)) (j-i)
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add]
 linear_combination hb
def full(P:RowPlan)(w s i x:ℕ):List Node→Option ℕ
 | []=>P.constantSum s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (min (w+1) (j+1))
  if i<j then add (P.chordSum s r i x j y) (P.full w r j y xs) else none
theorem full_sound(h:P.Sound g)(hs:s≤w+1)(hh:P.full w s i x xs=some c):
  (∑k∈Ico s (w+1),g k*march k i x xs)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[march]
  exact constant_sound h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[full] at hh
  split at hh
  · rename_i hi
    let r:=max s (min (w+1) (j+1))
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (chord_sound h ha hi hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      try dsimp only[r] at hk
      rw[march,ite_eq_left (by omega:k≤j)]
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    try dsimp only[r] at hk
    rw[march,ite_eq_right (by omega:¬k≤j)]
  contradiction
end RowPlan
end Aster71.Swell
end
end BevelMarch
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelGridTwo
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def clearRow (a w z p v q t : ℕ) : ℤ := 6*(DoubleCut.volume a w z p v q t : ℤ)

def twoInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+2*p < i ∨ (q ≤ i ∧ j≤q+2*p+1 ∧
    (j≤q+2*z+1 ∨ (q+2*z ≤ i ∧ j+z≤q+w+1) ∨ q+w ≤ i+z)))

theorem two_formula (ha : w≤a) (hq : q≤t) (hw : t≤q+w) (hp : t≤q+2*p)
    (he : (t-q)%2=0) :
    clearRow a w z p 2 q t = integrated (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (choices w z (t-q)) := by
  have h : t-q≤w := by omega
  rw [clearRow,DoubleCut.volume,ite_eq_left hq,ite_eq_left rfl,←two_closed ha,
    two_sum h he (by omega),families ha h he (by unfold choices;omega)]

theorem two_series (ha : WindowFit a w z p) (hc : twoInterval w z p q i j=true) :
    Series (clearRow a w z p 2 q) 2 i j := by
  have hw := ha.cap.tall
  have hz := ha.cap.deep
  have hp := ha.small
  intro r hr
  let n := many (j-i) 2 r
  have reach (k : ℕ) (hk : k<n) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rw [twoInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+2*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
      show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]
  by_cases he : (i+r-q)%2=0
  · let f := fun k => i+r+2*k-q
    have A : LinearOn n (fun k => w-f k) := by
      refine ⟨(w:ℤ)-↑(i+r-q),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have B : LinearOn n (fun k => a-f k/2) := by
      refine ⟨(a:ℤ)-↑((i+r-q)/2),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    have C : LinearOn n (fun k => choices w z (f k)) := by
      rcases hs with h|⟨h,g⟩|h
      · refine ⟨↑((i+r-q)/2+1),1,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨↑(z+1),0,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
      · refine ⟨(w:ℤ)-↑(i+r-q)+1,-2,fun k hk => ?_⟩
        have := reach k hk
        dsimp only [f,choices]
        omega
    refine (A.integrate B C).congr fun k hk => ?_
    have := reach k hk
    exact two_formula hw (by omega) (by omega) (by omega) (by omega)
  refine Cubic.zero fun k hk => ?_
  simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+2*k),ite_true,vol2,
    show ¬ (i+r+2*k-q≤w ∧ (i+r+2*k-q)%2=0 ∧ i+r+2*k-q≤2*p) by omega,ite_false,Nat.cast_zero,mul_zero]

end Aster71.Swell
end
end BevelGridTwo

section BevelGridThree
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

theorem triple_vol (ha : w≤a) (z p t : ℕ) :
    2*vol3 a w z p t = (w+1-t)*DoubleCut.length z p t*(2*a+1+DoubleCut.start p t+DoubleCut.length z p t-w) := by
  rw [←three_closed ha,three_sum]
  have hs : ∀ i<length z p t,
      2*(∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*(2*a+1+DoubleCut.start p t-w+1+2*i) := by
    intro i hi
    refine DoubleCut.descending fun j hj => ?_
    have h := three_data hi
    have he : last3 p t i=DoubleCut.start p t+2*i := rfl
    omega
  have he :
      2*(∑ i ∈ range (length z p t),∑ j ∈ range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
        (w+1-t)*length z p t*(2*a+1+DoubleCut.start p t+length z p t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => hs i (mem_range.mp hi)),←mul_sum,DoubleCut.ascending,
      mul_assoc,show 2*a+1+DoubleCut.start p t-w+length z p t=2*a+1+DoubleCut.start p t+length z p t-w by omega]
  exact he

def threeInterval (w z p q i j : ℕ) :=
  decide (j≤q ∨ q+w < i ∨ (q ≤ i ∧ j≤q+w+1 ∧
    (j≤q+3*z+1 ∨ (q+3*z ≤ i ∧ j≤q+2*p+1) ∨ q+2*p ≤ i)))

theorem three_series (ha : WindowFit a w z p) (hc : threeInterval w z p q i j=true) :
    Series (clearRow a w z p 3 q) 6 i j := by
  have hw := ha.cap.tall
  have hz := ha.large
  have hp := ha.short
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [threeInterval,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp only [clearRow,DoubleCut.volume,ite_eq_right (by omega : ¬q ≤ i+r+6*k),Nat.cast_zero,mul_zero]
  · refine Cubic.zero fun k hk => ?_
    simp only [clearRow,DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),show ¬(3:ℕ)=2 by decide,
      ite_false,vol3,show w+1-(i+r+6*k-q)=0 by omega,zero_mul,Nat.zero_div,Nat.cast_zero,mul_zero]
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length z p (f k)) := by
    rcases hs with h|⟨h,g⟩|h
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
    · refine ⟨↑(DoubleCut.length z p (i+r-q)),-3,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.length,DoubleCut.start]
      omega
  have S : LinearOn n (fun k => DoubleCut.start p (f k)) := by
    by_cases h : j≤q+2*p+1
    · refine ⟨↑((i+r-q)%2),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f,DoubleCut.start]
      omega
    refine ⟨↑(i+r-q-2*p),6,fun k hk => ?_⟩
    dsimp only [f,DoubleCut.start]
    omega
  have F : LinearOn n (fun k => 2*a+1+DoubleCut.start p (f k)+DoubleCut.length z p (f k)-w) := by
    obtain ⟨s,t,hs⟩ := S
    obtain ⟨l,m,hl⟩ := L
    refine ⟨2*a+1+s+l-w,t+m,fun k hk => ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
    push_cast
    ring
  refine (A.triple L F).congr fun k hk => ?_
  dsimp only [clearRow,f]
  rw [DoubleCut.volume,ite_eq_left (by omega : q ≤ i+r+6*k),ite_eq_right (by decide : ¬(3:ℕ)=2)]
  have he := congrArg (fun m : ℕ => (m:ℤ)) (triple_vol hw z p (i+r+6*k-q))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linear_combination 3*he

end Aster71.Swell
end
end BevelGridThree
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable{a b u w t:ℕ}
/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain(a w t:ℕ):=
 let z:=w+t/2-2*t
 let n:=min (t/2+1) (w+t/2+1-2*t)
 let h:=2*(a-(t-t/2))+2
 n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem plain_eq(ha:w≤a)(t:ℕ):plain a w t=vol a w t:=by
 let z:=rem w t
 let n:=length w t
 let h:=2*(a-cut t)+2
 have hz:z≤h:=by unfold h z rem cut;omega
 let L:=6*(z+1)*(h-z)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ)= ↑(h-z):=by unfold h at *;omega
 have he:integrated z (↑(h-z:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 omega
def simple(a w b u q t:ℕ):=
 plain a w t-(if q≤t then plain (a-b) (w-u) (t-q) else 0)
theorem simple_eq(ha:w≤a)(ht:w-u≤a-b)(q:ℕ):
  simple a w b u q=count a w b u q:=by
 funext t
 simp only[simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows
namespace Aster71.Swell
variable{a b c d e i j l q r u w x z:ℕ}{xs:List Node}
open Finset
theorem cropRow(i x:ℕ)(xs:List Node)(a w b u:ℕ):
  rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
  rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs:=by
 rw[rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+t/2+1-2*t=0:=by omega
 have hz:LinearRows.plain a w t=0:=by
  simp only[LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[LinearRows.simple,hz,Nat.zero_sub,zero_mul]
end Aster71.Swell
end
end MixedTotal
section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
def planD(b a w z p r:ℕ)(cuts:List ℕ):RowPlan where
 eval:=fun t=>clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
 stride:=if r=2 then 2 else 6
 valid:=fun i j=>if r=2 then
  twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
  else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
 breaks:=cuts
def OrderedD(b a w z p r:ℕ):= ∀t:ℕ,
  (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card≤(rowC a w z p r 0 t).card
theorem planD_sound(ha:WindowFit a w z p)(hr:r=2∨r=3)
  (ht:WindowFit (a-b) (w-6) (z-2) (p-r))(ho:OrderedD b a w z p r):
  (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)):=by
 constructor
 · simp only[planD]
   split<;>decide
 · intro t
   simp only[planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
   simp only[
    DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
 · intro i j hh
   rcases hr with rfl|rfl
   · simp only[planD,ite_true,Bool.and_eq_true] at hh ⊢
     exact(two_series ha hh.1).sub (two_series ht hh.2)
   simp only[planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
   exact(three_series ha hh.1).sub (three_series ht hh.2)
theorem bankD(ha:WindowFit a w z p)(hr:r=2∨r=3)
  (ht:WindowFit (a-b) (w-6) (z-2) (p-r))
  (hs:(planD b a w z p r cuts).full w 0 i x xs=some c)
  (ho:OrderedD b a w z p r):
  (∑t∈range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t)≤c:=by
 have he:=RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
 rw[←range_eq_Ico] at he
 simp only[bdr,show 6*radius 6=6 by decide,show ∀t:ℕ,6*t/6=t by intro t;omega]
 exact he
end Aster71.Swell
end
end BevelBank
section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(b u a w l e:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
theorem page_basic(h:pageMix b u a w l e i x xs=true):
  Basics b u a w l e∧chainMix b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure Card(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem card(h:pageMix b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  Card b u a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>bdr_mix ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv
structure CardC(b u a w z l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (r t)
theorem cardC(h:pageMix b u a w l e i x xs=true)(hu:0<u)
  (hf₁:fitsTest a w z=true)(hf₂:fitsTest (a-b) (w-u) (z-2)=true)
  (hs:rowSeries (countC a w z b u u) w u u 0 i x xs≤c):
  CardC b u a w z l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,bdr u u i x xs,?_,fun t ht=>bdr_mix ha.positive le_rfl ht hc⟩
 rw[rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
 rw[totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
 exact hs
structure CardD(b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)
def withinCardCost(c:ℕ)(o:Option ℕ):Bool:=
 match o with
 | none=>false
 | some z=>decide (z≤c)
theorem withinCardCost_sound{o:Option ℕ}(h:withinCardCost c o=true):
  ∃z,o=some z∧z≤c:=by
 cases o with
 | none=>contradiction
 | some z=>exact⟨z,rfl,of_decide_eq_true h⟩
theorem cardD(h:pageMix b 6 a w l e i x xs=true)
  (hf₁:fitD a w z p=true)(hf₂:fitD (a-b) (w-6) (z-2) (p-r)=true)
  (hr:r=2∨r=3)(hs:withinCardCost c ((planD b a w z p r cuts).full w 0 i x xs)=true):
  CardD b 6 a w z p r l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 obtain⟨c₀,hc₀,hcost⟩:=withinCardCost_sound hs
 exact⟨ha,hr,fun ho=>⟨bdr 6 6 i x xs,(bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hc₀ ho).trans hcost,
  fun t ht=>bdr_mix ha.positive le_rfl ht hc⟩⟩
def MixedLin(b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer b u a w l e k y∨OfferF b u a w l e k y)
structure CardM(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin b u a w l e t (r t)
theorem cardM(h:pageMix b 6 a w l e i x xs=true)
  (hs:rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c):
  CardM b 6 a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,bdr 5 9 i x xs,?_,?_⟩
 · rw[←cropRow,LinearRows.simple_eq ha.large ha.residual,
    rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [LinearRows.count_eq ha.large ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
 obtain⟨s,y,hs,hy,hO⟩:=march_mix ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
 exact⟨s,y,by omega,hy,hO⟩
end Aster71.Swell
end
end BevelCards
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hM : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : u₁*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    rw [h₆]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*n < 6*radius u₁*(k+1) := by simpa only [h₆] using hu
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectD {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : CardD b u₁ a w z₀ p₀ r₂ l e c)
    (hs : Mixed b u₁ a w l e u₁ n r)
    (hd : d≤923) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47215*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47215:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.rule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47215:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section OrdinaryGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Koala73.Geometry.Halyard71
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
/-- Clear the denominator in the ordinary volume before summing its row progression. -/
def plainEval(a w q t:ℕ):ℤ:=
 if q≤t then
  let z:=t-q
  ↑(3*((w+1-z)*num z*(2*a+1+z%2+num z-w)))
 else 0
theorem plainEval_eq(ha:w≤a)(q t:ℕ):
  plainEval a w q t=6*((Banner.row a w q t).card:ℤ):=by
 rw[slices,plainEval]
 split
 · rw[tail_sum]
   have he (t:ℕ):
     2*(∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+third t i))) =
      (w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
    rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),←mul_sum,ascending,
     mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
   dsimp only
   rw[←he]
   push_cast
   ring
 simp
def ordinarySlice(w q i j:ℕ):=decide (j≤q∨q+w< i∨(q≤ i∧j≤q+w+1))
theorem ordinary_eval_series(ha:w≤a)(hc:ordinarySlice w q i j=true):
  Series (plainEval a w q) 6 i j:=by
 intro r hr
 have reach (k:ℕ) (hk:k< many (j-i) 6 r):i+r+6*k<j:=by
  have:=(within (by decide:0<6) hr).mp hk
  omega
 rw[ordinarySlice,decide_eq_true_eq] at hc
 rcases hc with h|h|⟨hi,hj⟩
 · refine Cubic.zero fun k hk=> ?_
   have:=reach k hk
   simp[plainEval,show ¬ q≤ i+r+6*k by omega]
 · refine Cubic.zero fun k hk=> ?_
   simp[plainEval,show q≤ i+r+6*k by omega,show w+1-(i+r+6*k-q)=0 by omega]
 let z:=i+r-q
 let A:ℤ:= ↑(w+1-z)
 let B:ℤ:= ↑(num z)
 let C:ℤ:= ↑(2*a+1+z%2+num z-w)
 refine⟨3*A*B*C,3*(A*(B+C)-6*B*C),3*(A-6*(B+C)),-18,?_⟩
 intro k hk
 have ht:=reach k hk
 have hz:i+r+6*k-q=z+6*k:=by unfold z;omega
 have hm:num (z+6*k)=num z+k:=by unfold num;omega
 have hw:(↑(w+1-(z+6*k)):ℤ)=A-6*k:=by unfold A z;omega
 have ht':(↑(2*a+1+(z+6*k)%2+num (z+6*k)-w):ℤ)=C+k:=by
  rw[hm]
  unfold C
  omega
 simp only[plainEval,ite_eq_left (by omega:q≤ i+r+6*k),hz,Nat.cast_mul,hw,ht']
 rw[hm,Nat.cast_add]
 unfold B
 ring
theorem shift_order(hb:b≤a)(hu:u≤w)(hq:q≤u)
  (h:∃c d:ℕ,2*c+3*d=q∧c+d≤b)(t:ℕ):
  (Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card:=by
 obtain⟨c,d,he,hd⟩:=h
 let y:Shape:=Finsupp.single 2 c+Finsupp.single 3 d
 refine card_le_card_of_injOn (fun x=>x+y) ?_ (fun x _ x' _ he=>add_right_cancel he)
 intro x hx
 change x∈Banner.row (a-b) (w-u) q t at hx
 rw[Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq] at hx
 change x+y∈Banner.row a w 0 t
 rw[Banner.row,mem_filter,entry,ord_eq,deg_eq,Banner.tail_eq]
 simp only[y,Finsupp.add_apply,Finsupp.single_apply]
 norm_num at *
 omega
def ordinaryPlan(a w b u q:ℕ):RowPlan where
 eval:=fun t=>plainEval a w 0 t-plainEval (a-b) (w-u) q t
 stride:=6
 valid:=fun i j=>ordinarySlice w 0 i j && ordinarySlice (w-u) q i j
 breaks:=[q,w-u+q+1]
theorem ordinaryPlan_sound(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:q≤u)(h:∃c d:ℕ,2*c+3*d=q∧c+d≤b):
  (ordinaryPlan a w b u q).Sound (Banner.increment a w b u q):=by
 refine⟨by exact Nat.succ_pos 5,?_,?_⟩
 · intro t
   simp only[ordinaryPlan,plainEval_eq ha,plainEval_eq ht,Banner.increment,
    Nat.cast_sub (shift_order hb hu hq h t),mul_sub]
 intro i j hh
 simp only[ordinaryPlan,Bool.and_eq_true] at hh ⊢
 exact(ordinary_eval_series ha hh.1).sub (ordinary_eval_series ht hh.2)
end Aster71.Swell
end
end OrdinaryGrid
section ScaledMarch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
namespace RowPlan
variable{P:RowPlan}{g:ℕ→ℕ}{xs:List Node}
def ramp(P:RowPlan)(s t q d i x j y:ℕ):=
 let a:=min t (max s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)
theorem threshold(hq:0<q)(hd:0<d):
  (i*d+q-1)/q≤k↔i≤q*k/d:=by
 rw[Nat.le_div_iff_mul_le hd,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,
  Nat.succ_mul,Nat.mul_comm k q]
 omega
theorem ramp_sound(h:P.Sound g)(hs:s≤t)(hi:i<j)(hq:0<q)(hd:0<d)
  (hh:P.ramp s t q d i x j y=some c):
  (∑k∈Ico s t,g k*(x+(q*k/d-i)*(y-x)/(j-i)))≤c:=by
 let a:=min t (max s ((i*d+q-1)/q))
 obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
 have ha:s≤a:=le_min hs (le_max_left ..)
 have ht:a≤t:=min_le_left ..
 rw[←sum_Ico_consecutive _ ha ht]
 refine add_le_add ?_ (split_sound h (Nat.mul_pos (Nat.sub_pos_of_lt hi) hd) hn ?_)
 · refine le_trans (le_of_eq ?_) (constant_sound h hm)
   refine sum_congr rfl fun k hk=> ?_
   rw[mem_Ico] at hk
   have hh:¬i≤q*k/d:=by
    rw[←threshold hq hd]
    try dsimp only[a] at hk
    omega
   simp[show q*k/d-i=0 by omega]
 intro k hk
 rw[mem_Ico] at hk
 have hi':i≤q*k/d:=by rw[←threshold hq hd];dsimp only[a] at hk;omega
 have hb:(↑((q*k/d-i)*(y-x)/(j-i)):ℤ)*↑(j-i)≤(↑(q*k/d-i):ℤ)*↑(y-x):=by
  exact_mod_cast Nat.div_mul_le_self ((q*k/d-i)*(y-x)) (j-i)
 have hc:(↑(q*k/d):ℤ)*d≤ ↑q*k:=by exact_mod_cast Nat.div_mul_le_self (q*k) d
 rw[Nat.cast_sub hi'] at hb
 rw[Nat.cast_add,Nat.cast_mul]
 have h₁:=mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℤ) d)
 have h₂:=mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) (y-x))
 linear_combination h₁+h₂
def scaled(P:RowPlan)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>P.constantSum s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=max s (stop w u q j)
  if i<j then add (P.ramp s r q (6*radius u) i x j y) (P.scaled w u q r j y xs) else none
theorem scaled_sound(h:P.Sound g)(hs:s≤w+1)(hq:0<q)
  (hh:P.scaled w u q s i x xs=some c):
  (∑k∈Ico s (w+1),g k*bdr u q i x xs k)≤c:=by
 induction xs generalizing c s i x with
 | nil=>
  simp only[bdr,march]
  exact constant_sound h hh
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[scaled] at hh
  split at hh
  · rename_i hi
    let r:=max s (stop w u q j)
    obtain⟨m,n,hm,hn,rfl⟩:=add_some hh
    have ha:s≤r:=le_max_left ..
    have ht:r≤w+1:=max_le hs (min_le_left ..)
    have hd:0<6*radius u:=by unfold radius;split<;>decide
    rw[←sum_Ico_consecutive _ ha ht]
    refine add_le_add (le_trans (le_of_eq ?_) (ramp_sound h ha hi hq hd hm)) (le_trans (le_of_eq ?_) (ih ht hn))
    · refine sum_congr rfl fun k hk=> ?_
      rw[mem_Ico] at hk
      have ht':=(stop_iff (j:=j) (u:=u) hq (hk.2.trans_le ht)).mp (by dsimp only[r] at hk;omega)
      rw[bdr,march,ite_eq_left ht']
    refine sum_congr rfl fun k hk=> ?_
    rw[mem_Ico] at hk
    have ht':=mt (stop_iff (j:=j) (u:=u) hq hk.2).mpr (by dsimp only[r] at hk;omega)
    rw[bdr,march,ite_eq_right ht',bdr]
  contradiction
end RowPlan
end Aster71.Swell
end
end ScaledMarch
section OrdinaryBank
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{xs:List Node}
def plainCheck(a w b u q i x c:ℕ)(xs:List Node):=
 match (ordinaryPlan a w b u q).scaled w u q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)
theorem plain_bound(ha:w≤a)(ht:w-u≤a-b)(hb:b≤a)(hu:u≤w)
  (hq:0<q)(hq':q≤u)(he:∃c d:ℕ,2*c+3*d=q∧c+d≤b)
  (hok:plainCheck a w b u q i x c xs=true):
  rowSeries (count a w b u q) w u q 0 i x xs≤c:=by
 unfold plainCheck at hok
 split at hok
 · contradiction
 rename_i z hz
 rw[decide_eq_true_eq] at hok
 rw[rowSeries_eq _ hq (Nat.zero_le _)]
 have hs:=RowPlan.scaled_sound (ordinaryPlan_sound ha ht hb hu hq' he) (Nat.zero_le _) hq hz
 simp_rw [count_eq ha ht] at hs
 exact hs.trans hok
theorem plainCard(hp:pageMix b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hc:∀q,start u≤q→ q≤u→plainCheck a w b u q i x c xs=true):
  Card b u a w l e c:=by
 have hp':=hp
 simp only[pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine card hp ?_
 intro q hq hk
 refine plain_bound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
end Aster71.Swell
end
end OrdinaryBank
end
