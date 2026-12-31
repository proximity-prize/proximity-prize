import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.DoubleRowThree
import ProximityPrize.SubmissionLower.FacetCurve
import ProximityPrize.SubmissionLower.DoubleMomentPoles
import ProximityPrize.SubmissionLower.CroppedPages
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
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

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}

variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}

variable{K:Type} [Field K][Algebra K Φ]

variable{ι:Coord}{ν:Coord →₀ ℕ}

variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}

open DoubleCut

variable{Z₀ J M:ℕ}

theorem pair_total(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈roofC φ l a b Z₀ J M n)(i:ℕ):
  Ribbon φ (fun _=>1) (f.coeff i) (copies h f) a:=by
 apply ribbon_factor hφ hh hf _ i
 refine cloud_le.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 j
 have hv:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(strip_memC.mp (tail_memC.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩


theorem pair_cap(hp:h∈roofC φ r a b Z₀ J M (n+1)):
  cloud E h≤sheet φ (DoubleCut.rate M) (DoubleCut.rate M) n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap (DoubleCut.rate M) n P:=fun x hx=>
  Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hP x hx)).2.2.2.2
 exact⟨P,hv,hv,he⟩

theorem pair_guarded[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ l)(hu:6*n<6*l*(k+1))
  (hh:h≠0)(hr:h∈roofC φ r a b Z₀ J M (n+1))
  (hM:M=2∨M=3)(hW:spanIndex M H=2*M):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (pair_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have h₂:DoubleCut.rate M 2=2:=by rcases hM with rfl|rfl<;>decide
 have h₃:DoubleCut.rate M 3=M:=by rcases hM with rfl|rfl<;>decide
 have hc:Cut φ 2 (DoubleCut.rate M) (2*M):=
  make_cut (by decide) (by omega) (by omega) (Koala73.Loom.cap_equiv.mp hW.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hh hf (pair_cap hr) i) (trans_block hx hi)
 rw[h₂,h₃,mul_comm _ (2*M)] at hw
 have he:=Nat.le_of_mul_le_mul_left hw (by omega)
 have:=(Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*copies h f≤6*n by
  rw[mul_assoc];omega)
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
variable{a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀:ℕ}
variable{L δ i' h' k':ℕ}

structure WindowFit(a w z q₀:ℕ):Prop where
 cap:Clipped.Fits a w z
 large:2*z+2≤q₀
 small:2*q₀≤w
 short:w≤2*q₀+z

def fitD(a w z q₀:ℕ):=
 fitsTest a w z && decide (2*z+2≤q₀∧2*q₀≤w∧w≤2*q₀+z)


def countD(a w z q₀ r₀ b u t:ℕ):=
 DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def rowSeries(f:ℕ→ℕ)(w u q r i x:ℕ):List Node→ℕ
 | []=>Contact.loop (fun n=>f (r+n)*x) (w+1-r)
 | ⟨j,y⟩ :: xs=>
  let s:=max r (stop w u q j)
  Contact.loop (fun n=>
   let t:=r+n
   f t*(x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
   rowSeries f w u q s j y xs

theorem rowSeries_eq(f:ℕ→ℕ)(hq:0<q)(hr:r≤w+1)(i x:ℕ)(xs:List Node):
  rowSeries f w u q r i x xs =
   ∑t∈Ico r (w+1),f t*bdr u q i x xs t:=by
 induction xs generalizing r i x with
 | nil=>
  rw[rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
  rfl
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  have hi:r≤max r (stop w u q j):=le_max_left _ _
  have he:stop w u q j≤w+1:=min_le_left ..
  have hs:max r (stop w u q j)≤w+1:=max_le hr he
  rw[rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
  refine congrArg₂ (·+·) ?_ ?_
  · rw[sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn=> ?_
    have ht:r+n<stop w u q j:=by rw[mem_range] at hn;omega
    rw[bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
  · refine sum_congr rfl fun t ht=> ?_
    obtain⟨hb,ht⟩:=mem_Ico.mp ht
    have hj:=(le_max_right r (stop w u q j)).trans hb
    simp only[bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]

end Aster71.Swell
end
end BevelRows
end
section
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

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast5(n:ℕ):ℤ→ℤ→ℤ→ℤ→ℤ→ℤ
 | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e=>
  let p:=Nat.mul n (Nat.sub n 1)
  let q:=Nat.mul p (Nat.sub n 2)
  let r:=Nat.mul q (Nat.sub n 3)
  let s:=Nat.mul r (Nat.sub n 4)
  Int.subNatNat (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) a) (Nat.mul (Nat.mul 60 p) b)) (Nat.mul (Nat.mul 20 q) (Nat.add c a))) (Nat.mul (Nat.mul 5 r) (Nat.add d (Nat.mul 3 b)))) (Nat.mul s (Nat.add (Nat.add e (Nat.mul 6 c)) a)))
   (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p) a) (Nat.mul (Nat.mul 40 q) b)) (Nat.mul (Nat.mul 5 r) (Nat.add (Nat.mul 3 c) a))) (Nat.mul (Nat.mul 4 s) (Nat.add d b)))
 | a,b,c,d,e=>newtonSum n a b c d e


private theorem nat5_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem nat5_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem nat5_sub(a b:ℕ):Nat.sub a b=a-b:=rfl

private theorem fast5_eq(n:ℕ)(a b c d e:ℤ):
  fast5 n a b c d e=newtonSum n a b c d e:=by
 unfold fast5
 split
 · rw[Int.subNatNat_eq_coe]
   simp only[nat5_add,nat5_sub,nat5_mul,Int.ofNat_eq_natCast]
   unfold newtonSum
   by_cases hn:n<4
   · interval_cases n<;>norm_num<;>ring
   · simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
     rw[Nat.cast_sub (by omega:1≤n),Nat.cast_sub (by omega:2≤n),Nat.cast_sub (by omega:3≤n),Nat.cast_sub (by omega:4≤n)]
     push_cast
     ring
 · rfl

def quadratureFast(f:ℕ→ℤ)(n:ℕ):=
 match Nat.ble 6 n with
 | true=> fast5 n (f 0) (f 1) (f 2) (f 3) (f 4)
 | false=>
  match n with
  | 0=>0
  | 1=>120*(f 0)
  | 2=>120*(f 0+f 1)
  | 3=>120*(f 0+f 1+f 2)
  | 4=>120*(f 0+f 1+f 2+f 3)
  | _=>120*(f 0+f 1+f 2+f 3+f 4)

theorem quadratureFast_eq:quadratureFast=quadrature:=by
 funext f n
 unfold quadratureFast
 by_cases h:6≤n
 · rw [Nat.ble_eq.mpr h]
   exact fast5_eq n _ _ _ _ _
 have hn:Nat.ble 6 n=false:=Bool.eq_false_iff.mpr (fun hn=>h (Nat.ble_eq.mp hn))
 rw[hn]
 have he:n≤5:=by omega
 interval_cases n <;> simp only [quadrature,newtonSum] <;> push_cast <;> ring

def gridSum(f:ℕ→ℤ)(h i j:ℕ)(A B:ℤ):=
 iSum (fun r=>
  quadratureFast (fun k=>let t:=i+r+h*k;f t*(A+B*t)) (many (j-i) h r)) h

theorem grid_eq{f:ℕ→ℤ}(hh:0<h)(hf:Series f h i j)(A B:ℤ):
  120*(∑t∈Ico i j,f t*(A+B*t))=gridSum f h i j A B:=by
 rw[sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,quadratureFast_eq,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 have he (k:ℕ):A+B*(↑(i+(r+h*k)):ℤ)=A+B*(↑(i+r):ℤ)+B*h*k:=by push_cast;ring
 have hv:=quadrature_eq (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
 dsimp only at hv ⊢
 simp_rw [←add_assoc i r]
 simp_rw [←add_assoc i r] at he
 simp_rw [he]
 exact hv

-- The finite difference of order four of the product of a cubic and
-- an affine function uses just four cubic samples and the affine slope.
private def four(n:ℕ):ℤ→ℤ→ℤ→ℤ→ℤ→ℤ→ℤ
 | .ofNat a,.ofNat b,.ofNat c,.ofNat d,.ofNat x,.ofNat y=>
  let p:=Nat.mul n (Nat.sub n 1)
  let q:=Nat.mul p (Nat.sub n 2)
  let r:=Nat.mul q (Nat.sub n 3)
  let s:=Nat.mul (Nat.mul 4 (Nat.mul r (Nat.sub n 4))) y
  let u:=Nat.mul a x
  let v:=Nat.mul b (Nat.add x y)
  let w:=Nat.mul c (Nat.add x (Nat.mul 2 y))
  let z:=Nat.mul d (Nat.add x (Nat.mul 3 y))
  Int.subNatNat
   (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) u)
      (Nat.mul (Nat.mul 60 p) v)) (Nat.mul (Nat.mul 20 q) (Nat.add w u)))
      (Nat.mul (Nat.mul 5 r) (Nat.add z (Nat.mul 3 v))))
      (Nat.mul s (Nat.add d (Nat.mul 3 b))))
   (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p) u) (Nat.mul (Nat.mul 40 q) v))
      (Nat.mul (Nat.mul 5 r) (Nat.add (Nat.mul 3 w) u)))
      (Nat.mul s (Nat.add (Nat.mul 3 c) a)))
 | a,b,c,d,x,y=>newtonSum n (a*x) (b*(x+y)) (c*(x+2*y)) (d*(x+3*y)) ((4*d-6*c+4*b-a)*(x+4*y))

private theorem four_eq(n:ℕ)(hn:4≤n)(a b c d x y:ℤ):
 four n a b c d x y=newtonSum n (a*x) (b*(x+y)) (c*(x+2*y)) (d*(x+3*y)) ((4*d-6*c+4*b-a)*(x+4*y)):=by
 unfold four
 split
 · rw[Int.subNatNat_eq_coe]
   simp only[nat5_add,nat5_sub,nat5_mul,Int.ofNat_eq_natCast]
   unfold newtonSum
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
   rw[Nat.cast_sub (by omega:1≤n),Nat.cast_sub (by omega:2≤n),Nat.cast_sub (by omega:3≤n),Nat.cast_sub hn]
   ring
 · rfl

private def fourSamples(f:ℕ→ℤ)(n:ℕ)(x y:ℤ):=
 bif Nat.ble 5 n then four n (f 0) (f 1) (f 2) (f 3) x y
 else quadratureFast (fun k=>f k*(x+y*k)) n

private theorem fourSamples_eq{f:ℕ→ℤ}(hf:Cubic n f)(x y:ℤ):
 fourSamples f n x y=quadratureFast (fun k=>f k*(x+y*k)) n:=by
 unfold fourSamples
 by_cases h:5≤n
 · rw[Nat.ble_eq.mpr h,quadratureFast_eq]
   change four n (f 0) (f 1) (f 2) (f 3) x y=_
   dsimp only[quadrature]
   rw[four_eq n (by omega)]
   have he:f 4=4*f 3-6*f 2+4*f 1-f 0:=by
    obtain ⟨a,b,c,d,ht⟩:=hf
    rw[ht 4 (by omega),ht 3 (by omega),ht 2 (by omega),ht 1 (by omega),ht 0 (by omega)]
    push_cast
    ring
   rw[he]
   push_cast
   congr 1 <;> ring
 have hb:Nat.ble 5 n=false:=Bool.eq_false_iff.mpr (fun hh=>h (Nat.ble_eq.mp hh))
 rw[hb]
 rfl

def gridFour(f:ℕ→ℤ)(h i j:ℕ)(A B:ℤ):=
 iSum (fun r=>fourSamples (fun k=>f (i+r+h*k)) (many (j-i) h r) (A+B*(↑(i+r):ℤ)) (B*h)) h

theorem gridFour_eq{f:ℕ→ℤ}(hf:Series f h i j)(A B:ℤ):
 gridFour f h i j A B=gridSum f h i j A B:=by
 rw[gridFour,gridSum,iSum_eq,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 rw[fourSamples_eq (hf r (mem_range.mp hr))]
 apply congrArg (fun g=>quadratureFast g (many (j-i) h r))
 funext k
 dsimp only
 push_cast
 ring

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

def fourLeaf(P:RowPlan)(i j:ℕ)(A B:ℤ)(d:ℕ):=
 (gridFour P.eval P.stride i j A B).toNat/(720*d)

theorem fourLeaf_sound(h:P.Sound g)(hc:P.valid i j=true)(hd:0<d)
  (ht:∀t∈Ico i j,(R t:ℤ)*d≤A+B*t):
  (∑t∈Ico i j,g t*R t)≤P.fourLeaf i j A B d:=by
 rw[fourLeaf,gridFour_eq (h.series i j hc)]
 exact leaf_sound h hc hd ht

def splitSum(P:RowPlan)(j:ℕ)(A B:ℤ)(d:ℕ):ℕ→ List ℕ→Option ℕ
 | i,[]=>if i=j then some 0 else if P.valid i j then some (P.fourLeaf i j A B d) else none
 | i,k::ks=>
  if i=j then some 0 else
  if P.valid i j then some (P.fourLeaf i j A B d) else
  if i<k∧k<j then
   if P.valid i k then (P.splitSum j A B d k ks).map (P.fourLeaf i k A B d + ·) else none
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
  · cases hh;exact fourLeaf_sound h ‹_› hd ht
  contradiction
 | cons k ks ih=>
  rw[splitSum] at hh
  split at hh
  · subst i;simp
  split at hh
  · cases hh;exact fourLeaf_sound h ‹_› hd ht
  split at hh
  · rename_i hv
    split at hh
    · rename_i hk
      obtain⟨b,hb,rfl⟩:=Option.map_eq_some_iff.mp hh
      rw[←sum_Ico_consecutive _ hv.1.le hv.2.le]
      refine add_le_add (fourLeaf_sound h hk hd ?_) (ih hb ?_) <;>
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


end RowPlan
end Aster71.Swell
end
end BevelMarch
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Finset Polynomial
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
variable{f g:ℕ→ℤ}
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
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

/-- Evaluate the two signs separately when all Newton samples are nonnegative. -/
def fast6(n:ℕ):ℤ→ℤ→ℤ→ℤ→ℤ→ℤ→ℤ
 | .ofNat a, .ofNat b, .ofNat c, .ofNat d, .ofNat e, .ofNat f=>
  let p:=Nat.mul n (Nat.sub n 1)
  let q:=Nat.mul p (Nat.sub n 2)
  let r:=Nat.mul q (Nat.sub n 3)
  let s:=Nat.mul r (Nat.sub n 4)
  let t:=Nat.mul s (Nat.sub n 5)
  Int.subNatNat (Nat.add (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 120 n) a) (Nat.mul (Nat.mul 60 p) b)) (Nat.mul (Nat.mul 20 q) (Nat.add c a))) (Nat.mul (Nat.mul 5 r) (Nat.add d (Nat.mul 3 b)))) (Nat.mul s (Nat.add (Nat.add e (Nat.mul 6 c)) a)))) (Nat.mul t (Nat.add (Nat.add f (Nat.mul 10 d)) (Nat.mul 5 b))))
   (Nat.add (Nat.mul 6 (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 60 p) a) (Nat.mul (Nat.mul 40 q) b)) (Nat.mul (Nat.mul 5 r) (Nat.add (Nat.mul 3 c) a))) (Nat.mul (Nat.mul 4 s) (Nat.add d b)))) (Nat.mul t (Nat.add (Nat.add (Nat.mul 5 e) (Nat.mul 10 c)) a)))
 | a,b,c,d,e,f=>newton6 n a b c d e f


private theorem nat6_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem nat6_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem nat6_sub(a b:ℕ):Nat.sub a b=a-b:=rfl

private theorem fast6_eq(n:ℕ)(a b c d e f:ℤ):
  fast6 n a b c d e f=newton6 n a b c d e f:=by
 unfold fast6
 split
 · rw[Int.subNatNat_eq_coe]
   simp only[nat6_add,nat6_sub,nat6_mul,Int.ofNat_eq_natCast]
   unfold newton6 newtonSum
   by_cases hn:n<5
   · interval_cases n<;>norm_num<;>ring
   · simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
     rw[Nat.cast_sub (by omega:1≤n),Nat.cast_sub (by omega:2≤n),Nat.cast_sub (by omega:3≤n),Nat.cast_sub (by omega:4≤n),Nat.cast_sub (by omega:5≤n)]
     push_cast
     ring
 · rfl

def sample6Fast(f:ℕ→ℤ)(n:ℕ):=
 match Nat.ble 7 n with
 | true=> fast6 n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
 | false=>
  match n with
  | 0=>0
  | 1=>720*(f 0)
  | 2=>720*(f 0+f 1)
  | 3=>720*(f 0+f 1+f 2)
  | 4=>720*(f 0+f 1+f 2+f 3)
  | 5=>720*(f 0+f 1+f 2+f 3+f 4)
  | _=>720*(f 0+f 1+f 2+f 3+f 4+f 5)

theorem sample6Fast_eq:sample6Fast=sample6:=by
 funext f n
 unfold sample6Fast
 by_cases h:7≤n
 · rw [Nat.ble_eq.mpr h]
   exact fast6_eq n _ _ _ _ _ _
 have hn:Nat.ble 7 n=false:=Bool.eq_false_iff.mpr (fun hn=>h (Nat.ble_eq.mp hn))
 rw[hn]
 have he:n≤6:=by omega
 interval_cases n <;> simp only [sample6,newton6,newtonSum] <;> push_cast <;> ring

def fifthPanel(f:ℕ→ℤ)(i j:ℕ):=
 iSum (fun r=>sample6Fast (fun k=>f (i+r+2*k)) (many (j-i) 2 r)) 2

theorem fifthPanel_eq(h:∀r<2,SeriesFit (many (j-i) 2 r) 5 (fun k=>f (i+r+2*k))):
  fifthPanel f i j=720*(∑t∈Ico i j,f t):=by
 rw[sum_Ico_eq_sum_range,residue_sum _ (by decide:0<2),mul_sum,fifthPanel,sample6Fast_eq,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 simp_rw [←add_assoc i r]
 exact(sample6_eq (h r (mem_range.mp hr))).symm
end Aster71.Swell
end
section BevelGridTwo
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}

def clearRow(a w z p v q t:ℕ):ℤ:=6*(DoubleCut.volume a w z p v q t:ℤ)

def twoInterval(w z p q i j:ℕ):=
 decide (j≤q∨q+2*p< i∨(q≤ i∧j≤q+2*p+1 ∧
  (j≤q+2*z+1∨(q+2*z≤ i∧j+z≤q+w+1)∨q+w≤ i+z)))

theorem two_formula(ha:w≤a)(hq:q≤t)(hw:t≤q+w)(hp:t≤q+2*p)
  (he:(t-q)%2=0):
  clearRow a w z p 2 q t=integrated (w-(t-q):ℕ) (a-(t-q)/2:ℕ) (choices w z (t-q)):=by
 have h:t-q≤w:=by omega
 rw[clearRow,DoubleCut.volume,ite_eq_left hq,ite_eq_left rfl,←two_closed ha,
  two_sum h he (by omega),families ha h he (by unfold choices;omega)]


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
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}

theorem triple_vol(ha:w≤a)(z p t:ℕ):
  2*vol3 a w z p t=(w+1-t)*DoubleCut.length z p t*(2*a+1+DoubleCut.start p t+DoubleCut.length z p t-w):=by
 rw[←three_closed ha,three_sum]
 have hs:∀i<length z p t,
   2*(∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*(2*a+1+DoubleCut.start p t-w+1+2*i):=by
  intro i hi
  refine DoubleCut.descending fun j hj=> ?_
  have h:=three_data hi
  have he:last3 p t i=DoubleCut.start p t+2*i:=rfl
  omega
 have he:
   2*(∑i∈range (length z p t),∑j∈range (w+1-t),(a+1-(j+prev3 p t i+last3 p t i))) =
    (w+1-t)*length z p t*(2*a+1+DoubleCut.start p t+length z p t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>hs i (mem_range.mp hi)),←mul_sum,DoubleCut.ascending,
   mul_assoc,show 2*a+1+DoubleCut.start p t-w+length z p t=2*a+1+DoubleCut.start p t+length z p t-w by omega]
 exact he

def threeInterval(w z p q i j:ℕ):=
 decide (j≤q∨q+w< i∨(q≤ i∧j≤q+w+1 ∧
  (j≤q+3*z+1∨(q+3*z≤ i∧j≤q+2*p+1)∨q+2*p≤ i)))


end Aster71.Swell
end
end BevelGridThree
