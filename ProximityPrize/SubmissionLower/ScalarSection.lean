import ProximityPrize.SubmissionLower.BevelUpper
import ProximityPrize.SubmissionLower.CroppedRank
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.CroppedReserve
import ProximityPrize.SubmissionLower.DoubleTangent
import ProximityPrize.SubmissionLower.BevelLine
import ProximityPrize.SubmissionLower.Scalar033
set_option linter.all false
set_option Elab.async false

section AgMerge_BevelPower
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





theorem twos (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (∑ k ∈ range ((n+1)/2),f (2*k)) + ∑ k ∈ range (n/2),f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨j,h⟩ := h
      rw [show (n+1)/2=j by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
        sum_range_succ,show 2*j=n by omega,add_right_comm]
    obtain ⟨j,h⟩ := h
    rw [show (n+1)/2=j+1 by omega,show n/2=j by omega,show (n+1+1)/2=j+1 by omega,
      sum_range_succ (f:=fun k => f (2*k+1)),show 2*j+1=n by omega,add_assoc]

def chunk (f : ℕ → ℕ) (n r : ℕ) :=
  ∑ k ∈ range ((n+3-r)/4),f (4*k+r)

theorem fours (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range n,f k) =
      (chunk f n 0 + chunk f n 2) + (chunk f n 1 + chunk f n 3) := by
  rw [twos f n,twos (fun k => f (2*k)),twos (fun k => f (2*k+1))]
  simp only [chunk,show ((n+1)/2+1)/2=(n+3-0)/4 by omega,
    show ((n+1)/2)/2=(n+3-2)/4 by omega,show (n/2+1)/2=(n+3-1)/4 by omega,
    show n/2/2=(n+3-3)/4 by omega]
  simp only [show ∀ j : ℕ,2*(2*j)=4*j by intro j;omega,
    show ∀ j : ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]

/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def quadraticSum (a b c d e f n : ℤ) :=
  60*n*a*d + 30*n*(n-1)*(a*e+b*d) +
  10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
  15*n^2*(n-1)^2*(b*f+c*e) +
  2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f

theorem quadratic_sum (a b c d e f : ℤ) (n : ℕ) :
    60*(∑ k ∈ range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
      quadraticSum a b c d e f n := by
  induction n with
  | zero => simp [quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quadraticSum
    ring

end Aster71.Bevel
end
end
end AgMerge_BevelPower

section AgMerge_BevelLoose
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


def bulk (a w z p m : ℕ) := ∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x

theorem wide_pool (hp : w≤2*p+1) (a z : ℕ) : Hinge.pool a w z p = Contact.entries a w z := by
  ext x
  rw [Hinge.inside,entry,ord_eq]
  omega

theorem wide_bulk (hp : w≤2*p+1) (a z m : ℕ) : bulk a w z p m = cost a w z m := by
  rw [bulk,wide_pool hp,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Hinge.charge Tickets.Joint.fee Tickets.Joint.saved Contact.loss Tickets.fee Tickets.saved
  rw [Hinge.saturation (by omega : w-(x 1+2*x 2+3*x 3)+x 1≤2*(p-(x 2+x 3))+1)]

theorem wide_entries (hz : w≤z) (a : ℕ) : Contact.entries a w z = Contact.entries a w w := by
  ext x
  rw [entry,entry,ord_eq]
  omega

theorem saved_wide (hz : w≤z) (hw : b+2*c+3*d≤w) (a : ℕ) :
    Tickets.saved w z a b c d = Tickets.saved w w a b c d := by
  apply le_antisymm
  · rw [Tickets.unbounded hw,Tickets.saved]
    apply Nat.add_le_add_left
    exact le_min (le_trans (min_le_left ..) (min_le_left ..))
      (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..) (le_trans (min_le_left ..) (min_le_left ..))))
        (le_min (le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..))))
          (le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..)))))
  · unfold Tickets.saved Tickets.gain Tickets.limit
    gcongr

theorem full_bulk (hp : w≤2*p+1) (hz : w≤z) (a m : ℕ) :
    bulk a w z p m = cost a w w m := by
  rw [wide_bulk hp,cost,wide_entries hz,cost]
  refine sum_congr rfl fun x hx => ?_
  have hw := (entry.mp hx).2.1
  rw [ord_eq] at hw
  unfold Contact.loss Tickets.fee
  rw [saved_wide hz hw]

theorem crop_balance (hp : w≤2*p+1) (h : Clipped.BalancedC a w z n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [wide_bulk hp,Hinge.space,wide_pool hp]
  exact h.2

theorem full_balance (hp : w≤2*p+1) (hz : w≤z) (h : Balanced a w n) :
    DoubleCut.BalancedC a w z p n := by
  refine ⟨h.1,?_⟩
  change bulk a w z p n ≤ _
  rw [full_bulk hp hz,Hinge.space,wide_pool hp,wide_entries hz]
  exact h.2

end Aster71.Bevel
end
end
end AgMerge_BevelLoose

section AgMerge_DoubleBand
set_option autoImplicit false

section DoubleBand
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem core_count (a w z : ℕ) : count a w z (w/2)=Clipped.mass a w z := by
  rw [count,Hinge.pool_full,Clipped.mass]

theorem core_degree (a w z : ℕ) : degree a w z (w/2)=Clipped.degC a w z := by
  rw [degree,Hinge.pool_full,Clipped.degC]

theorem core_depth (a w z : ℕ) : depth a w z (w/2)=Clipped.derC a w z := by
  rw [depth,Hinge.pool_full,Clipped.derC]

theorem core_poles (h : Clipped.Fits a w z) : poles a w z (w/2)=Clipped.poleC a w z := by
  let D₀ := (Polynomial.X : Polynomial ℚ)
  have hd : D₀.natDegree=1 := Polynomial.natDegree_X
  have hd' : 0<D₀.natDegree := hd.symm ▸ Nat.zero_lt_one
  have h₀ := exact_rank hd' (show a≤a from le_rfl) le_rfl w z (w/2)
  have h₁ := Clipped.rankC hd' h (show a≤a from le_rfl) le_rfl
  have he : cell ℚ a w z (w/2)=box ℚ a w z := by
    rw [cell,Hinge.pool_full];rfl
  have hr : poleImg D₀ a a w z (w/2) a=Clipped.shortPole D₀ a a w z a := by
    rw [poleImg,shelf,he];rfl
  rw [hr,core_degree,core_depth,core_count,hd] at h₀
  rw [hd] at h₁
  omega

def agg (a w z p : ℕ) (f : Shape → ℕ) := ∑ x ∈ Hinge.pool a w z p,f x

theorem restore (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) :
    agg a w z (w/2) f = agg a w z p f +
      ∑ i ∈ range (w/2-p), Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
  have h : ∀ n≤w/2-p, agg a w z (p+n) f = agg a w z p f +
      ∑ i ∈ range n, Hinge.band a (p+1+i) (w-2*(p+1+i)) f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hu := Hinge.pool_step (k:=z) (P:=p+1+n) (R:=w-2*(p+1+n))
        (by omega : w=_) ha (by omega) (by constructor <;> omega) f
      rw [show p+1+n-1=p+n by omega] at hu
      rw [sum_range_succ,←Nat.add_assoc (agg a w z p f),←ih (by omega),show p+n.succ=p+1+n by omega]
      exact hu
  specialize h (w/2-p) le_rfl
  rwa [Nat.add_sub_of_le (by omega : p≤w/2)] at h

def vertex (v : ℤ → ℤ) (r : ℤ) := v r - v (r-1)

theorem along_row (v : ℤ → ℤ) (f : ℕ → ℤ) (h₀ : v (-1)=0) (h₁ : v (-2)=0)
    (h : ∀ b≤n, f b=vertex v b - vertex v ((b:ℤ)-1)) :
    ∑ b ∈ range (n+1), f b = vertex v n := by
  induction n with
  | zero =>
    rw [sum_range_one,h 0 le_rfl]
    simp [vertex,h₀,h₁]
  | succ n ih =>
    rw [sum_range_succ,ih (fun b hb => h b (by omega)),h _ le_rfl,Nat.cast_succ,
      add_sub_cancel_right]
    ring

theorem strips (v : ℤ → ℤ) (h₀ : v (-1)=0) (n : ℕ) :
    ∑ d ∈ range (n+1), vertex v (n-d:ℕ) = v n := by
  induction n with
  | zero => simp [vertex,h₀]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    rw [vertex,Nat.cast_succ,add_sub_cancel_right]
    ring

theorem cross_section (v : ℤ → ℤ) (f : Shape → ℕ) (a p r : ℕ) (M : ℤ)
    (h₀ : v (-1)=0) (h₁ : v (-2)=0)
    (h : ∀ d b, d+b≤r →
      M*((∑ i ∈ range (a-b-p+1), f (vec i b (p-d) d)):ℕ) =
        vertex v b - vertex v ((b:ℤ)-1)) :
    M*(Hinge.band a p r f:ℤ) = v r := by
  rw [Hinge.band,Nat.cast_sum,mul_sum,←strips v h₀ r]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [Nat.cast_sum,mul_sum]
  exact along_row _ _ h₀ h₁ fun b hb => h d b (by omega)

def removed (w p : ℕ) (g : ℤ → ℤ) (M : ℤ) := (Hinge.atEnd w p g / M).toNat

theorem layer_count (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (ha : w≤a)
    (f : Shape → ℕ) (g : ℤ → ℤ) (M : ℤ) (hM : 0<M)
    (h : ∀ P R : ℕ, w=2*P+R → p<P → M*(Hinge.band a P R f:ℤ)=g R-g ((R:ℤ)-2)) :
    agg a w z p f = agg a w z (w/2) f - removed w p g M := by
  rw [restore hp hk hw ha]
  have H : ∀ n≤w/2-p, M*(∑ i ∈ range n,(Hinge.band a (p+1+i) (w-2*(p+1+i)) f:ℤ)) =
      g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ,mul_add,ih (by omega),h _ _ (by omega) (by omega),
        show ((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
        show (w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
      omega
  specialize H (w/2-p) le_rfl
  rw [show p+(w/2-p)=w/2 by omega,←Nat.cast_sum] at H
  rw [removed,Hinge.atEnd,←H,Int.mul_ediv_cancel_left _ (ne_of_gt hM),Int.toNat_natCast,
    Nat.add_sub_cancel]

end Aster71.DoubleCut
end
end
end DoubleBand

section DoubleSums
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem sum_first (n : ℕ) :
    2*((∑ i ∈ range (n+1),i : ℕ):ℤ)=(n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih]
    push_cast;ring

theorem sum_second (n : ℕ) :
    6*((∑ i ∈ range (n+1),(i+1).choose 2 : ℕ):ℤ)=(n:ℤ)*(n+1)*(n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih,←sum_choose2 (n+1),show (6:ℤ)=3*2 by rfl,
      mul_assoc (3:ℤ) 2,sum_first]
    push_cast;ring

def faceCount (_x : Shape) : ℕ := 1
def faceDegree (x : Shape) := x.degree
def faceDepth (x : Shape) := x 1+x 2+x 3
def facePoles (x : Shape) := (x 0+1).choose 2

theorem innerCount (b d p n : ℕ) (hd : d≤p) :
    ((∑ i ∈ range (n+1),faceCount (vec i b (p-d) d) : ℕ):ℤ) = (n:ℤ)+1 := by
  simp [faceCount]

theorem innerDegree (b d p n : ℕ) (hd : d≤p) :
    2*((∑ i ∈ range (n+1),faceDegree (vec i b (p-d) d) : ℕ):ℤ) =
      ((n:ℤ)+1)*(n+2*(b+p)) := by
  have he (i : ℕ) : faceDegree (vec i b (p-d) d)=i+(b+p) := by
    rw [faceDegree,deg_eq]
    change i+b+(p-d)+d=i+(b+p)
    omega
  simp only [he,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [Nat.cast_add,mul_add,sum_first]
  push_cast;ring

theorem innerDepth (b d p n : ℕ) (hd : d≤p) :
    ((∑ i ∈ range (n+1),faceDepth (vec i b (p-d) d) : ℕ):ℤ) = ((n:ℤ)+1)*(b+p) := by
  have he (i : ℕ) : faceDepth (vec i b (p-d) d) = b+p := by
    change b+(p-d)+d=b+p
    omega
  simp only [he,sum_const,card_range,smul_eq_mul]
  push_cast;rfl

theorem innerPoles (b d p n : ℕ) (hd : d≤p) :
    6*((∑ i ∈ range (n+1),facePoles (vec i b (p-d) d) : ℕ):ℤ) = (n:ℤ)*(n+1)*(n+2) :=
  sum_second n

end Aster71.DoubleCut
end
end
end DoubleSums
end AgMerge_DoubleBand

section AgMerge_DoubleMomentCount
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneCount (a p r : ℤ) :=
  let q := a-p
  16*(r + 1)*(r + 2)*(3*q - r + 3)

def arcCount (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(4*q*r + 6*q + r^2 + 2*r)

theorem zoneCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) = zoneCount a p r := by
  refine cross_section (zoneCount a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneCount] <;> ring
  · simp [zoneCount] <;> ring
  intro d b hd
  rw [innerCount _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneCount
  ring

theorem arcCount_eq (ha : 2*p+r≤a) (hr : r≤p) :
    96*(Hinge.band a p r faceCount:ℤ) =
      arcCount a (2*p+r:ℕ) r - arcCount a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneCount_eq ha hr]
  push_cast
  unfold zoneCount arcCount
  ring

def fastCount (a w z p : ℕ) :=
  Clipped.massC a w z - removed w p (arcCount a w) 96

theorem fastCount_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    count a w z p=fastCount a w z p := by
  have he (p : ℕ) : count a w z p = agg a w z p faceCount := by
    simp [agg,faceCount,count]
  rw [he,layer_count hp hk hw hf.tall faceCount (arcCount a w) 96 (by decide) ?_,
    ←he,(core_count a w z),hf.massC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcCount_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
end AgMerge_DoubleMomentCount

section AgMerge_DoubleMomentDegree
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneDegree (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(12*p*q - 4*p*r + 12*p + 6*q^2 + 6*q - r^2 + r)

def arcDegree (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^2*r + 30*q^2 + 40*q*r*w - 40*q*r + 60*q*w - 60*q - 4*r^3 + 10*r^2*w - 31*r^2 + 20*r*w - 42*r)

theorem zoneDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) = zoneDegree a p r := by
  refine cross_section (zoneDegree a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDegree] <;> ring
  · simp [zoneDegree] <;> ring
  intro d b hd
  rw [show (1920:ℤ)=960*2 by rfl,mul_assoc,innerDegree _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDegree
  ring

theorem arcDegree_eq (ha : 2*p+r≤a) (hr : r≤p) :
    1920*(Hinge.band a p r faceDegree:ℤ) =
      arcDegree a (2*p+r:ℕ) r - arcDegree a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDegree_eq ha hr]
  push_cast
  unfold zoneDegree arcDegree
  ring

def fastDegree (a w z p : ℕ) :=
  Clipped.fullC a w z - removed w p (arcDegree a w) 1920

theorem fastDegree_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    degree a w z p=fastDegree a w z p := by
  have he (p : ℕ) : degree a w z p = agg a w z p faceDegree := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDegree (arcDegree a w) 1920 (by decide) ?_,
    ←he,(core_degree a w z),hf.fullC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDegree_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
end AgMerge_DoubleMomentDegree

section AgMerge_DoubleMomentDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zoneDepth (a p r : ℤ) :=
  let q := a-p
  80*(r + 1)*(r + 2)*(6*p*q - 2*p*r + 6*p + 2*q*r - r^2 + r)

def arcDepth (a w r : ℤ) :=
  let q := 2*a-w+2
  (-(r + 2)*(r + 4)*(5*q*r^2 - 20*q*r*w + 10*q*r - 30*q*w + 4*r^3 - 5*r^2*w + 21*r^2 - 10*r*w + 22*r))

theorem zoneDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) = zoneDepth a p r := by
  refine cross_section (zoneDepth a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zoneDepth] <;> ring
  · simp [zoneDepth] <;> ring
  intro d b hd
  rw [innerDepth _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zoneDepth
  ring

theorem arcDepth_eq (ha : 2*p+r≤a) (hr : r≤p) :
    960*(Hinge.band a p r faceDepth:ℤ) =
      arcDepth a (2*p+r:ℕ) r - arcDepth a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zoneDepth_eq ha hr]
  push_cast
  unfold zoneDepth arcDepth
  ring

def fastDepth (a w z p : ℕ) :=
  Clipped.partC a w z - removed w p (arcDepth a w) 960

theorem fastDepth_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    depth a w z p=fastDepth a w z p := by
  have he (p : ℕ) : depth a w z p = agg a w z p faceDepth := by
    rfl
  rw [he,layer_count hp hk hw hf.tall faceDepth (arcDepth a w) 960 (by decide) ?_,
    ←he,(core_depth a w z),hf.partC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcDepth_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
end AgMerge_DoubleMomentDepth

section AgMerge_DoubleMomentPoles
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def zonePoles (a p r : ℤ) :=
  let q := a-p
  96*(r + 1)*(r + 2)*(10*q^3 - 10*q^2*r + 30*q^2 + 5*q*r^2 - 15*q*r + 20*q - r^3 + 3*r^2 - 2*r)

def arcPoles (a w r : ℤ) :=
  let q := 2*a-w+2
  (r + 2)*(r + 4)*(20*q^3*r + 30*q^3 + 15*q^2*r^2 + 30*q^2*r + 12*q*r^3 + 63*q*r^2 - 14*q*r - 120*q + 2*r^4 + 12*r^3 - 8*r^2 - 48*r)

theorem zonePoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) = zonePoles a p r := by
  refine cross_section (zonePoles a p) _ _ _ _ _ ?_ ?_ ?_
  · simp [zonePoles] <;> ring
  · simp [zonePoles] <;> ring
  intro d b hd
  rw [show (11520:ℤ)=1920*6 by rfl,mul_assoc,innerPoles _ _ _ _ (by omega),Nat.cast_sub (by omega : p≤a-b),
    Nat.cast_sub (by omega : b≤a),vertex,vertex]
  unfold zonePoles
  ring

theorem arcPoles_eq (ha : 2*p+r≤a) (hr : r≤p) :
    11520*(Hinge.band a p r facePoles:ℤ) =
      arcPoles a (2*p+r:ℕ) r - arcPoles a (2*p+r:ℕ) ((r:ℤ)-2) := by
  rw [zonePoles_eq ha hr]
  push_cast
  unfold zonePoles arcPoles
  ring

def fastPoles (a w z p : ℕ) :=
  Clipped.extraC a w z - removed w p (arcPoles a w) 11520

theorem fastPoles_eq (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z) :
    poles a w z p=fastPoles a w z p := by
  have he (p : ℕ) : poles a w z p = agg a w z p facePoles := by
    rfl
  rw [he,layer_count hp hk hw hf.tall facePoles (arcPoles a w) 11520 (by decide) ?_,
    ←he,(core_poles hf),hf.extraC]
  · rfl
  · intro P R hu hc
    rw [hu]
    have := hf.tall
    exact arcPoles_eq (by omega) (by omega)

end Aster71.DoubleCut
end
end
end AgMerge_DoubleMomentPoles

section AgMerge_BevelMoment
set_option autoImplicit false

section BevelMoment
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


/-- The four weights used for the coefficient budget, clearing a factor of six. -/
def item (c d h e n g : ℕ) := c+d*n+h*g+e*(n-g+1).choose 2

theorem pole_twice (n : ℕ) : 2*(((n+1).choose 2:ℕ):ℤ) = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,Nat.cast_add,mul_add,ih]
    push_cast;ring

def budgetPoly (a c d h e g x M : ℤ) :=
  6*c + 3*d*(2*a+1-M) + 6*h*g + e*(3*x^2+6*x+2-3*(x+1)*M+M^2)

theorem item_row {g : ℕ} (ha : g+n ≤ a) (c d h e : ℕ) :
    6*((∑ i ∈ range n,item c d h e (a-i) g : ℕ):ℤ) =
      (n:ℤ)*budgetPoly a c d h e g ((a:ℤ)-g) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega)]
    have he := pole_twice (a-n-g)
    rw [Nat.cast_sub (by omega : g≤a-n),Nat.cast_sub (by omega : n≤a)] at he
    rw [item,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : n≤a)]
    rw [Nat.cast_succ]
    unfold budgetPoly
    linear_combination (3*(e:ℤ))*he

def stepPoly (d h e x M : ℤ) := 6*d-12*h+e*(18*x+18-10*M)

theorem shift_poly (a c d h e g x M i : ℤ) :
    budgetPoly a c d h e (g-2*i) (x+2*i) (M-2*i) =
    budgetPoly a c d h e g x M + stepPoly d h e x M*i + 28*e*i^2 := by
  unfold budgetPoly stepPoly
  ring

def quinticSum (r M A B C n : ℤ) :=
  quadraticSum ((r+1)*M) ((r+2)*M-2*(r+1)) (M-2*(r+2)) A B C n -
    2*(15*n^2*(n-1)^2*A+2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*B+
      5*n^2*(n-1)^2*(2*n^2-2*n-1)*C)

theorem quintic_sum (r M A B C : ℤ) (n : ℕ) :
    60*(∑ i ∈ range n,((i:ℤ)+1)*(i+1+r)*(M-2*i)*(A+B*i+C*(i:ℤ)^2)) =
      quinticSum r M A B C n := by
  induction n with
  | zero => simp [quinticSum,quadraticSum]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold quinticSum quadraticSum
    ring

end Aster71.Bevel
end
end
end BevelMoment

section BevelTotals
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.x₀ (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

def edgeMoment (a w Y₀ c d h e r : ℕ) :=
  let M : ℤ := (Y₀:ℤ)-r
  let G : ℤ := (w:ℤ)-r
  let x₀ : ℤ := (a:ℤ)-G
  quinticSum r M (budgetPoly a c d h e G x₀ M)
    (stepPoly d h e x₀ M) (28*e) (↑((Y₀+1-r)/2))

def edgeItem (a w Y₀ c d h e j : ℕ) :=
  weightRow j * ∑ i ∈ range (Y₀-j), item c d h e (a-i) (w-j)

theorem moment_sum (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (hr : r ≤ 1) (c d h e : ℕ) :
    360*((∑ k ∈ range ((Y₀+1-r)/2), edgeItem a w Y₀ c d h e (2*k+r):ℕ):ℤ) =
      edgeMoment a w Y₀ c d h e r := by
  unfold edgeMoment
  dsimp only
  rw [←quintic_sum,Nat.cast_sum,show (360:ℤ)=60*6 by rfl,mul_assoc,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have he : 2*j+r<Y₀ := by omega
  have hn : w-(2*j+r)+(Y₀-(2*j+r)) ≤ a := by omega
  rw [edgeItem,Nat.cast_mul,mul_left_comm,item_row hn,weightRow,
    show (2*j+r)/2=j by omega,show (2*j+r+1)/2=j+r by omega,
    Nat.cast_sub (le_of_lt he),Nat.cast_sub (by omega : 2*j+r ≤ w)]
  push_cast
  rw [show (Y₀:ℤ)-(2*j+r)=(Y₀:ℤ)-r-2*j by ring,
      show (w:ℤ)-(2*j+r)=(w:ℤ)-r-2*j by ring,
      show (a:ℤ)-(w-r-2*(j:ℤ))=(a:ℤ)-(w-r)+2*j by ring,
      shift_poly]
  ring

def sumByParity (a w Y₀ c d h e : ℕ) :=
  (edgeMoment a w Y₀ c d h e 0 + edgeMoment a w Y₀ c d h e 1).toNat / 360

theorem sumByParity_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    sumByParity a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [sumByParity,←moment_sum ha hw (by decide : 0≤1),←moment_sum ha hw (by decide : 1≤1),
    Nat.sub_zero,Nat.add_sub_cancel]
  change _ = ∑ j ∈ range Y₀,edgeItem a w Y₀ c d h e j
  rw [twos (edgeItem a w Y₀ c d h e) Y₀]
  simp only [add_zero]
  omega

/-- The weight of a row contributes only its first three binomial moments. -/
def μOne (r M n : ℤ) := quinticSum r M 3 0 0 n
def μTwo (r M n : ℤ) := quinticSum r M (3*(M-1)) (-6) 0 n
def μThree (r M n : ℤ) := quinticSum r M ((M-1)*(M-2)) (6-4*M) 4 n

theorem splitTier (r M n A B C : ℤ) :
    quinticSum r M (3*A+3*(M-1)*B+(M-1)*(M-2)*C) (-6*B+(6-4*M)*C) (4*C) n =
    A*μOne r M n + B*μTwo r M n + C*μThree r M n := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  ring

def leadTier (a w Y₀ c d h e : ℤ) :=
  2*(c+d*a+h*(w+1-Y₀)) + e*(a+Y₀-w)*(a+Y₀-w-1)
def midTier (a w Y₀ d h e : ℤ) := 2*h+4*e-d-3*e*(a+Y₀-w)

theorem tier_formula (r Y₀ n a w c d h e : ℤ) :
    quinticSum r (Y₀-r) (budgetPoly a c d h e (w-r) (a-(w-r)) (Y₀-r))
      (stepPoly d h e (a-(w-r)) (Y₀-r)) (28*e) n =
      leadTier a w Y₀ c d h e * μOne r (Y₀-r) n +
      midTier a w Y₀ d h e * μTwo r (Y₀-r) n + (7*e)*μThree r (Y₀-r) n := by
  rw [←splitTier]
  unfold budgetPoly stepPoly leadTier midTier
  congr 1 <;> ring

theorem evenTiers (n : ℤ) :
    μOne 0 (2*n) n + μOne 1 (2*n-1) n = 60*n*(n+1)^2*(n+2) ∧
    μTwo 0 (2*n) n + μTwo 1 (2*n-1) n = 12*n*(n+1)*(n+2)*(4*n^2+3*n-2) ∧
    μThree 0 (2*n) n + μThree 1 (2*n-1) n = 2*n*(n-1)*(n+1)*(n+2)*(8*n^2+8*n-3) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

theorem oddTiers (n : ℤ) :
    μOne 0 (2*n+1) (n+1) + μOne 1 (2*n) n = 30*(n+1)*(n+2)*(2*n^2+6*n+3) ∧
    μTwo 0 (2*n+1) (n+1) + μTwo 1 (2*n) n = 12*n*(n+1)*(n+2)*(4*n^2+13*n+8) ∧
    μThree 0 (2*n+1) (n+1) + μThree 1 (2*n) n = 2*n*(n+1)^2*(n+2)*(8*n^2+16*n-9) := by
  unfold μOne μTwo μThree quinticSum quadraticSum
  refine ⟨?_,?_,?_⟩ <;> ring

def binomialTotals (y : ℕ) : ℕ × ℕ × ℕ :=
  let n := y/2
  match Nat.beq (y%2) 0 with
  | true =>
    let n2 := n*n
    let p := n*(n+1)*(n+2)
    (60*p*(n+1),12*p*(4*n2+3*n-2),2*(n-1)*p*(8*n2+8*n-3))
  | false =>
    let n2 := n*n
    let p := (n+1)*(n+2)
    (30*p*(2*n2+6*n+3),12*n*p*(4*n2+13*n+8),2*n*(n+1)*p*(8*n2+16*n-9))

theorem binomialTotals_eq (y : ℕ) :
    μOne 0 y ((↑((y+1)/2:ℕ))) + μOne 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).1 ∧
    μTwo 0 y ((↑((y+1)/2:ℕ))) + μTwo 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.1 ∧
    μThree 0 y ((↑((y+1)/2:ℕ))) + μThree 1 ((y:ℤ)-1) (↑(y/2)) = ↑(binomialTotals y).2.2 := by
  unfold binomialTotals
  generalize hn : y/2=n
  by_cases he : y%2=0
  · have hb : Nat.beq (y%2) 0 = true := Nat.beq_eq.mpr he
    rw [hb,show (y+1)/2=n by omega,show (y:ℤ)=2*(n:ℤ) by omega]
    obtain ⟨h₁,h₂,h₃⟩ := evenTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      dsimp only
      have hs1 : 1 ≤ n+1 := by omega
      have hs2 : 2 ≤ 4*((n+1)*(n+1))+3*(n+1) := by nlinarith
      have hs3 : 3 ≤ 8*((n+1)*(n+1))+8*(n+1) := by nlinarith
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hs1,Nat.cast_sub hs2,Nat.cast_sub hs3]
      push_cast
      refine ⟨by ring, by ring, by ring⟩
  · have hb : Nat.beq (y%2) 0 = false := by
      cases hq : Nat.beq (y%2) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hq) he
    rw [hb,show (y+1)/2=n+1 by omega,show (y:ℤ)=2*(n:ℤ)+1 by omega,
      Int.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    obtain ⟨h₁,h₂,h₃⟩ := oddTiers n
    rw [h₁,h₂,h₃]
    cases n with
    | zero => norm_num
    | succ n =>
      dsimp only
      have hs9 : 9 ≤ 8*((n+1)*(n+1))+16*(n+1) := by nlinarith
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hs9]
      push_cast
      refine ⟨by ring, by ring, by ring⟩

def fastRows (a w y c d h e : ℕ) :=
  if y=0 then 0 else
  let x := a+y-w
  let (u,v,t) := binomialTotals y
  ((2*(c+d*a+h*(w+1))+e*x*x)*u + (2*h+4*e)*v + 7*e*t -
    ((2*h*y+e*x)*u + (d+3*e*x)*v))/360

def fastRows4 (a w y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match y with
  | 0 => (0, 0, 0, 0)
  | _ =>
    let x := a+y-w
    match binomialTotals y with
    | (u, v, t) =>
      ((2*u)/360,
       (2*a*u - v)/360,
       (2*(w+1)*u + 2*v - 2*y*u)/360,
       (x*x*u + 4*v + 7*t - (x*u + 3*x*v))/360)

theorem fastRows4_eq (a w y : ℕ) :
    fastRows4 a w y =
    (fastRows a w y 1 0 0 0, fastRows a w y 0 1 0 0,
     fastRows a w y 0 0 1 0, fastRows a w y 0 0 0 1) := by
  cases y with
  | zero => rfl
  | succ y =>
    simp only [fastRows4, fastRows, Nat.succ_ne_zero, ↓reduceIte]
    rcases binomialTotals (y+1) with ⟨u, v, t⟩
    simp only [Prod.mk.injEq, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      Nat.one_mul, Nat.mul_one, Nat.sub_zero]

theorem tier_sum (a w y c d h e : ℕ) :
    edgeMoment a w y c d h e 0 + edgeMoment a w y c d h e 1 =
    leadTier a w y c d h e * ↑(binomialTotals y).1 +
    midTier a w y d h e * ↑(binomialTotals y).2.1 + (7*(e:ℤ))*↑(binomialTotals y).2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := binomialTotals_eq y
  unfold edgeMoment
  dsimp only
  rw [tier_formula,tier_formula,←h₁,←h₂,←h₃]
  rw [Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_one,sub_zero]
  ring

theorem packed_eq {a w : ℕ} (ha : w≤a) (y c d h e : ℕ) :
    fastRows a w y c d h e = sumByParity a w y c d h e := by
  unfold fastRows sumByParity
  rw [tier_sum]
  split
  · subst y
    norm_num [binomialTotals]
  · dsimp only
    have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
    rw [sub]
    congr 2
    unfold leadTier midTier
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show w≤a+y by omega)]
    push_cast
    ring

theorem fastRows_eq (ha : 2*w ≤ a) (hw : 2*Y₀ ≤ w) (c d h e : ℕ) :
    fastRows a w Y₀ c d h e = sumRows a w Y₀ (item c d h e) := by
  rw [packed_eq (by omega : w≤a),sumByParity_eq ha hw]

end Aster71.Bevel
end
end
end BevelTotals
end AgMerge_BevelMoment

section AgMerge_BevelSpan
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


theorem chunk_zero {f : ℕ → ℕ} (n l : ℕ) (he : ∀ k, l ≤ k → f k = 0) :
    (∑ k ∈ range n,f k) = ∑ k ∈ range (min n l), f k := by
  symm
  apply sum_subset (range_mono (min_le_left ..))
  intro i hi h
  rw [mem_range] at hi h
  exact he i (by omega)

theorem pen_poly {k₀ : ℕ} (h : v*k₀ ≤ t/4) :
    (pen (t-4*(v*k₀)):ℤ) = ((t/4:ℕ)+1 : ℤ)*↑(t-2*(t/4)) +
      (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1 : ℤ)))*(k₀:ℤ) + (2*(v:ℤ)^2)*(k₀:ℤ)^2 := by
  unfold pen
  rw [show (t-4*(v*k₀))/4=t/4-v*k₀ by omega]
  have hq : 2*(v*k₀) ≤ t-2*(t/4) := by omega
  rw [show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem weight_poly (r k₀ : ℕ) :
    (weightRow (4*k₀+r):ℤ) =
      ↑(r/2+1)*↑((r+1)/2+1) + (2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ) + 4*(k₀:ℤ)^2 := by
  unfold weightRow
  rw [show (4*k₀+r)/2=2*k₀+r/2 by omega,show (4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
  push_cast
  ring

def polyRow (n v x r : ℕ) :=
  let t := x-v*r
  let q : ℤ := ↑(t/4)
  let a : ℤ := ↑(r/2+1)
  let b : ℤ := ↑((r+1)/2+1)
  let d : ℤ := ↑(t-2*(t/4))
  quadraticSum (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
    (↑(min ((n+3-r)/4) (t/4/v+1)))

theorem chunk_exact (hv : 0<v) (n x r : ℕ) :
    60*(chunk (fun j => weightRow j*pen (x-v*j)) n r:ℤ) = polyRow n v x r := by
  let t := x-v*r
  have step (i : ℕ) : x-v*(4*i+r)=t-4*(v*i) := by
    unfold t
    rw [Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
  unfold chunk
  rw [chunk_zero _ (t/4/v+1)]
  · unfold polyRow
    dsimp only
    rw [←quadratic_sum,Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have ht : i*v ≤ t/4 := (Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
    rw [mul_comm] at ht
    rw [Nat.cast_mul,weight_poly,step,pen_poly ht]
  · intro i hi
    have ht : t/4 < i*v := (Nat.div_lt_iff_lt_mul hv).mp (by omega)
    rw [mul_comm] at ht
    dsimp only
    rw [step,show t-4*(v*i)=0 by omega]
    simp [pen]

/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
private theorem bs_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem bs_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem bs_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem bs_div (a b : ℕ) : Nat.div a b = a / b := rfl

@[inline] private def bsMin (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

private theorem bsMin_eq (x y : ℕ) : bsMin x y = min x y := by
  dsimp only [bsMin]
  cases h : Nat.ble x y
  · rw [min_eq_right]
    exact Nat.le_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
  · rw [min_eq_left (Nat.ble_eq.mp h)]

def rowNumerator (a b c d e f n : ℕ) : ℕ :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  Nat.sub
    (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.mul (Nat.mul 60 n) a) d)
      (Nat.mul (Nat.mul (Nat.mul 30 s) b) d))
      (Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))))
      (Nat.mul (Nat.mul g b) f))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f))
    (Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c)))

theorem rowNumerator_eq (a b c d e f n : ℕ) :
    rowNumerator a b c d e f n =
    (quadraticSum a b c d (-(e:ℤ)) f n).toNat := by
  have sub (x y : ℕ) : x-y=((x:ℤ)-y).toNat := by omega
  unfold rowNumerator
  dsimp only
  simp only [bs_add, bs_sub, bs_mul, bs_div]
  rw [sub]
  congr 1
  unfold quadraticSum
  match n with
  | 0 => simp
  | 1 => push_cast; ring
  | n+2 =>
    have hp : 1≤3*((n+2)*(n+2-1)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
      Nat.cast_sub (show 1≤n+2 by omega)]
    push_cast
    ring

def ticketRow (n v x r : ℕ) :=
  let t := x-v*r
  let q := t/4
  let a := r/2+1
  let b := (r+1)/2+1
  let d := t-2*q
  rowNumerator (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
    (min ((n+3-r)/4) (q/v+1))

theorem ticketRow_eq (n v x r : ℕ) : ticketRow n v x r = (polyRow n v x r).toNat := by
  unfold ticketRow polyRow
  dsimp only
  rw [rowNumerator_eq]
  push_cast
  rw [neg_mul]

@[inline] private def ticketRow1 (n x r ab b2 : ℕ) : ℕ :=
  let t := Nat.sub x r
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  rowNumerator ab b2 4 (Nat.mul q1 d) (Nat.add d (Nat.mul 2 q1)) 2
    (bsMin (Nat.div (Nat.sub (Nat.add n 3) r) 4) q1)

@[inline] private def ticketRow2 (n x r ab b2 : ℕ) : ℕ :=
  let t := Nat.sub x (Nat.mul 2 r)
  let q := Nat.div t 4
  let d := Nat.sub t (Nat.mul 2 q)
  let q1 := Nat.add q 1
  rowNumerator ab b2 4 (Nat.mul q1 d) (Nat.mul 2 (Nat.add d (Nat.mul 2 q1))) 8
    (bsMin (Nat.div (Nat.sub (Nat.add n 3) r) 4) (Nat.add (Nat.div q 2) 1))

private theorem ticketRow1_eq (n x r ab b2 : ℕ)
    (hab : (r / 2 + 1) * ((r + 1) / 2 + 1) = ab)
    (hb2 : 2 * ((r / 2 + 1) + ((r + 1) / 2 + 1)) = b2) :
    ticketRow1 n x r ab b2 = ticketRow n 1 x r := by
  unfold ticketRow1 ticketRow
  dsimp only
  simp only [bs_add, bs_sub, bs_mul, bs_div, bsMin_eq, Nat.one_mul, Nat.div_one, hab, hb2]
  rfl

private theorem ticketRow2_eq (n x r ab b2 : ℕ)
    (hab : (r / 2 + 1) * ((r + 1) / 2 + 1) = ab)
    (hb2 : 2 * ((r / 2 + 1) + ((r + 1) / 2 + 1)) = b2) :
    ticketRow2 n x r ab b2 = ticketRow n 2 x r := by
  unfold ticketRow2 ticketRow
  dsimp only
  simp only [bs_add, bs_sub, bs_mul, bs_div, bsMin_eq, hab, hb2]
  rfl

def fastSpan (n v x : ℕ) :=
  ((ticketRow n v x 0 + ticketRow n v x 2) + (ticketRow n v x 1 + ticketRow n v x 3)) / 60

theorem fastSpan_eq (hv : 0<v) (n x : ℕ) : fastSpan n v x = spanCharge n v x := by
  unfold fastSpan spanCharge
  simp only [ticketRow_eq,←chunk_exact hv]
  rw [fours]
  omega

def fastSpan1 (n x : ℕ) : ℕ :=
  Nat.div (Nat.add
    (Nat.add (ticketRow1 n x 0 1 4) (ticketRow1 n x 2 4 8))
    (Nat.add (ticketRow1 n x 1 2 6) (ticketRow1 n x 3 6 10))) 60

def fastSpan2 (n x : ℕ) : ℕ :=
  Nat.div (Nat.add
    (Nat.add (ticketRow2 n x 0 1 4) (ticketRow2 n x 2 4 8))
    (Nat.add (ticketRow2 n x 1 2 6) (ticketRow2 n x 3 6 10))) 60

private theorem fastSpan1_eq (n x : ℕ) : fastSpan1 n x = fastSpan n 1 x := by
  unfold fastSpan1 fastSpan
  simp only [bs_add, bs_div]
  rw [ticketRow1_eq _ _ 0 1 4 rfl rfl, ticketRow1_eq _ _ 1 2 6 rfl rfl,
      ticketRow1_eq _ _ 2 4 8 rfl rfl, ticketRow1_eq _ _ 3 6 10 rfl rfl]

private theorem fastSpan2_eq (n x : ℕ) : fastSpan2 n x = fastSpan n 2 x := by
  unfold fastSpan2 fastSpan
  simp only [bs_add, bs_div]
  rw [ticketRow2_eq _ _ 0 1 4 rfl rfl, ticketRow2_eq _ _ 1 2 6 rfl rfl,
      ticketRow2_eq _ _ 2 4 8 rfl rfl, ticketRow2_eq _ _ 3 6 10 rfl rfl]

def fastLine (a w y m : ℕ) :=
  let a1 := Nat.add a 1
  let mw := Nat.add m w
  Nat.sub (fastSpan2 y (Nat.sub (Nat.add mw y) a1)) (fastSpan1 y (Nat.sub mw a1))

theorem fastLine_eq (a w y m : ℕ) : fastLine a w y m = baseLine a w y m := by
  unfold fastLine
  dsimp only
  rw [bs_sub, fastSpan2_eq, fastSpan1_eq, bs_sub, bs_sub, bs_add, bs_add, bs_add]
  rw [fastSpan_eq (by decide : 0<2), fastSpan_eq (by decide : 0<1), ←line_eq,
    Nat.add_sub_cancel]

end Aster71.Bevel
end
end
end AgMerge_BevelSpan

section AgMerge_BevelLedger
set_option autoImplicit false

section BevelLedger
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Biv Banner
variable {Y₀ : ℕ}

theorem edge_area (hp : w≤2*p+1) (hz : w≤z) (a : ℕ) :
    Hinge.pool a w z p = Contact.entries a w w := by
  rw [wide_pool hp,wide_entries hz]

theorem poles_full (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z) :
    DoubleCut.poles a w z p = poleBox a w := by
  let D₀ := (Polynomial.X : Polynomial ℚ)
  have hd : D₀.natDegree=1 := Polynomial.natDegree_X
  have hd' : 0<D₀.natDegree := hd.symm ▸ Nat.zero_lt_one
  have h₀ := DoubleCut.exact_rank hd' (show a≤a from le_rfl) le_rfl w z p
  have h₁ := Banner.full_rank hd' ha (show a≤a from le_rfl) le_rfl
  have he : DoubleCut.cell ℚ a w z p=box ℚ a w w := by
    rw [DoubleCut.cell,edge_area hp hz];rfl
  have hr : DoubleCut.poleImg D₀ a a w z p a=Banner.poleImage D₀ a a w a := by
    rw [DoubleCut.poleImg,DoubleCut.shelf,he];rfl
  rw [hr,DoubleCut.degree,DoubleCut.depth,DoubleCut.count,edge_area hp hz,hd] at h₀
  rw [degBox,derBox,sizeBox,hd] at h₁
  omega

inductive Model (a w z p : ℕ) : Prop
  | plain (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z)
  | cropped (hp : w≤2*p+1) (hf : Clipped.Fits a w z)
  | both (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z)

def baseCount (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then massFast a w else Clipped.massC a w z
  else DoubleCut.fastCount a w z p

theorem baseCount_eq (h : Model a w z p) : baseCount a w z p = DoubleCut.count a w z p := by
  unfold baseCount
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.count,edge_area hp hz,←mass_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.massC,←DoubleCut.core_count,
      DoubleCut.count,DoubleCut.count,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_count,hf.massC]
    rw [if_neg he,DoubleCut.fastCount_eq hp hk hw hf]

def baseDegree (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then degFast a w else Clipped.fullC a w z
  else DoubleCut.fastDegree a w z p

theorem baseDegree_eq (h : Model a w z p) : baseDegree a w z p = DoubleCut.degree a w z p := by
  unfold baseDegree
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.degree,edge_area hp hz,←deg_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.fullC,←DoubleCut.core_degree,
      DoubleCut.degree,DoubleCut.degree,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_degree,hf.fullC]
    rw [if_neg he,DoubleCut.fastDegree_eq hp hk hw hf]

def baseDepth (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then derFast a w else Clipped.partC a w z
  else DoubleCut.fastDepth a w z p

theorem baseDepth_eq (h : Model a w z p) : baseDepth a w z p = DoubleCut.depth a w z p := by
  unfold baseDepth
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.depth,edge_area hp hz,←der_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.partC,←DoubleCut.core_depth,
      DoubleCut.depth,DoubleCut.depth,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_depth,hf.partC]
    rw [if_neg he,DoubleCut.fastDepth_eq hp hk hw hf]

def basePoles (a w z p : ℕ) :=
  if w≤2*p+1 then
    if w≤z then poleFast a w else Clipped.extraC a w z
  else DoubleCut.fastPoles a w z p

theorem basePoles_eq (h : Model a w z p) : basePoles a w z p = DoubleCut.poles a w z p := by
  unfold basePoles
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [poles_full ha hp hz,pole_fast ha]
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.extraC,←DoubleCut.core_poles hf,
      DoubleCut.poles,DoubleCut.poles,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_poles hf,hf.extraC]
    rw [if_neg he,DoubleCut.fastPoles_eq hp hk hw hf]


end Aster71.Bevel
end
end
end BevelLedger

section BevelActual
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

theorem tiles_eq (a w z p L : ℕ) :
    tiles a w z p L = tiles a w z p (a+w-(a+w-L)) := by
  ext x
  rw [tile,tile,ord_eq]
  omega

theorem first_eq (x : Shape) : x.degree-(x 1+x 2+x 3) = x 0 := by
  rw [deg_eq]
  omega

def valueCount (a w z p L : ℕ) :=
  baseCount a w z p - fastRows a w (a+w-L) 1 0 0 0

theorem valueCount_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueCount a w z p L = count a w z p L := by
  have he := loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega

def valueDegree (a w z p L : ℕ) :=
  baseDegree a w z p - fastRows a w (a+w-L) 0 1 0 0

theorem valueDegree_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDegree a w z p L = degree a w z p L := by
  have he := loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega

def valueDepth (a w z p L : ℕ) :=
  baseDepth a w z p - fastRows a w (a+w-L) 0 0 1 0

theorem valueDepth_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDepth a w z p L = depth a w z p L := by
  have he := loss_eq hf (item 0 0 1 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDepth,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 1 0)
  omega

def valuePoles (a w z p L : ℕ) :=
  basePoles a w z p - fastRows a w (a+w-L) 0 0 0 1

theorem valuePoles_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valuePoles a w z p L = poles a w z p L := by
  have he := loss_eq hf (item 0 0 0 1)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valuePoles,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 0 1)
  omega


end Aster71.Bevel
end
end
end BevelActual
end AgMerge_BevelLedger

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked : trials.all checkProjection = true := by decide +kernel
private def primary0g0 : List (List Window) := [
  [⟨16,30,600,1160,706992712,1,1⟩,⟨31,92,1200,3640,1250043910,1,1⟩],
  [⟨12,15,440,560,387239540,1,1⟩,⟨16,92,600,3640,1751856586,1,1⟩],
  [⟨7,32,240,1240,1321936276,1,1⟩,⟨33,92,1280,3640,2257935574,1,1⟩],
  [⟨2,30,231,1160,1872953519,1,1⟩,⟨31,92,1200,3640,2771396133,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 7 3 primary0g0 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,70,297,2760,3417135011,1,1⟩,⟨71,92,2800,3640,3294571940,1,1⟩],
  [⟨3,88,363,3480,4467408380,1,1⟩,⟨89,92,3520,3640,3829470921,1,1⟩],
  [⟨3,92,429,3640,5227466951,1,1⟩],
  [⟨4,92,495,3640,5900473885,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 11 7 primary0g4 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,92,561,3640,6593452068,1,1⟩],
  [⟨4,92,627,3640,7308079908,1,1⟩],
  [⟨5,92,693,3640,8045895057,1,1⟩],
  [⟨5,92,759,3640,8808299885,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 15 11 primary0g8 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,92,825,3640,9596566923,1,1⟩],
  [⟨6,92,891,3640,10411844651,1,1⟩],
  [⟨6,92,957,3640,11255163704,1,1⟩],
  [⟨6,92,1023,3640,12127443412,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 19 15 primary0g12 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,92,1089,3640,13029498575,1,1⟩],
  [⟨7,92,1155,3640,13962046312,1,1⟩],
  [⟨7,92,1221,3640,14925712883,1,1⟩],
  [⟨8,92,1287,3640,15921040361,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 23 19 primary0g16 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,89,1353,3520,16565669495,1,1⟩,⟨90,92,3560,3640,14194043538,1,1⟩],
  [⟨8,84,1419,3320,16902137680,1,1⟩,⟨85,92,3360,3640,15081749024,1,1⟩],
  [⟨9,84,1485,3320,17908943501,1,1⟩,⟨85,92,3360,3640,15996961541,1,1⟩],
  [⟨9,80,1551,3160,18299998715,1,1⟩,⟨81,92,3200,3640,16939904402,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 27 23 primary0g20 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,83,1617,3280,19837603329,1,1⟩,⟨84,92,3320,3640,17910754645,1,1⟩],
  [⟨10,92,1683,3640,22579191042,1,1⟩],
  [⟨10,92,1749,3640,23805523541,1,1⟩],
  [⟨10,92,1815,3640,25065526730,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 31 27 primary0g24 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,92,1881,3640,26359234186,1,1⟩],
  [⟨11,92,1947,3640,27686644060,1,1⟩],
  [⟨11,92,2013,3640,29047722045,1,1⟩],
  [⟨12,92,2079,3640,30442404057,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 35 31 primary0g28 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,92,2145,3640,31870598661,1,1⟩],
  [⟨12,92,2211,3640,33332189247,1,1⟩],
  [⟨13,92,2277,3640,34827035997,1,1⟩],
  [⟨13,92,2343,3640,36354977645,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 39 35 primary0g32 = true := by decide +kernel
def primary0 : List (List Window) := (primary0g0++(primary0g4++(primary0g8++(primary0g12++(primary0g16++(primary0g20++(primary0g24++(primary0g28++(primary0g32++[])))))))))
private def primary1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 7 3 primary1g0 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 11 7 primary1g4 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 15 11 primary1g8 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨7,46,0,0,0,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 20 15 primary1g12 = true := by decide +kernel
def primary1 : List (List Window) := (primary1g0++(primary1g4++(primary1g8++(primary1g12++[]))))
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin primary0g0_ok (scanJoin primary0g4_ok (scanJoin primary0g8_ok (scanJoin primary0g12_ok (scanJoin primary0g16_ok (scanJoin primary0g20_ok (scanJoin primary0g24_ok (scanJoin primary0g28_ok (scanJoin primary0g32_ok (by decide +kernel))))))))))⟩,(scanJoin primary1g0_ok (scanJoin primary1g4_ok (scanJoin primary1g8_ok (scanJoin primary1g12_ok (by decide +kernel)))))⟩
private def backup0g0 : List (List Window) := [
  [⟨1,12,33,440,131230202,4,1⟩,⟨13,90,480,3560,558518532,1,1⟩],
  [⟨2,75,99,2960,858172574,4,1⟩,⟨76,90,3000,3560,789620931,1,1⟩],
  [⟨2,90,165,3560,1231801133,4,1⟩],
  [⟨2,90,231,3560,1538863340,4,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 7 3 backup0g0 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,90,297,3560,1868228817,4,1⟩],
  [⟨3,90,363,3560,2223385198,4,1⟩],
  [⟨3,90,429,3560,2607205881,4,1⟩],
  [⟨4,90,495,3560,3022021183,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 11 7 backup0g4 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,90,561,3560,3469690266,4,1⟩],
  [⟨4,90,627,3560,3951672611,4,1⟩],
  [⟨5,90,693,3560,4469095172,4,1⟩],
  [⟨5,90,759,3560,5022812330,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 15 11 backup0g8 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,90,825,3560,5613457411,5,1⟩],
  [⟨6,90,891,3560,6241485684,5,1⟩],
  [⟨6,87,957,3440,6719343939,5,1⟩,⟨88,90,3480,3560,5784657810,1,1⟩],
  [⟨6,81,1023,3200,6976418148,5,1⟩,⟨82,90,3240,3560,6373924021,1,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 19 15 backup0g12 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,81,1089,3200,7643346131,5,1⟩,⟨82,90,3240,3560,6995013992,1,1⟩],
  [⟨7,77,1155,3040,7992912885,5,1⟩,⟨78,90,3080,3560,7647954510,1,1⟩],
  [⟨7,73,1221,2880,8301313615,5,1⟩,⟨74,90,2920,3560,8332722301,1,1⟩],
  [⟨8,75,1287,2960,9203894737,5,1⟩,⟨76,90,3000,3560,9049253395,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 23 19 backup0g16 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,72,1353,2840,9590998789,6,1⟩,⟨73,90,2880,3560,9797450521,1,1⟩],
  [⟨8,71,1419,2800,10199242228,6,1⟩,⟨72,90,2840,3560,10577188931,1,1⟩],
  [⟨9,76,1485,3000,11648904608,6,1⟩,⟨77,90,3040,3560,11388321017,1,1⟩],
  [⟨9,78,1551,3080,12791085519,7,1⟩,⟨79,90,3120,3560,12230679967,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 27 23 backup0g20 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,77,1617,3040,13522237782,7,1⟩,⟨78,90,3080,3560,13104082663,1,1⟩],
  [⟨10,80,1683,3160,14963630781,8,1⟩,⟨81,90,3200,3560,14008331999,1,1⟩],
  [⟨10,76,1749,3000,15187394308,8,1⟩,⟨77,90,3040,3560,14943218724,1,1⟩],
  [⟨10,73,1815,2880,15534809733,9,1⟩,⟨74,90,2920,3560,15908522929,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 31 27 backup0g24 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,72,1881,2840,16260596761,10,1⟩,⟨73,90,2880,3560,16904015229,1,1⟩],
  [⟨11,65,1947,2560,15585785217,10,1⟩,⟨66,90,2600,3560,18526288109,1,1⟩],
  [⟨11,56,2013,2200,14222921100,11,1⟩,⟨57,90,2240,3560,21489405247,1,1⟩],
  [⟨12,47,2079,2079,13531891071,12,1⟩,⟨48,90,2079,3560,23963767443,1,1⟩],
  [⟨12,17,2145,2145,10985142457,13,9⟩,⟨18,70,2145,2760,19677673048,14,1⟩,⟨71,90,2800,3560,22138436722,1,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 36 31 backup0g28 = true := by decide +kernel
def backup0 : List (List Window) := (backup0g0++(backup0g4++(backup0g8++(backup0g12++(backup0g16++(backup0g20++(backup0g24++(backup0g28++[]))))))))
private def backup1g0 : List (List Window) := [
  [⟨1,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 7 3 backup1g0 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,45,0,0,0,0,0⟩],
  [⟨3,45,0,0,0,0,0⟩],
  [⟨3,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 11 7 backup1g4 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩],
  [⟨5,45,0,0,0,0,0⟩],
  [⟨5,45,0,0,0,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 15 11 backup1g8 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,45,0,0,0,0,0⟩],
  [⟨6,45,891,1760,2864846937,4,1⟩],
  [⟨6,45,957,1760,3124134828,1,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 18 15 backup1g12 = true := by decide +kernel
def backup1 : List (List Window) := (backup1g0++(backup1g4++(backup1g8++(backup1g12++[]))))
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin backup0g0_ok (scanJoin backup0g4_ok (scanJoin backup0g8_ok (scanJoin backup0g12_ok (scanJoin backup0g16_ok (scanJoin backup0g20_ok (scanJoin backup0g24_ok (scanJoin backup0g28_ok (by decide +kernel)))))))))⟩,(scanJoin backup1g0_ok (scanJoin backup1g4_ok (scanJoin backup1g8_ok (scanJoin backup1g12_ok (by decide +kernel)))))⟩
private def corner0g0 : List (List Window) := [
  [⟨1,19,33,720,230456739,4,1⟩,⟨20,83,760,3280,411728761,1,1⟩],
  [⟨2,83,99,3280,699401396,1,1⟩],
  [⟨2,83,165,3280,922179128,1,1⟩],
  [⟨2,83,231,3280,1165187201,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 7 3 corner0g0 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,83,297,3280,1432549100,1,1⟩],
  [⟨3,83,363,3280,1727489160,1,1⟩],
  [⟨3,83,429,3280,2052471897,4,1⟩],
  [⟨4,83,495,3280,2409336830,4,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 11 7 corner0g4 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,83,561,3280,2799425313,4,1⟩],
  [⟨4,83,627,3280,3223691325,4,1⟩],
  [⟨5,83,693,3280,3682792646,4,1⟩],
  [⟨5,83,759,3280,4177162791,4,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 15 11 corner0g8 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,83,825,3280,4707066198,4,1⟩],
  [⟨6,83,891,3280,5272639820,4,1⟩],
  [⟨6,83,957,3280,5873924127,5,1⟩],
  [⟨6,83,1023,3280,6510886103,5,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 19 15 corner0g12 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,83,1089,3280,7183436272,5,1⟩],
  [⟨7,83,1155,3280,7891441318,5,1⟩],
  [⟨7,83,1221,3280,8634733451,5,1⟩],
  [⟨8,83,1287,3280,9413117407,6,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 23 19 corner0g16 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,83,1353,3280,10226375679,6,1⟩],
  [⟨8,83,1419,3280,11074272466,6,1⟩],
  [⟨9,83,1485,3280,11956556652,6,1⟩],
  [⟨9,83,1551,3280,12872964077,7,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 27 23 corner0g20 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,83,1617,3280,13823219267,7,1⟩],
  [⟨10,83,1683,3280,14807036761,7,1⟩],
  [⟨10,83,1749,3280,15824122134,8,1⟩],
  [⟨10,83,1815,3280,16874172777,8,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 31 27 corner0g24 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,83,1881,3280,17956878510,9,1⟩],
  [⟨11,83,1947,3280,19071922042,9,5⟩],
  [⟨11,83,2013,3280,20218979333,10,5⟩],
  [⟨12,83,2079,3280,21397719864,11,5⟩]]
private theorem corner0g28_ok : scanChunk corner false 35 31 corner0g28 = true := by decide +kernel
def corner0 : List (List Window) := (corner0g0++(corner0g4++(corner0g8++(corner0g12++(corner0g16++(corner0g20++(corner0g24++(corner0g28++[]))))))))
private def corner1g0 : List (List Window) := [
  [⟨1,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 7 3 corner1g0 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,0,0,0,0,0⟩],
  [⟨3,41,0,0,0,0,0⟩],
  [⟨3,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 11 7 corner1g4 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩],
  [⟨5,41,693,1600,1679410869,1,1⟩],
  [⟨5,41,759,1600,1869817137,1,1⟩]]
private theorem corner1g8_ok : scanChunk corner true 15 11 corner1g8 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,41,825,1600,2070660478,1,1⟩],
  [⟨6,41,891,1600,2282009424,1,1⟩],
  [⟨6,41,957,1600,2503875504,1,1⟩]]
private theorem corner1g12_ok : scanChunk corner true 18 15 corner1g12 = true := by decide +kernel
def corner1 : List (List Window) := (corner1g0++(corner1g4++(corner1g8++(corner1g12++[]))))
theorem scan_corner : scans corner corner0 corner1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin corner0g0_ok (scanJoin corner0g4_ok (scanJoin corner0g8_ok (scanJoin corner0g12_ok (scanJoin corner0g16_ok (scanJoin corner0g20_ok (scanJoin corner0g24_ok (scanJoin corner0g28_ok (by decide +kernel)))))))))⟩,(scanJoin corner1g0_ok (scanJoin corner1g4_ok (scanJoin corner1g8_ok (scanJoin corner1g12_ok (by decide +kernel)))))⟩

private def sixth0g0 : List (List Window) := [
  [⟨16,31,600,1200,1792696140,1,1⟩,⟨32,92,1240,3640,3115631370,1,1⟩],
  [⟨12,44,440,1720,1672505808,1,1⟩,⟨45,92,1760,3640,4357836433,1,1⟩],
  [⟨6,15,200,560,1353261223,1,1⟩,⟨16,92,600,3640,5599298620,1,1⟩],
  [⟨2,44,231,1720,5643138755,1,1⟩,⟨45,92,1760,3640,6843672829,1,1⟩]]
private theorem sixth0g0_ok : scanChunk sixth false 7 3 sixth0g0 = true := by decide +kernel
private def sixth0g4 : List (List Window) := [
  [⟨3,92,297,3640,9663324500,1,1⟩],
  [⟨3,92,363,3640,11162193822,1,1⟩],
  [⟨3,92,429,3640,12669570680,1,1⟩],
  [⟨4,92,495,3640,14186523211,1,1⟩]]
private theorem sixth0g4_ok : scanChunk sixth false 11 7 sixth0g4 = true := by decide +kernel
private def sixth0g8 : List (List Window) := [
  [⟨4,92,561,3640,15714022919,1,1⟩],
  [⟨4,92,627,3640,17252975278,1,1⟩],
  [⟨5,92,693,3640,18804235454,1,1⟩],
  [⟨5,92,759,3640,20368616879,1,1⟩]]
private theorem sixth0g8_ok : scanChunk sixth false 15 11 sixth0g8 = true := by decide +kernel
private def sixth0g12 : List (List Window) := [
  [⟨5,92,825,3640,21946896159,1,1⟩],
  [⟨6,92,891,3640,23539815991,1,1⟩],
  [⟨6,92,957,3640,25148086980,1,1⟩],
  [⟨6,92,1023,3640,26772388802,1,1⟩]]
private theorem sixth0g12_ok : scanChunk sixth false 19 15 sixth0g12 = true := by decide +kernel
private def sixth0g16 : List (List Window) := [
  [⟨7,92,1089,3640,28413370995,1,1⟩],
  [⟨7,92,1155,3640,30071653540,1,1⟩],
  [⟨7,92,1221,3640,31747827304,1,1⟩],
  [⟨8,92,1287,3640,33442454425,1,1⟩]]
private theorem sixth0g16_ok : scanChunk sixth false 23 19 sixth0g16 = true := by decide +kernel
private def sixth0g20 : List (List Window) := [
  [⟨8,92,1353,3640,35156068655,1,1⟩],
  [⟨8,92,1419,3640,36889175705,1,1⟩],
  [⟨9,92,1485,3640,38642253581,1,1⟩],
  [⟨9,92,1551,3640,40415752935,1,1⟩]]
private theorem sixth0g20_ok : scanChunk sixth false 27 23 sixth0g20 = true := by decide +kernel
private def sixth0g24 : List (List Window) := [
  [⟨9,92,1617,3640,42210097436,1,1⟩],
  [⟨10,92,1683,3640,44025684152,1,1⟩],
  [⟨10,92,1749,3640,45862883950,1,1⟩],
  [⟨10,92,1815,3640,47722041918,1,1⟩]]
private theorem sixth0g24_ok : scanChunk sixth false 31 27 sixth0g24 = true := by decide +kernel
private def sixth0g28 : List (List Window) := [
  [⟨11,92,1881,3640,49603477796,1,1⟩],
  [⟨11,92,1947,3640,51507486426,1,1⟩],
  [⟨11,92,2013,3640,53434338209,1,1⟩],
  [⟨12,92,2079,3640,55384279580,1,1⟩]]
private theorem sixth0g28_ok : scanChunk sixth false 35 31 sixth0g28 = true := by decide +kernel
private def sixth0g32 : List (List Window) := [
  [⟨12,92,2145,3640,57357533479,1,1⟩],
  [⟨12,92,2211,3640,59354299838,1,1⟩],
  [⟨13,92,2277,3640,61374756064,1,1⟩],
  [⟨13,92,2343,3640,63419057527,1,1⟩]]
private theorem sixth0g32_ok : scanChunk sixth false 39 35 sixth0g32 = true := by decide +kernel
def sixth0 : List (List Window) := (sixth0g0++(sixth0g4++(sixth0g8++(sixth0g12++(sixth0g16++(sixth0g20++(sixth0g24++(sixth0g28++(sixth0g32++[])))))))))
private def sixth1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem sixth1g0_ok : scanChunk sixth true 7 3 sixth1g0 = true := by decide +kernel
private def sixth1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem sixth1g4_ok : scanChunk sixth true 11 7 sixth1g4 = true := by decide +kernel
private def sixth1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem sixth1g8_ok : scanChunk sixth true 15 11 sixth1g8 = true := by decide +kernel
private def sixth1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩],
  [⟨7,46,0,0,0,0,0⟩]]
private theorem sixth1g12_ok : scanChunk sixth true 20 15 sixth1g12 = true := by decide +kernel
def sixth1 : List (List Window) := (sixth1g0++(sixth1g4++(sixth1g8++(sixth1g12++[]))))
theorem scan_sixth : scans sixth sixth0 sixth1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin sixth0g0_ok (scanJoin sixth0g4_ok (scanJoin sixth0g8_ok (scanJoin sixth0g12_ok (scanJoin sixth0g16_ok (scanJoin sixth0g20_ok (scanJoin sixth0g24_ok (scanJoin sixth0g28_ok (scanJoin sixth0g32_ok (by decide +kernel))))))))))⟩,(scanJoin sixth1g0_ok (scanJoin sixth1g4_ok (scanJoin sixth1g8_ok (scanJoin sixth1g12_ok (by decide +kernel)))))⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner
  · exact verify_trial projection_checked hw scan_sixth

end Scalar7109.Tests
end

open Aster71

section

noncomputable section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

theorem sources : Contact.TwoSurpluses := by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [reserve_cost,linear_fast (by decide) (by decide)]
  decide +kernel

end Scalar7109.Biv
end
end

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

structure Plain (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  third_full : w ≤ z
  pair_full : w ≤ p
  bound : 3*m+5*Y₀ ≤ 3*a+w

/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : 0 < m → 3*(m+s)+8*J ≤ 4*W)
    (hp : W ≤ P) (hz : W ≤ Z₀) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ := hw he
  have h₄ : U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
    have h₀ : U+2*J ≤ W := by omega
    unfold Tickets.pairedGain Tickets.gain Tickets.limit
    dsimp only
    repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
    all_goals omega
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

theorem wide_split (hn : h+3*q ≤ 3*n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have ha := row_split (show h ≤ n+h by omega) (show q ≤ n+h by omega) e
  rw [sum_range_add,sum_range_add] at ha
  have hl : (∑ s ∈ range h, (h-level e (n+s))) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold level;omega
  have hr : (∑ s ∈ range h,spent e q h (n+s)) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold spent level
    split <;> omega
  rwa [hl,hr,add_zero,add_zero] at ha

theorem on_row (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.bound
  have h₁ := h.pair_full
  have h₂ := h.third_full
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) h₁ h₂]
  unfold height
  omega

theorem release_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

theorem point_sum (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.bound
  have hw := h.narrow
  have he := wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Plain a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Plain a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end Aster71.Bevel.Flat
end
end
