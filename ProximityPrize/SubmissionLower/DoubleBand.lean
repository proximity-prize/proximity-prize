import ProximityPrize.SubmissionLower.DoubleTangent
import ProximityPrize.SubmissionLower.CroppedReserve
set_option linter.all false
set_option Elab.async false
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
