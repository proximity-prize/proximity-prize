import ProximityPrize.SubmissionLower.BevelBend
import ProximityPrize.SubmissionLower.BevelGridTwo
import ProximityPrize.SubmissionLower.DoubleRowThree
import ProximityPrize.SubmissionLower.DoubleStrip
import ProximityPrize.SubmissionLower.Slateord7_9
set_option Elab.async false
set_option linter.all false


set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4

structure FrameBounds where
  degree : ℕ
  index : ℕ
  third : ℕ
  pair : ℕ
  slope : ℕ

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {F H : MvPolynomial Coord E}
  {A : FrameBounds} {ω : Coord → ℕ} {r t : ℕ} {x : Shape}

def FrameBounds.allows (A : FrameBounds) (F : MvPolynomial Coord E) : Prop :=
  F.totalDegree≤A.degree ∧ idx F≤A.index ∧ Clipped.endWeight F≤A.third ∧
    topPair F≤A.pair ∧ topSlope F≤A.slope

def FrameBounds.residual (A : FrameBounds) (H : MvPolynomial Coord E) : FrameBounds :=
  ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
    A.pair-topPair H,A.slope-topSlope H⟩

def FrameBounds.cells (A : FrameBounds) :=
  Bevel.tiles A.degree A.index A.third A.pair A.slope

def strip (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x<r)

def box (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  restrictSupport E (↑(strip A ω r) : Set Shape)

theorem mem_strip : x∈strip A ω r ↔
    x.degree≤A.degree ∧ ord x≤A.index ∧ Finsupp.weight Clipped.tag x≤A.third ∧
    Finsupp.weight DoubleCut.tag x≤A.pair ∧ Finsupp.weight Bevel.slope x≤A.slope ∧
    Finsupp.weight ω x<r := by
  rw [strip,mem_filter,FrameBounds.cells,Bevel.tile,Clipped.tag_eq,DoubleCut.tag_eq,Bevel.slope_eq]
  tauto

theorem mem_box : F∈box E A ω r ↔ ∀ x∈F.support,x∈strip A ω r :=
  mem_restrictSupport_iff E

theorem box_iff (hn : F≠0) :
    F∈box E A ω r ↔ A.allows F ∧ weightedTotalDegree ω F<r := by
  rw [mem_box]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight ω y)
    refine ⟨⟨Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.2.1⟩,?_⟩
    rw [weightedTotalDegree,hg]
    exact (mem_strip.mp (h x hx)).2.2.2.2.2
  rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
  exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
    (highest Bevel.slope F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩

theorem box_mono (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (box E A ω) := by
  intro r s hrs F hF
  exact mem_box.mpr fun x hx => by
    obtain ⟨hm,hn⟩ := (Finset.mem_filter.mp (mem_box.mp hF x hx))
    exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩

instance box_finite : Module.Finite E (box E A ω r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem box_size (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :
    finrank E (box E A ω r)=(strip A ω r).card := by
  rw [box,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

def view (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  (box E A ω r).map φ.toLinearMap

instance view_finite : Module.Finite E (view φ A ω r) := by
  unfold view
  infer_instance

theorem box_product (hh : H≠0) (ha : A.allows H) :
    H*F ∈ box E A ω r ↔ F ∈ box E (A.residual H) ω (r-weightedTotalDegree ω H) := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [box_iff (mul_ne_zero hh he),box_iff he]
  unfold FrameBounds.allows FrameBounds.residual at *
  simp only at *
  unfold idx Clipped.endWeight topPair topSlope at *
  rw [totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
    weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  omega

theorem box_kernel (hp : principal φ H) (hh : H≠0) (ha : A.allows H) :
    box E A ω r ⊓ LinearMap.ker φ.toLinearMap =
      (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E A ω r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(box_product hh ha).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩

theorem rank_sum (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (r : ℕ) :
    finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
      (strip A ω r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
    box_size,box_size] at hg
  exact hg

def row (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x+q=t)

theorem row_split (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :
    (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card := by
  have he : strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t := by
    ext x
    by_cases hx : x ∈ A.cells <;> simp [row,strip,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_mono (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (view φ A ω) := fun _ _ hrs => Submodule.map_mono (box_mono E A ω hrs)

theorem view_start (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    view φ A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
  rw [hz,map_zero]
  exact zero_mem _

def increment (A B : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  (row A ω 0 t).card-(row B ω q t).card

theorem view_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    finrank E (view φ A ω (t+1)) = finrank E (view φ A ω t)+
      increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  unfold increment
  omega

theorem row_order (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    (row (A.residual H) ω (weightedTotalDegree ω H) t).card ≤ (row A ω 0 t).card := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  omega

def roof (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) (t : ℕ) :=
  Banner.palette l (view φ A ω t)

theorem roof_mono (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (roof φ l A ω) := fun _ _ ht => palette_mono le_rfl (view_mono φ A ω ht)

theorem roof_start (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    roof φ l A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roof,view_start] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finite {l : ℕ} : Module.Finite E (roof φ l A ω t) := palette_finite

theorem roof_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (l t : ℕ) :
    finrank E (roof φ l A ω (t+1)) = finrank E (roof φ l A ω t)+
      (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  rw [roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000

namespace Aster71.SlopeTrim
open Finset
open scoped Classical

def omitted (m y : ℕ) :=
  let n := min (m+1) y
  n*(2*y+1-n)/2

theorem twice_omit (m y : ℕ) :
    2*(∑ j ∈ range (m+1),(y-(m-j))) =
      min (m+1) y*(2*y+1-min (m+1) y) := by
  let n := min (m+1) y
  have href : ∑ j ∈ range (m+1),(y-(m-j))=∑ j ∈ range (m+1),(y-j) := by
    simpa using sum_range_reflect (fun j => y-j) (m+1)
  rw [href]
  have hs : ∑ j ∈ range (m+1),(y-j)=∑ j ∈ range n,(y-j) := by
    symm
    refine sum_subset (range_mono (min_le_left ..)) ?_
    intro j hj hn
    simp only [mem_range,not_lt,n] at hj hn
    omega
  rw [hs]
  exact Aster71.DoubleCut.descending (n:=n) fun j hj => by have hn : n≤y := min_le_right ..; omega

theorem omit_eq (m y : ℕ) :
    ∑ j ∈ range (m+1),(y-(m-j))=omitted m y := by
  rw [omitted,←twice_omit,Nat.mul_comm,Nat.mul_div_cancel _ (by decide)]

/-- Six times the omitted column count up to a row-position cutoff. -/
def lossNumerator (m y : ℕ) :=
  let n := min m y
  n*(n+1)*(3*y+1-n)+3*(m-n)*y*(y+1)

theorem loss_cast (m y : ℕ) :
    (lossNumerator m y : ℤ)=
      let n : ℤ := ↑(min m y)
      n*(n+1)*(3*(y:ℤ)+1-n)+3*((m:ℤ)-n)*y*(y+1) := by
  unfold lossNumerator
  have hm : min m y≤m := min_le_left ..
  have hy : min m y≤3*y+1 := (min_le_right ..).trans (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub hy,Nat.cast_ofNat,Nat.cast_one]

theorem loss_prefix (m y : ℕ) :
    lossNumerator m y=6*∑ i ∈ range m,omitted i y := by
  induction m with
  | zero => simp [lossNumerator]
  | succ m ih =>
    rw [sum_range_succ,mul_add,←ih]
    apply Nat.cast_injective (R:=ℤ)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,loss_cast]
    have h₀ := twice_omit m y
    rw [omit_eq] at h₀
    have ht := congrArg (fun x : ℕ => (x:ℤ)) h₀
    have hy : min (m+1) y≤2*y+1 := (min_le_right ..).trans (by omega)
    simp only [Nat.cast_mul,Nat.cast_sub hy,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht
    by_cases h : m<y
    · rw [min_eq_left (by omega : m+1≤y),min_eq_left h.le] at *
      simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
      linear_combination -3*ht
    · have hm := Nat.le_of_not_gt h
      rw [min_eq_right (by omega : y≤m+1),min_eq_right hm] at *
      simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
      linear_combination -3*ht

def lossInterval (lo hi y : ℕ) :=
  (lossNumerator hi y-lossNumerator lo y)/6

theorem loss_interval (lo hi y : ℕ) (h : lo≤hi) :
    ∑ i ∈ Ico lo hi,omitted i y=lossInterval lo hi y := by
  unfold lossInterval
  rw [loss_prefix,loss_prefix,←Nat.mul_sub,Nat.mul_comm 6,Nat.mul_div_cancel _ (by decide)]
  have hsum := sum_range_add_sum_Ico (omitted · y) h
  omega

end Aster71.SlopeTrim

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {a w z p y q t : ℕ} {ω : Coord → ℕ}

def bareRow (a w z p : ℕ) (ω : Coord → ℕ) (q t : ℕ) :=
  (Hinge.pool a w z p).filter (fun x => Finsupp.weight ω x+q=t)

def removedRow (a w z p y : ℕ) (ω : Coord → ℕ) (q t : ℕ) :=
  (bareRow a w z p ω q t).filter (fun x => a+w-y < Finsupp.weight Bevel.slope x)

def sourceCells (w z p : ℕ) (mark : ℕ → ℕ → ℕ) (q t : ℕ) :=
  (sheets w).filter (fun x => x.2.2.1≤z ∧ x.2.1+x.2.2.1≤p ∧ mark x.2.1 x.2.2.1+q=t)

theorem sourceCells_mem {mark : ℕ → ℕ → ℕ} {j c d s : ℕ} :
    (j,c,d,s)∈sourceCells w z p mark q t ↔
      j+2*c+3*d+s=w ∧ d≤z ∧ c+d≤p ∧ mark c d+q=t := by
  rw [sourceCells,mem_filter,sheet_mem]

def cellLoss (y : ℕ) (x : Cell) :=
  y-(x.2.1+2*x.2.2.1+x.2.2.2)

theorem sum_ge (n m : ℕ) :
    ∑ i ∈ range n,(if m ≤ i then 1 else 0)=n-m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    split <;> omega

theorem removedRow_eq (ha : w≤a) (hy : y≤a-w)
    {mark : ℕ → ℕ → ℕ}
    (hmark : ∀ i j c d,Finsupp.weight ω (vec i j c d)=mark c d) :
    (removedRow a w z p y ω q t).card =
      ∑ x ∈ sourceCells w z p mark q t,cellLoss y x := by
  let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ Finsupp.weight ω x+q=t ∧
    a+w-y < Finsupp.weight Bevel.slope x then 1 else 0
  have he : removedRow a w z p y ω q t =
      (Contact.entries a w w).filter (fun x => x 3≤z ∧ x 2+x 3≤p ∧ Finsupp.weight ω x+q=t ∧
        a+w-y < Finsupp.weight Bevel.slope x) := by
    ext x
    simp only [removedRow,bareRow,mem_filter,Hinge.inside,entry,ord_eq]
    constructor <;> intro h <;> omega
  have hcard : (removedRow a w z p y ω q t).card =
      ∑ x ∈ Contact.entries a w w,f x := by
    rw [he,card_filter]
  rw [hcard,sourceCells,sum_filter]
  refine sheet_transfer a w _ _ fun j c d s h => ?_
  have hs (i : ℕ) : Finsupp.weight Bevel.slope (vec i j c d)=i+2*(j+c+d) := by
    rw [Bevel.slope_eq,deg_eq]
    simp [vec]
    omega
  simp only [f,hmark,hs]
  change (∑ i ∈ range (a+1-(j+c+d)),
      if d≤z ∧ c+d≤p ∧ mark c d+q=t ∧ a+w-y < i+2*(j+c+d) then 1 else 0) =
      if d≤z ∧ c+d≤p ∧ mark c d+q=t then y-(c+2*d+s) else 0
  by_cases hq : d≤z ∧ c+d≤p ∧ mark c d+q=t
  · have hw : 2*(j+c+d)≤a+w-y := by omega
    have hr (i : ℕ) : (a+w-y < i+2*(j+c+d))=((a+w-y-2*(j+c+d))+1 ≤ i) :=
      propext (by omega)
    simp only [←and_assoc,hq,true_and,hr,ite_true,sum_ge]
    omega
  · have hz (i : ℕ) : ¬(d≤z ∧ c+d≤p ∧ mark c d+q=t ∧ a+w-y < i+2*(j+c+d)) :=
      fun h => hq ⟨h.1,h.2.1,h.2.2.1⟩
    simp [hq,hz]

theorem row_slope_sub (ha : w≤a) (hy : y≤a-w)
    {mark : ℕ → ℕ → ℕ}
    (hmark : ∀ i j c d,Finsupp.weight ω (vec i j c d)=mark c d) :
    (row ⟨a,w,z,p,a+w-y⟩ ω q t).card = (bareRow a w z p ω q t).card -
      ∑ x ∈ sourceCells w z p mark q t,cellLoss y x := by
  rw [←removedRow_eq ha hy hmark]
  have hpart : bareRow a w z p ω q t=
      row ⟨a,w,z,p,a+w-y⟩ ω q t ∪ removedRow a w z p y ω q t := by
    ext x
    by_cases hs : Finsupp.weight Bevel.slope x≤a+w-y
    · simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
        hs,not_lt.mpr hs,true_and,and_false,or_false]
      tauto
    · simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
        hs,lt_of_not_ge hs,false_and,and_false,false_or,and_true]
  have hdis : Disjoint (row ⟨a,w,z,p,a+w-y⟩ ω q t) (removedRow a w z p y ω q t) := by
    rw [disjoint_left]
    intro x h₁ h₂
    simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_filter] at h₁ h₂
    omega
  conv => rhs; lhs; rw [hpart,card_union_of_disjoint hdis]
  omega

end Aster71.SlopeTrim
end

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a w z q₀ l L₀ L₁ Lmax : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {φ : MvPolynomial Coord E →ₐ[E] L} {P : Labels k} {ω : Coord → ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax

theorem base_slope (H : Form k) : topSlope (toE H)=topSlope H := by
  unfold topSlope weightedTotalDegree
  rw [Raw.base_support]

theorem base_pair (H : Form k) : Bevel.topPair (toE H)=Bevel.topPair H := by
  unfold Bevel.topPair weightedTotalDegree
  rw [Raw.base_support]

theorem project_slope (hP : P∈shelf k l a w z q₀ L₀) (hL : L₀≤Lmax)
    (hw : ∀ x : Shape,Finsupp.weight ω x≤ord x) :
    Banner.project k φ P∈roof φ l AB ω (w+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  have h := Bevel.tile.mp (Bevel.member.mp (hf i) _ hx)
  exact mem_strip.mpr ⟨h.1,h.2.1,(Clipped.tag_eq x).le.trans h.2.2.1,
    (DoubleCut.tag_eq x).le.trans h.2.2.2.1,
    (Bevel.slope_eq x).le.trans (h.2.2.2.2.trans hL),
    Nat.lt_succ_of_le ((hw x).trans h.2.1)⟩

theorem widen_double {r t : ℕ} :
    roof φ l AB (DoubleCut.rate r) t ≤ DoubleCut.roofC φ l a w z q₀ r t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,ht⟩

theorem widen_linear {t : ℕ} :
    roof φ l AB Banner.scaleLin t ≤ Banner.roofLin φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_memLin.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact Banner.strip_memLin.mpr ⟨ha,hw,ht⟩

theorem rate_ord (r : ℕ) (x : Shape) :
    Finsupp.weight (DoubleCut.rate r) x≤ord x := by
  change DoubleCut.mark r x≤ord x
  rw [DoubleCut.mark_eq,ord_eq]
  split <;> omega

theorem linear_ord (x : Shape) : Finsupp.weight Banner.scaleLin x≤ord x := by
  change Banner.tailLin x≤ord x
  rw [Banner.tail_eqLin,ord_eq]
  omega

theorem span_two (H : MvPolynomial Coord E) :
    weightedTotalDegree (DoubleCut.rate 2) H=2*topPair H := by
  have hmark (x : Shape) : Finsupp.weight (DoubleCut.rate 2) x=2*Finsupp.weight DoubleCut.tag x := by
    change DoubleCut.mark 2 x=_
    rw [DoubleCut.mark_eq,DoubleCut.tag_eq,if_pos rfl]
    omega
  by_cases he : H=0
  · subst H
    simp [topPair,weightedTotalDegree]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    rw [hmark]
    exact Nat.mul_le_mul_left 2 (highest DoubleCut.tag H x hx)
  obtain ⟨x,hx,heq⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr he)
    (fun y => Finsupp.weight DoubleCut.tag y)
  have hb := highest (DoubleCut.rate 2) H x hx
  rw [hmark,←heq] at hb
  exact hb

variable {F H R : Form k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {π : Labels k →ₗ[k] Labels k}
  {χ ξ t₀ r₀ m e δ c : ℕ} {bdr : ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem weighted_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀)
    (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H=L₁)
    (hL : L₀≤Lmax) (hω : ∀ x : Shape,Finsupp.weight ω x≤ord x)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS.le⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hZ,hS]
    exact ⟨hM.meter.size,hM.meter.width,hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) hp₀ (Or.inl hS) store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
