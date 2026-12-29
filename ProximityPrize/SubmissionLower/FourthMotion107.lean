import ProximityPrize.SubmissionLower.TiltRank7113
import ProximityPrize.SubmissionLower.PairLin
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
namespace Aster71.FourthMotion
open Aster71.Bevel.Tilt Aster71.Bevel.Tilt.Four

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
    topPair F≤A.pair ∧ topTag F≤A.slope

def FrameBounds.residual (A : FrameBounds) (H : MvPolynomial Coord E) : FrameBounds :=
  ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
    A.pair-topPair H,A.slope-topTag H⟩

def FrameBounds.cells (A : FrameBounds) :=
  physical A.degree A.index A.third A.pair A.slope

def strip (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x<r)

def box (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  restrictSupport E (↑(strip A ω r) : Set Shape)

theorem mem_strip : x∈strip A ω r ↔
    x.degree≤A.degree ∧ ord x≤A.index ∧ Finsupp.weight Clipped.tag x≤A.third ∧
    Finsupp.weight DoubleCut.tag x≤A.pair ∧ Finsupp.weight tag4 x≤A.slope ∧
    Finsupp.weight ω x<r := by
  rw [strip,mem_filter,FrameBounds.cells,Tilt.physical,mem_filter,Hinge.inside,Clipped.tag_eq,DoubleCut.tag_eq,tag4_eq,ord_eq]
  omega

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
    (highest tag4 F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩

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
  unfold idx Clipped.endWeight topPair topTag at *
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



variable {a w z p R q b u l i j r₀ L₀ : ℕ}

theorem widen {t : ℕ} :
    roof φ l ⟨a,w,z,p,R⟩ Banner.scale t ≤ DoubleCut.roofC φ l a w z p 3 t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  refine DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  change Banner.tail x<t at ht
  rw [DoubleCut.mark_eq]
  rw [Banner.tail_eq] at ht
  exact ht

theorem ordinary {t : ℕ} :
    roof φ l ⟨a,w,z,p,R⟩ Banner.scale t ≤ Banner.roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩

variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem base_tag (H : Form k) : topTag (toE H)=topTag H := by
  unfold topTag weightedTotalDegree
  rw [base_support]

theorem into_roof {P : Labels k} (φ : MvPolynomial Coord E →ₐ[E] L)
    (hP : P ∈ Four.shelf k l a w z p R L₀) :
    Banner.project k φ P∈roof φ l ⟨a,w,z,p,R⟩ Banner.scale (w+1) := by
  obtain ⟨hd,hf⟩ := Four.in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨hv,hR,_⟩ := mem_filter.mp (Four.member.mp (hf i) _ hx)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
  have hw := (Hinge.inside.mp hv).2.1
  change Banner.tail x<w+1
  rw [Banner.tail_eq]
  rw [ord_eq] at hw
  omega

def number (a w z p R q t : ℕ) :=
  if q ≤ t ∧ t≤q+2*R then DoubleCut.vol3 a w (min z (2*R-(t-q))) p (t-q) else 0

theorem row_eq (ha : w ≤ a) (z p R q t : ℕ) :
    (row ⟨a,w,z,p,R⟩ Banner.scale q t).card = number a w z p R q t := by
  unfold number
  split
  next hc =>
    have he : row ⟨a,w,z,p,R⟩ Banner.scale q t =
        DoubleCut.rowC a w (min z (2*R-(t-q))) p 3 q t := by
      ext x
      simp only [row,FrameBounds.cells,Tilt.physical,DoubleCut.rowC,mem_filter,Hinge.inside,
        DoubleCut.mark_eq,show (3:ℕ)≠2 by decide,ite_false]
      change (_ ∧ Banner.tail x+q=t) ↔ _
      rw [Banner.tail_eq]
      omega
    rw [he,DoubleCut.volume_eq ha (Or.inr rfl),DoubleCut.volume,if_pos hc.1,
      if_neg (by decide : ¬ (3:ℕ)=2)]
  next hc =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx',ht⟩ := mem_filter.mp hx
    have hr : x 2+2*x 3≤R := (mem_filter.mp hx').2
    change Banner.tail x+q=t at ht
    rw [Banner.tail_eq] at ht
    omega
end Aster71.FourthMotion
end

noncomputable section
namespace Aster71.FourthMotion
open Finset Swell DoubleCut
variable {a b c d e h i j k l m n p q r s t u v w x y z R : ℕ}

def rate6 (a w z p R q t : ℕ) : ℤ := 6*(number a w z p R q t:ℤ)
def zone (a w z p R : ℕ) := w≤a ∧ R=2*z ∧ 3*z≤2*p ∧ p≤R ∧ 2*R≤w
def gate (z p R q i j : ℕ) :=
  decide (j≤q ∨ q+R+p< i ∨ (q≤ i ∧ j≤q+R+p+1 ∧
    (j≤q+3*z+1 ∨ (q+3*z≤ i ∧ j≤q+2*p+1) ∨ q+2*p≤ i)))

theorem zero_rate (hs : q+R+p<t) : rate6 a w z p R q t=0 := by
  unfold rate6 number
  split
  · have he : DoubleCut.length (min z (2*R-(t-q))) p (t-q) = 0 := by
      unfold DoubleCut.length DoubleCut.start
      omega
    simp [DoubleCut.vol3,he]
  simp


theorem first_len (hr : R=2*z) (hz : 3*z≤2*p) (ht : t≤3*z) :
    DoubleCut.length (min z (2*R-t)) p t = (t/3+2-t%2)/2 := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : t/3≤min z (2*R-t)),max_eq_left (by omega)]

theorem second_len (hr : R=2*z) (ht : 3*z≤t) (hp : t≤2*p) :
    DoubleCut.length (min z (2*R-t)) p t = (2*R-t+2-t%2)/2 := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : 2*R-t≤z),min_eq_left (by omega),max_eq_left (by omega)]

theorem last_len (hr : R=2*z) (hz : 3*z≤2*p) (ht : 2*p≤t) (he : t≤R+p) :
    DoubleCut.length (min z (2*R-t)) p t = R+p+1-t := by
  unfold DoubleCut.length DoubleCut.start
  rw [min_eq_right (by omega : 2*R-t≤z),min_eq_left (by omega),max_eq_right (by omega)]
  omega

theorem phase (ha : zone a w z p R) (hc : gate z p R q i j=true) :
    Series (rate6 a w z p R q) 6 i j := by
  obtain ⟨hw,hr₀,hz,hp,hR⟩ := ha
  intro r hr
  let n := many (j-i) 6 r
  have reach (k : ℕ) (hk : k<n) : i+r+6*k<j := by
    have := (within (by decide : 0<6) hr).mp hk
    omega
  rw [gate,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,hs⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [rate6,number,show ¬ q ≤ i+r+6*k by omega]
  · exact Cubic.zero fun k _ => zero_rate (by omega)
  let f := fun k => i+r+6*k-q
  have A : LinearOn n (fun k => w+1-f k) := by
    refine ⟨(w:ℤ)+1-↑(i+r-q),-6,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have L : LinearOn n (fun k => DoubleCut.length (min z (2*R-f k)) p (f k)) := by
    rcases hs with h|⟨h,g⟩|h
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [first_len hr₀ hz (by omega),first_len hr₀ hz (by omega)]
      omega
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-3,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [second_len hr₀ (by omega) (by omega),second_len hr₀ (by omega) (by omega)]
      omega
    · refine ⟨↑(DoubleCut.length (min z (2*R-(i+r-q))) p (i+r-q)),-6,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      rw [last_len hr₀ hz (by omega) (by omega),last_len hr₀ hz (by omega) (by omega)]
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
  have F : LinearOn n (fun k => 2*a+1+DoubleCut.start p (f k)+DoubleCut.length (min z (2*R-f k)) p (f k)-w) := by
    obtain ⟨s,t,hs⟩ := S
    obtain ⟨l,m,hl⟩ := L
    refine ⟨2*a+1+s+l-w,t+m,fun k hk => ?_⟩
    dsimp only
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,hs k hk,hl k hk]
    push_cast
    ring
  refine (A.triple L F).congr fun k hk => ?_

  have ht := reach k hk
  dsimp only [rate6,number,f]
  rw [if_pos (by omega : q≤ i+r+6*k ∧ i+r+6*k≤q+2*R)]
  have he := congrArg (fun m : ℕ => (m:ℤ)) (triple_vol hw (min z (2*R-(i+r+6*k-q))) p (i+r+6*k-q))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at he
  linear_combination 3*he

def edges (z p R q : ℕ) := [q,q+3*z+1,q+2*p+1,q+R+p+1]
def plan (a w z p R b u r q : ℕ) : RowPlan where
  eval := fun t => rate6 a w z p R 0 t - rate6 (a-b) (w-u) (z-2) (p-r) (R-4) q t
  stride := 6
  valid := fun i j => gate z p R 0 i j && gate (z-2) (p-r) (R-4) q i j
  breaks := PairCalc.sorted (edges z p R 0 ++ edges (z-2) (p-r) (R-4) q)

theorem sound (ha : zone a w z p R) (hb : zone (a-b) (w-u) (z-2) (p-r) (R-4))
    (h : ∀ t,(row ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q t).card ≤
      (row ⟨a,w,z,p,R⟩ Banner.scale 0 t).card) :
    (plan a w z p R b u r q).Sound
      (increment ⟨a,w,z,p,R⟩ ⟨a-b,w-u,z-2,p-r,R-4⟩ Banner.scale q) := by
  refine ⟨Nat.succ_pos 5,?_,?_⟩
  · intro t
    rw [increment,Nat.cast_sub (h t)]
    simp only [plan,row_eq ha.1,row_eq hb.1,rate6,mul_sub]
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha hj.1).sub (phase hb hj.2)

end Aster71.FourthMotion
end
