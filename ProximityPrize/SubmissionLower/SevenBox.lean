import ProximityPrize.SubmissionLower.SevenGuard
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SevenBox
open Aster71.DoubleCut (tag tag_eq topPair)
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}


/-- The least n such that the last two exponents i,j obey
i+j ≤ ⌊3n/7⌋ and i+2j ≤ n−⌊3n/7⌋. -/
def level (s t : ℕ) := max ((7*s+2)/3) ((7*t-3)/4)

theorem level_le : level s t ≤ n ↔ s≤3*n/7 ∧ t≤n-3*n/7 := by
  unfold level
  omega

def mark (x : Shape) := level (x 2+x 3) (x 2+2*x 3)
def spanIndex (F : MvPolynomial Coord E) := level (topPair F) (Banner.widthLin F)

theorem mark_le (hx : x∈F.support) : mark x ≤ spanIndex F := by
  have h₁ := highest tag F _ hx
  have h₂ := highest Banner.scaleLin F _ hx
  change _ ≤ topPair F at h₁
  change Banner.tailLin x ≤ Banner.widthLin F at h₂
  rw [tag_eq] at h₁
  rw [Banner.tail_eqLin] at h₂
  unfold mark spanIndex level
  omega

theorem seven_span (hw : Banner.width H=7) (hu : idx H=7) :
    topPair H=3 ∧ Banner.widthLin H=4 := by
  have hs : topPair H≤3 := by
    refine Finset.sup_le fun x hx => ?_
    have he : Contact.ord x ≤ 7 := (highest Fin.val H x hx).trans hu.le
    rw [Contact.ord_eq] at he
    rw [tag_eq]
    omega
  have ht : Banner.widthLin H≤4 := by
    refine Finset.sup_le fun x hx => ?_
    have he : Contact.ord x ≤ 7 := (highest Fin.val H x hx).trans hu.le
    rw [Contact.ord_eq] at he
    change Banner.tailLin x≤4
    rw [Banner.tail_eqLin]
    omega
  have he : Banner.width H≤topPair H+Banner.widthLin H := by
    refine Finset.sup_le fun x hx => ?_
    have h₁ := highest tag H x hx
    have h₂ := highest Banner.scaleLin H x hx
    change _ ≤ topPair H at h₁
    change Banner.tailLin x ≤ Banner.widthLin H at h₂
    rw [tag_eq] at h₁
    rw [Banner.tail_eqLin] at h₂
    change Banner.tail x≤_
    rw [Banner.tail_eq]
    omega
  omega

def stripC (a w z q₀ r : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark x<r)

def tailBoxC (E : Type) [Field E] (a w z q₀ r : ℕ) :=
  restrictSupport E (↑(stripC a w z q₀ r) : Set Shape)

theorem strip_memC : x∈stripC a w z q₀ r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ x 2+x 3≤q₀ ∧ mark x<r := by
  rw [stripC,mem_filter,Hinge.inside,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z q₀ r ↔ ∀ x∈F.support,x∈stripC a w z q₀ r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z q₀ : ℕ) : Monotone (tailBoxC E a w z q₀) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,hj,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z q₀ r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ spanIndex F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight tag y)
    obtain ⟨y,hy,hy'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight Banner.scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
    · exact Finset.sup_le fun x hx => (Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
    change topPair F = _ at hg
    change Banner.widthLin F = Banner.tailLin y at hy'
    rw [tag_eq] at hg
    rw [Banner.tail_eqLin] at hy'
    have h₁ := (strip_memC.mp (h x hx)).2.2.2.2
    have h₂ := (strip_memC.mp (h y hy)).2.2.2.2
    unfold spanIndex
    rw [hg,hy']
    unfold mark level at *
    omega
  rintro ⟨ha,hw,hz,hq,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
    (mark_le hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z q₀ r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z q₀ r : ℕ) :
    finrank E (tailBoxC E a w z q₀ r)=(stripC a w z q₀ r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

def residualTailC (H : MvPolynomial Coord E) (a w z q₀ r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-3) (r-spanIndex H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r : ℕ) :=
  (tailBoxC E a w z q₀ r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z q₀ r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=3) (hv : 3≤q₀) (hw : Banner.widthLin H=4) :
    H*F ∈ tailBoxC E a w z q₀ r ↔ F ∈ residualTailC H a w z q₀ r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,spanIndex,topPair,Banner.widthLin,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,spanIndex,topPair,Banner.widthLin,Clipped.endWeight,level] at ht hu hq hw ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=3) (hv : 3≤q₀) (hw : Banner.widthLin H=4)
    (r : ℕ) : tailBoxC E a w z q₀ r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z q₀ r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z q₀ r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz hq hv hw).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz hq hv hw).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=3) (hv : 3≤q₀) (hw : Banner.widthLin H=4)
    (r : ℕ) : finrank E (tailViewC φ a w z q₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-3) (r-spanIndex H)).card =
      (stripC a w z q₀ r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv hw,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

def rowC (a w z q₀ q t : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark x+q=t)

theorem row_splitC (a w z q₀ q t : ℕ) :
    (stripC a w z q₀ (t+1-q)).card=(stripC a w z q₀ (t-q)).card+(rowC a w z q₀ q t).card := by
  have he : stripC a w z q₀ (t+1-q)=stripC a w z q₀ (t-q) ∪ rowC a w z q₀ q t := by
    ext x
    by_cases hx : x ∈ Hinge.pool a w z q₀ <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ : ℕ) :
    Monotone (tailViewC φ a w z q₀) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z q₀ hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ : ℕ) :
    tailViewC φ a w z q₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z q₀ b u q t : ℕ) := (rowC a w z q₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-3) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=3) (hv : 3≤q₀) (hw : Banner.widthLin H=4) (t : ℕ) :
    finrank E (tailViewC φ a w z q₀ (t+1)) = finrank E (tailViewC φ a w z q₀ t)+
      incrementC a w z q₀ H.totalDegree (idx H) (spanIndex H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-3) (spanIndex H) t).card≤(rowC a w z q₀ 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z q₀ (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz hq hv hw t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz hq hv hw (t+1)
  have he := row_splitC a w z q₀ 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ t : ℕ) :=
  Banner.palette l (tailViewC φ a w z q₀ t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ : ℕ) :
    Monotone (roofC φ l a w z q₀) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z q₀ ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ : ℕ) : roofC φ l a w z q₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z q₀ t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=3) (hv : 3≤q₀) (hw : Banner.widthLin H=4) (l t : ℕ) :
    finrank E (roofC φ l a w z q₀ (t+1)) = finrank E (roofC φ l a w z q₀ t)+
      (l+1)*incrementC a w z q₀ H.totalDegree (idx H) (spanIndex H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv hw t).1,mul_add]


open Deck Gauge Pool
theorem roof_bounds {P : Polynomial L} (h : P∈roofC φ l a w z q₀ (n+1)) :
    P∈Banner.roof φ l a w (n+1) ∧
      cloud E P≤sheet φ tag Banner.scaleLin (3*n/7) (n-3*n/7) := by
  constructor
  · refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) h
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h₁,h₂,_,_,h₃⟩ := strip_memC.mp (tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h₁,h₂,?_⟩
    rw [Banner.tail_eq]
    have := level_le.mp (Nat.le_of_lt_succ h₃)
    omega
  refine cloud_le.mpr fun i => ?_
  obtain ⟨F,hF,hf⟩ := (Banner.mem_palette.mp h).2 i
  refine ⟨F,fun x hx => ?_,fun x hx => ?_,hf⟩
  · rw [tag_eq]
    exact (level_le.mp (Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hF x hx)).2.2.2.2)).1
  change Banner.tailLin _ ≤ _
  rw [Banner.tail_eqLin]
  exact (level_le.mp (Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hF x hx)).2.2.2.2)).2

end Aster71.SevenBox
end

noncomputable section
namespace Aster71.SevenBox
open Aster71.DoubleCut (shelf in_shelf member)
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
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hp : 2*q₀+1≤w) (hzs : 3*z+3≤w) (hP : P ∈ shelf k l a w z q₀) :
    Banner.project k φ P ∈ roofC φ l a w z q₀ (7*w/6+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz,hq⟩ := Hinge.inside.mp (member.mp (hf i) _ hx)
  refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
  unfold mark level;rw [ord_eq] at hw;omega

end Aster71.SevenBox
end
