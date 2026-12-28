import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.DoubleSieve
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.BevelSieve
set_option linter.all false
set_option Elab.async false

section AgMerge_DoubleStrip
set_option autoImplicit false

section DoubleStrip
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rate (r₀ : ℕ) (i : Coord) := if r₀=2 then 2*tag i else Banner.scale i
def mark (r₀ : ℕ) (x : Shape) := Finsupp.weight (rate r₀) x
def spanIndex (r₀ : ℕ) (F : MvPolynomial Coord E) := weightedTotalDegree (rate r₀) F

theorem mark_eq (r₀ : ℕ) (x : Shape) :
    mark r₀ x = 2*x 2+(if r₀=2 then 2 else 3)*x 3 := by
  by_cases he : r₀=2
  · rw [mark,Finsupp.weight_eq_sum]
    simp [Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
  · have hr : rate r₀=Banner.scale := by funext i;simp [rate,he]
    simpa only [mark,hr,he,ite_false,Banner.tail] using Banner.tail_eq x

def stripC (a w z q₀ r₀ r : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x<r)

def tailBoxC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :=
  restrictSupport E (↑(stripC a w z q₀ r₀ r) : Set Shape)

theorem strip_memC : x∈stripC a w z q₀ r₀ r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ x 2+x 3≤q₀ ∧ mark r₀ x<r := by
  rw [stripC,mem_filter,Hinge.inside,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z q₀ r₀ r ↔ ∀ x∈F.support,x∈stripC a w z q₀ r₀ r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z q₀ r₀ : ℕ) : Monotone (tailBoxC E a w z q₀ r₀) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,hj,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z q₀ r₀ r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ spanIndex r₀ F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight (rate r₀) y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
    · exact Finset.sup_le fun x hx => (Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
    rw [spanIndex,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2.2
  rintro ⟨ha,hw,hz,hq,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
    (highest (rate r₀) F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z q₀ r₀ r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :
    finrank E (tailBoxC E a w z q₀ r₀ r)=(stripC a w z q₀ r₀ r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z q₀ r₀ r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ r : ℕ) :=
  (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z q₀ r₀ r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) :
    H*F ∈ tailBoxC E a w z q₀ r₀ r ↔ F ∈ residualTailC H a w z q₀ r₀ r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : tailBoxC E a w z q₀ r₀ r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z q₀ r₀ r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z q₀ r₀ r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz hq hv).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
      (stripC a w z q₀ r₀ r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q₀ r₀ q t : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x+q=t)

theorem row_splitC (a w z q₀ r₀ q t : ℕ) :
    (stripC a w z q₀ r₀ (t+1-q)).card=(stripC a w z q₀ r₀ (t-q)).card+(rowC a w z q₀ r₀ q t).card := by
  have he : stripC a w z q₀ r₀ (t+1-q)=stripC a w z q₀ r₀ (t-q) ∪ rowC a w z q₀ r₀ q t := by
    ext x
    by_cases hx : x ∈ Hinge.pool a w z q₀ <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    Monotone (tailViewC φ a w z q₀ r₀) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z q₀ r₀ hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    tailViewC φ a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z q₀ r₀ b u q t : ℕ) := (rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (t : ℕ) :
    finrank E (tailViewC φ a w z q₀ r₀ (t+1)) = finrank E (tailViewC φ a w z q₀ r₀ t)+
      incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz hq hv t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz hq hv (t+1)
  have he := row_splitC a w z q₀ r₀ 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ t : ℕ) :=
  Banner.palette l (tailViewC φ a w z q₀ r₀ t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) :
    Monotone (roofC φ l a w z q₀ r₀) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z q₀ r₀ ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) : roofC φ l a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z q₀ r₀ t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (l t : ℕ) :
    finrank E (roofC φ l a w z q₀ r₀ (t+1)) = finrank E (roofC φ l a w z q₀ r₀ t)+
      (l+1)*incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv t).1,mul_add]

end Aster71.DoubleCut
end
end
end DoubleStrip

section DoubleInterpolation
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
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


theorem base_top (H : Form k) : Clipped.endWeight (toE H) = Clipped.endWeight H := by
  unfold Clipped.endWeight weightedTotalDegree
  rw [base_support]

theorem base_pair (H : Form k) : topPair (toE H) = topPair H := by
  unfold topPair weightedTotalDegree
  rw [base_support]

theorem span_width (ht : Clipped.endWeight H=2) (hu : Raw.index H=6) (hq : topPair H=r₀) :
    spanIndex r₀ (toE H) = 2*r₀ := by
  have h₁ : Clipped.endWeight (toE H)=2 := (base_top H).trans ht
  have h₂ : topPair (toE H)=r₀ := (base_pair H).trans hq
  have h₃ : idx (toE H)=6 := (base_index H).trans hu
  have hm : ∀ x ∈ (toE H).support, x 2+x 3≤r₀ := by
    intro x hx
    rw [←tag_eq]
    exact (highest tag _ _ hx).trans h₂.le
  have hu' : ∀ x ∈ (toE H).support, 2*x 2+3*x 3 ≤ 6 := by
    intro x hx
    have he : ord x≤6 := (highest Fin.val _ _ hx).trans h₃.le
    rw [ord_eq] at he
    omega
  have he : 2≤r₀ := by
    rw [←h₁]
    exact Finset.sup_le fun x hx => by rw [Clipped.tag_eq];have := hm x hx;omega
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    change mark r₀ x ≤ _
    rw [mark_eq];have := hm x hx;have := hu' x hx;split <;> omega
  have hz : topPair (toE H) ≤ spanIndex r₀ (toE H)/2 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hx' : mark r₀ x ≤ spanIndex r₀ (toE H) := highest _ _ _ hx
    rw [mark_eq] at hx'
    split at hx' <;> omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ shelf k l a w z q₀) :
    Banner.project k φ P ∈ roofC φ l a w z q₀ r₀ (w+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz,hq⟩ := Hinge.inside.mp (member.mp (hf i) _ hx)
  refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
  rw [mark_eq];rw [ord_eq] at hw;split <;> omega

structure Funded (b u L h l a w z q₀ r₀ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ r₀ m e δ
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ r₀ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
  have h₁ := archive_surplusC hh hD hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap ((base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ hQ store_le
    (roof_startC φ l a w z q₀ r₀) (roof_monoC φ l a w z q₀ r₀)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Aster71.DoubleCut
end
end
end DoubleInterpolation
end AgMerge_DoubleStrip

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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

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


structure Funded (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateDouble (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem interpolateCrop (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem interpolateFull (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end
end
