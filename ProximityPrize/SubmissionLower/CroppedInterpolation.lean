import ProximityPrize.SubmissionLower.CroppedReserve
import ProximityPrize.SubmissionLower.Arc025
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tail x<r := by
  rw [stripC,mem_filter,entry,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z r ↔ ∀ x∈F.support,x∈stripC a w z r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z : ℕ) : Monotone (tailBoxC E a w z) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ width F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [width,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,width,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x+q=t)

theorem row_splitC (a w z q t : ℕ) :
    (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card := by
  have he : stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w z <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    Monotone (tailViewC φ a w z) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    tailViewC φ a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-2) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (width H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z t : ℕ) :=
  Banner.palette l (tailViewC φ a w z t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) :
    Monotone (roofC φ l a w z) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) : roofC φ l a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (width H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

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

theorem base_top (H : Form k) : endWeight (toE H) = endWeight H := by
  unfold endWeight weightedTotalDegree
  rw [base_support]

theorem top_width (ht : endWeight H = 2) (hu : Raw.index H = 6) :
    Banner.width (toE H) = 6 := by
  have hv : Banner.width (toE H) ≤ 6 := (width_bound _).trans ((Raw.base_index _).le.trans hu.le)
  apply le_antisymm hv
  have he : endWeight (toE H) = 2 := (base_top H).trans ht
  by_contra! hw
  have hu' : endWeight (toE H) ≤ 1 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hh : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [tail_eq] at hh
    omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rackC k l a w z) :
    Banner.project k φ P ∈ roofC φ l a w z (w+1) := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_mem.mpr ⟨hd,hw,ht⟩

structure Funded (b u L h l a w z m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z m e δ
  large : Fits a w z
  small : Fits (a-b) (w-u) (z-2)
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : endWeight H = 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := clipped_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ endWeight H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
  have h₁ := archive_surplusC hh hD hM.large hM.small hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ store_le
    (roof_startC φ l a w z) (roof_monoC φ l a w z)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl phys_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Clipped
end
end
