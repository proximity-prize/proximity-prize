import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc026
import ProximityPrize.SubmissionLower.BevelSelectM
import ProximityPrize.SubmissionLower.PairLin
import ProximityPrize.SubmissionLower.SevenPages

set_option linter.all false
set_option Elab.async false

section UnitSevenGuard
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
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


abbrev SevenEdges (r s : ℕ) := (Fin 2 × Fin (s/2+1)) ⊕ (Fin (r+1) × Fin 1)

def sevenValue (x y : Φ) (r s : ℕ) : SevenEdges r s → Φ :=
  Sum.elim (fun ij => x^ij.1.val*y^ij.2.val) (fun ij => x^ij.1.val*y^ij.2.val)

def sevenSpan (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (r s : ℕ) :=
  Submodule.span K (Set.range (sevenValue x y r s))

instance : Module.Finite K (sevenSpan K x y r s) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem sevenCount (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (r s : ℕ) :
    finrank K (sevenSpan K x y r s) ≤ r+s+3 := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_range_le _).trans ?_
  simp only [SevenEdges,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

/-- The unique exponent of weight seven is (2,1). All exponents preceding
it satisfy both i+j ≤ 3 and i+2j ≤ 4. Thus reduction preserves both
inequalities on the larger region as well. -/
theorem Lead.seven_rows (h : Lead K x y 2 3 7 2 1)
    (h₁ : i+j ≤ r) (h₂ : i+2*j ≤ s) :
    x^i*y^j ∈ sevenSpan K x y r s := by
  suffices hh : ∀ n i j, i+j ≤ r → i+2*j ≤ s → 2*i+3*j=n →
      x^i*y^j ∈ sevenSpan K x y r s from hh _ _ _ h₁ h₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hi hj he
    rcases lt_or_ge i 2 with hc|hc
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl
        (⟨i,hc⟩,⟨j,by omega⟩),rfl⟩)
    rcases lt_or_ge j 1 with hd|hd
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr
        (⟨i,by omega⟩,⟨j,hd⟩),rfl⟩)
    let V := sevenSpan K x y r s
    let L := LinearMap.mul K Φ (x^(i-2)*y^(j-1))
    have hb : Lower K x y 2 3 2 1 ≤ V.comap L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u,v,hp,rfl⟩
      change x^(i-2)*y^(j-1)*(x^u*y^v)∈V
      rw [mul_mul_mul_comm,←pow_add,←pow_add]
      unfold Prior at hp
      exact ih _ (by omega : 2*(i-2+u)+3*(j-1+v)<n) _ _ (by omega) (by omega) rfl
    have hx : x^(i-2)*y^(j-1)*(x^2*y^1)∈V := hb h.lower
    rwa [mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hc,Nat.sub_add_cancel hd] at hx

theorem Lead.seven_capacity {J : Type} [Fintype J] {u : J → Φ}
    (h : Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 2 1)
    (hl : LinearIndependent (base φ 2) u)
    (hu : ∀ j,u j∈sheet φ DoubleCut.tag Banner.scaleLin r s) :
    Fintype.card J ≤ r+s+3 := by
  have hs : Submodule.span (base φ 2) (Set.range u) ≤
      Plane.sevenSpan (base φ 2) (axis φ 2) (axis φ 3) r s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨P,hP,hQ,he⟩ := hu j
    rw [←he,as_sum P,map_sum]
    refine Submodule.sum_mem _ fun ν hν => ?_
    obtain ⟨c,hc⟩ := split_axis φ (by decide : (2:Coord)≠3) ν (P.coeff ν)
    have ha := hP ν hν
    have hb := hQ ν hν
    rw [DoubleCut.tag_eq] at ha
    change Banner.tailLin ν ≤ s at hb
    rw [Banner.tail_eqLin] at hb
    rw [show φ (monomial ν (P.coeff ν)) = c • (axis φ 2 ^ (ν 2)*axis φ 3 ^ (ν 3)) from
      congrArg Prod.fst hc]
    exact Submodule.smul_mem _ c (h.seven_rows ha hb)
  have ht := (Submodule.finrank_mono hs).trans (sevenCount ..)
  rw [finrank_span_eq_card hl] at ht
  omega

theorem Lead.seven_bound {h₀ : Polynomial Φ} (h : Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 2 1)
    (hφ : Fractions φ.toRingHom) (hh : h₀≠0) (hf : f∈parts h₀)
    (hp : cloud E h₀≤sheet φ DoubleCut.tag Banner.scaleLin r s)
    (hi : Transcendental (base φ 2) (f.coeff i)) :
    copies h₀ f ≤ r+s := by
  obtain ⟨y,c,hy,hs⟩ := asymptotic_spread hφ hh hp
  apply natural_coeff (c:=2*c+3)
  intro n
  have hw := trans_block hi (l:=1) (u:=fun _ => (1:Φ))
    (linearIndependent_unique_iff.mpr one_ne_zero) (n*copies h₀ f)
  let z := y*h₀.leadingCoeff^n
  have hz : z≠0 := mul_ne_zero hy (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh))
  have he := h.seven_capacity (r:=n*r+c) (s:=n*s+c) (independent_times hw hz) (fun p => by
    change z*(1*f.coeff i^p.2.val)∈_
    rw [one_mul]
    unfold z
    rw [mul_assoc]
    exact hs n _ (factor_member E hh hf i n p.2.val p.2.isLt.le))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,one_mul] at he
  exact he.trans_eq (by ring)

theorem seven_guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hW : Banner.width H=7) (hu : t<k+1)
    (hh : h≠0) (hr : h∈Banner.roof φ r a b (t+1))
    (hc : cloud E h≤sheet φ DoubleCut.tag Banner.scaleLin (3*t/7) (t-3*t/7)) :
    Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨c,d,hl⟩ := exists_lead (by decide : (2:Coord)≠3)
    (by decide : 0<Banner.scale 3) (Koala73.Loom.cap_equiv.mp hW.le)
    ((hp H).mpr (dvd_refl _)) hn
  change Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 c d at hl
  have hw := hl.fits
  by_cases hlo : c*2+d*3≤6
  · have hc' : Cut φ 2 Banner.scale 6 :=
      ⟨by decide,by decide,by decide,c,d,hlo,hl.lower⟩
    obtain ⟨u,hi⟩ := single φ δ _ hz hx
    have h₁ := hc'.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
    change 1*copies h f*(2*3)≤6*t at h₁
    omega
  have hc' : c=2 := by omega
  have hd' : d=1 := by omega
  subst c d
  have := hl.seven_bound hφ hh hf hc hx
  omega

end Aster71.Plane
end
end UnitSevenGuard

section UnitSevenBox
set_option autoImplicit false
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
end UnitSevenBox

section UnitSevenCounts
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SevenBox
open Finset Contact SlopeTrim
open scoped Classical
variable {a b c d i j n p q r s t u w x y z : ℕ}

def grows (n : ℕ) : Prop := n=0 ∨ 3*(n-1)/7 < 3*n/7
instance (n : ℕ) : Decidable (grows n) := by unfold grows;infer_instance

theorem eq_first (hg : grows n) :
    level (i+j) (i+2*j) = n ↔ i+j=3*n/7 ∧ j≤n-3*n/7-3*n/7 := by
  have hh := level_le (s:=i+j) (t:=i+2*j) (n:=n)
  have ht := level_le (s:=i+j) (t:=i+2*j) (n:=n-1)
  unfold grows at hg
  omega

theorem eq_second (hg : ¬grows n) :
    level (i+j) (i+2*j) = n ↔ i+2*j=n-3*n/7 ∧ i+j≤3*n/7 := by
  have hh := level_le (s:=i+j) (t:=i+2*j) (n:=n)
  have ht := level_le (s:=i+j) (t:=i+2*j) (n:=n-1)
  unfold grows at hg
  omega

def cells (a w z p n : ℕ) :=
  let c := 3*n/7
  let d := n-c
  if grows n then DoubleCut.vol2 a w (min z (d-c)) p (2*c)
  else pairedPlain a w z (min p c) d

theorem cells_eq (ha : w≤a) :
    (rowC a w z p 0 n).card = cells a w z p n := by
  unfold cells
  by_cases hg : grows n
  · have h₁ : rowC a w z p 0 n =
        DoubleCut.rowC a w (min z (n-3*n/7-3*n/7)) p 2 0 (2*(3*n/7)) := by
      ext v
      simp only [rowC,DoubleCut.rowC,mem_filter,Hinge.inside,mark,Nat.add_zero,eq_first hg,
        DoubleCut.mark_eq,ite_true]
      omega
    rw [h₁,DoubleCut.row_eq,if_pos (by omega),Nat.sub_zero,DoubleCut.two_closed ha,if_pos hg]
  have h₂ : rowC a w z p 0 n =
      bareRow a w z (min p (3*n/7)) Banner.scaleLin 0 (n-3*n/7) := by
    ext v
    simp only [rowC,bareRow,mem_filter,Hinge.inside,mark,Nat.add_zero,eq_second hg,
      show Finsupp.weight Banner.scaleLin v = v 2+2*v 3 from Banner.tail_eqLin v]
    omega
  rw [h₂,paired_bare ha,if_pos (by omega),Nat.sub_zero,if_neg hg]

def net (a w z p b u n : ℕ) :=
  cells a w z p n - if 7≤n then cells (a-b) (w-u) (z-2) (p-3) (n-7) else 0

theorem net_eq (ha : w≤a) (hr : w-u≤a-b) :
    incrementC a w z p b u 7 = net a w z p b u := by
  funext n
  rw [incrementC,cells_eq ha,net]
  by_cases hn : 7≤n
  · have he : rowC (a-b) (w-u) (z-2) (p-3) 7 n =
        rowC (a-b) (w-u) (z-2) (p-3) 0 (n-7) := by
      ext v
      simp only [rowC,mem_filter,Hinge.inside]
      omega
    rw [he,cells_eq hr,if_pos hn]
  have he : rowC (a-b) (w-u) (z-2) (p-3) 7 n = ∅ :=
    eq_empty_of_forall_notMem fun v hv => by
      have := (mem_filter.mp hv).2
      omega
  rw [he,card_empty,if_neg hn]

end Aster71.SevenBox
namespace Aster71.Swell.Affine
open Finset Banner SevenBox
variable {a b c d e i j k l n p q r s t u w x y z χ : ℕ} {xs : List Node}

structure CardSeven (χ b u a w z p l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  cap : 2*p+1≤w
  endCap : 3*z+3≤w
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (7*w/6+1),SevenBox.incrementC a w z p b u 7 t*r t) ≤ c ∧
      ∀ t≤7*w/6,Mixed (lane χ) b u a w l e 6 t (r t)

theorem cardSeven (h : pageMix (lane χ) b 7 a w l e i x xs=true)
    (hp : 2*p+1≤w) (hz : 3*z+3≤w)
    (hs : rowSeries (net a w z p b 7) (7*w/6) 7 6 0 i x xs≤c) :
    CardSeven χ b 7 a w z p l e c := by
  obtain ⟨hb,hc⟩ := page_basic h
  refine ⟨hb,hp,hz,bdr 7 6 i x xs,?_,?_⟩
  · rw [net_eq hb.large hb.residual,range_eq_Ico]
    rw [rowSeries_eq _ (by decide) (Nat.zero_le _)] at hs
    exact hs
  intro t ht
  obtain ⟨s,y,hk,hy,ho⟩ := march_mix (k:=t) hb.positive (by rw [laneStride];exact ht) hc
  have ht' : 6*t<6*stride (lane χ)*(s+1) := by rw [laneStride];omega
  have hy' : y<(bdr 7 6 i x xs t:ℚ)+1 := by
    rw [bdr,show 6*t/(6*radius 7)=t by unfold radius;norm_num]
    exact hy
  exact ho.imp (fun h => ⟨s,y,ht',hy',h⟩) (fun h => ⟨s,y,ht',hy',h⟩)

end Aster71.Swell.Affine
end
end UnitSevenCounts

section UnitSevenPolygon
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
namespace Aster71.Bevel
open Swell Finset

def GapPolygon (b u χ : ℕ) : Prop :=
  ∃ a w z p l d c, Swell.Affine.CardSeven χ b u a w z p l d c ∧
    Tilt.MapReady b u a w z p 2 3 l d c χ

private def ns_seven_13_32 : List Node := [⟨1,30025601⟩,⟨3584,31839568⟩,⟨7169,31839568⟩,⟨10754,32052844⟩,⟨14339,33385640⟩,⟨17924,35046708⟩,⟨21509,36991934⟩,⟨25094,39178914⟩,⟨28679,41569229⟩,⟨32264,44129470⟩,⟨35849,46831364⟩,⟨39434,49651402⟩,⟨43019,52570228⟩,⟨46604,55571989⟩,⟨50189,58643711⟩,⟨53774,61774764⟩,⟨57359,64956415⟩,⟨60944,68181456⟩,⟨64529,71443913⟩,⟨68114,74738808⟩,⟨71699,78061971⟩,⟨75284,81409888⟩,⟨78869,84779588⟩,⟨82454,88168539⟩,⟨86039,91574578⟩,⟨89624,94995843⟩,⟨93209,98430731⟩,⟨96794,101877847⟩,⟨100379,105335979⟩,⟨103964,108884096⟩,⟨107549,112490618⟩,⟨111134,116097384⟩,⟨114719,119704369⟩,⟨118304,123311553⟩,⟨121889,126918916⟩,⟨125474,130526444⟩,⟨129059,134134121⟩,⟨132644,137741935⟩,⟨136229,141349875⟩,⟨139814,144957930⟩,⟨143399,148566092⟩,⟨146984,152174353⟩,⟨150569,155782704⟩,⟨154154,159391140⟩,⟨157739,162999655⟩,⟨161324,166608243⟩,⟨164909,170216899⟩,⟨168494,173825619⟩,⟨172079,177434398⟩]

private theorem total_consecutive {i j k u x : ℕ} (f : ℕ → ℕ) (xs : List Node)
    (hi : i≤j+1) (hj : j+1≤k+1) :
    rowSeries f k u 6 i 0 x xs =
      rowSeries f j u 6 i 0 x xs + rowSeries f k u 6 (j+1) 0 x xs := by
  rw [rowSeries_eq _ (by decide) (hi.trans hj),rowSeries_eq _ (by decide) hi,
    rowSeries_eq _ (by decide) hj,sum_Ico_consecutive _ hi hj]

private theorem part0 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 9999 7 6 0 0 30025111 ns_seven_13_32 = 14004765402902334213218 := by decide +kernel
private theorem part10000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 19999 7 6 10000 0 30025111 ns_seven_13_32 = 14791782790595429373599 := by decide +kernel
private theorem part20000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 29999 7 6 20000 0 30025111 ns_seven_13_32 = 16788500533484812507710 := by decide +kernel
private theorem part30000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 39999 7 6 30000 0 30025111 ns_seven_13_32 = 19239871962257316298144 := by decide +kernel
private theorem part40000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 49999 7 6 40000 0 30025111 ns_seven_13_32 = 21771341956313850079405 := by decide +kernel
private theorem part50000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 59999 7 6 50000 0 30025111 ns_seven_13_32 = 24123703737469495966593 := by decide +kernel
private theorem part60000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 69999 7 6 60000 0 30025111 ns_seven_13_32 = 26111868385145591301514 := by decide +kernel
private theorem part70000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 79999 7 6 70000 0 30025111 ns_seven_13_32 = 27592518400774524995799 := by decide +kernel
private theorem part80000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 89999 7 6 80000 0 30025111 ns_seven_13_32 = 28445334073091839471746 := by decide +kernel
private theorem part90000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 99999 7 6 90000 0 30025111 ns_seven_13_32 = 28563351509746404796271 := by decide +kernel
private theorem part100000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 109999 7 6 100000 0 30025111 ns_seven_13_32 = 27863618099048653866947 := by decide +kernel
private theorem part110000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 119999 7 6 110000 0 30025111 ns_seven_13_32 = 25283502197659595916185 := by decide +kernel
private theorem part120000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 129999 7 6 120000 0 30025111 ns_seven_13_32 = 21186674682990777946877 := by decide +kernel
private theorem part130000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 139999 7 6 130000 0 30025111 ns_seven_13_32 = 16213814620016830595898 := by decide +kernel
private theorem part140000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 149999 7 6 140000 0 30025111 ns_seven_13_32 = 7496600448992002094180 := by decide +kernel
private theorem part150000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 159999 7 6 150000 0 30025111 ns_seven_13_32 = 679880937875554032110 := by decide +kernel
private theorem part160000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 169999 7 6 160000 0 30025111 ns_seven_13_32 = 0 := by decide +kernel
private theorem part170000 : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 172079 7 6 170000 0 30025111 ns_seven_13_32 = 0 := by decide +kernel

private theorem total_join {i j k u x a b : ℕ} {f : ℕ → ℕ} {xs : List Node}
    (hi : i≤j+1) (hj : j+1≤k+1) (ha : rowSeries f j u 6 i 0 x xs = a)
    (hb : rowSeries f k u 6 (j+1) 0 x xs = b) :
    rowSeries f k u 6 i 0 x xs = a+b :=
  (total_consecutive f xs hi hj).trans (congrArg₂ Nat.add ha hb)

private theorem seven_enough : rowSeries (SevenBox.net 376416 147497 31043 62090 13 7) 172079 7 6 0 0 30025111 ns_seven_13_32 ≤ 320167811273052699826075 := by
  exact le_of_eq_of_le
    (total_join (i:=0) (j:=9999) (k:=172079) (by decide) (by decide) part0
    (total_join (i:=10000) (j:=19999) (k:=172079) (by decide) (by decide) part10000
    (total_join (i:=20000) (j:=29999) (k:=172079) (by decide) (by decide) part20000
    (total_join (i:=30000) (j:=39999) (k:=172079) (by decide) (by decide) part30000
    (total_join (i:=40000) (j:=49999) (k:=172079) (by decide) (by decide) part40000
    (total_join (i:=50000) (j:=59999) (k:=172079) (by decide) (by decide) part50000
    (total_join (i:=60000) (j:=69999) (k:=172079) (by decide) (by decide) part60000
    (total_join (i:=70000) (j:=79999) (k:=172079) (by decide) (by decide) part70000
    (total_join (i:=80000) (j:=89999) (k:=172079) (by decide) (by decide) part80000
    (total_join (i:=90000) (j:=99999) (k:=172079) (by decide) (by decide) part90000
    (total_join (i:=100000) (j:=109999) (k:=172079) (by decide) (by decide) part100000
    (total_join (i:=110000) (j:=119999) (k:=172079) (by decide) (by decide) part110000
    (total_join (i:=120000) (j:=129999) (k:=172079) (by decide) (by decide) part120000
    (total_join (i:=130000) (j:=139999) (k:=172079) (by decide) (by decide) part130000
    (total_join (i:=140000) (j:=149999) (k:=172079) (by decide) (by decide) part140000
    (total_join (i:=150000) (j:=159999) (k:=172079) (by decide) (by decide) part150000
    (total_join (i:=160000) (j:=169999) (k:=172079) (by decide) (by decide) part160000
      part170000))))))))))))))))) (by decide)

private theorem card_seven_13_32 : Affine.CardSeven 32 13 7 376416 147497 31043 62090 2693474 4517 320167811273052699826075 := by
  have hp : Affine.pageMix (Affine.lane 32) 13 7 376416 147497 2693474 4517 0 30025111 ns_seven_13_32=true := by decide +kernel
  exact Affine.cardSeven hp (by decide) (by decide) seven_enough
private theorem pass_seven_13_32_0_0_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 0 0 :=
  Tilt.agree (xs:=[⟨334690,5618,1795489,427782203413119134787,39788,0,0,0,0,0,0⟩,⟨336280,5514,1881657,436154599300747577536,36220,0,0,0,0,0,0⟩,⟨337570,5552,1897013,438838299057202173332,44766,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_1_1_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 1 1 :=
  Tilt.agree (xs:=[⟨334305,5618,1783269,426556161740184204431,42679,0,0,0,0,0,0⟩,⟨335709,5513,1863538,434321350942364428561,40845,0,0,0,0,0,0⟩,⟨337186,5543,1897013,438141643639214756653,36403,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_2_2_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 2 2 :=
  Tilt.agree (xs:=[⟨333780,5610,1769192,425193541460065200817,43426,0,0,0,0,0,0⟩,⟨334850,5508,1837464,431837630660330738886,39202,0,0,0,0,0,0⟩,⟨336975,5525,1897013,438007343706411006452,40481,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_3_3_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 3 3 :=
  Tilt.agree (xs:=[⟨333160,5603,1751730,423452320041954071249,47348,0,0,0,0,0,0⟩,⟨333766,5499,1805398,428657992367217042375,44646,0,0,0,0,0,0⟩,⟨336094,5510,1877038,435718234794432846280,41270,0,0,0,0,0,0⟩,⟨337058,5534,1897013,437888009392494103006,48094,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_4_4_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 4 4 :=
  Tilt.agree (xs:=[⟨333211,5593,1756572,423913556504216714724,51184,0,0,0,0,0,0⟩,⟨334001,5499,1813018,429403400955339182944,47493,0,0,0,0,0,0⟩,⟨336189,5506,1881512,436168495145321528584,43220,0,0,0,0,0,0⟩,⟨336948,5516,1897013,438413869819597467978,29261,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_5_5_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 5 5 :=
  Tilt.agree (xs:=[⟨333891,5580,1782504,426511675400280047310,51378,0,0,0,0,0,0⟩,⟨335066,5494,1849276,432960527156716735991,49720,0,0,0,0,0,0⟩,⟨336810,5519,1897013,437733843404322333682,46448,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_6_6_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 6 6 :=
  Tilt.agree (xs:=[⟨334449,5564,1805647,428838013331337632441,51203,0,0,0,0,0,0⟩,⟨336100,5503,1879679,436023843881499398457,48409,0,0,0,0,0,0⟩,⟨337050,5523,1897013,438380479331619796267,50558,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_7_7_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1703923 1897014 7 7 :=
  Tilt.agree (xs:=[⟨334775,5535,1825856,430850679234795416118,51082,0,0,0,0,0,0⟩,⟨336643,5499,1897013,437952605637397047665,47535,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_0 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1897014 1986097 0 7 :=
  Tilt.agree (xs:=[⟨337023,5501,1910298,439231500871419290169,0,0,0,0,0,0,0⟩,⟨337435,5510,1920434,440235533413389799540,0,0,0,0,0,0,0⟩,⟨335999,5345,1933261,441452798799153964723,0,0,0,0,0,0,0⟩,⟨336773,5357,1954588,443518557157548386997,0,0,0,0,0,0,0⟩,⟨337674,5353,1986096,446571176024002709561,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_5 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 1986097 2180768 0 7 :=
  Tilt.agree (xs:=[⟨338993,5364,2025774,450448522592201521479,0,0,0,0,0,0,0⟩,⟨340241,5366,2066472,454445112444034021671,0,0,0,0,0,0,0⟩,⟨341454,5376,2102773,458039810400982095600,0,0,0,0,0,0,0⟩,⟨340579,5218,2137963,461404029794170513010,0,0,0,0,0,0,0⟩,⟨341994,5231,2180767,465572678095157800169,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_10 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 2180768 2411246 0 7 :=
  Tilt.agree (xs:=[⟨343432,5235,2228045,470196433239096395702,0,0,0,0,0,0,0⟩,⟨344863,5243,2273241,474659583106145524714,0,0,0,0,0,0,0⟩,⟨344055,5092,2313746,478561370022331973468,0,0,0,0,0,0,0⟩,⟨345551,5103,2360931,483149142643215984485,0,0,0,0,0,0,0⟩,⟨347115,5112,2411245,488079322689382466433,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_15 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 2411246 2656401 0 7 :=
  Tilt.agree (xs:=[⟨348610,5120,2459470,492846103473239985231,0,0,0,0,0,0,0⟩,⟨347900,4977,2506043,497318885475264686885,0,0,0,0,0,0,0⟩,⟨349389,4984,2555728,502163328802601974890,0,0,0,0,0,0,0⟩,⟨351080,5001,2607173,507229634467885284707,0,0,0,0,0,0,0⟩,⟨352491,5003,2656400,512096489566711048673,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_20 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 2656401 2922949 0 7 :=
  Tilt.agree (xs:=[⟨351884,4870,2707998,517022912008147663791,0,0,0,0,0,0,0⟩,⟨353527,4880,2762386,522345463165252795113,0,0,0,0,0,0,0⟩,⟨355142,4890,2815531,527593416026129517206,0,0,0,0,0,0,0⟩,⟨354460,4761,2867540,532602483927902170767,0,0,0,0,0,0,0⟩,⟨356106,4771,2922948,538011478445820428292,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_25 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 2922949 3186638 0 7 :=
  Tilt.agree (xs:=[⟨357709,4778,2978419,543466659312478862064,0,0,0,0,0,0,0⟩,⟨357668,4698,3028375,548348140218448229372,0,0,0,0,0,0,0⟩,⟨358293,4652,3082736,553603145491907728999,0,0,0,0,0,0,0⟩,⟨360147,4672,3140098,559224504569919938659,0,0,0,0,0,0,0⟩,⟨358719,4526,3186637,563823711129594593774,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_30 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 3186638 3466043 0 7 :=
  Tilt.agree (xs:=[⟨360937,4569,3242765,569230947763529251268,0,0,0,0,0,0,0⟩,⟨361382,4519,3296718,574536898095231436666,0,0,0,0,0,0,0⟩,⟨362760,4517,3352593,579994005637091231165,0,0,0,0,0,0,0⟩,⟨364199,4517,3409397,585561186654722809024,0,0,0,0,0,0,0⟩,⟨365634,4517,3466042,591134175671491055029,0,0,0,0,0,0,0⟩]) (by decide +kernel)
private theorem pass_seven_13_32_0_7_35 : Tilt.Coverage 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 3466043 3566881 0 7 :=
  Tilt.agree (xs:=[⟨367037,4517,3521424,596603205497330678012,0,0,0,0,0,0,0⟩,⟨368239,4517,3566880,601304518175706726779,0,0,0,0,0,0,0⟩]) (by decide +kernel)
theorem plan_seven_13_32 : GapPolygon 13 7 32 := by
  have h : Tilt.MapReady 13 7 376416 147497 31043 62090 2 3 2693474 4517 320167811273052699826075 32 := (Tilt.Coverage.join (Tilt.Coverage.stack (Tilt.Coverage.stack (Tilt.Coverage.stack pass_seven_13_32_0_0_0 pass_seven_13_32_1_1_0) (Tilt.Coverage.stack pass_seven_13_32_2_2_0 pass_seven_13_32_3_3_0)) (Tilt.Coverage.stack (Tilt.Coverage.stack pass_seven_13_32_4_4_0 pass_seven_13_32_5_5_0) (Tilt.Coverage.stack pass_seven_13_32_6_6_0 pass_seven_13_32_7_7_0))) (Tilt.Coverage.join (Tilt.Coverage.join (Tilt.Coverage.join pass_seven_13_32_0_7_0 pass_seven_13_32_0_7_5) (Tilt.Coverage.join pass_seven_13_32_0_7_10 pass_seven_13_32_0_7_15)) (Tilt.Coverage.join (Tilt.Coverage.join pass_seven_13_32_0_7_20 pass_seven_13_32_0_7_25) (Tilt.Coverage.join pass_seven_13_32_0_7_30 pass_seven_13_32_0_7_35))))
  exact ⟨376416,147497,31043,62090,2693474,4517,320167811273052699826075,card_seven_13_32,h⟩
end Aster71.Bevel
end UnitSevenPolygon

section UnitSevenRoute
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Bevel
variable {ξ χ : ℕ}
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

variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem fleet_polygon {m₀ : ℕ} {μ₀ : ℕ → ℕ} (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤m₀,finrank E (cap (t+1))=finrank E (cap t)+μ₀ t)
    (hv : ∀ P ∈ V,ρ P ∈ cap (m₀+1))
    (hr : ∀ t≤m₀,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1))) (r : ℕ) :
    layerLimit E ρ (Banner.layer V H l a w d n r) (due m₀ μ₀ bdr r) := by
  intro t p hp hi
  let U := fleet E ρ (Banner.layer V H l a w d n r)
  have he : U ≤ cap (m₀+1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact hv P hP.1
  have hU : Module.Finite E U := by
    have := hf (m₀+1)
    exact Submodule.finiteDimensional_of_le he
  have hx : Submodule.span E (Set.range fun i => ρ (p i)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact enters (hp i)
  have ht := Submodule.finrank_mono hx
  rw [finrank_span_eq_card hi,Fintype.card_fin] at ht
  have hb := slice_bound (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
    (fun i hi hs => (hr i hi).mono_left (slower hs))
  rw [inf_eq_left.mpr he] at hb
  exact ht.trans hb

theorem sievePolygon {m₀ : ℕ} [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤m₀,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (m₀+1))
    (hg : ∑ t ∈ range (m₀+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤m₀,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤m₀,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr (m₀)),LC H ∣ P :=
    fun P hP => zero_factor hz (hx (m₀) le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr (m₀)),due (m₀) (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due (m₀) (fun t => (l+1)*fees t) bdr) (m:=bdr (m₀)) hz
    (fun r _ => fleet_polygon (w:=w) (m₀:=m₀) (μ₀:=fun t => (l+1)*fees t) h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hsl hv hs)))






variable [Fintype ι] [CharP k 2130706433]
theorem extraPolygon (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hW : Banner.width (toE H)=7) (h₇ : Raw.index H=7)
    (hcap : 2*q₀+1≤w) (hz : 3*z+3≤w)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=3) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 3 L₁ m e δ c)
    (ht : ∑ t ∈ range (7*w/6+1),
      SevenBox.incrementC a w z q₀ H.totalDegree (Raw.index H) 7 t*bdr t ≤ c) :
    ∃ t≤7*w/6,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ SevenBox.roofC φ l a w z q₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤3 ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  obtain ⟨hPair,hLin⟩ := SevenBox.seven_span hW ((base_index _).trans h₇)
  have hmark : SevenBox.spanIndex (toE H)=7 := by
    rw [SevenBox.spanIndex,hPair,hLin]
    decide
  have hr (t : ℕ) := SevenBox.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint hLin l t
  simp_rw [base_degree,base_index,hmark] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sievePolygon (m₀:=7*w/6) (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (SevenBox.roof_startC φ l a w z q₀) (SevenBox.roof_monoC φ l a w z q₀)
    (fun _ => SevenBox.roof_finiteC) (fun t _ => hr t)
    (fun P hP => SevenBox.project_capC φ hcap hz (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  · refine Submodule.span_mono (Set.image_mono ?_) hy
    intro P h
    exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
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

variable {χ : ℕ}

theorem selectPolygon {z₀ p₀ : ℕ} (hW : Banner.width H=7) (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈SevenBox.roofC φ l a w z₀ p₀ (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  rw [Affine.laneStride] at hu
  obtain ⟨hrf,hcl⟩ := SevenBox.roof_bounds hroof
  have hguard := Plane.seven_guarded hφ hf hsep hd hb hsmall hW (by omega : n<k+1) h₀ hrf hcl
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hrf (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem selectBFPolygon {z₀ p₀ : ℕ} (hW : Banner.width H=7) (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈SevenBox.roofC φ l a w z₀ p₀ (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  rw [Affine.laneStride] at hu
  obtain ⟨hrf,hcl⟩ := SevenBox.roof_bounds hroof
  have hguard := Plane.seven_guarded hφ hf hsep hd hb hsmall hW (by omega : n<k+1) h₀ hrf hcl
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hrf (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem rejectBPolygon {z₀ p₀ : ℕ} (hW : Banner.width H=7) (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈SevenBox.roofC φ l a w z₀ p₀ (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.Mixed (Affine.lane χ) b u₁ a w l e 6 n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectPolygon hW hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBFPolygon hW hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem Trace.gapPolygon {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hq : Banner.width (toE H)=7) (hp₃ : DoubleCut.topPair H=3) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapPolygon H.totalDegree (Raw.index H) χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ :=
    Bevel.Tilt.choose_funds hfund τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨r,hr,hs⟩ := p.supply
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraPolygon hh.toAtom τ.positive hq hi p.cap p.endCap htop hp₃ hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve (Or.inr hi) hb hm hg hμ hS') hφ hF hr
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBPolygon (χ:=χ) hq hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end UnitSevenRoute

section UnitSevenPairPlans
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem Trace.seventhPair (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7)
    (hb : 11≤H.totalDegree ∧ H.totalDegree≤16)
    (hq : Banner.width (toE H)=7) (htop : Clipped.endWeight H=2)
    (hGate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H)) : False := by
  obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  by_cases hx : H.totalDegree=13 ∧ χ=32
  · refine τ.gapPolygon g hh (by omega) hq (seven_pair hi hq) htop hi
      (by omega) hGate hm hinc hg ?_
    rw [hx.1,hi,hx.2]
    exact plan_seven_13_32
  refine τ.gapSeven g hh (by omega) hq (seven_pair hi hq) htop (Or.inr hi)
    (by omega) hGate hm hinc hg ?_
  have hχ : χ=32 ∨ χ=33 := by omega
  rw [hi]
  obtain ⟨hb₀,hb₁⟩ := hb
  rcases hχ with rfl|rfl <;> interval_cases H.totalDegree
  · exact plan_seven_11_32
  · exact plan_seven_12_32
  · exfalso; omega
  · exact plan_seven_14_32
  · exact plan_seven_15_32
  · exact plan_seven_16_32
  · exact plan_seven_11_33
  · exact plan_seven_12_33
  · exact plan_seven_13_33
  · exact plan_seven_14_33
  · exact plan_seven_15_33
  · exact plan_seven_16_33

end Aster71.Swell

end
end UnitSevenPairPlans
