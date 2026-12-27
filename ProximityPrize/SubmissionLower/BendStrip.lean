import ProximityPrize.SubmissionLower.Arc025
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def scaleLin (i : Coord) := i.val-1

def tailLin (x : Shape) := Finsupp.weight scaleLin x

theorem tail_eqLin (x : Shape) : tailLin x=x 2+2*x 3 := by
  rw [tailLin,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,scaleLin]
  omega

def widthLin (F : MvPolynomial Coord E) := weightedTotalDegree scaleLin F

def stripLin (a w r : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x<r)

def tailBoxLin (E : Type) [Field E] (a w r : ℕ) :=
  restrictSupport E (↑(stripLin a w r) : Set Shape)

theorem strip_memLin : x∈stripLin a w r ↔ x.degree≤a ∧ ord x≤w ∧ tailLin x<r := by
  rw [stripLin,mem_filter,entry,ord_eq]
  omega

theorem tail_memLin : F∈tailBoxLin E a w r ↔ ∀ x∈F.support,x∈stripLin a w r :=
  mem_restrictSupport_iff E

theorem tail_monoLin (a w : ℕ) : Monotone (tailBoxLin E a w) := by
  intro r s hrs F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hx,hh,ht⟩ := strip_memLin.mp (tail_memLin.mp hF x hx)
  exact strip_memLin.mpr ⟨hx,hh,ht.trans_le hrs⟩

theorem tail_iffLin (hn : F≠0) : F∈tailBoxLin E a w r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ widthLin F<r := by
  rw [tail_memLin]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memLin.mp (h x hx)).2.1,?_⟩
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memLin.mp (h x hx)).2.2
  rintro ⟨ha,hw,hr⟩ x hx
  exact strip_memLin.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceLin : Module.Finite E (tailBoxLin E a w r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeLin (E : Type) [Field E] (a w r : ℕ) :
    finrank E (tailBoxLin E a w r)=(stripLin a w r).card := by
  rw [tailBoxLin,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Banner
end
end

/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailLin (H : MvPolynomial Coord E) (a w r : ℕ) :=
  tailBoxLin E (a-H.totalDegree) (w-idx H) (r-widthLin H)

def tailViewLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w r : ℕ) :=
  (tailBoxLin E a w r).map φ.toLinearMap

instance view_finiteLin : Module.Finite E (tailViewLin φ a w r) := by
  unfold tailViewLin
  infer_instance

theorem tail_productLin (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) :
    H*F ∈ tailBoxLin E a w r ↔ F ∈ residualTailLin H a w r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffLin (mul_ne_zero hh he),residualTailLin,tail_iffLin he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,weight_mul _ hh he,weight_mul _ hh he]
  unfold idx widthLin at *
  omega

theorem tail_kernelLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : tailBoxLin E a w r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailLin H a w r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxLin E a w r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productLin hh hb hu).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productLin hh hb hu).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w)
    (r : ℕ) : finrank E (tailViewLin φ a w r)+(stripLin (a-H.totalDegree) (w-idx H) (r-widthLin H)).card =
      (stripLin a w r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxLin E a w r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelLin hp hh hb hu,inj_map_dim _ hx,
    residualTailLin,tail_sizeLin,tail_sizeLin] at hg
  exact hg

end Aster71.Banner
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowLin (a w q t : ℕ) := (Contact.entries a w w).filter (fun x => tailLin x+q=t)

theorem row_splitLin (a w q t : ℕ) :
    (stripLin a w (t+1-q)).card=(stripLin a w (t-q)).card+(rowLin a w q t).card := by
  have he : stripLin a w (t+1-q)=stripLin a w (t-q) ∪ rowLin a w q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w w <;> simp [rowLin,stripLin,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    Monotone (tailViewLin φ a w) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoLin a w hrs)

theorem view_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (a w : ℕ) :
    tailViewLin φ a w 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffLin he).mp hF).2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementLin (a w b u q t : ℕ) := (rowLin a w 0 t).card-(rowLin (a-b) (w-u) q t).card

theorem view_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (t : ℕ) :
    finrank E (tailViewLin φ a w (t+1)) = finrank E (tailViewLin φ a w t)+
      incrementLin a w H.totalDegree (idx H) (widthLin H) t ∧
    (rowLin (a-H.totalDegree) (w-idx H) (widthLin H) t).card≤(rowLin a w 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoLin φ a w (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumLin hp hh hb hu t
  have h₂ := tail_rank_sumLin hp hh hb hu (t+1)
  have he := row_splitLin a w 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitLin,he] at h₂
  unfold incrementLin
  omega

def roofLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w t : ℕ) :=
  palette l (tailViewLin φ a w t)

theorem roof_monoLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) :
    Monotone (roofLin φ l a w) := fun _ _ ht => palette_mono le_rfl (view_monoLin φ a w ht)

theorem roof_startLin (φ : MvPolynomial Coord E →ₐ[E] L) (l a w : ℕ) : roofLin φ l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofLin,view_startLin] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteLin : Module.Finite E (roofLin φ l a w t) := palette_finite

theorem roof_incrementLin (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (l t : ℕ) :
    finrank E (roofLin φ l a w (t+1)) = finrank E (roofLin φ l a w t)+
      (l+1)*incrementLin a w H.totalDegree (idx H) (widthLin H) t := by
  rw [roofLin,roofLin,palette_dim,palette_dim,(view_incrementLin hp hh hb hu t).1,mul_add]

end Aster71.Banner
end
end

/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

theorem project_capLin (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rack k l a w) :
    project k φ P ∈ roofLin φ l a w (w+1) := by
  obtain ⟨hd,hf⟩ := in_rack.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memLin.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,_⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memLin.mpr ⟨ha,hw,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

end Aster71.Banner
end
end
