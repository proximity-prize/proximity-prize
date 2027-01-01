import ProximityPrize.SubmissionLower.Arc029
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scale(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 2 else 0
def tail(x:Shape):=Finsupp.weight scale x
theorem tail_eq(x:Shape):tail x=x 2+2*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega
def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)
def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)
theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega
theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E
theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner.Angle18
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)
def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance
theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega
theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg
end Aster71.Banner.Angle18
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)
theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]
end Aster71.Banner.Angle18
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
end Aster71.Banner.Angle18
end
end
