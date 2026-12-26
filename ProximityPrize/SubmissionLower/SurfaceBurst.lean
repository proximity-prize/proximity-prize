import ProximityPrize.SubmissionLower.SurfaceCount
import ProximityPrize.SubmissionLower.SurfaceSection
import ProximityPrize.SubmissionLower.SurfaceTrace
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SurfaceCensus
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Idx" => Fin 4
variable {E : Type} [Field E] {I : Ideal (MvPolynomial Idx E)}

theorem crowded {m a b u v : ℚ}
    (hm : 10^40 ≤ m) (ha : 40000 ≤ b) (hb : b ≤ 110000*a)
    (hu : 45*a/100*m^2 < u)
    (hv : v ≤ 3800000*b+1)
    (hcost : u*1000000000000 ≤ v*((m+1)*(m+1)) + 4*(m+1)*1450000^4*1000000000000) :
    False := by
  have hp : 0 < a := by linarith
  have ht : 0 < m := by linarith
  have he : (m+1)*(m+1) ≤ 101/100*m^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm ht.le]
  have h₁ := mul_le_mul_of_nonneg_right (show v ≤ 420000000000*a by linarith)
    (show 0 ≤ (m+1)*(m+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 420000000000*a by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show 1/3 ≤ a by linarith) (sq_nonneg m)
  have h₄ := mul_le_mul_of_nonneg_right hm ht.le
  linarith only [hcost,hu,h₁,h₂,h₃,h₄,hm]

theorem spread (hd : dim I = 2) (ha : affineDegree I ≤ 1800000)
    {b : ℚ} (hz : 40000 ≤ b) (hb : b ≤ 110000*affineDegree I) :
    3800000*b+1 < (affineHilbertFunction I 3800000:ℚ) := by
  by_contra! h
  have ht : affineHilbertFunction I 3800000 < 1450000*1450000*450000 := by
    exact_mod_cast (show (affineHilbertFunction I 3800000:ℚ) < 1450000*1450000*450000 by
      linarith only [ha,hb,h])
  have h₁ : 45*affineDegree I/100 < (affineHilbertPolynomial I).coeff 2 := by
    have hpos : 0 < affineDegree I := by linarith only [hz,hb]
    rw [affineDegree,Polynomial.leadingCoeff,
      show (affineHilbertPolynomial I).natDegree = 2 from hd] at hpos ⊢
    norm_num [Nat.factorial] at hpos ⊢
    linarith
  obtain ⟨m,hm⟩ := eventually_atTop.mp (lower_eventual hd h₁)
  let n := m+10^40
  have ht' := hm n (Nat.le_add_right _ _)
  refine crowded (m:=(n:ℚ)) (by exact_mod_cast (show 10^40 ≤ n from Nat.le_add_left _ _))
    hz hb ht' h ?_
  exact_mod_cast rows_count ht n

end Aster71.SurfaceCensus
namespace Aster71.Trace
open MvPolynomial Finset Filter Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Idx" => Fin 4
variable {E : Type} [Field E] {I P : Ideal (MvPolynomial Idx E)}
    {B : Box Idx} {j : K → Idx → E} {T : Finset K} {n s v l r : ℕ}
    {D : Derivation ℤ (MvPolynomial Idx E) (MvPolynomial Idx E)}
theorem full_section (h : I ≤ P)
    (hc : affineHilbertFunction P n < affineHilbertFunction I n) :
    ∃ g : MvPolynomial (Fin 4) E, g ∈ P ∧ g ∉ I ∧ g.totalDegree ≤ n := by
  let f := ((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
    (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
  exact fun hm => hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))

theorem tangent_many [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (ha : affineDegree I ≤ 1800000)
    (hz : 40000 ≤ affineDegree P) (ha' : 900*affineDegree I ≤ affineDegree P)
    (hb : affineDegree P ≤ 110000*affineDegree I)
    (hv : 165 ≤ v) (hr : 75180 ≤ r) (hs : v ≤ s) : Tangent D P := by
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz'⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz') 3800000
  have hbig := SurfaceCensus.spread hd ha hz hb
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hbig
  norm_num [Nat.factorial] at hsmall hbig
  obtain ⟨g,hg,hg',hg₀⟩ := full_section hip (Nat.cast_lt.mp (hsmall.trans_lt hbig))
  have hg₁ : Still D P 4500 g := h.impose hc hg (k:=70000) (by omega) (by omega) (by omega)
  apply trace_tangent hi hd hip h.prime h.dim_eq ht hg' hg₁ (by decide)
  have hi' := affineDegree_pos hi.ne_top
  have hh : (g.totalDegree:ℚ) ≤ 3800000 := by exact_mod_cast hg₀
  push_cast
  linarith only [ha',mul_le_mul_of_nonneg_right hh hi'.le,hi']

end Aster71.Trace
end
