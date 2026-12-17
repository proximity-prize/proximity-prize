import ProximityPrize.SubmissionLower.Jet91Shadow
import ProximityPrize.SubmissionLower.Jet91Cylinder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open Polynomial MvPolynomial
open K1_13 (Geom Row InBox shape indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
noncomputable section


theorem exists_support95 {p : Shape} {g : Row 4} (hb : p.j ≤ p.b) (hj : 3*p.t ≤ p.j)
    (ht : 2 ≤ p.t) (hg : InBox (shape g) p) (C : Ideal GeoJets5) (hc : C.IsPrime) :
    ∃ a : GeoJets5, Support g p a C := by
  classical
  have hs : Spec p g := ⟨by omega,by omega,ht,hg⟩
  let a := if generic5 (second g) ∈ C then 1 else generic5 (second g)
  have he : a=generic5 (second g) ∨ generic5 (second g) ∈ C := by
    unfold a; split <;> [right; left] <;> first | assumption | rfl
  have ha : Base (delta p) a := by
    unfold a; split
    · exact base_one _
    · exact hs.base
  have hn : a ∉ C := by
    unfold a;split
    · exact (Ideal.ne_top_iff_one C).mp hc.ne_top
    · assumption
  refine ⟨a,ha,hn,?_⟩
  intro n
  constructor
  · apply Build.in_shadow hs ha C he n
    have hu := Build.den p g n
    simp only [mul_sub,mul_one] at hu ⊢
    exact hu.weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    exact Build.in_shadow hs ha C he n (Build.pad hs n i hi)

end

end Jet91
