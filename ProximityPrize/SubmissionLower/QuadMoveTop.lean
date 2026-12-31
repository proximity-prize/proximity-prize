import ProximityPrize.SubmissionLower.QuadFormalImage
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
variable{k:Type} [Field k]
private abbrev Frame(k:Type)[Field k]:=MvPolynomial (Fin 4) (Polynomial k)

private def lift0:Form k →+* Frame k:=
 eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,X 0,X 1,0]

private theorem lift_image:image (lift0 (k:=k)) (X 2) (X 3)=RingHom.id _:=by
 have he:Polynomial.eval₂RingHom ((lift0 (k:=k)).comp C) (lift0 (X 0))=C:=by
  ext a<;>simp[lift0]
 unfold image
 rw[he]
 ext1
 · apply RingHom.ext
   intro p
   simp
 · rename_i i
   fin_cases i<;>simp[lift0]

private theorem lift_degree(A:Form k):degreeOf 3 (lift0 A)=0:=by
 induction A using MvPolynomial.induction_on with
 | C c=>simp[lift0]
 | add p q hp hq=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[hp,hq];simp))
 | mul_X p i hp=>
  rw[map_mul]
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  rw[hp]
  fin_cases i<;>simp[lift0,degreeOf_X]

private theorem lift_sum(A B:Frame k)
  (hA:degreeOf 3 A=0)(hB:degreeOf 3 B=0):degreeOf 3 (A+B)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[hA,hB];simp))

private theorem lift_power(F:Form k)(n:ℕ):
  degreeOf 3 (lift0 F*X 2^n)=0:=by
 apply Nat.eq_zero_of_le_zero
 exact(degreeOf_mul_le ..).trans ((Nat.add_le_add le_rfl (degreeOf_pow_le ..)).trans
  (by simp[lift_degree,degreeOf_X]))

theorem part_ne{H:MvPolynomial (Fin 4) (Polynomial k)}
  (hw:weightedTotalDegree Fin.val H≤7)(hh:degreeOf 3 H=2):
  part H 0 2≠0:=by
 intro hE
 have he:=expand hw lift0 (X 2) (X 3)
 rw[lift_image,RingHom.id_apply,hE,map_zero,zero_mul,zero_add] at he
 have hs (F:Form k):degreeOf 3 (lift0 F*X 2)=0:=by
  simpa using lift_power F 1
 have hu:degreeOf 3 H≤1:=by
  rw[he]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[lift_sum _ _ (lift_sum _ _ (lift_power ..) (hs _)) (lift_degree _)]
    simp[degreeOf_X]
  · rw[lift_sum _ _ (lift_sum _ _ (lift_sum _ _ (lift_power ..) (lift_power ..)) (hs _)) (lift_degree _)]
    decide
 omega

end Aster71.Plane.QuadTaylor.FormalFlow
end
