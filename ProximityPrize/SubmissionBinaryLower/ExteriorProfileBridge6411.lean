import ProximityPrize.SubmissionBinaryLower.ExteriorNativePrice6411
import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorScalar6411

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open ReceiverExteriorScalar6411

set_option autoImplicit false
set_option maxHeartbeats 500000

abbrev ExteriorProfileRows6411 (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ) : Prop :=
  NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf:ℚ)-5242874) s2e r

theorem plan13_exterior_lower6411 (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorProfileRows6411 a r x s2e) :
    ExteriorLowerPass6411 false a r := by
  obtain ⟨hs,hc,hr⟩ := plan13_exterior_rectangles6411 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
    ((a.wf:ℚ)-5242874) s2e r rows
  refine ⟨?_,?_,?_⟩
  case refine_1 => apply (Int.cast_le (R:=ℚ)).mp; norm_num [lowerRoomSource]; linarith only [hs]
  case refine_2 => apply (Int.cast_le (R:=ℚ)).mp; norm_num [lowerRoomCofactor]; linarith only [hc]
  case refine_3 => apply (Int.cast_lt (R:=ℚ)).mp; norm_num [lowerMargin]; linarith only [hr]


#print axioms plan13_exterior_lower6411

theorem plan16_exterior_lower6411 (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorProfileRows6411 a r x s2e) (e86 : 5506159 ≤ a.wf+4*a.n0+2*a.n1) :
    ExteriorLowerPass6411 true a r := by
  have branch : 5506159-(a.wf:ℚ)-4*a.n0-2*a.n1≤0 := by
    have qbranch := (Int.cast_le (R:=ℚ)).mpr e86
    push_cast at qbranch
    linarith only [qbranch]
  obtain ⟨hs,hc,hr⟩ := plan16_exterior_rectangles6411 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
    ((a.wf:ℚ)-5242874) s2e r rows (by linarith only [branch])
  refine ⟨?_,?_,?_⟩
  case refine_1 => apply (Int.cast_le (R:=ℚ)).mp; norm_num [lowerRoomSource]; linarith only [hs]
  case refine_2 => apply (Int.cast_le (R:=ℚ)).mp; norm_num [lowerRoomCofactor]; linarith only [hc]
  case refine_3 => apply (Int.cast_lt (R:=ℚ)).mp; norm_num [lowerMargin]; linarith only [hr]


#print axioms plan16_exterior_lower6411

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
