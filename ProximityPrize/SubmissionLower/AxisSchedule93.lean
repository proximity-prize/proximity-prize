import ProximityPrize.SubmissionLower.AxisMirrorLedger90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)


theorem bank2868 : Bank 4000 2868 730705453645824 7242068620842 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2868,4000,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 730705453645824 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4000 900 7242068620842 (by decide) (by decide +kernel)

theorem bank2880 : Bank 4017 2880 737577216245760 7341692793611 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2880,4017,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 737577216245760 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4017 900 7341692793611 (by decide) (by decide +kernel)

theorem bank2892 : Bank 4034 2892 744482990456832 7442246034332 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2892,4034,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 744482990456832 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4034 900 7442246034332 (by decide) (by decide +kernel)

theorem bank2904 : Bank 4051 2904 751422776279040 7543732769618 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2904,4051,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 751422776279040 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4051 900 7543732769618 (by decide) (by decide +kernel)

theorem bank2916 : Bank 4067 2916 758396573712384 7640106403786 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2916,4067,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 758396573712384 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4067 900 7640106403786 (by decide) (by decide +kernel)

theorem bank2928 : Bank 4084 2928 765404382756864 7743417853282 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2928,4084,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 765404382756864 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4084 900 7743417853282 (by decide) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
