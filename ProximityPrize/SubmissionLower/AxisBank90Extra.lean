import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open K1_14 (Shape)
theorem bankX4030 : Bank 4030 2902 750263783391232 7418502630052 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2902,4030,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 750263783391232 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4030 900 7418502630052 (by decide) (by decide +kernel)

theorem bankX4040 : Bank 4040 2909 754324391854080 7477958061322 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2909,4040,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 754324391854080 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4040 900 7477958061322 (by decide) (by decide +kernel)

theorem bankX4050 : Bank 4050 2915 757814124871680 7537737041692 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2915,4050,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 757814124871680 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4050 900 7537737041692 (by decide) (by decide +kernel)

theorem bankX4010 : Bank 4010 2888 742177286651904 7300558810812 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2888,4010,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 742177286651904 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4010 900 7300558810812 (by decide) (by decide +kernel)

theorem bankX4020 : Bank 4020 2895 746214748323840 7359369846882 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2895,4020,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 746214748323840 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4020 900 7359369846882 (by decide) (by decide +kernel)

theorem bankX4070 : Bank 4070 2929 765989902090240 7658269253732 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2929,4070,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 765989902090240 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4070 900 7658269253732 (by decide) (by decide +kernel)

theorem bankX4000 : Bank 4000 2881 738151398375424 7242068620842 := by
  refine ⟨?_,?_,by decide,by decide,by decide,by decide,by unfold TerminalBanks.inside;decide,by decide⟩
  · let s:Shape:=⟨2881,4000,900,491000⟩
    have eq:=P1_7_1_2.six_nodeRows s (by decide) (by decide)
    have closed : 262144 * P1_7_1_2.sixPerNode (s.m - 2*s.J) s.J = 6 * 738151398375424 := by decide
    rw [closed] at eq
    change P1_7_1.nodeRows s≤_
    omega
  · exact _root_.ZPoleFast.certified_of_fast 4000 900 7242068620842 (by decide) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end

