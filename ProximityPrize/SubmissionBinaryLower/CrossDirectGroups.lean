import ProximityPrize.SubmissionBinaryLower.CrossDirectDefs
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
def form1 (x : ℕ → ℚ) : ℚ := -x 5
def P1 (x : ℕ → ℚ) : Prop := form1 x ≤0
def form3 (x : ℕ → ℚ) : ℚ := -x 7
def P3 (x : ℕ → ℚ) : Prop := form3 x ≤0
def form230 (x : ℕ → ℚ) : ℚ := -23898514873506814063652+4330922814895838*x 2+11926129281111996*x 4+5962028001004356*x 5-3794857713416986*x 6+4708424560*x 7
def P230 (x : ℕ → ℚ) : Prop := form230 x ≤0
def form231 (x : ℕ → ℚ) : ℚ := -23898481795206195495738+4330922377470696*x 2+11926132470788754*x 4+5962031793057234*x 5-3794681763687052*x 6+9102643680*x 7
def P231 (x : ℕ → ℚ) : Prop := form231 x ≤0
def form232 (x : ℕ → ℚ) : ℚ := -47797029723115069645270+8661845625460734*x 2+23852258550297830*x 4+11924055996046670*x 5-7589715423039108*x 6+9416849120*x 7
def P232 (x : ℕ → ℚ) : Prop := form232 x ≤0
def form233 (x : ℕ → ℚ) : ℚ := -47796963566513832509442+8661844750610450*x 2+23852264929651346*x 4+11924063580152426*x 5-7589363523579240*x 6+18205287360*x 7
def P233 (x : ℕ → ℚ) : Prop := form233 x ≤0
def GCompanionUpper (x : ℕ → ℚ) : Prop := P20 x ∨ P28 x
def GFourthUpper (x : ℕ → ℚ) : Prop := P21 x ∨ P26 x ∨ P27 x
def GPolarUpper (x : ℕ → ℚ) : Prop := P22 x ∨ P25 x
def GPriceFailure (x : ℕ → ℚ) : Prop := P19 x ∨ P29 x ∨ P30 x ∨ P31 x ∨ P32 x ∨ P33 x
def GSecondPlaneUpper (x : ℕ → ℚ) : Prop := P23 x ∨ P24 x
def Gold (x : ℕ → ℚ) : Prop := P219 x ∨ P229 x ∨ P230 x ∨ P231 x ∨ P232 x ∨ P233 x
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
