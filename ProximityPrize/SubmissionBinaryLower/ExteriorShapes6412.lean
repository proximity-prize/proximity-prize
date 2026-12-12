import Mathlib
namespace ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
structure NativeRows (x:Fin 21→ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho:ℚ) : Prop where
  h0 : (-(n0) ≤ 0)
  h1 : (-(n3) ≤ 0)
  h2 : (-(exceptional) ≤ 0)
  h3 : (-(n1)+e1 ≤ 0)
  h4 : (-5528232+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-43913+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-126769+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481627+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
  h19 : (x 2+(3)*(x 3)+(2)*(x 4)+-(x 11)+x 14+x 15+x 16 ≤ 0)
  h20 : (2621425+(1048576)*(x 10)+(-524288)*(x 20) ≤ 0)
  h22 : ((-2097152)*(x 0)+n0=0)
  h23 : ((-2097152)*(x 1)+n1=0)
  h24 : ((-2097152)*(x 3)+n3=0)
  h25 : ((-1048575)*(x 20)+wf=0)
  h26 : (-(x 14) ≤ 0)
  h27 : (-(x 16) ≤ 0)
  h29 : (-(x 4) ≤ 0)
  h31 : (-(x 8) ≤ 0)
  h33 : ((-2097152)*(x 14)+(-2097152)*(x 16)+(-2097152)*(x 18)+e1 ≤ 0)
  h34 : (-(e1) ≤ 0)
  h35 : ((-4194304)*(x 4)+(-2097152)*(x 10)+(-4194304)*(x 14)+(-4194304)*(x 16)+(-4194304)*(x 18)+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(s2e) ≤ 0)
  h36 : (-(s2e) ≤ 0)
  h89 : (-(rho) ≤ 0)
  h90 : (1048574+(2097152)*(x 6)+(6291456)*(x 7)+(10485760)*(x 8)+-(wf)+tax+-(n0)+-(n3)+-(exceptional)+-(e1)+-(rho) ≤ 0)

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1111736129) + (-3600) * (tax) + (-2760) * (n0) + (-2760) * (n1) + (-2160) * (exceptional) + (1840) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1111736131) + (-3599) * (tax) + (-2760) * (n0) + (-2760) * (n1) + (-2160) * (exceptional) + (-1) * (t) + (1840) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10331702812160431668660) + (-4017475133638800) * (tax) + (92652721524226576) * (n0) + (46322255342872636) * (n1) + (-44753037477909256) * (n3) + (1912632881955960) * (exceptional) + (40319238835177188) * (t) + (2006442769089360) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10332744948849900365650) + (-4017747180280800) * (tax) + (92653342653475806) * (n0) + (46322879087581566) * (n1) + (-44750213834434016) * (n3) + (1911895822731660) * (exceptional) + (40319236559051343) * (t) + (2003511266084160) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10333567732268012594650) + (-4017202860196800) * (tax) + (92653968621475806) * (n0) + (46323505055581566) * (n1) + (-44750213834434016) * (n3) + (1912385710731660) * (exceptional) + (40318964512409343) * (t) + (2003093954084160) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20663405607660082451174) + (-8034950260797600) * (tax) + (185305442899012710) * (n0) + (92644510611032250) * (n1) + (-89506074883634248) * (n3) + (3825265760827620) * (exceptional) + (80638477605322209) * (t) + (4012885534940320) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20665489881039019845154) + (-8035494354081600) * (tax) + (185306685157511170) * (n0) + (92645758100450110) * (n1) + (-89500427596683768) * (n3) + (3823791642379020) * (exceptional) + (80638473053070519) * (t) + (4007022528929920) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20667135447875244303154) + (-8034405713913600) * (tax) + (185307937093511170) * (n0) + (92647010036450110) * (n1) + (-89500427596683768) * (n3) + (3824771418379020) * (exceptional) + (80637928959786519) * (t) + (4006187904929920) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
