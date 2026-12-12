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
  h4 : (-5533652+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-49385+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-142305+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481466+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1273608479) + (-3700) * (tax) + (-2880) * (n0) + (-2880) * (n1) + (-2140) * (exceptional) + (1840) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1273608480) + (-3699) * (tax) + (-2880) * (n0) + (-2880) * (n1) + (-2140) * (exceptional) + (-1) * (t) + (1840) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10299804465896934081060) + (-4380675333154600) * (tax) + (90627432496062756) * (n0) + (45309335983965396) * (n1) + (-44522477524017596) * (n3) + (2195656638259810) * (exceptional) + (40195454183188858) * (t) + (2189001870232160) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10301102680056240796900) + (-4380970689243600) * (tax) + (90628117909938686) * (n0) + (45310023876201126) * (n1) + (-44519557753674456) * (n3) + (2194615364407310) * (exceptional) + (40195451984964438) * (t) + (2185917503844960) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-10302027336595866096150) + (-4380379737490600) * (tax) + (90628807885938686) * (n0) + (45310713852201126) * (n1) + (-44519557753674456) * (n3) + (2195128054907310) * (exceptional) + (40195156628875438) * (t) + (2185476685844960) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20599608915703418146474) + (-8761350659464200) * (tax) + (181254864850519750) * (n0) + (90618671897135310) * (n1) + (-89044954978466988) * (n3) + (4391313273089350) * (exceptional) + (80390908303571304) * (t) + (4378003737041920) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20602205344022031578154) + (-8761941371642200) * (tax) + (181256235678271610) * (n0) + (90620047681606770) * (n1) + (-89039115437780708) * (n3) + (4389230725384350) * (exceptional) + (80390903907122464) * (t) + (4371835004267520) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-20604054657101282176654) + (-8760759468136200) * (tax) + (181257615630271610) * (n0) + (90621427633606770) * (n1) + (-89039115437780708) * (n3) + (4390256106384350) * (exceptional) + (80390313194944464) * (t) + (4370953368267520) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
