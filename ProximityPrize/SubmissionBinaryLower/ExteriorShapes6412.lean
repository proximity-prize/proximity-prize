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
  h4 : (-5518542+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-36000+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-95643+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481948+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1006181879) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2940) * (exceptional) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]
#print axioms rect0

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1006181880) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2940) * (exceptional) + (-1) * (t) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]
#print axioms rect1

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-17931455970583527917255) + (-7801099855840975) * (tax) + (158362790894758086) * (n0) + (79173909860326436) * (n1) + (-77654144270844706) * (n3) + (826636287190) * (exceptional) + (70801912330097633) * (t) + (1948855785516032) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner10

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-17933005932647970516545) + (-7801459226969350) * (tax) + (158363588533317566) * (n0) + (79174710270516666) * (n1) + (-77650722400962716) * (n3) + (1629817555240) * (exceptional) + (70801909852003588) * (t) + (1946887952218112) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner11

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-17934034462851643085170) + (-7800740211668850) * (tax) + (158364391281942566) * (n0) + (79175513019141666) * (n1) + (-77650722400962716) * (n3) + (2432566180240) * (exceptional) + (70801550480875213) * (t) + (1946608355418112) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner12

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-35862911923237829009894) + (-15602199703880700) * (tax) + (316725581631153070) * (n0) + (158347819641479220) * (n1) + (-155308288464033898) * (n3) + (1653272574380) * (exceptional) + (141603824589392579) * (t) + (3897711569082368) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner20

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-35866011847366714208474) + (-15602918446137450) * (tax) + (316727176908272030) * (n0) + (158349420461859680) * (n1) + (-155301444724269918) * (n3) + (3259635110480) * (exceptional) + (141603819633204489) * (t) + (3893775902486528) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner21

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-35868068907774059345724) + (-15601480415536450) * (tax) + (316728782405522030) * (n0) + (158351025959109680) * (n1) + (-155301444724269918) * (n3) + (4865132360480) * (exceptional) + (141603100890947739) * (t) + (3893216708886528) * (rho) := by
  linarith only [h.h0, h.h1, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]
#print axioms corner22

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
