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
  h6 : (-40013+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-111301+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481787+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1088135879) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1088135880) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (-1) * (t) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11110220872461605026495) + (-4836625479940975) * (tax) + (98184803281712486) * (n0) + (49087913247280836) * (n1) + (-48290877596279906) * (n3) + (1327501193529390) * (exceptional) + (43701002346564073) * (t) + (1207974389025792) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11111741892771660092385) + (-4836984851069350) * (tax) + (98185600916155966) * (n0) + (49088713653355066) * (n1) + (-48287488242797916) * (n3) + (1327392601795440) * (exceptional) + (43700999879528628) * (t) + (1206006557161472) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11112792800002820161010) + (-4836265835768850) * (tax) + (98186403664780966) * (n0) + (49089516401980066) * (n1) + (-48287488242797916) * (n3) + (1328086132920440) * (exceptional) + (43700640508400253) * (t) + (1205726960361472) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22220441727007066079334) + (-9673250952080700) * (tax) + (196369606405061870) * (n0) + (98175826415388020) * (n1) + (-96581755114669098) * (n3) + (2655002384918580) * (exceptional) + (87402004622641419) * (t) + (2415948776101888) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22223483767627176211114) + (-9673969694337450) * (tax) + (196371201673948830) * (n0) + (98177427227536480) * (n1) + (-96574976407705118) * (n3) + (2654785201450680) * (exceptional) + (87401999688570529) * (t) + (2412013112373248) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22225585582089496348364) + (-9672531663736450) * (tax) + (196372807171198830) * (n0) + (98179032724786480) * (n1) + (-96574976407705118) * (n3) + (2656172263700680) * (exceptional) + (87401280946313779) * (t) + (2411453918773248) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
