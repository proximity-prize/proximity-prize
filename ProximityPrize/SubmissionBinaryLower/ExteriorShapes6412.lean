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
  h6 : (-45446+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-126717+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1212044999) + (-3950) * (tax) + (-3000) * (n0) + (-3000) * (n1) + (-2400) * (exceptional) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1212045000) + (-3949) * (tax) + (-3000) * (n0) + (-3000) * (n1) + (-2400) * (exceptional) + (-1) * (t) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11150305655712862810815) + (-4836625479940975) * (tax) + (98184817290921396) * (n0) + (49087927256489746) * (n1) + (-48330629207912246) * (n3) + (1897843147112200) * (exceptional) + (43701002346564073) * (t) + (1856842419000320) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11151865784623279835105) + (-4836984851069350) * (tax) + (98185631315160326) * (n0) + (49088744052359426) * (n1) + (-48327183182992356) * (n3) + (1897186921230700) * (exceptional) + (43700999879528628) * (t) + (1855019269632000) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11152950524465223903730) + (-4836265835768850) * (tax) + (98186450446410326) * (n0) + (49089563183609426) * (n1) + (-48327183182992356) * (n3) + (1897842226230700) * (exceptional) + (43700640508400253) * (t) + (1854739672832000) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22300611293444975567974) + (-9673250952080700) * (tax) + (196369634423479690) * (n0) + (98175854433805840) * (n1) + (-96661258337869638) * (n3) + (3795686291164100) * (exceptional) + (87402004622641419) * (t) + (3713684835004416) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22303731551265809616554) + (-9673969694337450) * (tax) + (196371262471957550) * (n0) + (98177488025545200) * (n1) + (-96654366288029858) * (n3) + (3794373839401100) * (exceptional) + (87401999688570529) * (t) + (3710038536267776) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22305901030949697753804) + (-9672531663736450) * (tax) + (196372900734457550) * (n0) + (98179126288045200) * (n1) + (-96654366288029858) * (n3) + (3795684449401100) * (exceptional) + (87401280946313779) * (t) + (3709479342667776) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
