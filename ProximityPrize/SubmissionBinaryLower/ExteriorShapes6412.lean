import Mathlib
namespace ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
structure EvenRows (x:Fin 21→ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho:ℚ) : Prop where
  h0 : (-(n0) ≤ 0)
  h1 : (-(n3) ≤ 0)
  h2 : (-(exceptional) ≤ 0)
  h3 : (-(n1)+e1 ≤ 0)
  h4 : (-5518542+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-42725+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-119039+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481707+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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
  nonnegativeD1 : 0 ≤ x 18
  nonnegativeA0 : 0 ≤ x 5
  nonnegativeN1 : 0 ≤ n1
  nativeGap : wf + 2097152 * x 5 - 2097152 * x 6 - 6291456 * x 7 - 10485760 * x 8 ≤ 1069545

private theorem even_rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1087175879) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89, h.h90, h.nonnegativeA0, h.nonnegativeN1, h.nativeGap]

private theorem even_rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1087175880) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (-1) * (t) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89, h.h90, h.nonnegativeA0, h.nonnegativeN1, h.nativeGap]

private theorem even_corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11130248574366991906495) + (-4836625479940975) * (tax) + (98184803281712486) * (n0) + (49087913247280836) * (n1) + (-48290877596279906) * (n3) + (1327501193529390) * (exceptional) + (43701002346564073) * (t) + (1532408404013056) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h35, h.h36, h.h90, h.nonnegativeD1]

private theorem even_corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11131771963031074172385) + (-4836984851069350) * (tax) + (98185600916155966) * (n0) + (49088713653355066) * (n1) + (-48287488242797916) * (n3) + (1327392601795440) * (exceptional) + (43700999879528628) * (t) + (1530512913396736) * (rho) := by
  linarith only [h.h90, h.h36, h.h35, h.h34, h.h33, h.h7, h.h31, h.h29, h.h27, h.h26, h.h25, h.h24, h.h23, h.h6, h.h22, h.h20, h.h1, h.h19, h.h5, h.h18, h.h17, h.h16, h.h14, h.h0, h.h12, h.h13]

private theorem even_corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11132822608140234241010) + (-4836265835768850) * (tax) + (98186403664780966) * (n0) + (49089516401980066) * (n1) + (-48287488242797916) * (n3) + (1328086132920440) * (exceptional) + (43700640508400253) * (t) + (1530233316596736) * (rho) := by
  linarith only [h.h0, h.h33, h.h14, h.h90, h.h16, h.h17, h.h18, h.h5, h.h12, h.h19, h.h35, h.h20, h.h1, h.h22, h.h6, h.h23, h.h36, h.h24, h.nonnegativeD1, h.h25, h.h26, h.h27, h.h29, h.h31, h.h7, h.h13]

private theorem even_corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22260497130785536799334) + (-9673250952080700) * (tax) + (196369606405061870) * (n0) + (98175826415388020) * (n1) + (-96581755114669098) * (n3) + (2655002384918580) * (exceptional) + (87402004622641419) * (t) + (3064816805553152) * (rho) := by
  linarith only [h.h13, h.h18, h.h31, h.h29, h.h16, h.h27, h.h26, h.h25, h.h17, h.h24, h.h90, h.h36, h.h23, h.h34, h.h14, h.h6, h.h33, h.h22, h.h1, h.h20, h.h35, h.h19, h.h0, h.h5, h.h12, h.h7]

private theorem even_corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22263543908113701331114) + (-9673969694337450) * (tax) + (196371201673948830) * (n0) + (98177427227536480) * (n1) + (-96574976407705118) * (n3) + (2654785201450680) * (exceptional) + (87401999688570529) * (t) + (3061025824320512) * (rho) := by
  linarith only [h.h0, h.h19, h.h5, h.h29, h.h26, h.h35, h.h7, h.h20, h.h1, h.h22, h.h33, h.h31, h.h6, h.h14, h.h23, h.h27, h.h36, h.h18, h.h16, h.h90, h.nonnegativeD1, h.h24, h.h12, h.h17, h.h25, h.h13]

private theorem even_corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22265645198332021468364) + (-9672531663736450) * (tax) + (196372807171198830) * (n0) + (98179032724786480) * (n1) + (-96574976407705118) * (n3) + (2656172263700680) * (exceptional) + (87401280946313779) * (t) + (3060466630720512) * (rho) := by
  linarith only [h.h29, h.h13, h.h25, h.h17, h.h12, h.h5, h.h24, h.nonnegativeD1, h.h18, h.h90, h.h16, h.h19, h.h36, h.h35, h.h27, h.h23, h.h14, h.h6, h.h31, h.h33, h.h22, h.h1, h.h0, h.h26, h.h20, h.h7]

/-- Exterior room and corner inequalities used by the integer plan. -/
structure NativeRows (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) : Prop where
  paid_rect0 : 0 < (1087175879) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (1024) * (rho)
  paid_rect1 : 0 < (1087175880) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (-1) * (t) + (1024) * (rho)
  paid_corner10 : 0 < (-11130248574366991906495) + (-4836625479940975) * (tax) + (98184803281712486) * (n0) + (49087913247280836) * (n1) + (-48290877596279906) * (n3) + (1327501193529390) * (exceptional) + (43701002346564073) * (t) + (1532408404013056) * (rho)
  paid_corner11 : 0 < (-11131771963031074172385) + (-4836984851069350) * (tax) + (98185600916155966) * (n0) + (49088713653355066) * (n1) + (-48287488242797916) * (n3) + (1327392601795440) * (exceptional) + (43700999879528628) * (t) + (1530512913396736) * (rho)
  paid_corner12 : 0 < (-11132822608140234241010) + (-4836265835768850) * (tax) + (98186403664780966) * (n0) + (49089516401980066) * (n1) + (-48287488242797916) * (n3) + (1328086132920440) * (exceptional) + (43700640508400253) * (t) + (1530233316596736) * (rho)
  paid_corner20 : 0 < (-22260497130785536799334) + (-9673250952080700) * (tax) + (196369606405061870) * (n0) + (98175826415388020) * (n1) + (-96581755114669098) * (n3) + (2655002384918580) * (exceptional) + (87402004622641419) * (t) + (3064816805553152) * (rho)
  paid_corner21 : 0 < (-22263543908113701331114) + (-9673969694337450) * (tax) + (196371201673948830) * (n0) + (98177427227536480) * (n1) + (-96574976407705118) * (n3) + (2654785201450680) * (exceptional) + (87401999688570529) * (t) + (3061025824320512) * (rho)
  paid_corner22 : 0 < (-22265645198332021468364) + (-9672531663736450) * (tax) + (196372807171198830) * (n0) + (98179032724786480) * (n1) + (-96574976407705118) * (n3) + (2656172263700680) * (exceptional) + (87401280946313779) * (t) + (3060466630720512) * (rho)

theorem EvenRows.toNativeRows (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : EvenRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho :=
  ⟨even_rect0 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_rect1 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner10 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner11 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner12 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner20 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner21 x wf tax n0 n1 n3 exceptional e1 t s2e rho h,
   even_corner22 x wf tax n0 n1 n3 exceptional e1 t s2e rho h⟩

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1087175879) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (1024) * (rho) := h.paid_rect0

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1087175880) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (-1) * (t) + (1024) * (rho) := h.paid_rect1

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11130248574366991906495) + (-4836625479940975) * (tax) + (98184803281712486) * (n0) + (49087913247280836) * (n1) + (-48290877596279906) * (n3) + (1327501193529390) * (exceptional) + (43701002346564073) * (t) + (1532408404013056) * (rho) := h.paid_corner10

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11131771963031074172385) + (-4836984851069350) * (tax) + (98185600916155966) * (n0) + (49088713653355066) * (n1) + (-48287488242797916) * (n3) + (1327392601795440) * (exceptional) + (43700999879528628) * (t) + (1530512913396736) * (rho) := h.paid_corner11

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11132822608140234241010) + (-4836265835768850) * (tax) + (98186403664780966) * (n0) + (49089516401980066) * (n1) + (-48287488242797916) * (n3) + (1328086132920440) * (exceptional) + (43700640508400253) * (t) + (1530233316596736) * (rho) := h.paid_corner12

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22260497130785536799334) + (-9673250952080700) * (tax) + (196369606405061870) * (n0) + (98175826415388020) * (n1) + (-96581755114669098) * (n3) + (2655002384918580) * (exceptional) + (87402004622641419) * (t) + (3064816805553152) * (rho) := h.paid_corner20

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22263543908113701331114) + (-9673969694337450) * (tax) + (196371201673948830) * (n0) + (98177427227536480) * (n1) + (-96574976407705118) * (n3) + (2654785201450680) * (exceptional) + (87401999688570529) * (t) + (3061025824320512) * (rho) := h.paid_corner21

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-22265645198332021468364) + (-9672531663736450) * (tax) + (196372807171198830) * (n0) + (98179032724786480) * (n1) + (-96574976407705118) * (n3) + (2656172263700680) * (exceptional) + (87401280946313779) * (t) + (3060466630720512) * (rho) := h.paid_corner22

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
