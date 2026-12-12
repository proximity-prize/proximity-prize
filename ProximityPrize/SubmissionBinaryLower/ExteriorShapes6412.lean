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
  h4 : (-5535847+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-52109+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-150005+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481386+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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
  ExtPriceFailure :
    ((134592119 : ℚ) - 560 * (n0 + n1 + exceptional) + 11040 * n3 < 0) ∨
  ((139834994 : ℚ) - wf - 560 * (n0 + n1 + exceptional) + 11040 * n3 < 0) ∨
  ((-982579823699215850898762 : ℚ) + 177898585300154348 * wf + 482751154800452556 * n0 + 241367809125138856 * n1 - 192309215935519136 * n3 + 582159056360 * exceptional ≤ 0) ∨
  ((-982569771645058403211498 : ℚ) + 177898567021214546 * wf + 482752056481741874 * n0 + 241368735608200274 * n1 - 192267887665847912 * n3 + 1533442233680 * exceptional ≤ 0) ∨
  ((-1965159646398845193155870 : ℚ) + 355797170419329094 * wf + 965502309109797310 * n0 + 482735618004732010 * n1 - 384618431675400568 * n3 + 1164318112720 * exceptional ≤ 0) ∨
  ((-1965139542290530297781342 : ℚ) + 355797133861449490 * wf + 965504112472375946 * n0 + 482737470970854846 * n1 - 384535775136058120 * n3 + 3066884467360 * exceptional ≤ 0)
  R17 : x 8 ≤ x 3
  edge : exceptional ≤ 5000
  gapHi : wf-1048574-2097152*x 6-6291456*x 7-10485760*x 8+2097152*x 5 ≤ 20971
  ld : 2097152*x 10 ≤ wf-5242874
  nn18 : 0 ≤ x 18
  nn5 : 0 ≤ x 5
  nn6 : 0 ≤ x 6
  shell : 2097152*(x 5+x 6+x 7+x 8) ≤ 1482999

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (453878277) + (-3554) * (tax) + (-2404) * (n0) + (-2404) * (n1) + (-1536) * (exceptional) + (1776) * (rho) := by
  rcases h.ExtPriceFailure with branch | branch | branch | branch | branch | branch <;> linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h16, h.h17, h.h19, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn6, h.shell, h.gapHi, h.ld, h.R17, branch, h.edge]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (453878278) + (-3553) * (tax) + (-2404) * (n0) + (-2404) * (n1) + (-1536) * (exceptional) + (-1) * (t) + (1776) * (rho) := by
  rcases h.ExtPriceFailure with branch | branch | branch | branch | branch | branch <;> linarith only [h.h0, h.h1, h.h2, h.h3, h.h5, h.h6, h.h7, h.h12, h.h16, h.h17, h.h19, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn6, h.shell, h.gapHi, h.ld, h.R17, branch, h.edge]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-13868168874621160241593) + (-6807966565940367) * (tax) + (117865823957415214) * (n0) + (58925492418521148) * (n1) + (-58973989354117978) * (n3) + (3411173469575488) * (exceptional) + (54383617220807957) * (t) + (3402966164415936) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-13869351781919577470663) + (-6808228315401522) * (tax) + (117866351811131534) * (n0) + (58926022185894948) * (n1) + (-58971869087800578) * (n3) + (3409918333457238) * (exceptional) + (54383615455091557) * (t) + (3400217520202656) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-13870001151544689637118) + (-6807704595438182) * (tax) + (117866883193767654) * (n0) + (58926553568531068) * (n1) + (-58971869087800578) * (n3) + (3410257852479318) * (exceptional) + (54383353705630402) * (t) + (3399824951333376) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-27736337736378763747690) + (-13615933125565276) * (tax) + (235731647805492786) * (n0) + (117850984782380582) * (n1) + (-117947978653528356) * (n3) + (6822346935986682) * (exceptional) + (108767234391166874) * (t) + (6805932325674144) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-27738703550975598205830) + (-13616456624487586) * (tax) + (235732703512925426) * (n0) + (117852044317128182) * (n1) + (-117943738120893556) * (n3) + (6819836663750182) * (exceptional) + (108767230859734074) * (t) + (6800435037247584) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-27740002290225822538740) + (-13615409184560906) * (tax) + (235733766278197666) * (n0) + (117853107082400422) * (n1) + (-117943738120893556) * (n3) + (6820515701794342) * (exceptional) + (108766707360811764) * (t) + (6799649899509024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h5, h.h6, h.h12, h.h16, h.h17, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h33, h.h35, h.h36, h.h90, h.nn5, h.nn18, h.gapHi]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
