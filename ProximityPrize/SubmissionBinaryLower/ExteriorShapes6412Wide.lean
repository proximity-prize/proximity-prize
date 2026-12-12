import Mathlib
namespace ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412Wide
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
  edge : 5000 ≤ exceptional
  gapHi : wf-1048574-2097152*x 6-6291456*x 7-10485760*x 8+2097152*x 5 ≤ 20971
  ld : 2097152*x 10 ≤ wf-5242874
  nativeTax1 : 3*tax ≤ 2097152*x 10+2*(n0+n3+wf-1048574-6291456*x 7-10485760*x 8)
  nn5 : 0 ≤ x 5
  nn6 : 0 ≤ x 6
  shell : 2097152*(x 5+x 6+x 7+x 8) ≤ 1482999

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (471276423) + (-2913) * (tax) + (-2020) * (n0) + (-2020) * (n1) + (-1026) * (exceptional) + (1456) * (rho) := by
  rcases h.ExtPriceFailure with branch | branch | branch | branch | branch | branch <;> linarith only [h.h0, h.h1, h.h6, h.h7, h.h12, h.h16, h.h17, h.h19, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h35, h.h36, h.h89, h.nn5, h.nn6, h.shell, h.nativeTax1, h.gapHi, h.ld, h.R17, branch, h.edge]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (471276424) + (-2912) * (tax) + (-2020) * (n0) + (-2020) * (n1) + (-1026) * (exceptional) + (-1) * (t) + (1456) * (rho) := by
  rcases h.ExtPriceFailure with branch | branch | branch | branch | branch | branch <;> linarith only [h.h0, h.h1, h.h5, h.h6, h.h7, h.h12, h.h16, h.h17, h.h19, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h35, h.h36, h.h89, h.nn5, h.nn6, h.shell, h.nativeTax1, h.gapHi, h.ld, h.R17, branch, h.edge]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-5797733201821358644692) + (-2664411645070448) * (tax) + (50018920044550686) * (n0) + (25005947084185218) * (n1) + (-24770982392276188) * (n3) + (1784603155108302) * (exceptional) + (22665311309015124) * (t) + (1331618549861600) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-5798354381595991210092) + (-2664555761835968) * (tax) + (50019217433971406) * (n0) + (25006245867652228) * (n1) + (-24769744068821498) * (n3) + (1783265559565452) * (exceptional) + (22665310045805624) * (t) + (1330104525356880) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-5798726677412914669612) + (-2664267379807488) * (tax) + (50019517398800206) * (n0) + (25006545832481028) * (n1) + (-24769744068821498) * (n3) + (1783417917938892) * (exceptional) + (22665165929040104) * (t) + (1329888313084240) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11595466394411886690068) + (-5328823285898112) * (tax) + (100037840009453234) * (n0) + (50011894128552192) * (n1) + (-49541964745107362) * (n3) + (3569206307374758) * (exceptional) + (45330622581938548) * (t) + (2663237097601808) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11596708753961151820868) + (-5329111519429152) * (tax) + (100038434788294674) * (n0) + (50012491695486212) * (n1) + (-49539488098197982) * (n3) + (3566531116289058) * (exceptional) + (45330620055519548) * (t) + (2660209048592368) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-11597453345594998739908) + (-5328534755372192) * (tax) + (100039034717952274) * (n0) + (50013091625143812) * (n1) + (-49539488098197982) * (n3) + (3566835833035938) * (exceptional) + (45330331821988508) * (t) + (2659776624047088) * (rho) := by
  linarith only [h.h0, h.h1, h.h5, h.h12, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90, h.nn5, h.gapHi, h.edge]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412Wide
