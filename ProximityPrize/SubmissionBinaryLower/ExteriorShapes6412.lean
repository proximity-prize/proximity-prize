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
  h4 : (-5535838+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-52109+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-150004+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1479542+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1141595619) + (-3200) * (tax) + (-2520) * (n0) + (-2520) * (n1) + (-1420) * (exceptional) + (3190) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1141595620) + (-3199) * (tax) + (-2520) * (n0) + (-2520) * (n1) + (-1420) * (exceptional) + (-1) * (t) + (3190) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-7952573988288027492630) + (-2713501869225600) * (tax) + (72436337349295936) * (n0) + (36215072433805496) * (n1) + (-34389416524205996) * (n3) + (2591677232754970) * (exceptional) + (30687099838221448) * (t) + (2709799629062020) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-7953179262419277606270) + (-2713692926329600) * (tax) + (72436784491911366) * (n0) + (36215521968423126) * (n1) + (-34387223386307856) * (n3) + (2589402272880370) * (exceptional) + (30687097811674128) * (t) + (2705797797412820) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-7953784605786151054270) + (-2713310632921600) * (tax) + (72437236075911366) * (n0) + (36215973552423126) * (n1) + (-34387223386307856) * (n3) + (2589656736880370) * (exceptional) + (30686906754570128) * (t) + (2705226149412820) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-15905147961574524608434) + (-5427003733331200) * (tax) + (144872674561918830) * (n0) + (72430144799280870) * (n1) + (-68778832983524388) * (n3) + (5183354460619890) * (exceptional) + (61374199618541544) * (t) + (5419599253007280) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-15906358509837024835714) + (-5427385847539200) * (tax) + (144873568847149690) * (n0) + (72431043868516130) * (n1) + (-68774446707728108) * (n3) + (5178804540870690) * (exceptional) + (61374195565446904) * (t) + (5411595589708880) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-15907569196570771731714) + (-5426621260723200) * (tax) + (144874472015149690) * (n0) + (72431947036516130) * (n1) + (-68774446707728108) * (n3) + (5179313468870690) * (exceptional) + (61373813451238904) * (t) + (5410452293708880) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h6, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
