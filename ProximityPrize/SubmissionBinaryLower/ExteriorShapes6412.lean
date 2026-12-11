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
  h6 : (-37301+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-103515+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1481867+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem rect0 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1036667129) + (-3950) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem rect1 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (1036667130) + (-3949) * (tax) + (-2940) * (n0) + (-2940) * (n1) + (-2540) * (exceptional) + (-1) * (t) + (1024) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h4, h.h6, h.h7, h.h8, h.h89, h.h5]

theorem corner10 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-12554560267917772490345) + (-5460725089878475) * (tax) + (110853856972660986) * (n0) + (55421810938229336) * (n1) + (-54419231812882906) * (n3) + (1512721942037890) * (exceptional) + (49478169086734673) * (t) + (1363948142600192) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner11 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-12556099885423334136485) + (-5461084461006850) * (tax) + (110854654609676966) * (n0) + (55422611346876066) * (n1) + (-54415822136650916) * (n3) + (1512613142876440) * (exceptional) + (49478166612787603) * (t) + (1361980309839872) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner12 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-12557136739433986392610) + (-5460365445706350) * (tax) + (110855457358301966) * (n0) + (55423414095501066) * (n1) + (-54415822136650916) * (n3) + (1513306674001440) * (exceptional) + (49477807241659228) * (t) + (1361700713039872) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner20 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-25109120517903633928934) + (-10921450171955700) * (tax) + (221707713786958870) * (n0) + (110843621797285020) * (n1) + (-108838463548022098) * (n3) + (3025443881915580) * (exceptional) + (98956338102785144) * (t) + (2727896283250688) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner21 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-25112199752914757221214) + (-10922168914212450) * (tax) + (221709309060990830) * (n0) + (110845222614578480) * (n1) + (-108831644195558118) * (n3) + (3025226283592680) * (exceptional) + (98956333154891004) * (t) + (2723960617730048) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

theorem corner22 (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (h : NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho) : 0 < (-25114273460936061733464) + (-10920730883611450) * (tax) + (221710914558240830) * (n0) + (110846828111828480) * (n1) + (-108831644195558118) * (n3) + (3026613345842680) * (exceptional) + (98955614412634254) * (t) + (2723401424130048) * (rho) := by
  linarith only [h.h0, h.h1, h.h2, h.h3, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h89, h.h90, h.h5, h.h22, h.h23, h.h24, h.h25]

end ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412
