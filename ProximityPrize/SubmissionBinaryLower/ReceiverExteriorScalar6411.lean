import Mathlib
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorScalar6411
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
  h6 : (-31829+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-88841+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h12 : (1+-(x 0)+-(x 1)+-(x 2)+-(x 3) ≤ 0)
  h13 : (-(x 0)+x 5 ≤ 0)
  h14 : (-(x 1)+x 6 ≤ 0)
  h16 : ((-2097152)*(x 0)+(4194304)*(x 1)+(6291456)*(x 2)+(-2097152)*(x 3)+(-8388608)*(x 4)+(2097152)*(x 10)+(-12582912)*(x 14)+(-16777216)*(x 15)+(-6291456)*(x 16)+(-2097152)*(x 17)+(2097152)*(x 18)+(3)*(s2e) ≤ 0)
  h17 : (10485745+(-1048576)*(x 10)+(8388608)*(x 11)+(1048576)*(x 17)+(-4194304)*(x 20) ≤ 0)
  h18 : (1482028+(-2097152)*(x 5)+(-2097152)*(x 6)+(-2097152)*(x 7)+(-2097152)*(x 8) ≤ 0)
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

theorem plan13_exterior_rectangles6411 (x:Fin 21→ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho:ℚ)
    (h:NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho)
    : 0 < 1361055299+(-4400)*(tax)+(-3400)*(n0)+(-3400)*(n1)+(-3400)*(exceptional)+(512)*(rho) ∧
      0 < 1361055300+(-4399)*(tax)+(-3400)*(n0)+(-3400)*(n1)+(-3400)*(exceptional)+-(t)+(512)*(rho) ∧
      0 < -254746342343+(-89586)*(tax)+(2345076)*(n0)+(1172461)*(n1)+(-1113598)*(n3)+(9)*(exceptional)+(1000000)*(t)+(15950)*(rho) := by
  refine ⟨?_,?_,?_⟩
  · linarith only [h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89]
  · linarith only [h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89]
  · linarith only [h.h0, h.h1, h.h3, h.h5, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, h.h90]
#print axioms plan13_exterior_rectangles6411

theorem plan16_exterior_rectangles6411 (x:Fin 21→ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho:ℚ)
    (h:NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho)
    (e86: (5506159+-(wf)+(-4)*(n0)+(-2)*(n1) ≤ 0))
    : 0 < 952528994+(-3080)*(tax)+(-2380)*(n0)+(-2380)*(n1)+(-2380)*(exceptional)+(512)*(rho) ∧
      0 < 952528995+(-3079)*(tax)+(-2380)*(n0)+(-2380)*(n1)+(-2380)*(exceptional)+-(t)+(512)*(rho) ∧
      0 < -254794453680+(-89595)*(tax)+(2345123)*(n0)+(1172450)*(n1)+(-1113486)*(n3)+(11)*(exceptional)+(1000000)*(t)+(19800)*(rho) := by
  refine ⟨?_,?_,?_⟩
  · linarith only [h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89]
  · linarith only [h.h0, h.h1, h.h2, h.h4, h.h5, h.h6, h.h7, h.h8, h.h89]
  · linarith only [h.h0, h.h1, h.h5, h.h7, h.h12, h.h13, h.h14, h.h16, h.h17, h.h18, h.h19, h.h20, h.h22, h.h23, h.h24, h.h25, h.h26, h.h27, h.h29, h.h31, h.h33, h.h34, h.h35, h.h36, e86, h.h90]
#print axioms plan16_exterior_rectangles6411
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorScalar6411
