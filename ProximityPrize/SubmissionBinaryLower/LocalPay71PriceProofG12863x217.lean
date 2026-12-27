import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x70
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF12863x51gen71s0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x51gen71s0r0 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:= pay71PriceProofF12863x49gen71s0r13 hp0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x51gen71s0r0

section ProofsReceiptF69N1
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF128x68p836a443d35:Rules53 .f 128 ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have y:=h.q.hr
  have o:=h.q.hv.1
  have d:=h.limit
  have u0:=h.q.hv.2
  have u3:=h.q.he.1
  have u4:=hz.hw
  have u6:=h.pay.pole.1
  have u9:=h.q.hi
  have v0:=h.pay.pos
  have v5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,u9,h.bi,h.so,h.cz,v0,u6,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with u7|⟨u7,v2⟩|u7
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u3,o,u0,h.b0,h.so,az,u4,t0,u7]
   ·rcases h.cash67 with l|⟨l,u2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u7,l]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,u4,t0,y0,u2]
   ·rcases h.zeros60 with ⟨l,u2⟩|⟨l,u2⟩|⟨l,u2,v3,u1⟩|⟨l,u2,v3,u1⟩|⟨l,u2,v3,u1⟩|⟨l,u2,v3,u1⟩|⟨l,u2,v3,u1⟩
    ·rcases h.cash67 with t|⟨t,v4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ez,ezr,erz,az,u4,t0,y0,u7,v4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,o,h.bi,h.cz,d,u6,un,ez,ezr,t0,y0,u7,u2]
    ·rcases h.zero67plus with t|t|t|t|⟨t,v4⟩|t|t|t
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,v3,u1,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,u0,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,h.bi,h.cz,d,u6,un,ezr,erz,u4,t0,y0,v4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,u0,h.bi,h.cz,u6,ut,ezr,erz,u4,t0,y0,v3,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,h.bi,h.cz,d,u6,un,ezr,erz,u4,t0,y0,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,h.bi,h.cz,d,u6,un,ezr,erz,u4,t0,y0,t]
    ·rcases h.zero66 with t|t|t|t
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,t]
     ·rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·rcases h.zero67plus with x|x|x|x|⟨x,v1⟩|x|x|x
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,y,h.bi,h.cz,ut,erz,u4,t0,y0,l,u1,j,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,u0,y,h.bi,h.cz,d,ut,erz,u4,t0,y0,l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,d,u6,un,ezr,erz,t0,y0,t,x,v1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,erz,t0,y0,l,t,x]
      ·rcases h.zero67plus with x|x|x|x|⟨x,v1⟩|x|x|x
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,u5,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,u0,y,h.bi,h.cz,d,ut,erz,u4,t0,y0,l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,v1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,erz,u4,t0,y0,l,t,x]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,j]
      ·rcases h.zero67plus with x|x|x|x|⟨x,v1⟩|x|x|x
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,j,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,u0,y,h.bi,h.cz,d,ut,erz,u4,t0,y0,l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,v1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,erz,u4,t0,y0,l,t,x]
      ·rcases h.zero67plus with x|x|x|x|⟨x,v1⟩|x|x|x
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,j,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,u0,y,h.bi,h.cz,d,ut,erz,t0,y0,l,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,v1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,t,x]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,erz,t0,y0,l,t,x]
     ·rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,h.b0,h.bi,h.cz,u6,un,ezr,erz,t0,y0,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,h.bi,h.cz,u6,un,ezr,erz,u4,t0,y0,t,j,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,h.bi,h.cz,u6,un,ezr,erz,u4,t0,y0,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,h.bi,h.cz,u6,un,ezr,erz,u4,t0,y0,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,h.bi,h.cz,u6,un,ezr,erz,u4,t0,y0,v3,t,j]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,re,ut,ez,erz,t0,y0,l,v3,u1]
    ·rcases h.zero67 with t|t|t|⟨t,v4⟩|t|t|t
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,t]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,ut,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,ut,ez,ezr,erz,u4,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,h.bi,h.cz,d,u6,un,ez,ezr,erz,t0,y0,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,u6,un,ez,ezr,erz,u4,t0,y0,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,h.bi,h.cz,d,u6,un,ez,ezr,erz,t0,y0,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,u6,un,ez,ezr,erz,u4,t0,y0,j]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,t,v4,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,y,h.bi,h.cz,ut,ez,erz,u4,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,t]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,re,ut,ezr,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,ut,ez,ezr,erz,u4,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,d,re,ut,ez,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
    ·rcases h.zero67 with t|t|t|⟨t,v4⟩|t|t|t
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,t]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,t]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,ut,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,ut,ez,ezr,erz,u4,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,d,u6,un,ezr,erz,t0,y0,j,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,u6,un,ez,ezr,erz,u4,t0,y0,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,u6,un,ez,ezr,erz,u4,t0,y0,j]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,v4,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,y,h.bi,h.cz,ut,ez,erz,u4,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,o,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,t]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,ut,ez,ezr,erz,u4,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
     ·rcases h.zero67plus with j|j|j|j|⟨j,u5⟩|j|j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u2,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,re,ut,ezr,erz,t0,y0,l,u1,t,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u3,h.bi,h.cz,d,ut,ez,ezr,erz,u4,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,y,h.bi,h.cz,d,re,ut,ez,ezr,erz,t0,y0,l,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,ut,ez,erz,t0,y0,l,u1,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u0,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,o,u0,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with u7|⟨u7,v2,y4⟩
   ·rcases splitGap53 h.q.hp (by decide) 15 with l|l
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,ez,kwz,tf,l]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with t|t
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.cz,v0,ut,ez,kz,kwz,y0,u7,t]
     ·rcases h.neg hz with j|⟨j,u5⟩
      ·rcases h.vCases with x|⟨x,v1,y2,v9,y3,v7⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.so,h.cz,v0,ut,y0,u7,l,t,x]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u9,h.bi,h.cz,v0,u6,tf,y0,j,x,v9,v7,ve]
      ·rcases h.vCases with x|⟨x,v1,y2,v9,y3,v7⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u9,h.bi,h.cz,v0,ut,y0,u7,l,t,j,u5,x]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,u9,h.bi,h.cz,v0,u6,kz,tf,y0,u5,x,v7,ve]
   ·rcases h.cash67 with l|⟨l,u2⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u7,l]
    ·rcases h.uCases with t|⟨t,v4,y1,y5,y6⟩
     ·rcases splitGap53 h.q.hp (by decide) 15 with j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,ez,kwz,tf,j]
      ·rcases splitGap53 h.modT (by decide) 0 with x|x
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u7,t,x]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with u8|u8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,h.q.hK,h.bi,h.cz,v0,ez,kwz,y0,v2,t,x,u8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.so,h.cz,v0,y0,v2,t,j,x,u8]
     ·rcases splitGap53 h.q.hp (by decide) 15 with j|j
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,ez,kwz,tf,j]
      ·rcases step53 T 15 with x|x
       ·rcases splitGap53 h.modT (by decide) 3 with u8|u8
        ·rcases splitMultiple53 hb0 (by decide) (-2) with v6|v6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.cz,uk,kwz,y0,v2,u2,t,y1,u8,v6]
         ·rcases step53 T 10 with v8|v8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.cz,uk,y0,v2,u2,t,y1,j,v6,v8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.cz,v0,um,uk,y0,v2,j,v6,v8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[t,x,u8]
       ·rcases splitGap53 h.modT (by decide) 3 with u8|u8
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,x,u8]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with v6|v6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,h.bi,h.cz,v0,um,uk,ez,kwz,y0,v2,u8,v6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[m,n,s,v5,u9,h.bi,h.cz,v0,um,uk,y0,v2,j,u8,v6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.pay.pos
  have o:=h.q.he.2
  have u2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,j⟩|⟨m,j⟩
  ·rcases h.fix with n|⟨n,u0,u3⟩
   ·rcases hf with d|d
    ·rcases more (by omega) with l|l
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hi,h.q.ha,h.b0,h.so,h.cz,x,u2,un,av,cm,hg,j,d,l]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.bi,h.so,h.cz,x,u2,un,uv,cm,hg,ie,m,j,l]
    ·rcases more (by omega) with l|l
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hi,h.q.ha,h.b0,h.so,h.cz,x,ut,av,cm,hg,m,j,n,l]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.bi,h.so,h.cz,x,u2,un,uv,cm,hg,ie,m,j,l]
   ·rcases h.cash67 with d|⟨d,u1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,d]
    ·rcases hf with l|l
     ·rcases more (by omega) with y|y
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hi,h.q.ha,h.b0,h.so,h.cz,x,av,cm,hg,j,n,u0,l,y]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hv.2,h.so,h.cz,x,um,av,cm,hg,m,j,n,u0,u1,y]
     ·rcases more (by omega) with y|y
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,x,av,cm,hg,m,j,n,y]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,o,h.q.hv.2,h.so,h.cz,x,um,av,cm,hg,m,j,n,u0,u1,y]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[s,t,h.q.hi,h.bi,h.so,h.cz,x,ut,uv,cm,hg,ie,gr,her,m,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have n:=h.q.hi
  have x:=h.q.hc
  have o:=h.q.he.2
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  have u4:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,n,u4,h.q.ha,h.bi,h.so,h.cz,l,u0,av,hg,hs,hL,hX,wax0,wax1,j]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,n,u1,h.bi,h.so,h.cz,l,u0,uv,hg,hk,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,n,u4,h.q.ha,h.bi,h.so,h.cz,l,u0,av,hg,hs,wax0,wax1,wax2,wax3,j]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,n,u1,h.bi,h.so,h.cz,l,u0,uv,hg,hk,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,n,u4,h.q.ha,h.bi,h.so,h.cz,l,u0,av,hg,hs,wax0,wax1,wax2,wax3,j]
    ·rcases splitGap53 h.q.hp (by decide) 31 with m|m
     ·rcases h.cash67 with s|⟨s,d⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,u1,h.bi,h.so,h.cz,l,ut,hg,hk,wax0,wax1,wax2,wax3,j,m,s]
      ·rcases step53 k 20 with u2|u2
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,u4,u1,h.so,h.cz,l,um,hg,hk,wax0,wax1,wax2,wax3,j,s,u2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,o,u1,h.bi,h.cz,l,uv,av,hg,hk,wax0,wax1,wax2,wax3,j,m,d,u2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,n,h.bi,h.so,h.cz,l,um,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,m]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[x,n,h.bi,h.so,h.cz,l,ut,uk,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,n,h.q.ha,h.bi,h.so,h.cz,l,u0,un,av,ue,cm,hs,lmu,xmu,g0x0,y,j]
   ·rcases nearDiv53 nuq with m|⟨m,u3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,u1,h.bi,h.so,h.cz,l,ut,uv,cm,hk,hs,lmu,xmu,g0x0,y,j,m]
    ·rcases h.bucket hg with s|⟨s,d⟩|⟨s,d⟩|⟨s,d⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,s]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,h.bi,h.so,h.cz,l,ut,uk,ur,ue,hk,rv,xmu,g0x0,y,m,u3,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,h.bi,h.so,h.cz,l,ut,uk,ur,ue,hk,rv,xmu,y,m,u3,s,d]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,h.bi,h.so,h.cz,l,ut,ur,ue,cm,hk,rv,xmu,y,j,m,u3,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have s:=h.q.hX
  have t:=h.q.hv.1
  have x:=h.pay.pos
  have o:=h.q.hL
  have d:=h.q.hi
  have u2:=h.q.ha
  have u3:=h.pay.pole.1
  have u4:=high.w2
  have u8:=h.q.he.2
  have u9:=h.q.hv.2
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[t,u9,u2,h.b0,h.so,hg,hw,j,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[t,u9,u2,h.b0,h.so,hg,hw,j,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,t,u2,h.b0,h.so,h.cz,x,u3,av,hg,la,hw,j,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) 57 with l|l
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,s,t,u2,h.b0,h.so,h.cz,x,u3,av,hg,la,j,wax0,wax1,l]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,s,d,h.bi,h.so,h.cz,x,ut,uv,av,ie,j,g0x0,wax0,wax1,l]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,d,t,u2,h.b0,h.so,h.cz,x,u3,av,hg,la,j,wax0,wax1,wax2,wax3]
   ·rcases step53 r 89 with l|l
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,u8,t,u2,h.b0,h.so,h.cz,x,u3,av,hg,j,wax0,wax1,wax2,l]
    ·rcases h.vCases with m|⟨m,u6,v1,v2,v3,v0⟩
     ·rcases h.uCases with u5|⟨u5,v4,v5,v8,v9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,d,h.b0,h.so,h.cz,x,u3,la,j,g0x0,wax0,wax1,wax2,l,m,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,u8,d,h.b0,h.so,h.cz,x,um,hg,j,wax0,wax1,wax2,m,v4,v5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,u8,d,h.b0,h.so,h.cz,x,u3,hg,j,wax0,wax1,wax2,m,u6,v0]
   ·rcases h.mains60 high with ⟨l,u0⟩|⟨l,u0,u7,u1⟩|⟨l,u0,u7,u1⟩|⟨l,u0,u7,u1,v6⟩|⟨l,u0,u7,u1,v6⟩
    ·rcases h.cash67 with m|⟨m,u6⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[l,m]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,d,h.bi,h.cz,v7,uv,av,ie,lm,j,u4,g0x0,wax0,wax1,wax2,u6]
    ·rcases step53 p 373 with m|m
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,t,u9,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,u0,u7,u1,m]
     ·rcases step53 b 0 with u5|u5
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,t,u2,h.cz,ut,lm,j,u4,g0x0,wax0,wax1,wax2,l,u1,m,u5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,u8,u2,h.bi,h.cz,ut,lm,j,u4,g0x0,wax0,wax1,wax2,l,m,u5]
    ·rcases h.vCases with m|⟨m,u6,v1,v2,v3,v0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,u8,u2,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,l,u0,u1,m]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[u8,d,u4,u7,m,u6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,h.q.he.1,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,u0,u1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,s,h.q.he.1,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,u0,u1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,s,t,u9,h.bi,h.cz,v7,ut,av,ie,lm,j,u4,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[n,o,s,t,u9,h.bi,h.cz,v7,ut,av,ie,lm,j,u4,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,s,d,h.bi,h.so,h.cz,x,u3,un,av,lm,la,j,u4,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,s,d,h.bi,h.so,h.cz,x,u3,un,av,lm,la,j,u4,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[o,s,h.q.he.1,d,h.b0,h.so,h.cz,x,u3,av,lm,la,j,u4,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsReceiptF69N1
