import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
/-- Local constraints for the fifth-level ratio estimates, including the
three positive-order cases and both logarithmic derivative bounds. -/
structure RatioSite72 (i b v k r e w g a z u n D y:ℤ):Prop where
 st:AstraLog6430.Site i b v k r e w
 an:0≤a
 zn:0≤z
 gd:(2:ℤ)^5∣g
 zd:(2:ℤ)^5∣z
 ord:(2:ℤ)^0*u=z+k-r+w
 lo : -(u%2)≤D
 cases :
  let h:=(2:ℤ)^0
  let d:=h*D
  (g=0∧w≤r+i∧(w<0 → -w≤k)∧(v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) ∧
    (-(k-r+w)≤d∨k-r+w≤d)) ∨
  (4≤g∧z=0∧(v=1 → e=1) ∧
   ((g≤r∧(2*g≤w+r∨2*g-i≤r)∧(5*g≤4*r∨2*g≤w+r) ∧
      (w≤r+i∨w=2*g+a-r)∧w≤2*r+i) ∨
    (k=r-w∧cond true (g-d≤r+i) (n-n%2≤D)∧(v=1 → 2≤r)∧u=0∧0<n ∧
      (a+2*g-w-r≤h*n∨2*g-r-i≤2*(h*n))) ∨
    (w=2*g+a-r∧w≤2*r+i-4*v∧5*w≤4*g+4*r-2*e+5*i+2∧(v=1 → a=1))))
 shift : a+2*g-2*w≤k ∨ r-2*w≤2*k
 three : g=0 → v=1 → k=1-2*w ∨ 2+r-2*w≤2*k
 small : g=0 → r=1 → w=1 → False
 large : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4
 tw:(e+u)%4≤1
 yl: -2*((e+u)%2)≤y
 ny:u=0 → 0<n → 0<g → n-n%2≤D ∧ D-8≤y ∧ (g-2*e≤y ∨ 2*D-g+2*e≤y)
 node:0<g → i≤e
 near:0<g → r+i<2*g+3*0 → w+r<a+2*g →
   u=0 ∧ 0<n ∧ (a+2*g-w-r≤n ∨ 2*g+3*0-r-i≤2*n)

/-- Every signed rate valid at every local point can be summed. Only the
allowance, derivative costs and credit bound require sign conditions. -/
def RatioCap72 (x:ℕ→ℚ) (z:ℚ):Prop :=
 ∀ K R E W G I B V F Y A Z C P:ℤ, 0≤I → 0≤F → 0≤Y → 0≤C →
  (∀ i b v k r e w g a t u n D y:ℤ, RatioSite72 i b v k r e w g a t u n D y →
     0≤K*k+R*r+E*e+W*w+G*g+I*i+B*b+V*v+F*D+Y*y+A*a+Z*t+C*(g-g%64)+
       P*(if g=0 then 0 else max 0 (2*r-w+2*i-4*v))) →
  0≤(K:ℚ)*(x 10/2)+R*uDegree x+E*yDegree x+W*(qDegree x-x 14)+G*qDegree x+
    I*(x 4+x 5)+B*x 5+V*x 6+A*x 8+Z*z+C*((x 18-x 19)/2+yDegree x/4)+P*x 23

def RatioBill69 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
  721*db+373*dp ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+
    900*(x 4+x 5)-328*x 5-891*x 6 ∧
  0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+
    6000*(x 4+x 5)-2073*x 5-6000*x 6 ∧
  0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+
    6000*(x 4+x 5)-2179*x 5-6000*x 6 ∧
  8700*db+4850*dp ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6 ∧
  0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6 ∧
  0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+
    12*(x 4+x 5)-4*x 6+2*x 23 ∧
  RatioCap72 x z ∧
  (106*db+62*dp-49*dt ≤ 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6 ∨
   908*db+481*dp+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6 ∧
   908*db+481*dp+41*dt+10*(x 10-(qDegree x-x 14)-5*db-2*dp+dt-4*x 6-3*(x 4+x 5)) ≤
     2*cash+359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+
       662*(x 4+x 5)-160*x 5-578*x 6)
end ProximityPrize.SubmissionBinaryLower.T60
