import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uAn2 (H y m:ℤ):Prop :=
 (H=16) \/
   (H=32 /\ y<=18560 /\ 3*m<=17408+1*y) \/
   (H=32 /\ 18624<=y) \/
   (H=64 /\ y<=2560) \/
   (H=64 /\ 2560<=y /\ y<=9344 /\ 20*m<=0+11*y) \/
   (H=64 /\ 9472<=y /\ y<=11904 /\ 25*m<=0+13*y) \/
   (H=64 /\ 12032<=y /\ y<=14208 /\ 255*m<=13056+128*y) \/
   (H=64 /\ 14336<=y) \/
   (H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y) \/
   (H=128 /\ 8448<=y) \/
   (H=256 /\ 512<=y /\ y<=3584 /\ 3*m<=0+1*y) \/
   (H=256 /\ 4096<=y) \/
   (H=512 /\ 1024<=y /\ y<=3072 /\ 8*m<=y-1016) \/
   (H=512 /\ 4096<=y) \/
   (H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y) \/
   (1024<=H /\ 4096<=y)
structure EdgeLedger70 (x:ℕ->ℚ) (h H y m:ℤ) (db dp:ℕ) (fund:ℚ) : Prop where
 due: ∀ q:EdgeRate70,q.Good h ->
   ∃ i b v k r e w g a z0 c d bn:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<= -h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn
 due72: ∀ (q:EdgeRate70) (p:ℤ),q.Good72 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<= -h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 yd:(y:ℚ)=yDegree x
 hh:H=4*h
 ht:2*H<=y
 mass:m<=y
end ProximityPrize.SubmissionBinaryLower.T60
