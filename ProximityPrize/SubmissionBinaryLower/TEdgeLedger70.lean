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
 (H=16) ∨
   (H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y) ∨
   (H=32 ∧ 18624≤y) ∨
   (H=64 ∧ y≤2560) ∨
   (H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y) ∨
   (H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y) ∨
   (H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y) ∨
   (H=64 ∧ 14336≤y) ∨
   (H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y) ∨
   (H=128 ∧ 8448≤y) ∨
   (H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y) ∨
   (H=256 ∧ 4096≤y) ∨
   (H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016) ∨
   (H=512 ∧ 4096≤y) ∨
   (H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨
   (1024≤H ∧ 4096≤y)
structure EdgeLedger70 (x:ℕ→ℚ) (h H y m:ℤ) (db dp:ℕ) (fund:ℚ) : Prop where
 due: ∀ q:EdgeRate70,q.Good h →
   ∃ i b v k r e w g a z0 c d bn:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn
 due72: ∀ (q:EdgeRate70) (p:ℤ),q.Good72 p h →
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   (cash:ℚ)≤fund ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 yd:(y:ℚ)=yDegree x
 hh:H=4*h
 ht:2*H≤y
 mass:m≤y
 extra75:H=64→(y≤2560→20*m≤40+11*y) ∧ 3*m≤4550+y

 extra76low:H=128→y≤8192→
   y≤768 ∨ (768≤y ∧ y≤2048 ∧ 100*m≤27*y) ∨
   (2048≤y ∧ y≤3840 ∧ 2*m≤y-1370) ∨
   (3840≤y ∧ y≤6144 ∧ 2*m≤y-1460) ∨
   (6144≤y ∧ 512*m≤28735+176*y)
 extra76mid:H=128→8448≤y→y≤9471→
   1000*(m:ℚ)≤899376+246*(y:ℚ)-276*((x 18-x 19)/2)
 extra76high:H=256→4096≤y→y≤4608→m≤698
 extra76wide:H=64→14336≤y→y≤17279→5*m≤17054+y

 dueG9: ∀ (q:EdgeRate70) (p:ℤ),q.GoodG9 p h →
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   (cash:ℚ)≤fund ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 gap9:h≤256 ∨ 512≤h
 tall6:1024≤H→4096≤y→(6144≤y ∧ (8192≤y ∨ 2048≤x 18-x 19)) ∨ (((H=1024 ∧ m≤267) ∨ (H=2048 ∧ m≤1)) ∧
   ∀ (q:EdgeRate70) (p:ℤ),q.GoodWide6 p h →
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧ c≤0 ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   (cash:ℚ)≤fund ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+q.k*(g-w+db))
 tri6:x 10≤x 11 ∨ x 10≤2*x 8+4*x 14
 dueWide6: ∀ (q:EdgeRate70) (p:ℤ),q.GoodWide6 p h →
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c ∧
   d≤ -h ∧
   8*(bn:ℚ)≤6*(x 18-x 19)+yDegree x ∧
   (cash:ℚ)≤fund ∧
   q.due db dp≤q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+q.k*(g-w+db)
 cap16x79:H=16→65536≤y ∨ 4*m≤4500+3*y
 cap32y79:H=32→18624≤y→256*m≤33826+129*y
 cap64a79:H=64→2560≤y→512*m≤18237+257*y
 cap64b79:H=64→9472≤y→y≤11904→128*m≤262144+33*y

end ProximityPrize.SubmissionBinaryLower.T60
