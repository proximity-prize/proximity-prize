import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def Msk (H y m:ℤ):Prop:=
 (H=16) \/
   (H=32/\ y<=18560/\ 3*m<=17408+1*y) \/
   (H=32/\ 18624<=y) \/
   (H=64/\ y<=2560) \/
   (H=64/\ 2560<=y/\ y<=9344/\ 20*m<=0+11*y) \/
   (H=64/\ 9472<=y/\ y<=11904/\ 25*m<=0+13*y) \/
   (H=64/\ 12032<=y/\ y<=14208/\ 255*m<=13056+128*y) \/
   (H=64/\ 14336<=y) \/
   (H=128/\ 256<=y/\ y<=8192/\ 5*m<=400+2*y) \/
   (H=128/\ 8448<=y) \/
   (H=256/\ 512<=y/\ y<=3584/\ 3*m<=0+1*y) \/
   (H=256/\ 4096<=y) \/
   (H=512/\ 1024<=y/\ y<=3072/\ 8*m<=y-1016) \/
   (H=512/\ 4096<=y) \/
   (H=1024/\ 2048<=y/\ y<=2048/\ 1*m<=1+0*y) \/
   (1024<=H/\ 4096<=y)
structure BK0 (x:ℕ->ℚ) (h H y m:ℤ) (db dp:ℕ) (NB:ℚ):Prop where
 vZ:∀ q:VY,q.AJK h ->
   ∃ i b v k r e w g a z0 c d bn:ℤ,∃ z:ℚ,
   AZi x z i b v k r e w g a z0 c/\
   d<= -h/\
   8*(bn:ℚ)<=6*(x 18-x 19)+LV x/\
   q.vZ db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn
 BHA:∀ (q:VY) (p:ℤ),q.Afq p h ->
   ∃ i b v k r e w g a z0 c d bn O7:ℤ,∃ z:ℚ,
   AZi x z i b v k r e w g a z0 c/\
   d<= -h/\
   8*(bn:ℚ)<=6*(x 18-x 19)+LV x/\
   (O7:ℚ)<=NB/\
   q.vZ db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*O7
 yd:(y:ℚ)=LV x
 hh:H=4*h
 ht:2*H<=y
 mass:m<=y
 AiD:H=64->(y<=2560->20*m<=40+11*y)/\ 3*m<=4550+y
 Odq:H=128->y<=8192->
   (y<=768/\ 768*m<=161*y) \/(768<=y/\ y<=2048/\ 100*m<=27*y) \/
   (2048<=y/\ y<=3840/\ 2*m<=y-1370) \/
   (3840<=y/\ y<=6144/\ 32*m<=11*y-1024) \/
   (6144<=y/\ 512*m<=28735+176*y)
 TFx:H=128->8448<=y->y<=9471->
   1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)
 OVS:H=256->4096<=y->5120<=y \/m<=698
 OVT:H=64->14336<=y->y<=17279->5*m<=17054+y
 EIv:∀ (q:VY) (p:ℤ),q.GoodG9 p h ->
   ∃ i b v k r e w g a z0 c d bn O7:ℤ,∃ z:ℚ,
   AZi x z i b v k r e w g a z0 c/\
   4*(c:ℚ)+8*h<=2*(x 18-x 19)+LV x/\
   d<= -h/\
   8*(bn:ℚ)<=6*(x 18-x 19)+LV x/\
   (O7:ℚ)<=NB/\
   q.vZ db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*O7
 I7u:h<=256 \/512<=h
structure CLk (x:ℕ->ℚ) (h H y m:ℤ) (db dp:ℕ) (NB:ℚ) (τ:ℕ):Prop where
 shape:H=128->8448<=y->y<=10239->
   1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)
 step:H=128->8448<=y->139264<=16*(y:ℚ)+x 18-x 19
 HUW:∀ (q:VY) (p wt:ℤ),q.GoodP9 p wt h ->
   ∃ i b v k r e w g a z0 c d bn O7:ℤ,∃ z:ℚ,
   AZi x z i b v k r e w g a z0 c/\
   4*(c:ℚ)+8*h<=2*(x 18-x 19)+LV x/\
   d<= -h/\
   8*(bn:ℚ)<=6*(x 18-x 19)+LV x/\
   (O7:ℚ)<=NB/\
   q.vZ db dp+wt*τ<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*O7
 Pe5:x 10≤x 11∨x 10≤2*x 8+4*x 14
 O0e:∀ (q:VY) (p wt σ:ℤ),q.GoodW78 p wt σ h ->
   ∃ i b v k r e w g a z0 c d bn O7:ℤ,∃ z:ℚ,
   AZi x z i b v k r e w g a z0 c/\
   4*(c:ℚ)+8*h<=2*(x 18-x 19)+LV x/\
   d<= -h/\
   8*(bn:ℚ)<=6*(x 18-x 19)+LV x/\
   (O7:ℚ)<=NB/\
   q.vZ db dp+wt*τ<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*O7+σ*(g-w+db)

theorem C52 {x:ℕ->ℚ} {h H y m:ℤ} {db dp τ:ℕ} {NB:ℚ}
 (po:CLk x h H y m db dp NB τ) (b0:ℤ) (M:ℚ)
 (hh:b0=h∨(b0=256∧b0≤h)) (hm:(m:ℚ)≤M):
 A4E x db dp NB τ b0 M:=by
 refine ⟨po.Pe5,?_⟩
 intro q p wt σ hi hj prove
 have Tj:b0≤h:=by omega
 have pf:=prove h hh
 have hd:=pf.2.2.2.1
 have hc:=pf.2.2.2.2.2.1
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,O7,z,acc,charge,dn,Kw,back,KX⟩:=po.O0e q p wt σ pf
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=acc
 have rhs:=Int.cast_le (R:=ℚ).mpr KX
 have hd1:=Int.cast_le (R:=ℚ).mpr (show d≤ -b0 by omega)
 have hhi:=Int.cast_le (R:=ℚ).mpr Tj
 have hp:=Int.cast_nonneg (R:=ℚ) pf.2.2.1
 have K4:=Int.cast_nonneg (R:=ℚ) hi
 have K5:=Int.cast_nonneg (R:=ℚ) hj
 have K3:=Int.cast_nonneg (R:=ℚ) hd
 have K2:=Int.cast_nonneg (R:=ℚ) hc
 have hxx:=Int.cast_nonneg (R:=ℚ) pf.2.2.2.2.1
 unfold VY.vZ at rhs
 push_cast at rhs hd1 ⊢
 have cf:(c:ℚ)≤(x 18-x 19)/2+LV x/4-2*b0:=by linarith only[charge,hhi]
 have bf:(bn:ℚ)≤(6*(x 18-x 19)+LV x)/8:=by linarith only[Kw]
 linear_combination rhs+mul_le_mul_of_nonneg_left ii K4+mul_le_mul_of_nonneg_left hm K5+
  mul_le_mul_of_nonneg_left hd1 K3+mul_le_mul_of_nonneg_left cf K2+
  mul_le_mul_of_nonneg_left bf hxx+mul_le_mul_of_nonneg_left back hp+
  (q.k:ℚ)/2*ik+(q.r:ℚ)*ir+(q.e:ℚ)*ie+((q.g:ℚ)+σ)*ig-σ*iw+(q.v:ℚ)*iv
end ProximityPrize.SubmissionBinaryLower.T60
