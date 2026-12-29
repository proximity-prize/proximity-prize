import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
 extra75:H=64->(y<=2560->20*m<=40+11*y) /\ 3*m<=4550+y
 extra76low:H=128->y<=8192->
   y<=768 \/ (768<=y /\ y<=2048 /\ 100*m<=27*y) \/
   (2048<=y /\ y<=3840 /\ 2*m<=y-1370) \/
   (3840<=y /\ y<=6144 /\ 2*m<=y-1460) \/
   (6144<=y /\ 512*m<=28735+176*y)
 extra76mid:H=128->8448<=y->y<=9471->
   1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)
 extra76high:H=256->4096<=y->y<=4608->m<=698
 extra76wide:H=64->14336<=y->y<=17279->5*m<=17054+y
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
def ush (i r e w g a z u D χ : ℤ) : Prop :=
 ∃ xx y₀:ℤ, 0<=xx /\ 2*xx<=r+i /\ 0<=y₀ /\ y₀<=1 /\
  χ%2=0 /\ -xx-1<=χ /\ (0<xx -> xx<g -> xx%2=1 -> χ= -xx-1) /\
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds /\ D+u<=χ+g) \/ (χ+g=D+u /\ D+u<=ds) \/ (χ+g=ds /\ ds<=D+u))
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}
lemma uDF1 (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)) <= 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm sn
 rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ujh W dw'
 rw[dw] at b
 have lo:=uAk0 mn dm
 rw[ufz (pow_ne_zero _ du) an,udA du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega
lemma uBDg (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<3)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M)) :
 -(ord x M%8) <= ord x ((∂ U)^(2^l)/(M/∂ M)) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ (by omega: l<4) eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=ulG x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=ugV x wn dw'
 rw[dw] at b
 have lo:=uAk3 mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) an,ord_pow x du,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[ord_div x mn dm] at tr lo ⊢
 clear * - sm tr b lo r h8
 interval_cases l <;> norm_num at * <;> omega
variable {f:FractionRing (Polynomial F)}
lemma uDF2 (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<3)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0<=ord x Y₀) (eu:ord x Y₀<=1) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) (h8:8∣ord x (∂ (Y₀*f))) :
 let y:=ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f)))
 let D:=ord x (∂ f/f)
 let e:=ord x Y₀
 ∀g:ℤ, 32∣g -> D+e-4<=y /\ (g-e<=y \/ 2*D-g+3*e<=y):=by
 dsimp only
 intro g gd
 have mn:=mul_ne_zero s.nz (nz df)
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=uAWf s df dm x uy fu pos
  rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ du) (div_ne_zero mn dm),
     ord_pow x du,ord_div x mn dm,unit,
     ord_mul x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have low:=ugV x (nz du) du
  clear * - sm ord low gd
  interval_cases l <;> norm_num at * <;> omega
 have lo:=near_D df x fu
 have bound:=uBDg s mn dm sm eq du x h8
 rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at bound
 omega
def uAQw (Y₀ f:E) : Prop :=
 ∃ L:E, spatialDegree L<=0 /\
   (∀x:F, -((ord x (Y₀*f))%8) <= ord x L) /\
   (∀x:F, Near Y₀ f x ->
     let D:=ord x (∂ f/f)
     let e:=ord x Y₀
     ∀g:ℤ, 32∣g -> D+e-4<=ord x L /\ (g-e<=ord x L \/ 2*D-g+3*e<=ord x L))
def Hard72 (Y₀ f:E) : Prop :=
 ∃ W U:E, ∂ (Y₀*f)=W^8 /\ ∂ W≠0 /\ (Y₀*f)/∂ (Y₀*f)+Y₀/∂ Y₀=U^8 /\ ∂ U≠0
lemma fork72 {W:E} {h:ℕ} (s:Split Y₀) (df:∂ f≠0)
 (de:∂ (Y₀*f)=W^8) (dw:∂ W≠0) (hs:h<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^h)) (du:∂ U≠0) :
 uAQw Y₀ f \/ Hard72 Y₀ f := by
 by_cases h3:h=3
 ·subst h
  exact Or.inr ⟨W,U,de,dw,eq,du⟩
 have sm:h<3:=by omega
 have wn:=nz dw
 have mn:=mul_ne_zero s.nz (nz df)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ wn
 have h8 (x:F):8∣ord x (∂ (Y₀*f)):=by
  rw[de,ord_pow x wn]
  norm_num
 left
 refine ⟨_,uDF1 s mn dm hs eq du,fun x=>uBDg s mn dm sm eq du x (h8 x),?_⟩
 rintro x ⟨ey,eu,uy,fu,nh⟩
 exact uDF2 s df dm sm eq du x ey eu uy fu nh (h8 x)
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cq552_0:_F:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 3002 _v1) (_m 1925 _v2)) (_m 751 _v5)) (_m 847 _v3)) (_m 2088 _v7)) (_m 6000 _v8)) (_m 956 _v9)) (_m 5999 _v6)) (_m 1174 _v0)) (_m 9700 _v10)) (_m 914 _v4))))
private abbrev _cq552_1:_F:=(_p (_s (_s _v2 _v5) (_m 2 _v11)))
private abbrev _cq552_2:_F:=(_p (_g (_s (_s _v2 _v5) (_m 2 _v11))))
private abbrev _cq552_3:_F:=(_p (_s (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9) (_m 3 _v10)))
private abbrev _cq552_4:_F:=(_al (_p (_g _v10)) (_p (_g _v6)))
private abbrev _cq552_5:_F:=(_p (_s (_s (_n 1) _v8) _v6))
private abbrev _cq552_6:_F:=(_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 4 _v13)))
private abbrev _cq552_7:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 4 _v13)))
private abbrev _cq552_8:_F:=(_p (_s (_a _v1 _v8) (_m 2 _v10)))
private abbrev _cq552_9:_F:=(_p (_s (_a _v2 _v8) (_m 3 _v10)))
private abbrev _cq552_10:_F:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 2 _v12)))
private abbrev _cq552_11:_F:=(_p (_s (_a (_a _v4 (_m 2 (_a (_s _v1 _v2) _v3))) (_m 2 _v5)) (_m 4 _v12)))
private abbrev _cq552_12:_F:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9))
private abbrev _cq552_13:_F:=(_p (_a (_s (_n 1) (_a (_s _v1 _v2) _v3)) (_m 2 _v14)))
private abbrev _cq552_14:_F:=(_al (_p (_g _v10)) (_al (_p (_s (_a _v1 _v8) (_n 3))) (_p (_s _v10 (_n 2)))))
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDd (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n)) :
  9700*c <= 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
  have h32 : 0 <= r+i-w := by clear * - wi;omega
  have h33 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
  have h34 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 <= -v \/ 0 <= w \/ 0 <= k+w-1 := by clear * - z3 vn iv ii;omega
  have h36 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 21 (_B 7 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 5 (_B 4 (_L w) (_L y)) (_B 6 (_L e) (_L v)))) (_B 11 (_B 9 (_B 8 (_L g) (_L i)) (_B 10 (_L b) (_L c))) (_B 13 (_B 12 (_L ((r-e)/2)) (_L ((k-r+w+e)/2))) (_B 14 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p (_s _v2 _v5))) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14))))) (_B 8 (_L (_p (_s (_a (_s _v1 _v2) _v3) (_m 2 _v14)))) (_B 9 (_L _cq552_13) (_L (_p (_a _v0 (_n 1)))))))) (_B 15 (_B 12 (_B 11 (_L (_p _v9)) (_L _cq552_6)) (_B 13 (_L _cq552_7) (_B 14 (_L _cq552_8) (_L _cq552_14)))) (_B 18 (_B 16 (_L _cq552_3) (_B 17 (_L _cq552_9) (_L _cq552_4))) (_B 19 (_L _cq552_10) (_B 20 (_L _cq552_11) (_L (_p _v6))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_g _v7)))) (_B 24 (_L (_p (_s (_a _v2 _v8) _v3))) (_B 25 (_L (_al (_p _v3) (_p (_a _v3 _v1)))) (_L (_al (_p (_g _v6)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3)))))))) (_B 29 (_B 27 (_L (_al (_p (_g _v6)) (_al (_p _v3) (_p (_s (_a _v1 _v3) (_n 1)))))) (_B 28 (_L (_al (_p (_a _v0 (_a (_s _v1 _v2) _v3))) (_p (_s _v0 (_a (_s _v1 _v2) _v3))))) (_L _cq552_5))) (_B 30 (_L (_p _v5)) (_B 31 (_L (_p (_s (_n 1) _v5))) (_L _0))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_C 2 1 (_J 25 (_J 24 (_C 13 (-1) (_V 13 0x24580a80064429f06270a74047029c07630a64260c29808280a580e4829503bc0a3c356028d09160a3012582890100) (_C 12 (-1) (_V 4 0x22104200112010b) (_C 14 (-1) (_V 14 0x1e3c0a8839202a1751f0a130a78457c299062f0a6020a029603920a4c061028f10ac0a3412582890f1e0a2008e02820100) (_J 14 (_E (_a _v1 _v8) 0 (_V 14 0xbba0a8c24b02a20e480a8424b029708280a5814500e4829305dd0a3c513428e02210a2812582860a130a0c219c2810100) (_V 12 0x2ee82a3176f0a640d3c29708280a580e4829501470a40883c28e04960a240bbc28303bc0a080d902810100)) (_J 14 (_V 12 0x650829f08cd0a785f8c29c2e6a0a6427b429718780a582ad829525e40a408cb828e0dc20a242cd02820300) (_V 5 0x11f011c01140110030e)))))) (_C 13 (-1) (_V 5 0x420011f011d0118010c) (_J 14 (_C 12 (-1) (_V 4 0x22104200112010b) (_E (_a _v1 _v8) 0 (_J 27 (_V 13 0x2ee82a20e480a84125829b092c0a5c20a0296051403920a4c177428f144d0a38088428a0a130a0c219c2810100) (_V 12 0x28e0a8839202a104960a6c20a0296051403920a4c177428f144d0a38088428a0a130a0c219c2810100)) (_V 12 0x2ee82a2176f0a640d3c29708280a580e4829501470a40883c28e04960a240bbc28303bc0a080d902810100))) (_J 14 (_V 12 0x650829f08cd0a785f8c29c2e6a0a6427b429718780a582ad829525e40a408cb828e0dc20a242cd02820300) (_V 5 0x11f011c01140110030e))))) (_Z 25 31)) (_C 11 0 (_V 4 0x220011f011e0105) (_J 24 (_J 27 (_J 17 (_V 13 0x5de0a80192829f03630a7006d029b08280a580e4829516db0a44140c28f01470a280b8828902ef0a102f282810100) (_C 10 0 (_V 13 0x16db0a8417782a0064a0a7c06d029b08280a580e4829503630a44140c28f01470a280b8828902ef0a10219c2810100) (_J 14 (_Z 14 33) (_J 14 (_C 3 1 (_V 12 0xfca0a88177829e092c0a6c414029607240a54bb7829118360a4032d428e01930a341de0282ea010200) (_E (_s (_s (_a (_s (_m 2 _v1) _v3) (_m 3 _v8)) _v9) (_m 4 _v6)) 3 (_C 11 1 (_C 13 0 (_V 9 0x12304250224011c0311030e010c01050102) (_C 12 1 (_V 4 0x22604250112010b) (_V 13 0xb800a8cab602a61e390a7861e029718780a582ad82932ac90a444e0c29012610a3c370828904530a08057c2810300))) (_V 13 0x1bf70a8cb4782a40dc20a7461e02960ab60a547a6429125e40a3c3d5028e0dc20a245a3c28401470a085fb82810300)) (_C 10 1 (_C 14 0 (_V 13 0x10c42a308670a883c282a525e40a900bbc29e08280a580e4829506ab0a442b7428e750a04960a241e142880100) (_V 14 0x5030a8c0da02a50caf0a9006902a0021d0a7820a029603920a540d8c29108670a40051c28a02e20a2406d0286d2040100)) (_C 12 (-1) (_V 13 0x13402a211080a94165429d04960a6c20a029603920a54221029206ab0a440e5c29004310a3c1d1828d750a0100) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_V 14 0x8520aa009d02a7087e0a931470125829b08280a580e4829504290a481ee8291092c0a400ef028f03d50a3404e82850100) (_V 13 0xe480aa041402a625700a90284c29e06420a7020a0296189f0a500e482930ea90a4029cc28f06b70a2812582890100)) (_V 14 0x15b00a9c78482a60e480a9481b02a4c51d04960a6c20a029624b50a500e4829308670a403c2428f0b4d0a282b602840100)) (_C 10 2 (_V 12 0x15a02a7051c0a980bbc29e08280a580e482950a330a441e14290034f0a3c12582896d0275010100) (_V 12 0x4d00a9c0bbc29ed21c01b40a6c20a029603920a540a4429109390a40140c28f01470a280b882890100))))))) (_C 12 (-1) (_V 13 0x21482a2013a0a74125829b08280a580e4829504290a4821fc29107f20a400ef028f04d00a380f5428d75010100) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_V 14 0x8520a9409d02a4c51c04960a6c20a029603920a5410a429207ba0a4424b029003bc0a3c21f828e03d50a3404e82850100) (_V 13 0xe480a9441402a30a130a78190829c08280a58627c29403920a4c3aa42900a730a3c95c028e06b70a2812582890100)) (_V 14 0xe480a8856c02a41e120a8f1474125829b08280a5892d429403920a4c219c2900f090a3c81b028e0b4d0a282b602840100)) (_C 10 2 (_V 12 0x15a02a4051c0a8c0bbc29e08280a580e482950a330a441e14290034f0a3c12582896d0275010100) (_V 12 0x4d00a900bbc29ed21c01b40a6c20a029603920a540a4429109390a40140c28f01470a280b882890100)))))))) (_J 17 (_V 13 0x5de02a012580a7c28cc29820a00a583920295512f0a445dbc28f0a0d087f0a2849602890bbc0a105da42810400) (_C 10 0 (_V 13 0x144bc2a117780a80496029f0a330a6082802960e480a545dbc28f0a0d087f0a2849602890bbc0a105da42810400) (_C 13 (-1) (_V 13 0x1e140a8a6884125829d04360a6020a029603920a545dbc291133f0a341e1428c04960a240ef028275010100) (_C 12 (-1) (_V 4 0x22304220112010b) (_C 3 0 (_V 14 0x17742a40e480a8c1c782a006840a78125829b08280a580e48293176f0a441a10290092c0a340e3c28403bc0a0810102810100) (_C 14 (-1) (_V 14 0x13402a40e480a8c50982a50a130a78125829b08280a580e4829315070a46683c482c28d0a130a200c8828275010100) (_C 13 0 (_J 14 (_Z 14 33) (_J 14 (_C 10 1 (_V 12 0x4360a9097902a70bbc0a98125829b08280a580e48295176f0a444cfc28e02ef0a300ef028275010100) (_C 11 2 (_V 14 0x1d40aa031782a70a060a941b2029e04290a6c414029607240a5443f829110ce0a401de028f07aa0a34140c286ea050200) (_V 14 0x26802a812de0a940ff429e04530a6c61e02960ab60a5428a429116db0a403c2428f03d50a2825bc28604d00a1009682810300))) (_C 11 2 (_V 14 0x1d40a9c28182a506c80a7810a429b10500a581c9029510fe0a44433829007780a3c317828e07aa0a34140c286ea050200) (_V 14 0x26802a712de0a940ff429e04530a6c61e02960ab60a5428a429116db0a403c2428f03d50a2825bc28604d00a1009682810300)))) (_V 14 0x12de02a609a00a805b6c29e0dc20a6c61e02960ab60a5428a429116db0a403c2428f12de0a2c0f5428a04d00a1009682810300))))))))) (_E (_a _v1 _v8) 0 (_V 13 0x65950a84bbc02a024b00a7c519829841400a5872402952ede0a3d450c28d10fe0a2892c028917780a110ce02810800) (_J 27 (_C 10 0 (_V 13 0x16db0a8817782a0064a0a7c0d8c29c01b40a6c20a029603920a54140c28f01470a280b8828902ef0a102f282810100) (_C 13 (-1) (_V 13 0x2ef02a304a90a880d8c29c04960a6c346020a029603920a5424b029005030a3c0bbc28c01470a280a782810100) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_C 11 1 (_C 3 1 (_V 12 0x1930a901f942a602ef0a78125829b08280a580e48295176f0a44306c29007240a380ef028275010100) (_E (_a _v1 _v8) 3 (_C 14 0 (_V 14 0x97902a40ff40aa012ac2a6ea2503640a7820a029603920a545dbc29113b40a38125828907fa0a21d4140ef02820100) (_C 13 0 (_V 5 0x4290228011d010c0107) (_C 12 1 (_V 4 0x22a04290112010b) (_V 14 0xab602aa0b9c0a9ce080787429e12aa0a5c61e02960ab60a4c4e4429119350a4032bc28f017b0a2837082891c040300)))) (_V 12 0x19420a902ee82a702ef0a780d3c29708280a580e48295176f0a4410d829004960a240ef028275010100))) (_V 13 0x6fdc2a40f0a0a94125829d08280a580e482950a330a440d3c28f051c0a38125828907850a11b4081fe82810100))) (_C 12 (-1) (_V 4 0x42302250112010b) (_C 11 2 (_C 0 (-1) (_C 12 0 (_V 10 0x324022801270226011c011b0114011201100105) (_E (_a _v1 _v8) 4 (_V 13 0x25700a9041402a90e480aa0284c29e06420a7020a0296189f0a500e482930ea90a4029cc28f06b70a2812582890100) (_V 13 0x6a402a4051c0aa455402a60d970a7828cc29c08280a580e48295122d0a400d3c28f04960a242aa02856d020100))) (_V 13 0x7eb02a404290a9c47a02a60be30a7821fc29c6d1b08280a580e4829510e60a400ef028f03d50a3423d02850100)) (_E (_a _v1 _v8) 4 (_V 14 0x206c0a9078482a715b00a9839202a5c51d04960a6c20a029624b50a500e4829308670a403c2428f0b4d0a282b602840100) (_C 10 2 (_J 17 (_Z 17 36) (_V 13 0x38d42a8051c0a9c17782a608280a580e482950a330a441258290034f0a3c125828902ef0a11b4080d902810100)) (_J 17 (_Z 17 40) (_V 12 0x4d00aa00bbc29ed21c01b40a6c20a029603920a540a4429109390a40140c28f01470a280b882890100))))))) (_C 12 (-1) (_V 4 0x22404230112010b) (_C 11 2 (_C 0 (-1) (_C 12 0 (_V 10 0x22701260225011c011b011401120110030e0105) (_E (_a _v1 _v8) 4 (_V 13 0x10500aa039202a70a130a78190829c08280a58627c29403920a4c3aa42900a730a3c95c028e06b70a2812582890100) (_V 13 0x14702a815500a94365c29e0a330a7020a029603920a5448b4290034f0a3c6a4028e04960a242aa02856d020100))) (_V 13 0x10a42a611e80a942f8c29e087f0a71b46c20a029603920a54439829003bc0a3c7eb028e03d50a3423d02850100)) (_E (_a _v1 _v8) 4 (_V 14 0xe480a9078482a615b00a971474125829b08280a5892d429403920a4c219c2900f090a3c81b028e0b4d0a282b602840100) (_C 10 2 (_J 17 (_Z 14 17) (_V 13 0x38d42a7051c0a9817782a508280a580e482950a330a441258290034f0a3c125828902ef0a11b4080d902810100)) (_J 17 (_Z 17 39) (_V 12 0x4d00a9c0bbc29ed21c01b40a6c20a029603920a540a4429109390a40140c28f01470a280b882890100)))))))))) (_C 10 0 (_J 26 (_V 13 0x25e40a883c242a105de0a80051c29f034f0a6c5dbc29a08280a580e4829501470a240bbc28403bc0a0812ac2810100) (_J 26 (_V 13 0x1450c2a20a2117780a80496029f0a330a6882802960e480a545dbc28f087f0a2849602890bbc0a105da42810400) (_V 13 0x16db0a8817782a004960a7c0d8c29c01b40a6820a029603920a54140c28f01470a28125828902ef0a102f282810100))) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_V 12 0x19420a8c0bbc29e034f0a6c20a029603920a545dbc29104360a403c2428e01470a240ef028275010100)) (_C 12 (-1) (_J 17 (_Z 17 35) (_V 13 0x4d00a8c17782a4601b08280a580e4829502ef0a485dbc29104360a403c2428d04360a240ef028275010100)) (_C 11 2 (_V 14 0xfd602a323d00a9450302a421cc0a7843f829c092c0a6c414029602210a54140c29321cc0a401de028f07aa0a3447a02850200) (_J 17 (_Z 17 35) (_V 14 0x26802a525bc0a905b6c29e0dc20a6c61e029601470a5425bc2930a290a445b6c2900f090a3c0f5428a04d00a1009682810300))))) (_C 12 (-1) (_J 17 (_Z 14 17) (_V 13 0x5de0a8d806c20a029603920a540bbc292176f0a4410d829004d00a383c2428d04360a240ef028275010100)) (_C 11 2 (_V 14 0x8f402a4140c0a8c873029e10fe0a7024b029b10500a58088429505030a4c873029007780a3cfd6028e07aa0a3447a02850200) (_J 17 (_Z 14 17) (_V 14 0x26802a425bc0a8c5b6c29e0dc20a6c61e029601470a5425bc2930a290a445b6c2900f090a3c0f5428a04d00a1009682810300)))))))))))) 31 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h17⟩,⟨h18.1,⟨h18.2,h19⟩⟩⟩⟩,⟨⟨⟨h2,h20.1⟩,⟨h20.2,⟨h23,h24⟩⟩⟩,⟨⟨h25,⟨h26,h27⟩⟩,⟨h28.2,⟨h29,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30,h31.2⟩,⟨h32,⟨h33,h34⟩⟩⟩,⟨⟨h35,⟨h36,h4⟩⟩,⟨h5,⟨h6,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have large:=mid.large
  have ne : 2*g+3*c<=r+i \/ a+2*g<=w+r \/ (u=0 /\ D-8<=y /\ (a+2*g-w-r<=D+1 \/ 2*g+3*c-r-i<=2*D+2)):=by
   by_cases h:2*g+3*c<=r+i
   ·exact .inl h
   right
   by_cases p:a+2*g<=w+r
   ·exact .inl p
   right
   have gp:0<g:=by omega
   obtain ⟨un,np,cv⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   clear * - lo1 un cv
   omega
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h32 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h34 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= (k-r+w) /\ 0 <= -(k-r+w) := by clear * - ne ord zz;omega
  have h35 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= D+1-a-2*g+w+r \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  have h36 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= y-D+8 := by clear * - ne;omega
  have h38 : 0 <= r-g := by clear * - gr;omega
  have h39 : 0 <= r+i-w \/ 0 <= r+2*g+2*i-2*w-e \/ 0 <= 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h40 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 23 (_B 8 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L v) (_L g)))) (_B 12 (_B 10 (_B 9 (_L i) (_L b)) (_B 11 (_L c) (_L ((r-e)/2)))) (_B 14 (_B 13 (_L ((k-r+w+e)/2)) (_L ((k-r+w+e)/4))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (g/32)) (_L a)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p _v16)) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p (_s _v7 (_m 32 _v15))))) (_B 8 (_L (_p (_g (_s _v7 (_m 32 _v15))))) (_B 9 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v9)))))) (_B 15 (_B 12 (_B 11 (_L _cq552_6) (_L _cq552_7)) (_B 13 (_L (_p (_s _v16 (_m 4 _v10)))) (_B 14 (_L _cq552_8) (_L _cq552_3)))) (_B 17 (_B 16 (_L _cq552_9) (_L _cq552_4)) (_B 18 (_L _cq552_10) (_B 19 (_L _cq552_11) (_L (_p _v6))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_s _v7 (_n 32))))) (_B 23 (_L (_al (_p (_g _v6)) (_p (_s _v5 (_n 1))))) (_B 24 (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_bo (_p (_a (_s _v1 _v2) _v3)) (_p (_g (_a (_s _v1 _v2) _v3))))))) (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_al (_p (_a (_a (_s (_s (_a _v0 (_n 1)) _v16) (_m 2 _v7)) _v3) _v2)) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10)))))))))) (_B 27 (_B 26 (_L (_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_p (_a (_s _v4 _v0) (_n 8)))))) (_L (_p (_s _v2 _v7)))) (_B 28 (_L (_al (_p (_s (_a _v2 _v8) _v3)) (_al (_p (_s (_s (_a (_a _v2 (_m 2 _v7)) (_m 2 _v8)) (_m 2 _v3)) _v5)) (_p (_s (_s (_a (_a (_a (_m 8 _v2) (_m 8 _v7)) (_m 10 _v8)) (_n 4)) (_m 10 _v3)) (_m 4 _v5)))))) (_B 29 (_L _cq552_5) (_L (_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v8) (_m 2 _v7))))))))) (_B 35 (_B 32 (_B 31 (_L (_p (_s (_n 1) _v5))) (_L _cq552_12)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_C 11 15 (_V 5 0x220011e011a01150105) (_J 22 (_J 29 (_J 23 (_V 12 0xbbc29e01340a74194429705630a581b8829503920a50120c28e02b40a371c241258288e2010100) (_J 23 (_J 27 (_V 13 0x2ef0a7809a029b04f60a5c071029503920a50144c9c3c177428e04f60a30088428904960a200d282810100) (_J 27 (_V 14 0xa860a80208029e0a150a6c10d829a289a0a5c724029428132ee80a38a26828c11080a2492c028805430a106a782810800) (_C 5 0 (_V 14 0xf3282a120740a80285429be41acb020a5e3b40294c813ea880a3b2c0828c55280a26ddc0288103a0a1214582812800) (_E (_a _v1 _v8) 33 (_V 14 0x50a82a202f90a84bc102a0012a0a686fdc29718fe0a50a1dc29333200a386fdc28c18fc0a24806828817820a107b682810700) (_E (_a (_s _v1 _v2) _v3) 52 (_V 13 0x31582a30c080a883aac29e19430a5c26f829511da0a52d44c75e028e19430a302b3028916ee0a2043002810500) (_C 12 26 (_V 4 0x224012301210111) (_C 4 (-2) (_C 13 13 (_V 5 0x125042408260112020b) (_C 12 27 (_V 4 0x22704260111010a) (_C 15 1 (_V 15 0x3e400aa013902a70a3d0a7806e029b1a4b0a5c132c29610a10a5004e42921c180a38692c28c096c0a245bb828801f20a1c3ee02810500) (_V 14 0x207400ea1341029e0a150a6c447829acb020a5e3b40294c813ea880a3b2c0828c55280a26ddc0288103a0a1a14582812800)))) (_V 13 0x249882a5103a0a89250c29e0bc10a6c686b58ac2971fa70a5ba12028ed62b0a313cb0289bc060a2209502812900)))))))) (_J 24 (_V 12 0x134029f08cd0a7809d829c1bab0a60147029707b30a587b782950ab60a5028e428e03d50a2437082880300) (_J 24 (_V 13 0xeab0a78181029d15a70a6027b82a10e8e0a54476829413f50a4c892028e15a70a303e7028916ee0a2039602810500) (_J 24 (_V 13 0xeab0a7812f429d16ee0a6027b82a10e8e0a54476829413f50a4c892028e15a70a303e7028901470a0c39602810500) (_J 25 (_V 12 0x134029f08cd0a7809d829c14ca0a641b84298051c0a5c1ecc2961ede0a542ad82940a390a380f542890300) (_J 25 (_V 13 0xeab0a78181029d0ec60a642ddc29805580a845ee829511da0a502b242931ffd0a383b1828c0d510a2427082810500) (_V 12 0x8cd0a780e7029d0e1c0ab60a6430f029802b40a5c152c29607380a5425ac28f103d0a3814242890300)))))))) (_C 10 11 (_V 12 0x46fc2a102ef0a781e1429d0a330a581b8829503920a500d3c28e051c0a3412582886d0275010100) (_J 23 (_V 12 0x13402a102ef0a781e142970a330a581b8829503920a500d3c28e051c0a3412582886d0275010100) (_J 23 (_J 27 (_V 13 0x2ef0a7809a029b04f60a5c071029503920a50144c9c3c177428e04f60a30088428904960a200d282810100) (_J 27 (_V 13 0x358c29e09790a74285429b289a0a5c3af02951c900a50a04cbba028e289a0a30442028924b00a2044942810800) (_V 13 0x1341029e111e0a74285429bcb020a5c85602958ed00a53204faa2028ecb020a3154a0289b7700a21cfe02812800))) (_J 24 (_V 12 0x4d00a840bbc29ed21c09390a6006d029702910a58292829503920a50140c28e01470a2412582880100) (_J 24 (_V 13 0x2c010a78604029d44910a6050a82a23eea0a54d638294289f0a4d882028e44910a30a81028944ca0a2085a02810f00) (_J 24 (_V 13 0xb00429e18100a751244298142a0a88fba8295358e0a50a27c29362080a39124428c2a040a24e42085a02810f00) (_J 25 (_V 12 0x4d00a840bbc29ed21c06ee0a64092c29801b40a5c0a442960a4a0a540e4829405030a38051c2890100) (_J 25 (_V 13 0x8cd0a78134029d09960a641b8429801480a8848582950ab60a500a7c293123b0a38265828c07070a240fb82810300) (_V 12 0x233429e04d00a7409d829c0ab60a6430f0298051c0a5c1ecc29609a00a542a7c28f0f090a380f542890300)))))))))) (_J 29 (_J 23 (_V 12 0x2ef0a7804d029d05630a70194429706e20a540e4829404830a380ad028dc70904960a2019142810100) (_J 23 (_E (_a _v1 _v8) 33 (_V 14 0x50a82a12f040a8004a829a1bf70a5c0be429618fe0a50a1dc29333200a386fdc28c18fc0a24806828817820a107b682810700) (_J 16 (_V 13 0xf582a102ef0a781e9c29c06e20a6a8c5c0e4829417820a400fc828ea30c360904960a203dac2810100) (_J 27 (_V 13 0x2ef0a7809a029b04f60a5c071029503920a50144c9c3c177428e04f60a30088428904960a200d282810100) (_J 27 (_V 13 0x3820a841b5429e07d60a6c0c4829a1ab10a5c476829406eb0a406e4028e1ab10a30239028916ee0a203d482810500) (_E (_a (_s _v1 _v2) _v3) 52 (_V 13 0x31582a20c080a843aac29e19430a5c26f829511da0a52d44c75e028e19430a302b3028916ee0a2043002810500) (_C 12 26 (_V 4 0x223012201160111) (_C 4 (-2) (_C 13 13 (_V 5 0x124042308250112020b) (_C 12 27 (_V 4 0x22604250111010a) (_C 15 1 (_V 15 0x3e400a9c13902a60a3d0a7806e029b1a4b0a5c428429401390a48132c2901c180a38692c28c096c0a245bb828801f20a1c3ee02810500) (_V 14 0x207400e9d341029e0a150a6c447829acb020a5e3b40294c813ea880a3b2c0828c55280a26ddc0288103a0a1a14582812800)))) (_V 13 0x249882a4103a0a85250c29e0bc10a6c686b58ac2971fa70a43a12028ed62b0a313cb0289bc060a2209502812900)))))))) (_J 24 (_V 12 0x134029f08cd0a7828a429c1bab0a6014702971ede0a542ad82940a390a380f542890dc20a201ecc2810300) (_J 24 (_V 13 0xeab0a78181029d15a70a6027b82a10e8e0a54476829413f50a4c892028e15a70a303e7028916ee0a2039602810500) (_J 24 (_V 13 0xeab0a7812f429d16ee0a6027b82a10e8e0a54476829413f50a4c892028e15a70a303e7028901470a0c39602810500) (_J 25 (_V 12 0x134029f08cd0a7828a429c14ca0a641b84298051c0a5c7b782950ab60a5028e428e03d50a241ecc2810300) (_J 25 (_V 13 0xeab0a78181029d0ec60a642ddc29805580a845ee829511da0a502b242931ffd0a383b1828c0d510a2427082810500) (_V 12 0x233429e039c0a74156429c0ab60a6430f029802b40a5c1ce0295096b0a3c40f428e05090a24152c2810300)))))))) (_C 10 11 (_V 12 0x11bf0a840bbc29e07850a7428cc29c06e20a540e48294034f0a38147028d04960a21b4082aa02810100) (_J 23 (_V 12 0x4d00a840bbc29e0a330a701e1429706e20a540e48294034f0a38147028d04960a21b4082aa02810100) (_J 23 (_J 27 (_V 13 0x2ef0a7809a029b04f60a5c071029503920a50144c9c3c177428e04f60a30088428904960a200d282810100) (_J 27 (_V 13 0x358c29e09790a74285429b289a0a5c3af02951c900a50a04cbba028e289a0a30442028924b00a2044942810800) (_V 13 0x1341029e111e0a74285429bcb020a5c85602958ed00a53204faa2028ecb020a3154a0289b7700a21cfe02812800))) (_J 24 (_V 12 0x13402a102ef0a780d8c29c09390a6006d02970a4a0a540e4829405030a38051c28904960a200a442810100) (_J 24 (_V 13 0x2c010a78604029d44910a6050a82a23eea0a54d638294289f0a4d882028e44910a30a81028944ca0a2085a02810f00) (_J 24 (_V 13 0xb00429e18100a751244298142a0a88fba8295358e0a50a27c29362080a39124428c2a040a24e42085a02810f00) (_J 25 (_V 12 0x13402a102ef0a780d8c29c06ee0a64092c29801b40a5c292829503920a50140c28e01470a240a442810100) (_J 25 (_V 13 0x8cd0a78134029d09960a641b8429801480a8848582950ab60a500a7c293123b0a38265828c07070a240fb82810300) (_V 12 0x233429e04d00a7428a429c0ab60a6430f0298051c0a5c26802950a9f0a3c3c2428e03d50a241ecc2810300)))))))))))) 32 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h10,h12.1⟩⟩⟩,⟨⟨h12.2,h13.1⟩,⟨h13.2,⟨h19,h2⟩⟩⟩⟩,⟨⟨⟨h20.1,h20.2⟩,⟨h22,⟨h23,h25⟩⟩⟩,⟨⟨h26,h27⟩,⟨h28.2,⟨h29,h3⟩⟩⟩⟩⟩,⟨⟨⟨⟨h30,h31⟩,⟨h32,⟨h34,h35⟩⟩⟩,⟨⟨h36,h38⟩,⟨h39,⟨h4,h40⟩⟩⟩⟩,⟨⟨⟨h6,h9⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have near:=ny un np (by omega)
  have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases p:a+2*g<=w+r
   ·left;omega
   exact (strong (by omega) (by omega) (by omega)).2.2
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h33 : 0 <= y-D+8 := by clear * - near;omega
  have h34 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
  have h35 : 0 <= g-32 := by clear * - gd ge;omega
  have h36 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h37 : 0 <= e-i := by clear * - no ge;omega
  have h42 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
  have h44 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
  have h46 : 0 <= r+i-g+D := by clear * - lg;omega
  have h47 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h52 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h53 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h54 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h61 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h62 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-2 \/ 0 <= D-g := by clear * - ch ca near gd;omega
  have h63 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-6 \/ 0 <= D-g+2 := by clear * - ch ca near gd;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 26 (_B 6 (_B 3 (_B 1 (_L D) (_B 2 (_L k) (_L r))) (_B 4 (_L w) (_B 5 (_L y) (_L e)))) (_B 9 (_B 7 (_L v) (_B 8 (_L g) (_L i))) (_B 10 (_L b) (_B 11 (_L c) (_L ((r-e)/2)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_B 4 (_L (_p (_s _v2 _v5))) (_L _cq552_1)))) (_B 7 (_B 6 (_L _cq552_2) (_L (_p _v9))) (_B 8 (_L _cq552_8) (_B 9 (_L _cq552_14) (_L _cq552_3))))) (_B 15 (_B 12 (_B 11 (_L _cq552_9) (_L _cq552_4)) (_B 13 (_L (_p _v6)) (_B 14 (_L (_p (_a _v4 (_n 2)))) (_L (_p (_a (_s _v4 _v0) (_n 8))))))) (_B 17 (_B 16 (_L (_al (_p (_a (_s _v4 _v7) (_m 2 _v5))) (_p (_s (_a (_s _v4 (_m 2 _v0)) _v7) (_m 2 _v5))))) (_L (_p (_s _v7 (_n 32))))) (_B 18 (_L (_al (_p (_g _v6)) (_p (_s _v5 (_n 1))))) (_B 19 (_L (_p (_s _v5 _v8))) (_L _cq552_5)))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_a (_s _v1 _v2) _v3))) (_L (_p (_g (_a (_s _v1 _v2) _v3))))) (_B 23 (_L (_al (_p (_g _v6)) (_p (_s _v2 (_n 2))))) (_B 24 (_L (_p (_a (_s (_a _v2 _v8) _v7) _v0))) (_L (_p (_s (_a (_s (_m 2 _v2) (_m 3 _v3)) (_m 3 _v8)) (_m 4 _v6))))))) (_B 27 (_B 26 (_L (_p _v5)) (_L (_p (_s (_a _v1 _v8) _v5)))) (_B 28 (_L (_p (_s (_s (_a (_s (_m 3 _v1) _v2) (_m 3 _v8)) (_m 4 _v6)) _v9))) (_B 29 (_L (_p (_s (_a _v1 _v8) (_m 3 _v6)))) (_L (_p (_s (_n 1) _v5))))))) (_B 35 (_B 32 (_B 31 (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10))))) (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 2))) (_p (_s _v0 _v7)))))) (_B 33 (_L (_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 6))) (_p (_a (_s _v0 _v7) (_n 2)))))) (_B 34 (_L _cq552_12) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_J 30 (_V 12 0x3e40c29e84030a74495829b35da0a620bf82902aa50a39d81428db39d0a33b16028956a20a1a04602812d00) (_J 15 (_E (_a _v1 _v8) 0 (_V 11 0x7b0b0a890d0829a24b00a5c51982941c900a3c7a2028a2ede0a248ddc28710fe0a1835582830800) (_J 32 (_V 12 0x1ee6c2a0b11d0a74495829a18ac0a61ee6c2903ffd0a3c488428e3e770a31f6c028927cc0a1916982811700) (_J 32 (_V 11 0x4b750a806e1029e78e40a745c6429c03da0a6c238c29402250a4cab6028f30970a241e842860c00) (_J 22 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_J 31 (_V 12 0x1ee6c29fb11d0a74495829a18ac0a61ee6c2903ffd0a3c488428e3e770a31f6c028927cc0a1916982811700) (_J 31 (_V 7 0x323011f01140113050c01090106) (_C 10 0 (_V 3 0x12202240123) (_J 8 (_Z 8 36) (_J 8 (_C 10 1 (_V 3 0x22501230108) (_C 11 2 (_V 12 0xea26062f0a94125829f0a880a7421fc2966d1403920a3c219c28a03bc0a240f5428775050100) (_V 12 0x26802a60dc20a7c65a429d0a290a5814702940ab60a3c5b6c28a0f090a240f5428604d00a1009682810300))) (_C 11 2 (_V 12 0xea2504960a7c2a2029d087f0a59b4500e4828f08670a280ef0289062f0a200f5428775050100) (_V 12 0x26802a50dc20a7c65a429d0a290a5814702940ab60a3c5b6c28a0f090a240f5428604d00a1009682810300))))))) (_V 11 0xb46c2a306e10a7865a429d464d0a5827b42950ab60a3fc42813402830b340a0818bc2810300)) (_C 11 0 (_V 4 0x223011d01160105) (_C 10 0 (_V 12 0x1f1c02a455740a8c5bb82a007a50a7428a429c05210a50476828f15ac0a240c002862aba0a10a80c2810500) (_J 31 (_V 12 0x1ee6c29fb11d0a74495829a18ac0a61ee6c2903ffd0a3c488428e3e770a31f6c028927cc0a1916982811700) (_J 31 (_V 11 0x4d00a901bb829f024b0a78284c29d01b40a500d8c29303920a3c140c28901470a180a442810100) (_J 8 (_Z 8 36) (_J 8 (_J 11 (_Z 11 36) (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_C 10 1 (_V 3 0x22601250108) (_C 11 2 (_V 12 0xea27062f0a98125829f0a880a75b4500e4828f087f0a2c219c28a03bc0a240f5428775050100) (_V 12 0x26802a70dc20a7c65a429d051c0a502ad828f0a290a2c5b6c28a0f090a240f5428604d00a1009682810300))) (_V 11 0x32842a504960a7c284c29d034f0a540e4828f176f0a2c10d828a02680a200ef028275010100))) (_C 11 2 (_V 12 0x11e80a94125829f13070a75b45021fc29303920a3c439828a03bc0a247eb028803d50a1c23d02850100) (_J 11 (_Z 8 11) (_V 12 0x26802a50dc20a7c65a429d051c0a502ad828f0a290a2c5b6c28a0f090a240f5428604d00a1009682810300))))))))))))) (_J 31 (_V 12 0x7719c39f01700d0e7991a829b65b60a6007719c390b8d10a3c04242c38ed07a0a3009309c389da090a1b58f82817e00) (_J 31 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_V 7 0x322011f01140113050c01090106) (_J 17 (_J 32 (_V 12 0x7719c3a001700d0e7991a829b65b60a6007719c390b8d10a3c04242c38ed07a0a3009309c389da090a1b58f82817e00) (_J 32 (_V 11 0x28502a011970a78134029b0a290a65305009d82920a290a442ad828f0a390a240f542860300) (_V 11 0x2d1b0a883ae82a007d20a78327c29904d00a5c27b4295464d0a442ad828f0b340a08057c2810300))) (_J 22 (_V 11 0x78f02a203710a84465c29e015f0a60c9e4296023a0a54327c2910ab60a3c94241e782820300) (_J 32 (_V 12 0x7719c3a001700d0e7991a829b65b60a6007719c390b8d10a3c04242c38ed07a0a3009309c389da090a1b58f82817e00) (_J 32 (_V 11 0x209d0a81197029e17190a700f6829b08e30a500894293327c0a44ab6028f30970a241e842860c00) (_C 11 0 (_V 4 0x223011d01160105) (_J 11 (_V 12 0x155d02a33aa20a8028a429c05210a50ff0c29111da0a3df1c028b15ac0a240c002862aba0a10a80c2810500) (_V 12 0xb46c2a209a00a8c4e282a007d20a7827b4295116f0a442ad828f464d0a2c13402840b340a0818bc2810300)))))))) (_V 11 0x22d00a7c1aac29c0c9f0a65785c0a982940ab60a3c635c28a0c930a26dc1c057c2860300))))) 34 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,⟨h11,h12.1⟩⟩⟩,⟨⟨h12.2,h2⟩,⟨h23,⟨h24,h25⟩⟩⟩⟩,⟨⟨⟨h26,h27⟩,⟨h3,⟨h30,h33⟩⟩⟩,⟨⟨h34,h35⟩,⟨h36,⟨h37,h4⟩⟩⟩⟩⟩,⟨⟨⟨⟨h42.1,h42.2⟩,⟨h44,⟨h46,h47⟩⟩⟩,⟨⟨h5,h52⟩,⟨h53,⟨h54,h6⟩⟩⟩⟩,⟨⟨⟨h61,h62⟩,⟨h63,⟨h9,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h33 : 0 <= e-i := by clear * - no ge;omega
  have h38 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
  have h39 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
  have h40 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _go 26 (_B 9 (_B 4 (_B 2 (_B 1 (_L D) (_L k)) (_B 3 (_L r) (_L w))) (_B 6 (_B 5 (_L y) (_L e)) (_B 7 (_L v) (_B 8 (_L g) (_L i))))) (_B 13 (_B 11 (_B 10 (_L b) (_L c)) (_B 12 (_L ((r-e)/2)) (_L ((k-r+w+e)/2)))) (_B 15 (_B 14 (_L ((k-r+w+e)/4)) (_L ((k-r+w)/2))) (_B 16 (_L (g/32)) (_B 17 (_L a) (_L (a/2))))))) (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L _cq552_0) (_L (_p _v8))) (_B 3 (_L (_p (_s _v8 _v9))) (_L (_p _v16)))) (_B 6 (_B 5 (_L _cq552_1) (_L _cq552_2)) (_B 7 (_L (_p (_s _v7 (_m 32 _v15)))) (_L (_p (_g (_s _v7 (_m 32 _v15)))))))) (_B 12 (_B 10 (_B 9 (_L (_p (_s _v16 (_m 2 _v17)))) (_L (_p (_s (_a (_n 1) (_m 2 _v17)) _v16)))) (_B 11 (_L (_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14)))) (_L _cq552_13))) (_B 14 (_B 13 (_L (_p (_a _v0 (_n 1)))) (_L (_p _v9))) (_B 15 (_L _cq552_6) (_L _cq552_7))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_p (_s _v16 (_m 4 _v10)))) (_L _cq552_3)) (_B 19 (_L _cq552_4) (_L (_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 2 _v12)))))) (_B 22 (_B 21 (_L _cq552_10) (_L _cq552_11)) (_B 23 (_L (_p _v6)) (_L (_p (_a _v4 (_n 2))))))) (_B 28 (_B 26 (_B 25 (_L (_p (_s _v7 (_n 32)))) (_L (_p (_s _v5 _v8)))) (_B 27 (_L (_p (_a (_s (_s _v3 (_m 2 _v7)) _v16) _v2))) (_L (_p (_s (_s (_a (_m 2 _v2) _v8) (_m 4 _v6)) _v3))))) (_B 30 (_B 29 (_L _cq552_5) (_L (_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v5)) (_m 5 _v8)) (_n 2)) (_m 5 _v3))))) (_B 31 (_L (_p _v5)) (_B 32 (_L (_p (_s (_n 1) _v5))) (_L _cq552_12))))))) (_B 50 (_B 41 (_B 37 (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_L _0))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0)))) (_B 45 (_B 43 (_B 42 (_L _0) (_L _0)) (_B 44 (_L _0) (_L _0))) (_B 47 (_B 46 (_L _0) (_L _0)) (_B 48 (_L _0) (_B 49 (_L _0) (_L _0)))))) (_B 58 (_B 54 (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))) (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0)))) (_B 62 (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_L _0))) (_B 64 (_B 63 (_L _0) (_L _0)) (_B 65 (_L _0) (_B 66 (_L _0) (_L _0)))))))) (_E (_a _v1 _v8) 20 (_V 13 0x27b82a102ef0a7c1e1429a06e20a600e4829713e10a582b50291015a0a401c6028d04960a3018ac283e2010100) (_C 3 41 (_V 13 0x13e102a228212ef00a7de14029a6e200a60e4802975dbc0a45450c29021fc0a35258028c270d0a0d76902811000) (_C 12 20 (_V 14 0x17782a3018e0a8806842a104960a68041029803920a5c0a8429602ef0a501a1029104960a400b2028d04960a30090c2810100) (_C 13 10 (_V 15 0x300a02a447680a8c30202a102550a7c650c29a09be0a62d45847682951d780a44650c290300a0a3c2b3028d16ee0a3043002810500) (_C 12 21 (_V 4 0x22504240114010e) (_E (_a _v1 _v8) 21 (_V 14 0x1c0082a672600a94d81c2a030d80a7c33e429d326a0a69b708296156c0a54396029308900a44c9a8290282f0a346e1028c0600) (_C 4 (-1) (_E (_a (_s _v1 _v2) _v3) 43 (_V 5 0x22801270425021f0115) (_C 14 21 (_V 3 0x2290128010b) (_J 18 (_C 15 1 (_V 16 0x528c03a9e5060aa0e0502a5452d000ea90b4c29dd2e70a6c0f0829a72830a5c38142950545080e480f08290a5180a2808a5a038786700a0a91282812400) (_V 14 0x12f000ea9079029f13dc0a76fd1029a80880a5ed05b4c50291b6b50a41329028da5180a3025e0286088f0a0dbce02812400)) (_C 10 0 (_C 15 1 (_V 16 0x528c03a9e5060aa0e0502a5452d000eac1514203aa42d30a774b9c29b03c20a69ca0c2970e050a540f08290a5180a2808a5a038786700a0a91282812400) (_V 14 0xe3400aac223c2a0316b0a7c3b9429d8f730a698198297871695c00a463dcc290397b0a35ef4828c071a0a194da82811b00)) (_E (_a _v1 _v8) 23 (_V 14 0x24b02a920dc0aad1a202aa02ef0a7c0ed029c0c1b0a68403829803920a5cf11429614000a44306c29010440a34125828a0100) (_C 3 44 (_V 14 0x24b02a914000ab01c902ab0a880aa80bbc29f0c1b0a68403829803920a5c5dbc2920c1b0a40125828a03bc0a0832402810100) (_C 10 1 (_C 17 1 (_V 4 0x22e042a01100109) (_C 15 1 (_C 12 22 (_V 14 0xf0a02b00414000ebd450c2ad28470ab078782ab0bad0a781aac2990e480a5c7850294176f0a4421fc28d12580a3082802870400) (_V 15 0x14a30a9f4c502b0114b400ebf12a02ad3f610a7c892029d24170a68d314295d2e70a48905c29029460a322968287219c0a0817b02810900)) (_V 15 0x4bc003af111e0ab9079029f13dc0a76fd1029a80880a5ed05b4c50291b6b50a41329028da5180a30223c28809780a19bce02812400))) (_C 11 12 (_V 10 0x122e142d071f011d051c051a0618051605100905) (_C 12 22 (_V 15 0x97a0aa475582af18100ab46eac29a0e8e0a60476829713f50a583aac29422480a446eac2900f9c0a3448c428c04bd0a2839602810500) (_C 13 11 (_V 5 0x1270830042f0115020f) (_C 12 23 (_V 4 0x23104300114010e) (_C 14 23 (_V 6 0x12704320431021f0115020b) (_C 0 (-1) (_E (_a _v1 _v8) 27 (_V 12 0xc3406330c32112d011d021a02190c1603110210030d060a) (_C 11 13 (_V 15 0xadae0ad548ec2b40a220ac944dc29f17590a759f2829a31fc0a5eb94829226700a459f282903b230a30144428a56d70a1437602820e00) (_E (_a _v1 _v8) 28 (_V 14 0xc302b606e20ad654b60878105029a03920a5c187429607630a44105029003a70a34125828c03710a10114c2810100) (_C 2 28 (_V 14 0x128142b73aa20ad869082b50cc80a74bd7429a18060a640b4829811da0a5dd4ac2922f5d0a405bb828c0d210a104ab02820500) (_C 3 48 (_V 14 0x62082b809c60adc1c902b317740ac80bbc29f09790a682b2829803920a5c5dbc29209790a402ee828a03bc0a084ed02810100) (_C 12 24 (_V 14 0x119a0ae420e02b801860adf4cd830f029a0ab60a5c400c29608cd0a5056502910c3c0a40298028d0dc20a3013042810300) (_C 13 12 (_V 5 0x127083a04390115020f) (_C 12 25 (_V 4 0x23b043a0114010e) (_E (_a (_s _v1 _v2) _v3) 51 (_V 5 0x127023c043b021f0115) (_C 14 25 (_V 3 0x23d013c010b) (_C 5 0 (_C 15 1 (_V 15 0x3e400afc1f2c2be04e40af40dc029d1a4b0a68476829704cb0a4870602911a4b0a4025b028d147c0a3009c828a01f20a1c3ee02810500) (_V 14 0x4bc00afc41e42be088f0ab413dc29d2fd10a6880882972d1634c50a44bf4429013290a34a51828c025e0a186f382810900)) (_C 12 26 (_V 6 0x23f013e023d01330114010a) (_C 13 13 (_V 5 0x1270840043f0115020f) (_C 12 27 (_V 4 0x24104400114010e) (_C 15 1 (_V 15 0x3e400b0813902c10a3d0a7c0dc029d1a4b0a68428429701390a54132c2921c180a44692c290096c0a345bb828c01f20a1c3ee02810500) (_V 14 0x4bc00b08223c2ad10790a7c13dc29d2fd10a6880882972d1634c50a44bf4429013290a34a51828c025e0a186f382810900)))))))))))))))) (_V 14 0x4960acf28b84cb4061829f821d05180a680e48297051605dd0a44146029002210a3594100d3c2810100)))))))))))))) (_V 13 0xef3603a745680a9807e44839f8c910a74859429b056a2e0e6860e02980600a80e4415a8b83900217d80e3413342038c0361a60e040430280)))))))) 33 ⟨⟨⟨⟨⟨⟨bad,h0⟩,⟨h1,h10⟩⟩,⟨⟨h12.1,h12.2⟩,⟨h13.1,h13.2⟩⟩⟩,⟨⟨⟨h14.1,h14.2⟩,⟨h17,h18.2⟩⟩,⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩⟩⟩,⟨⟨⟨⟨h22,h25⟩,⟨h27,h28.1⟩⟩,⟨⟨h28.2,h29⟩,⟨h3,h30⟩⟩⟩,⟨⟨⟨h31,h33⟩,⟨h38.1,h39⟩⟩,⟨⟨h4,h40⟩,⟨h5,⟨h6,h9⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "∂" => rationalDerivative
theorem u39 (data:A.TerminalData B r):ext (rhoErrorA data)≠0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
theorem uBhX (A:NativeAlphaData s p q R T) :
 ∂ (ext (planeMap A.Y))=(ext (planeMap A.layer.den))^4:=by
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
 have dy₀:(alphaY (C A.eta) A.layer.num A.layer.den).derivative=A.layer.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change ∂ (ext (algebraMap K[X] E (alphaY (C A.eta) A.layer.num A.layer.den)))=_
 rw[uh8,ufU,dy₀,map_pow,map_pow]
theorem uBhS (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
 ∂ (ext (A.terminalY B)*ext (planeMap A.Y))=ext (planeMap (A.cross B))^4:=by
 rw[ugO,z5dy67,uBhX]
 have h:B.den^4*A.Y+alphaY (C A.eta) B.num B.den*A.layer.den^4=(A.cross B)^4:=by
  unfold NativeAlphaData.Y NativeAlphaData.cross alphaY
  rw[show ∀x y:K[X],(x+y)^4=x^4+y^4 from fun x y=>add_pow_char_pow x y 2 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*B.den^4*A.layer.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2)
 have t:=congrArg ext (congrArg planeMap h)
 simp only [map_mul,map_add,map_pow] at t
 exact t
private theorem uCTw {a y v:EL} (an:a≠0) (yn:y≠0) (vn:v≠0) :
 ∂ (a*y*v)/(a*y*v)=∂ a/a+∂ (y*v)/(y*v):=by
 rw[mul_assoc,ugO]
 field_simp
 <;>ring
theorem uAsI (data:A.TerminalData B r) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y)):=by
 have ny:ext (planeMap A.Y)≠0:=extN5 (uic A.layer.coprime).ne_zero
 have ng:=extN5 (C_ne_zero.mpr A.gamma_ne)
 rw[uCTw (u39 data) (extend_ne (A.ulL B)) ny,
    uBhS,NativeAlphaData.terminalCross,map_mul,mul_pow,mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 4 ng)]
private theorem uBhj {g l y k w z a v u:E} (wn:w≠0) (yn:y≠0) (vn:v≠0)
 (fac:g*l=w^2*y) (e:E) :
 (e^(2^5)*(a^2*g)*z^2*(k^2*u)/(v^2*(1:E)))*y=
  (e^16*a*g*z*k/(v*w))^2*(l*u):=by
 rw[mul_one,div_mul_eq_mul_div]
 have al:g*y=g^2*l/w^2:=by
  rw[eq_div_iff (pow_ne_zero 2 wn)]
  linear_combination -g*fac
 rw[show e^(2^5)*(a^2*g)*z^2*(k^2*u)*y=e^32*a^2*z^2*k^2*u*(g*y) by norm_num;ring,al]
 field_simp
 <;>ring
theorem uBhh (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∃ C₀:EL,ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y)=
   C₀^2*(ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 have fac:planeMap (D.gj 2)*(planeMap (D.gj 1)/planeMap Ndom)=A.layer.next^2*planeMap A.Y:=by
  rw[<-mul_div_assoc,<-map_mul]
  exact A.layer.factor
 have y:planeMap A.Y≠0:=plane_ne (uic A.layer.coprime).ne_zero
 have a:=uBhj (k:=A.terminalK) (u:=data.direction) (a:=planeMap (C A.gamma))
   (z:=A.terminalZ B) A.layer.next_ne y data.terminalV_ne fac (planeMap e)
 have h:rhoErrorA data*A.terminalY B*planeMap A.Y=
   (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next))^2*
   (planeMap (D.gj 1)/planeMap Ndom*data.direction):=by
  rw[<-a,rhoErrorA,NativeAlphaData.TerminalData.S,data.det,dPow,map_pow,mul_one,
     <-div_div,div_mul_cancel₀ _ (A.ulL B)]
 refine ⟨ext (planeMap e^16*planeMap (C A.gamma)*planeMap (D.gj 2)*A.terminalZ B*A.terminalK/(A.terminalV B*A.layer.next)),?_⟩
 simpa only [map_mul,map_pow] using congrArg ext h
private theorem uCT0 {b c:EL} (n:c^2*b≠0) :
 ∂ (c^2*b)/(c^2*b)=∂ b/b:=by
 have cn:=left_ne_zero_of_mul n
 rw[ugO,Z5.uzS,zero_mul,zero_add,mul_div_mul_left _ _ cn]
theorem uBhe (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))/
   (ext (rhoErrorA data)*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=by
 obtain ⟨c,h⟩:=uBhh data e dPow
 rw[h]
 apply uCT0
 rw[<-h]
 exact mul_ne_zero (mul_ne_zero (u39 data) (extend_ne (A.ulL B)))
   (extN5 (uic A.layer.coprime).ne_zero)
theorem uAsH (data:A.TerminalData B r) (e:K[X]) (dPow:B.den=e^(2^5)) :
 ∂ (ext (rhoErrorA data))/ext (rhoErrorA data)+(ext (A.terminalCross B))^4/
   ((ext (planeMap (C A.gamma)))^4*ext (A.terminalY B)*ext (planeMap A.Y))=
 ∂ (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)/
   (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction):=
 (uAsI data).symm.trans (uBhe data e dPow)
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsEdgeRefund6x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyW : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9z (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (U:0<=fund) (S:8*k-4*w-34-31*i<=fund) : 0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨M,o,N,p,L,m,n,f,q,H,O,V,F⟩:=j
 obtain ⟨G,W,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16 /\ 0<=16-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,F,L,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,U,O,V,G,b,N,A,E,L,n,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,M,O,F,G,W,N,B,A,E,L,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,M,O,V,F,G,W,N,B,E,L,H]
    ·linarith only[K,S,Q,M,V,F,G,W,N,B,A,E,L,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,U,M,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,L]
      ·linarith only[K,T,U,M,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[K,S,U,O,V,G,b,N,A,E,L,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,M,O,F,G,W,N,B,A,E,L,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,M,O,V,F,G,W,N,B,E,L,H]
    ·linarith only[K,S,Q,M,V,F,G,W,N,B,A,E,L,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,U,M,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,L]
      ·linarith only[K,T,U,M,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB90 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16 /\ 0<=16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB91 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (V:h=16) (C:0<=fund) (K:8*k-4*w-34-31*i<=fund) : 0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨W,n,G,o,L,Q,p,M,l,b,E,q,S⟩:=f
 obtain ⟨U,d,s,T,A,t,u,y,z,Ua,Ub,m,N,Uc,O,Ud,Ue,B⟩:=j
 have H:0<=h-16 /\ 0<=16-h:=by clear * - V;omega
 have hg:0<g:=by clear * - U V;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,S,L,Q]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[F,K,P,C,E,S,d,T,A,G,N,H,M]
   ·linarith only[A,B,H]
   ·linarith only[F,K,C,E,A,G,N,B,H,L,Q,M]
  ·obtain A|A|A:=A
   ·linarith only[F,K,P,C,E,S,d,T,A,G,N,H,M]
   ·obtain O|O:=O
    ·linarith only[F,P,C,W,E,S,T,A,O,B,Q]
    ·linarith only[F,C,W,E,T,A,G,O,B,L]
   ·linarith only[F,K,C,E,A,G,N,B,H,L,Q,M]
  ·linarith only[F,K,C,E,U,G,m,N,B,H,L,M,l,b]
  ·linarith only[F,K,C,E,U,G,N,B,H,L,M,b]
private theorem uB92 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (C:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyW.value i v k r e g c x D+1*fund:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16 /\ 0<=16-h:=by clear * - f;omega
 have hg:0<g:=by clear * - L f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyW,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,P,C,G,K,U,A,B,V,W,N,O,E,F]
 ·linarith only[H,P,C,G,L,A,B,V,W,N,O,E,F,T]
 ·obtain b|b:=lt_or_ge e 1
  ·linarith only[H,b,C,Q,G,K,L,p,A,B,E,F,T]
  ·obtain d|d:=lt_or_ge ((r-e)/2) 22
   ·linarith only[d,n,j,L,A,S,B,N,O,E,F]
   ·obtain M|M:=M
    ·linarith only[H,b,d,C,Q,G,K,j,U,A,B,M,N,E,F]
    ·linarith only[H,C,Q,G,K,L,A,S,B,M,O,E,T]
 ·linarith only[H,P,C,G,K,U,A,S,B,V,W,N,o,F]
theorem uB9y (height:h=16) : uyW.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9z base cur height pos floor
 ·exact uB90 base cur height pos floor
 ·exact uB91 base cur height pos floor
 ·exact uB92 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund6x72
section ProofsEdgeRefund7x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyX : EdgeRate70 :=⟨0,56,-56,-33,51,-68,22,0,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB94 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (W:0<=fund) (S:8*k-4*w-34-31*i<=fund) : 0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain ⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16 /\ 0<=16-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,F,M,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,W,O,U,G,b,N,A,E,M,n,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,L,O,F,G,V,N,B,A,E,M,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,L,O,U,F,G,V,N,B,E,M,H]
    ·linarith only[K,S,Q,L,U,F,G,V,N,B,A,E,M,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,W,L,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,M]
      ·linarith only[K,T,W,L,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[K,S,L,O,U,G,b,N,A,E,M,f,H]
   ·obtain B|B|B|B:=B
    ·linarith only[K,S,Q,L,O,F,G,V,N,B,A,E,M,H]
    ·linarith only[B,A,E]
    ·linarith only[K,S,Q,L,O,U,F,G,V,N,B,E,M,H]
    ·linarith only[K,S,Q,L,U,F,G,V,N,B,A,E,M,H]
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·linarith only[K,Q,W,L,O,F,G,P,C,H]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,F,P,M]
      ·linarith only[K,T,W,L,O,F,G,N,C,H]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB95 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16 /\ 0<=16-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB96 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (d:h=16) (F:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨N,o,T,p,E,V,q,Q,m,f,G,s,M⟩:=j
 obtain ⟨W,b,t,O,A,u,y,z,Ua,Ub,Uc,n,L,Ud,B,Ue,Uf,C⟩:=l
 have K:0<=h-16 /\ 0<=16-h:=by clear * - d;omega
 have hg:0<g:=by clear * - W d;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,M,E,V]
 ·obtain C|C|C|C:=C
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·linarith only[H,S,F,N,G,M,O,A,L,B,K,E]
    ·linarith only[H,F,N,G,b,O,A,L,B,K,E]
   ·linarith only[A,C,K]
   ·linarith only[H,P,F,G,A,T,L,C,K,E,V,Q]
  ·obtain B|B:=B
   ·obtain A|A|A:=A
    ·linarith only[H,S,F,N,G,M,O,A,L,B,K,E]
    ·linarith only[H,S,F,N,G,M,O,A,B,C]
    ·linarith only[H,P,F,G,A,L,B,C,K,E,V,Q]
   ·obtain U|U:=lt_or_ge ((r-e)/2) 1
    ·linarith only[U,M,B,E]
    ·obtain A|A|A:=A
     ·linarith only[H,U,F,N,G,M,b,O,A,L,K,E]
     ·linarith only[H,U,F,N,G,M,b,O,A,C,E]
     ·linarith only[H,P,F,G,A,T,L,B,C,K,E,Q]
  ·linarith only[H,P,F,G,W,T,n,L,C,K,E,Q,m,f]
  ·linarith only[H,P,F,G,W,T,L,C,K,E,Q,f]
private theorem uB97 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (b:h=16) (H:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyX.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,n,Q,o,C,p,q,K,L,f,E,M,j⟩:=l
 obtain ⟨S,s,N,T,t,A,u,y,z,Ua,Ub,F,U,V,O⟩:=m
 have B:0<=h-16 /\ 0<=16-h:=by clear * - b;omega
 have hg:0<g:=by clear * - S b;omega
 suffices answer:0<=56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyX,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(56*r-56*e-33*g+51*i-68*v+22*D+17*c+4*x+2*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,P,H,E,M,T,A,F,U,V,B,C,K,L]
 ·linarith only[G,P,H,E,S,A,F,U,V,B,C,K,L,f]
 ·obtain W|W:=lt_or_ge ((r-e)/2) 22
  ·linarith only[W,n,j,S,A,Q,F,B,C,K,L]
  ·obtain O|O:=O
   ·obtain N|N:=N
    ·linarith only[G,P,H,E,M,N,T,A,Q,F,B,C,K,L]
    ·linarith only[G,W,H,d,E,M,j,N,T,O,B]
   ·linarith only[G,H,d,E,M,S,A,Q,F,O,B,C,K,f]
 ·linarith only[G,P,E,M,T,A,Q,F,U,V,B,C,L]
theorem uB93 (height:h=16) : uyX.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB94 base cur height pos floor
 ·exact uB95 base cur height pos floor
 ·exact uB96 base cur height pos floor
 ·exact uB97 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund7x72
section ProofsTEdgeCost7x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=16) : 0<=ur7.value i v k r e g c x D:=by
 obtain ⟨M,n,Q,o,E,d,l,V,p,F,N,S,O⟩:=f
 obtain ⟨G,W,T,A,q,s,t,C,B,L⟩:=j
 have H:0<=h-16 /\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*0+11*c+3*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,O,E,d]
 ·obtain B|B|B:=B
  ·obtain T|T:=T
   ·linarith only[K,N,S,G,T,Q,B,H,E,l,V,F]
   ·linarith only[K,M,N,S,G,T,Q,B,H,E,V,F]
  ·obtain C|C|C|C:=C
   ·linarith only[K,P,M,N,O,G,W,Q,C,B,H,E,F]
   ·linarith only[C,B,H]
   ·obtain A|A:=A
    ·linarith only[K,P,M,N,S,O,G,W,A,C,H,E,F]
    ·linarith only[K,M,N,S,G,A,Q,C,H,E,F]
   ·obtain A|A:=A
    ·linarith only[K,P,M,S,O,G,W,A,C,B,H,E,F]
    ·linarith only[K,M,S,G,A,Q,C,B,H,E,F]
  ·obtain L|L|L:=L
   ·obtain U|U:=lt_or_ge k 1
    ·obtain A|A:=A
     ·linarith only[K,P,U,N,O,G,A,B,L,d,V,F]
     ·linarith only[U,A,B]
    ·obtain A|A:=A
     ·linarith only[K,P,U,M,N,O,G,A,L,E,F]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·linarith only[b,O,A,E]
      ·linarith only[K,b,M,N,O,G,A,Q,B,L,F]
   ·linarith only[B,L,H]
   ·linarith only[B,L,H]
private theorem uDNH (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0<=ur7.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDNI (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (o:h=16) : 0<=ur7.value i v k r e g c x D:=by
 obtain ⟨O,p,M,q,C,V,s,G,l,d,E,t,Q⟩:=m
 obtain ⟨f,W,b,P,A,u,y,z,Ua,Ub,Uc,H,S,N,L,Ud,Ue,B⟩:=n
 have K:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,Q,C,V]
 ·obtain N|N:=N
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·linarith only[F,T,O,E,Q,W,P,A,H,N,K,C,G]
    ·linarith only[A,B,K]
    ·linarith only[F,E,W,A,H,S,B,K,C,V,G]
   ·obtain U|U:=lt_or_ge k 1
    ·obtain A|A|A:=A
     ·linarith only[F,T,U,E,Q,P,A,M,H,N,K,V,G]
     ·obtain L|L:=L
      ·linarith only[F,T,U,E,Q,P,A,H,L,B,V,G]
      ·linarith only[F,U,E,P,A,M,H,L,B,C,G]
     ·linarith only[F,U,E,A,M,H,S,B,K,C,V,G]
    ·obtain L|L:=L
     ·obtain A|A|A:=A
      ·linarith only[F,T,U,O,E,Q,P,A,N,L,K,C]
      ·linarith only[F,T,U,O,E,Q,P,A,L,B,C]
      ·linarith only[F,O,E,A,H,S,L,B,K,C,V,G]
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·linarith only[j,Q,L,C]
      ·obtain A|A|A:=A
       ·linarith only[F,j,O,E,Q,W,P,A,H,N,K,C,G]
       ·linarith only[F,j,O,E,Q,P,A,M,H,B,C,G]
       ·linarith only[F,O,E,A,M,H,S,L,B,K,C,G]
   ·linarith only[F,O,E,f,M,H,N,B,K,C,G,l,d]
   ·linarith only[F,O,E,f,M,H,N,B,K,C,G,d]
  ·obtain B|B|B|B:=B
   ·linarith only[F,E,W,P,M,H,S,N,B,K,C,G]
   ·obtain b|b:=b
    ·linarith only[F,E,W,b,P,M,H,S,N,K,C,G]
    ·linarith only[F,E,W,b,P,M,H,N,B,K,C,G]
   ·linarith only[F,O,E,f,M,H,S,B,K,C,G,l,d]
   ·linarith only[F,O,E,f,M,H,S,B,K,C,G,d]
private theorem uDNJ (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0<=ur7.value i v k r e g c x D:=by
 obtain ⟨H,m,M,p,K,q,s,L,N,T,B,O,d⟩:=j
 obtain ⟨U,f,P,Q,t,A,u,y,z,Ua,C,E,V,n,S⟩:=l
 have F:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x by
  simp only[EdgeRate70.value,ur7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(5*k+31*r-36*e-21*g+19*i-50*v+14*D+1*e+11*c+3*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,B,O,Q,A,M,E,V,F,K,L,N]
 ·linarith only[G,H,B,U,f,A,E,V,F,K,L,N,T]
 ·obtain W|W:=lt_or_ge r 45
  ·linarith only[W,m,U,A,M,E,F,L,N]
  ·obtain C|C|C|C:=C
   ·linarith only[G,H,B,O,Q,A,M,C,E,F,K,L,N]
   ·linarith only[G,W,H,B,M,C,E,V,K,L,N,T]
   ·linarith only[G,H,B,O,U,M,C,E,F,K,L,N,T]
   ·obtain P|P:=P
    ·linarith only[G,H,B,O,P,Q,A,M,E,F,K,L,N]
    ·obtain S|S:=S
     ·linarith only[G,W,H,B,O,P,Q,C,S,F,K,L]
     ·obtain b|b:=lt_or_ge ((r-e)/2) 23
      ·linarith only[G,b,B,O,d,U,A,M,E,S,F,K,L,T]
      ·linarith only[G,b,H,B,O,d,f,P,Q,M,C,E,S,F]
 ·linarith only[G,H,B,O,Q,A,E,V,n,F,K,N,T]
theorem uATE (height:h=16) : ur7.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNG base cur height
 ·exact uDNH base cur height
 ·exact uDNI base cur height
 ·exact uDNJ base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost7x70
section ProofsTEdgeCost5x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM8 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0<=uyN.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16 /\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,V,A,F,B,C]
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,A,F,B,C]
     ·linarith only[Q,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,N,L,E,A,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,E,A,W,B,C]
   ·obtain Q|Q:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,V,A,F,B,G,C]
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,A,F,B,G,C]
     ·linarith only[Q,A,G,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,N,L,E,A,B,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,E,A,W,B,G,C]
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·linarith only[H,P,Q,K,O,L,E,G,U,f,d,C]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,L,E,A,U,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,L,E,A,W,G,U,C]
   ·linarith only[G,U,T]
   ·linarith only[G,U,T]
private theorem uDM9 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0<=uyN.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDNA (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0<=uyN.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain O|O:=O
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·linarith only[L,C,F,G,Q,B,M,H,N,K,P,E]
   ·linarith only[B,A,K]
   ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·linarith only[U,V,f,P]
   ·obtain B|B|B:=B
    ·linarith only[L,U,C,F,V,G,Q,B,M,H,N,K,E]
    ·linarith only[L,U,C,F,V,G,Q,B,H,A,P,E]
    ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,S]
 ·obtain A|A|A|A:=A
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,S]
private theorem uDNB (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (p:h=16) : 0<=uyN.value i v k r e g c x D:=by
 obtain ⟨F,n,o,S,q,s,t,G,M,O,B,H,j⟩:=l
 obtain ⟨Q,P,u,T,y,A,z,Ua,Ub,Uc,K,L,U,b,N⟩:=m
 have C:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyN,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0≤-1-(2*k+13*r-15*e-9*g+17*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[E,F,B,H,T,A,L,U,b,C,S,G,M]
 ·linarith only[E,F,B,Q,A,L,U,b,C,S,G,M,O]
 ·obtain N|N:=N
  ·obtain d|d:=lt_or_ge k 43
   ·obtain K|K|K|K:=K
    ·linarith only[E,d,F,B,H,P,T,A,K,L,C,G,M]
    ·linarith only[E,F,B,Q,P,A,K,L,U,C,G,M,O]
    ·linarith only[E,F,B,H,Q,P,K,L,N,C,G,M,O]
    ·obtain V|V:=lt_or_ge r 45
     ·linarith only[E,V,n,B,H,Q,A,L,C,S,G,M,O]
     ·obtain W|W:=lt_or_ge c 1
      ·obtain f|f:=lt_or_ge ((r-e)/2) 23
       ·linarith only[E,V,W,f,F,B,H,j,T,K,N,C,G]
       ·linarith only[E,W,f,F,B,H,j,P,T,K,C,S,G]
      ·linarith only[E,V,W,F,B,H,P,A,L,N,C,G,M]
   ·linarith only[E,d,F,B,H,Q,P,A,L,N,C,M,O]
  ·linarith only[E,F,B,H,Q,P,A,o,L,N,C,G,O]
 ·linarith only[E,F,B,H,T,A,L,U,b,C,S,M,O]
theorem uB9V (height:h=16) : uyN.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM8 base cur height
 ·exact uDM9 base cur height
 ·exact uDNA base cur height
 ·exact uDNB base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost5x70
section ProofsTEdgeCost6x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNC (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0<=uyO.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16 /\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+1*x):=by clear * - hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·linarith only[P,L,M,f]
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·linarith only[H,O,N,E,b,W,G,T,M,m,d,C]
   ·linarith only[H,K,O,N,E,b,W,G,T,M,d,C]
  ·obtain B|B|B|B:=B
   ·linarith only[H,P,K,O,L,E,V,W,B,G,T,M,C]
   ·linarith only[B,G,T]
   ·obtain Q|Q:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,V,A,F,B,C]
      ·linarith only[H,K,O,N,E,V,A,F,B,M,C]
      ·linarith only[H,P,K,O,N,L,E,A,F,B,C]
     ·linarith only[Q,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,N,L,E,A,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,E,A,W,B,C]
   ·obtain Q|Q:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,V,A,F,B,G,C]
      ·linarith only[H,K,N,E,V,A,F,B,G,M,C]
      ·linarith only[H,P,K,N,L,E,A,F,B,G,C]
     ·linarith only[Q,A,G,T]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,N,L,E,A,B,T,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,E,A,W,B,G,C]
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·linarith only[H,P,Q,K,O,L,E,G,U,f,d,C]
    ·obtain A|A:=A
     ·linarith only[H,P,Q,K,O,L,E,A,U,M,C]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,L,E,A,W,G,U,C]
   ·linarith only[G,U,T]
   ·linarith only[G,U,T]
private theorem uDND (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0<=uyO.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 linarith only[P,C,H,K,L,M,E,N,O,F,G]
private theorem uDNE (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16) : 0<=uyO.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain O|O:=O
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·linarith only[L,C,F,G,Q,B,M,H,N,K,P,E]
   ·linarith only[B,A,K]
   ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·linarith only[U,V,f,P]
   ·obtain B|B|B:=B
    ·linarith only[L,U,C,F,V,G,Q,B,M,H,N,K,E]
    ·linarith only[L,U,C,F,V,G,Q,B,H,A,P,E]
    ·linarith only[L,C,F,G,B,M,H,N,A,K,P,E]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,O,A,K,E,S]
 ·obtain A|A|A|A:=A
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,G,Q,M,H,N,O,A,K,E]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,W,S]
  ·linarith only[L,C,F,T,G,M,H,N,A,K,E,S]
private theorem uDNF (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16) : 0<=uyO.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x by
  simp only[EdgeRate70.value,uyO,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[C,E,B,K,S,A,L,V,b,H,T,F,M]
 ·linarith only[C,E,B,U,A,L,V,b,H,T,F,M,O]
 ·obtain N|N:=N
  ·obtain W|W:=lt_or_ge r 45
   ·linarith only[C,W,m,B,K,U,A,L,H,T,F,M,O]
   ·obtain G|G|G|G:=G
    ·linarith only[C,E,B,K,P,S,A,G,L,N,H,F,M]
    ·linarith only[C,W,E,B,U,P,A,G,L,V,F,M,O]
    ·linarith only[C,E,B,K,U,P,G,L,N,H,F,M,O]
    ·obtain Q|Q:=Q
     ·linarith only[C,E,B,K,P,Q,S,A,L,N,H,F,M]
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·linarith only[C,W,d,E,B,K,f,Q,S,G,N,H,F]
      ·linarith only[C,d,E,B,K,f,P,Q,S,G,H,T,F]
  ·linarith only[C,E,B,K,U,P,A,n,L,N,H,F,O]
 ·linarith only[C,E,B,K,S,A,L,V,b,H,T,M,O]
theorem uB9W (height:h=16) : uyO.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNC base cur height
 ·exact uDND base cur height
 ·exact uDNE base cur height
 ·exact uDNF base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvH : EdgeRate70 :=⟨2022,13554,-15576,-9097,20000,-18899,6065,0,4549,1011⟩
private theorem uDPN (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16) : 0<=uvH.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,V,b,A,s,t,G,C,H,U⟩:=l
 have B:0<=h-16 /\ 0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,N,f]
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·linarith only[K,P,O,F,b,W,H,B,N,m,d,E]
   ·linarith only[K,L,P,O,F,b,W,H,B,N,d,E]
  ·obtain C|C|C|C:=C
   ·linarith only[K,Q,L,P,M,F,V,W,C,H,B,N,E]
   ·linarith only[C,H,B]
   ·obtain S|S:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,P,O,F,V,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,V,A,G,C,B,E]
      ·linarith only[K,L,P,O,F,V,A,G,C,B,N,E]
      ·linarith only[K,Q,L,P,O,M,F,A,G,C,B,E]
     ·linarith only[S,A,C,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,O,M,F,A,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,O,M,F,A,W,C,B,E]
   ·obtain S|S:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[K,L,O,F,V,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,V,A,G,C,H,B,E]
      ·linarith only[K,L,O,F,V,A,G,C,H,B,N,E]
      ·linarith only[K,Q,L,O,M,F,A,G,C,H,B,E]
     ·linarith only[S,A,H,B]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,O,M,F,A,C,B,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,O,M,F,A,W,C,H,B,E]
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·linarith only[K,Q,S,L,P,M,F,H,U,f,d,E]
    ·obtain A|A:=A
     ·linarith only[K,Q,S,L,P,M,F,A,U,N,E]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,M,A,N]
      ·linarith only[K,T,L,P,M,F,A,W,H,U,E]
   ·linarith only[H,U,B]
   ·linarith only[H,U,B]
private theorem uDPO (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16) : 0<=uvH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPP (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (q:h=16) : 0<=uvH.value i v k r e g c x D:=by
 obtain ⟨L,b,P,s,K,d,t,Q,p,f,F,u,S⟩:=n
 obtain ⟨m,y,E,M,A,z,Ua,Ub,Uc,Ud,Ue,H,T,C,N,Uf,Ug,O⟩:=o
 have B:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,S,K,d]
 ·obtain j|j:=lt_or_ge w 18
  ·obtain O|O|O|O:=O
   ·obtain C|C:=C
    ·obtain A|A|A:=A
     ·obtain V|V:=lt_or_ge w 1
      ·obtain N|N:=N
       ·linarith only[G,W,V,L,F,S,M,A,H,C,N,B]
       ·obtain l|l:=lt_or_ge ((r-e)/2) 1
        ·linarith only[l,S,N,K]
        ·linarith only[G,V,l,L,F,S,M,A,P,H,C,B]
      ·linarith only[G,W,V,b,F,S,M,A,H,C,B,K,Q]
     ·linarith only[A,O,B]
     ·linarith only[G,L,F,A,P,H,T,O,B,K,d,Q]
    ·linarith only[G,L,F,M,P,H,T,C,O,B,K,Q]
   ·obtain U|U:=lt_or_ge w 1
    ·obtain N|N:=N
     ·obtain E|E:=E
      ·obtain C|C:=C
       ·obtain A|A|A:=A
        ·linarith only[G,W,U,L,F,S,M,A,H,C,N,B]
        ·linarith only[E,A,B]
        ·linarith only[G,L,F,E,A,H,T,N,B,K,d,Q]
       ·linarith only[G,U,L,F,E,M,H,T,C,N,B,K]
      ·linarith only[G,W,U,L,F,S,E,M,H,N,O,B]
     ·obtain V|V:=lt_or_ge ((r-e)/2) 1
      ·linarith only[V,S,N,K]
      ·obtain E|E:=E
       ·obtain C|C:=C
        ·obtain A|A|A:=A
         ·linarith only[G,U,V,L,F,S,M,A,P,H,C,B]
         ·linarith only[E,A,B]
         ·linarith only[G,L,F,E,A,P,H,T,N,B,K,Q]
        ·linarith only[G,U,L,F,E,M,P,H,T,C,B,K]
       ·linarith only[G,U,V,L,F,S,E,M,P,H,O,B]
    ·obtain E|E:=E
     ·obtain C|C:=C
      ·obtain A|A|A:=A
       ·linarith only[G,W,U,b,F,S,M,A,H,C,B,K,Q]
       ·linarith only[E,A,B]
       ·linarith only[G,U,F,E,A,P,H,T,B,K,d,Q]
      ·linarith only[G,L,F,E,M,P,H,T,C,B,K,Q]
     ·linarith only[G,W,U,b,F,S,E,M,H,O,B,K,Q]
   ·linarith only[G,j,L,F,m,P,T,O,B,K,Q,p,f]
   ·linarith only[G,L,F,m,P,H,T,O,B,K,Q,f]
  ·linarith only[G,j,b,F,M,P,H,T,B,K,Q,f]
private theorem uDPQ (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) : 0<=uvH.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,O,K,L,C,M,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,E,Q,S,N⟩:=W
 have F:0<=h-16 /\ 0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x by
  simp only[EdgeRate70.value,uvH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(2022*k+13554*r-15576*e-9097*g+20000*i-18899*v+6065*D+4549*c+1011*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,H,C,M,U,A,E,Q,S,F,B,O,K]
 ·linarith only[G,H,C,P,A,E,Q,S,F,B,O,K,L]
 ·obtain N|N:=N
  ·obtain T|T:=lt_or_ge k 42
   ·linarith only[G,T,b,C,M,P,A,E,F,B,O,K,L]
   ·linarith only[G,T,H,C,M,P,A,E,N,F,B,K,L]
  ·linarith only[G,H,C,M,P,A,d,E,N,F,B,O,L]
 ·linarith only[G,H,C,M,U,A,E,Q,S,F,B,K,L]
theorem uApb (height:h=16) : uvH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPN base cur height
 ·exact uDPO base cur height
 ·exact uDPP base cur height
 ·exact uDPQ base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost6x70
end
section
section ProofsEdge73row10_51
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux8 : EdgeRate70 :=⟨1,6,-7,-4,2,-14,3,13,2,1⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8A (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,q,Q,s,L,j,n,b,t,G,M,O,H⟩:=l
 obtain ⟨C,V,W,A,u,y,E,B,F,P⟩:=m
 have S:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - C f;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*0+2*c+1*x):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,H,L,j]
 ·obtain F|F|F:=F
  ·obtain W|W:=W
   ·linarith only[K,M,O,C,W,Q,F,S,L,n,b,G]
   ·linarith only[K,N,M,O,C,W,Q,F,S,L,b,G]
  ·obtain B|B|B|B:=B
   ·linarith only[K,T,N,M,H,C,V,Q,B,F,S,L,G]
   ·linarith only[B,F,S]
   ·obtain E|E|E|E:=E
    ·obtain A|A:=A
     ·linarith only[K,N,M,O,C,V,A,E,B,L,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,H,E,L]
      ·linarith only[K,U,N,M,O,H,C,A,Q,B,G]
    ·obtain A|A:=A
     ·linarith only[K,T,N,M,O,H,C,V,A,E,B,G]
     ·linarith only[A,E]
    ·obtain A|A:=A
     ·linarith only[K,T,M,O,H,C,V,A,E,B,L,G]
     ·linarith only[A,E]
    ·obtain A|A:=A
     ·linarith only[K,T,N,M,O,H,C,A,E,B,G]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,H,A,L]
      ·linarith only[K,U,N,M,O,H,C,E,Q,B,G]
   ·linarith only[K,N,O,C,V,Q,B,F,S,L,j,G]
  ·obtain P|P|P:=P
   ·obtain A|A:=A
    ·linarith only[K,T,N,M,H,C,A,F,P,L,b,G]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,H,A,L]
     ·linarith only[K,d,N,M,H,C,A,Q,F,P,G]
   ·linarith only[F,P,S]
   ·linarith only[F,P,S]
private theorem uB8B (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (S:0<=fund) (T:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,U,G,V,W,b,H,d,f,K,L,M,j⟩:=C
 obtain ⟨B,N,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 linarith only[Q,F,L,M,B,N,G,O,P,H,K]
private theorem uB8C (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase270 i v k r e w g a c x D h)
 (S:h=64) (d:0<=fund) (f:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨W,j,L,l,M,O,m,E,b,T,F,n,o⟩:=U
 obtain ⟨P,G,p,Q,A,q,s,t,u,y,z,H,N,Ua,Ub,Uc,Ud,B⟩:=V
 have C:0<=h-64 /\ 0<=64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain B|B|B|B:=B
 ·obtain A|A|A:=A
  ·linarith only[K,F,G,Q,A,L,H,N,C,M,O,E]
  ·linarith only[A,B,C]
  ·linarith only[K,F,G,A,L,H,N,B,C,M,O,E]
 ·obtain A|A|A:=A
  ·linarith only[K,F,G,Q,A,L,H,N,C,M,O,E]
  ·linarith only[K,W,F,G,Q,A,H,B,C,M,O,E]
  ·linarith only[K,F,G,A,L,H,N,B,C,M,O,E]
 ·linarith only[K,F,P,G,L,H,N,B,C,E,b,T]
 ·linarith only[K,F,P,G,L,H,N,B,C,M,E,T]
private theorem uB8D (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (S:h=64) (W:0<=fund) (b:8*k-4*w-34-31*i<=fund) : 0<=ux8.value i v k r e g c x D+0*fund:=by
 obtain ⟨d,f,B,C,j,l,m,M,E,N,F,O,n⟩:=U
 obtain ⟨P,G,o,T,p,A,q,s,t,u,y,H,Q,z,Ua⟩:=V
 have K:0<=h-64 /\ 0<=64-h:=by clear * - S;omega
 have hg:0<g:=by clear * - P S;omega
 suffices answer:0<=1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x by
  simp only[EdgeRate70.value,ux8,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(1*k+6*r-7*e-4*g+2*i-14*v+3*D+13*e+2*c+1*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[L,F,O,G,T,A,B,H,Q,K,C,M,E]
 ·linarith only[L,F,P,G,A,B,H,Q,K,C,M,E,N]
 ·linarith only[L,F,O,P,G,A,B,H,K,C,M,E,N]
 ·linarith only[L,F,O,G,T,A,B,H,Q,K,C,E,N]
theorem uB79 (height:h=64) : ux8.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8A base cur height pos floor
 ·exact uB8B base cur height pos floor
 ·exact uB8C base cur height pos floor
 ·exact uB8D base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row10_51
section ProofsEdge73row8_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyB : EdgeRate70 :=⟨0,55,-55,-33,55,-55,22,55,17,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8b (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,n,S,o,M,l,m,b,p,G,N,P,T⟩:=f
 obtain ⟨F,U,V,A,q,s,t,C,B,H⟩:=j
 have E:0<=h-32 /\ 0<=32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - F d;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*0+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,T,M,l]
 ·obtain V|V:=V
  ·obtain B|B|B:=B
   ·linarith only[K,W,N,P,F,V,S,B,E,M,m,b,G]
   ·obtain C|C|C|C:=C
    ·linarith only[K,O,Q,L,N,T,F,U,S,C,B,E,M,G]
    ·linarith only[C,B,E]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,P,T,F,U,A,C,E,M,G]
     ·linarith only[K,O,L,N,P,F,A,S,C,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,T,F,U,A,C,B,E,M,G]
     ·linarith only[K,O,L,P,F,A,S,C,B,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,Q,W,L,N,T,F,A,H,G]
     ·linarith only[K,W,L,N,F,V,A,B,H,M,b,G]
    ·linarith only[B,H,E]
    ·linarith only[B,H,E]
  ·obtain B|B|B:=B
   ·linarith only[K,O,L,N,P,F,V,S,B,E,M,b,G]
   ·obtain C|C|C|C:=C
    ·linarith only[K,O,Q,L,N,T,F,U,S,C,B,E,M,G]
    ·linarith only[C,B,E]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,P,T,F,U,A,C,E,M,G]
     ·linarith only[K,O,L,N,P,F,A,S,C,E,M,G]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,T,F,U,A,C,B,E,M,G]
     ·linarith only[K,O,L,P,F,A,S,C,B,E,M,G]
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·linarith only[K,Q,W,L,N,T,F,A,H,G]
     ·linarith only[K,W,L,N,F,A,S,H,M,G]
    ·linarith only[B,H,E]
    ·linarith only[B,H,E]
private theorem uB8c (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,T,H,U,V,W,b,K,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 linarith only[Q,F,G,M,N,B,H,O,P,K,L]
private theorem uB8d (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (V:h=32) (M:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨f,m,H,n,Q,S,o,K,j,W,C,p,P⟩:=b
 obtain ⟨T,N,q,U,A,s,t,u,y,z,Ua,l,L,Ub,Uc,Ud,Ue,B⟩:=d
 have E:0<=h-32 /\ 0<=32-h:=by clear * - V;omega
 have hg:0<g:=by clear * - T V;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain O|O:=lt_or_ge ((r-e)/2) 0
 ·linarith only[O,P,Q,S]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[F,G,O,M,C,P,N,U,A,H,L,E,K]
   ·linarith only[A,B,E]
   ·linarith only[F,G,C,N,A,H,L,B,E,Q,S,K]
  ·obtain A|A|A:=A
   ·linarith only[F,G,O,M,C,P,N,U,A,H,L,E,K]
   ·linarith only[F,O,M,f,C,P,N,U,A,B]
   ·linarith only[F,G,C,N,A,H,L,B,E,Q,S,K]
  ·linarith only[F,G,M,C,T,H,l,L,B,E,K,j,W]
  ·linarith only[F,G,M,C,T,H,L,B,E,K,W]
private theorem uB8e (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (G:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyB.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,j,W,P,l,m,n,H,K,L,B,M,o⟩:=d
 obtain ⟨N,p,q,b,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=f
 have T:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - N U;omega
 suffices answer:0<=55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund by
  simp only[EdgeRate70.value,uyB,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(55*r-55*e-33*g+55*i-55*v+22*D+55*e+17*c+4*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,O,G,B,M,b,A,C,Q,S,T,P,H,K]
 ·linarith only[F,O,G,B,N,A,C,Q,S,T,P,H,K,L]
 ·obtain E|E:=E
  ·linarith only[F,G,V,B,M,N,A,C,E,H,K,L]
  ·linarith only[F,G,V,B,M,N,A,W,C,E,H,L]
 ·linarith only[F,O,B,M,b,A,W,C,Q,S,T,P,K,L]
theorem uB8a (height:h=32) : uyB.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8b base cur height pos floor
 ·exact uB8c base cur height pos floor
 ·exact uB8d base cur height pos floor
 ·exact uB8e base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row8_94
end
section
section ProofsEdgeRefund8x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyY : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB99 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=32) (T:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,b,n,j,q,G,N,U,P⟩:=l
 obtain ⟨F,V,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-32 /\ 0<=32-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·linarith only[W,P,K,b]
 ·obtain d|d:=d
  ·obtain A|A|A:=A
   ·linarith only[H,T,N,U,F,d,M,A,E,K,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,L,N,F,V,M,B,A,E,K,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,L,N,U,F,V,M,B,E,K,b,G]
    ·linarith only[H,Q,W,L,U,P,F,V,M,B,A,E,K,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,W,T,L,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,K]
      ·linarith only[H,S,T,L,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,Q,T,N,U,F,d,M,A,E,K,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,L,N,F,V,M,B,A,E,K,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,L,N,U,F,V,M,B,E,K,b,G]
    ·linarith only[H,Q,W,L,U,P,F,V,M,B,A,E,K,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,W,T,L,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,K]
      ·linarith only[H,S,T,L,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uCAA (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uCAB (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=32) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,b,E,M]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·linarith only[A,B,K]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·obtain P|P:=P
    ·linarith only[G,T,C,V,F,b,Q,A,P,B,M]
    ·linarith only[G,C,V,F,Q,A,H,P,B,E]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·linarith only[G,L,C,F,S,H,l,O,B,K,E,N,j,W]
  ·linarith only[G,L,C,F,S,H,O,B,K,E,N,W]
private theorem uCAC (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=32) (B:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyY.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0<=h-32 /\ 0<=32-h:=by clear * - W;omega
 have hg:0<g:=by clear * - O W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyY,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[F,P,B,C,L,S,A,E,T,U,N,G,H,K]
 ·linarith only[F,P,B,C,O,A,E,T,U,N,G,H,K,Q]
 ·obtain V|V:=lt_or_ge r 90
  ·linarith only[F,V,B,l,C,L,O,A,E,N,G,H,K,Q]
  ·obtain M|M:=M
   ·linarith only[F,V,B,b,C,L,S,A,E,M,N,G,H,K]
   ·linarith only[F,B,b,C,L,O,A,d,E,M,G,H,Q]
 ·linarith only[F,P,B,C,L,S,A,d,E,T,U,N,m,K]
theorem uB98 (height:h=32) : uyY.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB99 base cur height pos floor
 ·exact uCAA base cur height pos floor
 ·exact uCAB base cur height pos floor
 ·exact uCAC base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund8x72
section ProofsEdgeRefund10x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyR : EdgeRate70 :=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9a (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·linarith only[d,S,K,Q]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[H,U,N,V,F,b,M,A,E,K,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,P,U,N,V,F,b,M,A,E,K,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,P,L,N,F,W,M,B,A,E,K,Q,G]
    ·linarith only[B,A,E]
    ·linarith only[H,P,L,N,V,F,W,M,B,E,K,Q,G]
    ·linarith only[H,P,L,V,F,W,M,B,A,E,K,Q,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,d,U,L,N,S,F,O,C,G]
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·linarith only[T,S,O,K]
      ·linarith only[H,T,U,L,N,S,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB9b (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 linarith only[S,G,F,N,O,B,H,P,Q,K,L,M]
private theorem uB9c (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=64) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-64 /\ 0<=64-h:=by clear * - U;omega
 have hg:0<g:=by clear * - S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·linarith only[T,b,E,M]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·linarith only[A,B,K]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·obtain A|A|A:=A
   ·linarith only[G,L,C,F,Q,A,H,O,K,E,M,N]
   ·obtain P|P:=P
    ·linarith only[G,T,C,V,F,b,Q,A,P,B,M]
    ·linarith only[G,C,V,F,Q,A,H,P,B,E]
   ·linarith only[G,L,C,F,A,H,O,B,K,E,M,N]
  ·linarith only[G,L,C,F,S,H,l,O,B,K,E,N,j,W]
  ·linarith only[G,L,C,F,S,H,O,B,K,E,N,W]
private theorem uB9d (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64) (E:0<=fund) (O:8*k-4*w-34-31*i<=fund) : 0<=uyR.value i v k r e g c x D+1*fund:=by
 obtain ⟨l,m,P,n,L,p,q,F,B,b,G,M,d⟩:=f
 obtain ⟨N,o,s,Q,t,A,u,y,z,Ua,Ub,C,S,T,Uc⟩:=j
 have H:0<=h-64 /\ 0<=64-h:=by clear * - W;omega
 have hg:0<g:=by clear * - N W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyR,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,O,E,G,M,Q,A,C,S,T,H,L,F,B]
 ·linarith only[K,O,E,G,N,A,C,S,T,H,L,F,B,b]
 ·obtain U|U:=lt_or_ge ((r-e)/2) 90
  ·obtain V|V:=lt_or_ge i 1
   ·linarith only[U,V,m,d,N,A,C,H,L,F,B]
   ·linarith only[K,V,E,G,M,N,A,P,C,L,F,B,b]
  ·linarith only[K,U,E,l,G,M,d,o,Q,A,P,C,H,F,B]
 ·linarith only[K,O,E,G,M,Q,A,P,C,S,T,H,n,B]
theorem uB9Z (height:h=64) : uyR.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9a base cur height pos floor
 ·exact uB9b base cur height pos floor
 ·exact uB9c base cur height pos floor
 ·exact uB9d base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund10x72
section ProofsEdgeRefund9x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyZ : EdgeRate70 :=⟨0,125,-125,-74,114,-152,50,0,37,8⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uCAE (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=32) (W:0<=fund) (S:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨O,o,N,p,L,m,n,f,q,H,P,T,M⟩:=j
 obtain ⟨G,V,b,B,s,t,u,C,A,E⟩:=l
 have F:0<=h-32 /\ 0<=32-h:=by clear * - d;omega
 have hg:¬0<g:=by clear * - G d;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,M,L,m]
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·linarith only[K,W,P,T,G,b,N,A,F,L,n,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,S,Q,O,P,M,G,V,N,C,A,F,L,H]
    ·linarith only[C,A,F]
    ·linarith only[K,S,Q,O,P,T,M,G,V,N,C,F,L,H]
    ·obtain B|B:=B
     ·linarith only[K,S,Q,T,M,G,V,B,N,C,A,F,L,H]
     ·linarith only[K,S,O,T,G,B,N,C,A,F,L,H]
   ·obtain E|E|E:=E
    ·obtain B|B:=B
     ·linarith only[K,Q,W,O,P,M,G,B,E,H]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,B,L]
      ·linarith only[K,U,W,O,P,M,G,N,E,H]
    ·linarith only[A,E,F]
    ·linarith only[A,E,F]
  ·obtain A|A|A:=A
   ·linarith only[K,S,O,P,T,G,b,N,A,F,L,f,H]
   ·obtain C|C|C|C:=C
    ·linarith only[K,S,Q,O,P,M,G,V,N,C,A,F,L,H]
    ·linarith only[C,A,F]
    ·linarith only[K,S,Q,O,P,T,M,G,V,N,C,F,L,H]
    ·obtain B|B:=B
     ·linarith only[K,S,Q,T,M,G,V,B,N,C,A,F,L,H]
     ·linarith only[K,S,O,T,G,B,N,C,A,F,L,H]
   ·obtain E|E|E:=E
    ·obtain B|B:=B
     ·linarith only[K,Q,W,O,P,M,G,B,E,H]
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·linarith only[U,M,B,L]
      ·linarith only[K,U,W,O,P,M,G,N,E,H]
    ·linarith only[A,E,F]
    ·linarith only[A,E,F]
private theorem uCAF (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32 /\ 0<=32-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uCAG (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=32) (K:0<=fund) (M:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨N,n,T,o,E,V,p,O,l,d,F,q,U⟩:=f
 obtain ⟨W,P,s,Q,A,t,u,y,z,Ua,Ub,m,L,Uc,H,Ud,Ue,B⟩:=j
 have C:0<=h-32 /\ 0<=32-h:=by clear * - b;omega
 have hg:0<g:=by clear * - W b;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,U,E,V]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[G,S,K,N,F,U,P,Q,A,L,C,E]
   ·linarith only[A,B,C]
   ·linarith only[G,M,F,P,A,T,L,B,C,E,V,O]
  ·obtain H|H:=H
   ·obtain A|A|A:=A
    ·linarith only[G,S,K,N,F,U,Q,A,L,H,C,E]
    ·linarith only[G,S,K,N,F,U,Q,A,H,B,C]
    ·linarith only[G,M,K,F,A,L,H,B,C,E,V,O]
   ·obtain A|A|A:=A
    ·linarith only[G,K,N,F,P,Q,A,L,H,C,E]
    ·linarith only[G,K,N,F,P,Q,A,H,B,C,E]
    ·linarith only[G,M,F,P,A,T,L,H,B,C,E,O]
  ·linarith only[G,M,K,F,W,T,m,L,B,C,E,O,l,d]
  ·linarith only[G,M,K,F,W,T,L,B,C,E,O,d]
private theorem uCAH (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=32) (K:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyZ.value i v k r e g c x D+3*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0<=h-32 /\ 0<=32-h:=by clear * - U;omega
 have hg:0<g:=by clear * - P U;omega
 suffices answer:0<=125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund by
  simp only[EdgeRate70.value,uyZ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(125*r-125*e-74*g+114*i-152*v+50*D+37*c+8*x+3*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,Q,K,C,O,W,A,E,S,T,G,B,L,M]
 ·linarith only[H,Q,K,C,P,A,E,S,T,G,B,L,M,N]
 ·obtain F|F:=F
  ·linarith only[H,K,V,C,O,P,A,E,F,G,B,L,M,N]
  ·linarith only[H,K,V,C,O,P,j,A,E,F,G,B,L,N]
 ·linarith only[H,Q,C,O,W,A,f,E,S,T,G,B,M,N]
theorem uCAD (height:h=32) : uyZ.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uCAE base cur height pos floor
 ·exact uCAF base cur height pos floor
 ·exact uCAG base cur height pos floor
 ·exact uCAH base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund9x72
section ProofsMoreEdge72row9_72316
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvJ : EdgeRate70 :=⟨10,66,-75,-44,96,-150,30,0,22,5⟩
private theorem uDPZ (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,l,m,b,q,E,O,N,L⟩:=f
 obtain ⟨F,U,d,A,s,t,G,B,C,V⟩:=j
 have T:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·linarith only[Q,L,M,l]
 ·obtain C|C|C:=C
  ·obtain d|d:=d
   ·linarith only[H,O,N,F,d,W,C,T,M,m,b,E]
   ·linarith only[H,K,O,N,F,d,W,C,T,M,b,E]
  ·obtain B|B|B|B:=B
   ·linarith only[H,Q,K,O,L,F,U,W,B,C,T,M,E]
   ·linarith only[B,C,T]
   ·obtain P|P:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,O,N,F,U,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,U,A,G,B,E]
      ·linarith only[H,K,O,N,F,U,A,G,B,M,E]
      ·linarith only[H,Q,K,O,N,L,F,U,A,G,B,E]
     ·linarith only[P,A,B,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,N,L,F,A,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,O,N,L,F,A,W,B,E]
   ·obtain P|P:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·linarith only[H,K,N,F,U,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,U,A,G,B,C,E]
      ·linarith only[H,K,N,F,U,A,G,B,C,M,E]
      ·linarith only[H,Q,K,N,L,F,U,A,G,B,C,E]
     ·linarith only[P,A,C,T]
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,N,L,F,A,B,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,S,K,N,L,F,A,W,B,C,E]
  ·obtain V|V|V:=V
   ·obtain P|P:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[H,Q,P,K,O,L,F,A,C,V,b,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,L,A,M]
      ·linarith only[H,P,S,K,O,L,F,W,C,V,b,E]
    ·linarith only[H,Q,P,O,L,F,W,C,V,M,b,E]
   ·linarith only[C,V,T]
   ·linarith only[C,V,T]
private theorem uDPa (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPb (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨F,m,P,n,C,b,o,G,d,T,H,p,U⟩:=f
 obtain ⟨V,W,q,Q,B,s,t,u,y,z,Ua,K,O,M,N,Ub,Uc,A⟩:=j
 have E:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,U,C,b]
 ·obtain M|M:=M
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·linarith only[L,S,F,H,U,W,Q,B,K,M,E,C,G]
    ·linarith only[B,A,E]
    ·linarith only[L,F,H,W,B,K,O,A,E,C,b,G]
   ·obtain N|N:=N
    ·obtain B|B|B:=B
     ·linarith only[L,S,F,H,U,Q,B,K,O,N,E,C,G]
     ·linarith only[L,S,F,H,U,Q,B,K,N,A,E,C,G]
     ·linarith only[L,F,H,B,K,O,N,A,E,C,b,G]
    ·obtain B|B|B:=B
     ·linarith only[L,F,H,Q,B,P,K,M,N,E,C,G]
     ·linarith only[L,F,H,Q,B,P,K,N,A,E,C,G]
     ·linarith only[L,F,H,B,P,K,O,N,A,E,C,G]
   ·linarith only[L,F,H,V,P,K,M,A,E,C,G,d,T]
   ·linarith only[L,F,H,V,P,K,M,A,E,C,G,T]
  ·obtain A|A|A|A:=A
   ·linarith only[L,F,H,W,Q,K,O,M,A,E,C,G]
   ·linarith only[L,F,H,W,Q,K,O,M,A,E,C,G]
   ·linarith only[L,F,H,V,P,K,O,A,E,C,G,d,T]
   ·linarith only[L,F,H,V,P,K,O,A,E,C,G,T]
private theorem uDPc (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) : 0<=uvJ.value i v k r e g c x D:=by
 obtain ⟨B,d,P,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨Q,W,n,T,o,A,p,q,s,t,u,F,S,y,G⟩:=V
 have H:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x by
  simp only[EdgeRate70.value,uvJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(10*k+66*r-75*e-44*g+96*i-150*v+30*D+22*c+5*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[K,B,E,O,T,A,P,F,S,H,C,L,M]
 ·linarith only[K,B,E,Q,W,A,F,S,H,C,L,M,N]
 ·obtain G|G:=G
  ·linarith only[K,B,E,O,Q,A,F,G,H,C,L,M,N]
  ·linarith only[K,B,E,O,Q,A,P,F,G,H,C,L,N]
 ·linarith only[K,B,E,O,T,A,P,F,S,H,C,M,N]
theorem uApd (height:h=32) : uvJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPZ base cur height
 ·exact uDPa base cur height
 ·exact uDPb base cur height
 ·exact uDPc base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72316
section ProofsEdgeRefund11x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyS : EdgeRate70 :=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9f (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=64) (W:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-64 /\ 0<=64-h:=by clear * - f;omega
 have hg:¬0<g:=by clear * - F f;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·linarith only[V,P,L,b]
 ·obtain d|d:=d
  ·obtain A|A|A:=A
   ·linarith only[H,W,N,T,F,d,M,A,E,L,n,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,K,N,F,U,M,B,A,E,L,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,K,N,T,F,U,M,B,E,L,b,G]
    ·linarith only[H,Q,V,K,T,P,F,U,M,B,A,E,L,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,V,W,K,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,L]
      ·linarith only[H,S,W,K,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
  ·obtain A|A|A:=A
   ·linarith only[H,Q,K,N,T,F,d,M,A,E,L,j,G]
   ·obtain B|B|B|B:=B
    ·linarith only[H,Q,K,N,F,U,M,B,A,E,L,b,G]
    ·linarith only[B,A,E]
    ·linarith only[H,Q,K,N,T,F,U,M,B,E,L,b,G]
    ·linarith only[H,Q,V,K,T,P,F,U,M,B,A,E,L,G]
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·linarith only[H,V,W,K,N,P,F,O,C,G]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,P,O,L]
      ·linarith only[H,S,W,K,N,P,F,M,C,G]
    ·linarith only[A,C,E]
    ·linarith only[A,C,E]
private theorem uB9g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64 /\ 0<=64-h:=by clear * - A;omega
 have hg:0<g:=by clear * - B A;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 linarith only[S,F,M,N,B,O,G,P,Q,H,K,L]
private theorem uB9h (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=64) (F:0<=fund) (K:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨d,m,L,n,C,O,o,M,f,U,G,p,V⟩:=W
 obtain ⟨P,j,q,Q,A,s,t,u,y,z,Ua,l,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0<=h-64 /\ 0<=64-h:=by clear * - T;omega
 have hg:0<g:=by clear * - P T;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·linarith only[S,V,C,O]
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·linarith only[H,K,F,G,Q,A,L,N,E,C,O,M]
   ·linarith only[A,B,E]
   ·linarith only[H,K,F,G,A,L,N,B,E,C,O,M]
  ·obtain A|A|A:=A
   ·linarith only[H,K,F,G,Q,A,L,N,E,C,O,M]
   ·linarith only[H,S,F,d,G,V,j,Q,A,B,E,C]
   ·linarith only[H,K,F,G,A,L,N,B,E,C,O,M]
  ·linarith only[H,K,F,G,P,L,l,N,B,E,C,M,f,U]
  ·linarith only[H,K,F,G,P,L,N,B,E,C,M,U]
private theorem uB9i (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64) (H:0<=fund) (Q:8*k-4*w-34-31*i<=fund) : 0<=uyS.value i v k r e g c x D+2*fund:=by
 obtain ⟨t,o,b,y,C,z,Ua,L,K,S,E,M,p⟩:=q
 obtain ⟨N,u,U,T,Ub,A,Uc,Ud,Ue,Uf,O,F,d,j,V⟩:=s
 have B:0<=h-64 /\ 0<=64-h:=by clear * - n;omega
 have hg:0<g:=by clear * - N n;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyS,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0≤-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[G,Q,H,E,M,T,A,F,d,j,B,C,L,K]
 ·linarith only[G,Q,H,E,N,A,F,d,j,B,C,L,K,S]
 ·obtain W|W:=lt_or_ge k 167
  ·obtain f|f:=lt_or_ge c 1
   ·obtain V|V:=V
    ·obtain O|O|O|O:=O
     ·linarith only[f,T,O,B]
     ·linarith only[G,Q,H,E,N,A,O,F,d,B,C,L,K,S]
     ·linarith only[G,Q,H,E,M,N,b,O,F,B,C,L,K,S]
     ·obtain P|P:=lt_or_ge i 1
      ·linarith only[W,P,o,N,O,F,B,L,K]
      ·obtain l|l:=lt_or_ge w 334
       ·linarith only[G,P,l,H,E,M,N,F,V,B,C,K,S]
       ·linarith only[G,f,l,H,o,E,M,T,A,b,B,C,L]
    ·linarith only[G,W,H,E,M,N,A,F,V,B,C,L,S]
   ·linarith only[G,W,f,H,E,M,N,A,F,B,C,L,K]
  ·obtain m|m:=lt_or_ge r 180
   ·linarith only[W,m,N,A,F,B,K]
   ·obtain U|U:=U
    ·linarith only[G,Q,H,E,M,U,T,A,b,F,B,C,L,K]
    ·obtain P|P:=lt_or_ge ((r-e)/2) 90
     ·linarith only[m,P,p,C]
     ·linarith only[G,P,H,t,E,M,p,u,U,T,B,C]
 ·linarith only[G,Q,E,M,T,A,b,F,d,j,B,C,K,S]
theorem uB9e (height:h=64) : uyS.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9f base cur height pos floor
 ·exact uB9g base cur height pos floor
 ·exact uB9h base cur height pos floor
 ·exact uB9i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund11x72
section ProofsMoreEdge72row9_72378
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvK : EdgeRate70 :=⟨752,4991,-5743,-3384,5239,-7000,2256,0,1692,376⟩
private theorem uDPd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨L,o,V,p,M,l,m,d,q,E,P,N,F⟩:=f
 obtain ⟨G,W,b,A,s,t,H,B,C,U⟩:=j
 have T:0<=h-32 /\ 0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain O|O:=lt_or_ge ((r-e)/2) 0
 ·linarith only[O,F,M,l]
 ·obtain C|C|C:=C
  ·obtain b|b:=b
   ·linarith only[K,P,N,G,b,V,C,T,M,m,d,E]
   ·linarith only[K,L,P,N,G,b,V,C,T,M,d,E]
  ·obtain B|B|B|B:=B
   ·linarith only[K,O,L,P,F,G,W,V,B,C,T,M,E]
   ·linarith only[B,C,T]
   ·obtain Q|Q:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[K,L,P,N,G,W,A,H,B,M,E]
      ·linarith only[K,O,L,P,N,F,G,W,A,H,B,E]
      ·linarith only[K,O,P,N,F,G,W,A,H,B,M,E]
      ·linarith only[K,O,L,P,N,F,G,A,H,B,E]
     ·linarith only[Q,A,B,T]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,N,F,G,A,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,S,L,P,N,F,G,A,V,B,E]
   ·obtain Q|Q:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·linarith only[K,L,N,G,W,A,H,B,C,M,E]
      ·linarith only[K,O,L,N,F,G,W,A,H,B,C,E]
      ·linarith only[K,O,N,F,G,W,A,H,B,C,M,E]
      ·linarith only[K,O,L,N,F,G,A,H,B,C,E]
     ·linarith only[Q,A,C,T]
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,N,F,G,A,B,T,M,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,S,L,N,F,G,A,V,B,C,E]
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge w 1
    ·obtain A|A:=A
     ·linarith only[K,O,Q,L,P,F,G,A,C,U,E]
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·linarith only[S,F,A,M]
      ·linarith only[K,Q,S,L,P,F,G,V,C,U,E]
    ·linarith only[K,O,Q,P,F,G,V,C,U,M,d,E]
   ·linarith only[C,U,T]
   ·linarith only[C,U,T]
private theorem uDPe (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 linarith only[P,C,K,L,M,E,N,O,F,G,H]
private theorem uDPf (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (t:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨N,u,S,y,E,W,z,H,s,f,B,Ua,O⟩:=p
 obtain ⟨o,j,L,M,A,Ub,Uc,Ud,Ue,Uf,Ug,G,T,F,K,Uh,Ui,P⟩:=q
 have Q:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·linarith only[U,O,E,W]
 ·obtain b|b:=lt_or_ge r 53
  ·obtain P|P|P|P:=P
   ·obtain A|A|A:=A
    ·obtain F|F:=F
     ·obtain V|V:=lt_or_ge e 1
      ·linarith only[C,V,N,B,j,M,A,G,T,W,H]
      ·obtain l|l:=lt_or_ge k 1
       ·linarith only[C,U,V,l,B,O,M,A,S,G,F,H]
       ·obtain K|K:=K
        ·linarith only[C,U,l,N,B,O,M,A,F,K,E]
        ·obtain m|m:=lt_or_ge ((r-e)/2) 1
         ·linarith only[m,O,K,E]
         ·linarith only[C,m,N,B,O,M,A,S,G,F,E,H]
     ·linarith only[C,N,B,M,A,S,G,T,F,Q,E,H]
    ·linarith only[A,P,Q]
    ·linarith only[C,N,B,A,S,G,T,P,Q,E,W,H]
   ·obtain K|K:=K
    ·obtain L|L:=L
     ·obtain F|F:=F
      ·obtain A|A|A:=A
       ·obtain n|n:=lt_or_ge w 1
        ·linarith only[C,U,n,N,B,O,M,A,G,F,K]
        ·linarith only[C,U,n,B,O,M,A,G,F,K,E,H]
       ·linarith only[L,A,Q]
       ·linarith only[C,N,B,L,A,G,T,K,Q,E,W,H]
      ·linarith only[C,B,L,M,S,G,T,F,K,Q,E,H]
     ·obtain V|V:=lt_or_ge k 1
      ·linarith only[C,U,V,B,O,L,M,G,K,P,W,H]
      ·linarith only[C,U,V,N,B,O,L,M,K,P,E]
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·linarith only[d,O,K,E]
     ·obtain L|L:=L
      ·obtain F|F:=F
       ·obtain A|A|A:=A
        ·linarith only[C,d,N,B,O,M,A,S,G,F,E,H]
        ·linarith only[L,A,Q]
        ·linarith only[C,N,B,L,A,S,G,T,K,Q,E,H]
       ·linarith only[C,B,j,L,M,S,G,T,F,Q,E,H]
      ·linarith only[C,d,N,B,O,L,M,S,G,P,E,H]
   ·linarith only[C,b,B,o,S,G,T,P,Q,E,H,s,f]
   ·linarith only[C,b,B,o,S,G,T,P,Q,E,H,f]
  ·linarith only[C,b,N,B,j,M,G,T,Q,E,H,f]
private theorem uDPg (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (d:h=32) : 0<=uvK.value i v k r e g c x D:=by
 obtain ⟨K,f,b,j,B,l,m,L,M,O,C,N,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,F⟩:=W
 have G:0<=h-32 /\ 0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x by
  simp only[EdgeRate70.value,uvK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0≤-1-(752*k+4991*r-5743*e-3384*g+5239*i-7000*v+2256*D+1692*c+376*x):=by clear * - hn;omega
 obtain A|A|A|A:=A
 ·linarith only[H,K,C,N,Q,A,E,S,T,G,B,L,M]
 ·linarith only[H,K,C,P,A,E,S,T,G,B,L,M,O]
 ·obtain F|F:=F
  ·obtain U|U:=lt_or_ge r 90
   ·linarith only[H,U,C,N,P,A,E,F,G,B,L,M,O]
   ·linarith only[H,U,K,C,N,Q,A,E,F,G,B,L,M]
  ·linarith only[H,K,C,N,P,A,b,E,F,G,B,L,O]
 ·linarith only[H,K,C,N,Q,A,E,S,T,G,B,M,O]
theorem uApe (height:h=32) : uvK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPd base cur height
 ·exact uDPe base cur height
 ·exact uDPf base cur height
 ·exact uDPg base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row9_72378
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uDdE {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i<=b)
    (h5:2*w-r<=max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)
    (hq:0<=q) (he:0<=e) (he1:e<=1) :
    2*w<=r+2*i \/ w+e<=r+g+i:=by
  by_cases hs:2*w<=r+2*i
  ·exact Or.inl hs
  right
  have hm:1<=m:=by omega
  have hp:(max 0 (q-(m+1)/2-b-i)+1)/2<=q/2:=by omega
  omega
private theorem uDdF {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n) :
    let i:=kind.lowAllowance
    let g:=n.secondNumerator
    let r:=2*n.terminalDenominator+n.finalSource
    let w:=g-n.firstDirection
    2*w<=r+2*i \/ w+n.finalSource<=r+g+i:=by
  intro i g r w
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w g;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w g;omega
  have nq:0<=n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w g
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.umD] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
    rwa [eq]
  have src:=p.second_source_simple
  exact uDdE p.second_factor p.wronskian sr p.middle_lower shift fee nq (by omega) (by omega)
theorem uBOC (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
    let i:=ucY D x
    let e:=ord x (ext (A.terminalY B))
    let g:=ord x (ext (planeMap (A.secondG B)))
    let r:=2*ord x (ext (A.terminalD B))+e
    let w:=g-ord x (ext R)
    2*w<=r+2*i \/ w+e<=r+g+i:=by
  obtain ⟨kind,h⟩:=ujT D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  have hres := uDdF p
  exact hres
end
end ProximityPrize.SubmissionBinaryLower.T60
end
