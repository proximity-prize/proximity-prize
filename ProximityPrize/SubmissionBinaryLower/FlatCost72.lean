import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.FlatCuts72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i b v k r e w g a z u n D c d χ : ℤ}
private theorem ai (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0->0<n->0<g->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1->2<=r/\w<=0/\(w<0->1-w<=k)) (zl:-(k-r+w)<=D\/k-r+w<=D) :
 1946*c<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have sm0:=mid.small g0
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0:0<=i:=ii
 have a1:0<=v:=vn
 have a2:i+v<=1:=iv
 have a3:0<=e:=en
 have a4:e<=1:=eu
 have a5:0<=r:=rn
 have a6 : -i<=k:=ki
 have a7:0<=a:=an
 have a8:0<=z:=zn
 have a10:3*c<=r:=cr
 have a11:u=z+k-r+w:=ord
 have a12:4*v-3*i+3*c<=2*k-w:=by clear * - cw bn;omega
 have aI:4*c<=a:=by clear * - ca;omega
 have aw:2*c<=k+i:=by clear * - ck;omega
 have a15:c=0\/v=0:=cv
 have a16:r-e=2*((r-e)/2):=by clear * - er;omega
 have a17:e<=r:=by clear * - er en eu rn;omega
 have a18:2*(c/2)<=c:=by clear * - cn;omega
 have aU:c<=2*(c/2)+1:=by clear * - cn;omega
 have a20:5*c-2*(c/2)<=a:=by clear * - ca;omega
 have a21:3*c-2*(c/2)<=k+i:=by clear * - ck;omega
 have aH:4*v-3*i+4*c-2*(c/2)<=2*k-w:=by clear * - cw bn;omega
 have aB:3*c+e-c+2*(c/2)<=r:=by clear * - er cr en eu;omega
 have aJ:3*c+c-2*(c/2)-e<=r:=by clear * - er cr en eu;omega
 have ao : -1<=D:=by clear * - lo;omega
 have aM : -e-e-u+8*((e+u)/8)<=D:=by clear * - tw lo en eu;omega
 have aq:e+e+u-8*((e+u)/8)-2<=D:=by clear * - tw lo en eu;omega
 have aL:e+u<=8*((e+u)/8)+1:=by clear * - tw;omega
 have ap:32*((g-z)/32)=g-z:=by clear * - gd zd;omega
 have am:g=0:=g0
 have aO:w<=r+i:=wi
 have aV:v=0\/2<=r/\w<=0:=by clear * - z3 vn iv ii;omega
 have aQ : -(k-r+w)<=D\/k-r+w<=D:=by clear * - zl;omega
 have aR:0<=k+w+i:=by clear * - zero ki ii;omega
 have aS:0<=xx:=by clear * - xn;omega
 have aG:2*xx<=r+i:=xu
 have aF:y0<=1:=yu
 have aC : -xx-1<= χ :=xl
 have aT:0<= χ \/2<=r+i:=by clear * - xe xl xu;omega
 have aP:0<= χ \/1<=xx:=by clear * - xe xl;omega
 have aK:D+u=(z+a+2*g-w-r+4*xx-e-y0)/\D+u<= χ+g\/ χ+g=D+u/\D+u<=(z+a+2*g-w-r+4*xx-e-y0)\/ χ+g=(z+a+2*g-w-r+4*xx-e-y0)/\(z+a+2*g-w-r+4*xx-e-y0)<=D+u:=tie
 have aN:2*(((g-z)/32)/2)<=((g-z)/32):=by clear * - gd;omega
 have aD:((g-z)/32)<=2*(((g-z)/32)/2)+1:=by clear * - gd;omega
 have av:4458*(((g-z)/32)/2)-4458*((g-z)/32)-200*(e+u-8*((e+u)/8))<=d:=by clear * - pay gd zd g0;omega
 have aA:0<=d+200*(e+u-8*((e+u)/8)):=by clear * - pay gd zd g0 zn;omega
 have al:522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c<= -1:=by clear * - bad;omega
 have y1:((e+u)/8)<= -1\/0<=((e+u)/8):=by clear * - cn;omega
 obtain b1x0y0|b1x1y0:=y1
 ·rcases aK with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a10,a11,aI,aw,a2,ao,aL,a3,am,aF,aC,a5,aA,al,a8,b1x0y0,b2x0y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a11,aw,a2,aL,a3,am,aG,aC,a5,aA,al,a8,b1x0y0,b2x1y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a11,aw,ao,aL,am,aG,a4,aC,aA,al,a8,b1x0y0,b2x1y0,b3x1y0]
  ·exfalso;linarith only[a0,a10,a11,a12,aI,a2,ao,aL,am,aR,a4,aF,aC,aA,al,a8,b1x0y0,b2x2y1]
 ·rcases aV with b2x0y0|⟨b2x1y0,b2x1y1⟩
  ·obtain b3x0y0|b3x1y0:=aT
   ·have y4:(((g-z)/32)/2)<= -1\/0<=(((g-z)/32)/2):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5:((e+u)/8)<=3\/4<=((e+u)/8):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a11,a12,aw,aq,a3,ap,am,a5,aD,aA,al,b2x0y0,b3x0y0,b4x0y0,b5x0y0]
     ·have y6:(((g-z)/32)/2)<= -2\/ -1<=(((g-z)/32)/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a10,a12,aw,ao,aq,a3,am,aD,av,al,a6,b2x0y0,b3x0y0,b6x0y0]
      ·rcases aK with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a10,a11,a12,a17,ao,ap,am,a4,av,al,a8,b2x0y0,b3x0y0,b5x1y0,b6x1y0,b7x0y1]
       ·exfalso;linarith only[a0,a10,a11,a12,a17,ao,ap,am,a4,av,al,a8,b2x0y0,b3x0y0,b5x1y0,b6x1y0,b7x1y0]
       ·exfalso;linarith only[a0,a12,aI,a20,aB,ao,aq,ap,am,aO,aS,a4,aF,aD,av,al,b2x0y0,b3x0y0,b4x0y0,b7x2y0]
    ·have y5:d<= -1\/0<=d:=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=aQ
       ·have y8:e<=0\/1<=e:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,aJ,ap,am,aO,aN,av,al,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x0y0,b7x0y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,aH,aJ,ao,aq,ap,am,av,al,a8,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x0y0,b8x0y0,b9x1y0]
        ·have y9:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a17,a21,aH,aB,ao,aq,ap,am,av,al,a8,b2x0y0,b3x0y0,b4x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a10,a11,a17,aH,aB,ao,aq,ap,am,av,al,a8,b2x0y0,b3x0y0,b4x1y0,b8x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a10,a11,a17,a21,aH,aB,ap,am,aN,av,al,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b5x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a10,a11,a12,aB,ao,aq,a3,ap,am,av,al,a8,b1x1y0,b2x0y0,b3x0y0,b4x1y0,b6x1y0]
     ·have y6:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=aQ
       ·have y8:e<=0\/1<=e:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a10,aH,aJ,am,aO,al,b2x0y0,b3x0y0,b5x1y0,b6x0y0,b7x0y0,b8x0y0]
        ·have y9:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a17,a21,aH,aB,ao,aq,am,al,a8,b2x0y0,b3x0y0,b5x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a10,a11,a12,aU,aM,ap,am,aO,a4,aN,al,b2x0y0,b3x0y0,b4x1y0,b5x1y0,b6x0y0,b9x1y0]
       ·exfalso;linarith only[a0,aw,a21,aB,a3,am,aR,al,b2x0y0,b3x0y0,b5x1y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a12,aw,a21,aB,ao,a3,am,al,b2x0y0,b3x0y0,b5x1y0,b6x1y0]
   ·rcases aK with ⟨b4x0y0,b4x0y1⟩|⟨b4x1y0,b4x1y1⟩|⟨b4x2y0,b4x2y1⟩
    ·obtain b5x0y0|b5x1y0:=aP
     ·have y6:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,a21,aH,aJ,ao,aq,am,aA,al,a8,b2x0y0,b3x1y0,b5x0y0,b6x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a10,a12,aw,a18,ao,aq,a3,am,aA,al,b2x0y0,b5x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a10,a11,a12,aw,ao,am,a4,a5,aA,al,a8,b2x0y0,b4x0y1,b6x1y0]
     ·exfalso;linarith only[a0,a11,a12,a20,aB,ao,aq,a3,am,aG,aF,aA,al,a7,a8,b2x0y0,b4x0y0,b4x0y1,b5x1y0]
    ·have y5:(((g-z)/32)/2)<= -1\/0<=(((g-z)/32)/2):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a11,aw,ao,aq,ap,am,a4,a5,aD,aA,al,b1x1y0,b2x0y0,b4x1y0,b5x0y0]
     ·have y6:i<=0\/1<=i:=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a16,a4,b3x1y0,b6x0y0,b8x0y0]
        ·obtain b9x0y0|b9x1y0:=aQ
         ·exfalso;linarith only[a0,a11,a16,aH,aJ,ao,aq,a3,ap,am,av,al,a8,b2x0y0,b4x1y0,b5x1y0,b7x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,a21,aH,aM,ap,am,a4,aN,av,al,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b7x0y0,b8x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a10,a11,a12,aw,aB,ao,ap,am,a4,av,al,a8,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b7x1y0]
      ·exfalso;linarith only[a11,a17,a21,aH,aB,ao,aM,ap,am,a4,av,al,a8,b1x1y0,b2x0y0,b4x1y0,b5x1y0,b6x1y0]
    ·have y5:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·obtain b6x0y0|b6x1y0:=aP
      ·have y7:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,a21,aH,aJ,ao,aq,am,aA,al,a8,b2x0y0,b3x1y0,b5x0y0,b6x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a10,a12,aw,a18,ao,aq,a3,am,aA,al,b2x0y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,aI,aq,a3,am,aF,a5,aA,al,a6,a7,a8,b4x2y0,b5x0y0,b6x1y0]
     ·exfalso;linarith only[a0,a11,a20,aH,aB,ao,aq,a3,am,aO,aS,aF,aC,a5,aA,al,b2x0y0,b4x2y0,b5x1y0]
  ·have y3:(((g-z)/32)/2)<= -1\/0<=(((g-z)/32)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4:((e+u)/8)<=3\/4<=((e+u)/8):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·exfalso;linarith only[a0,a11,aw,a2,aq,aL,a3,ap,am,aR,aG,aC,aD,aA,al,b3x0y0,b4x0y0,b5x0y0]
     ·rcases aK with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·exfalso;linarith only[a0,a10,a11,aI,aw,aq,aL,a3,ap,am,aG,aF,aC,aD,aA,al,b3x0y0,b4x0y0,b5x1y0,b6x0y0]
      ·exfalso;linarith only[a0,a10,a11,aw,ao,aq,a3,ap,am,aG,aC,aD,aA,al,b3x0y0,b4x0y0,b5x1y0,b6x1y0]
      ·exfalso;linarith only[a0,a10,a11,aI,aw,aq,a3,ap,am,aG,aF,aC,aD,aA,al,b2x1y1,b3x0y0,b4x0y0,b5x1y0,b6x2y1]
    ·have y5:(((g-z)/32)/2)<= -2\/ -1<=(((g-z)/32)/2):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a10,a12,aw,a2,ao,aq,a3,am,aG,aC,aD,av,al,b2x1y1,b5x0y0]
     ·obtain b6x0y0|b6x1y0:=a15
      ·rcases aK with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a11,a2,ao,aq,ap,am,a4,aD,av,al,a6,b2x1y0,b3x0y0,b4x1y0,b6x0y0,b7x0y1]
       ·exfalso;linarith only[a0,a11,a2,ao,aq,ap,am,a4,aD,av,al,a6,b2x1y0,b3x0y0,b4x1y0,b6x0y0,b7x1y0]
       ·exfalso;linarith only[a0,a12,aI,a2,ao,aq,ap,am,aS,a4,aF,aD,av,al,b2x1y0,b2x1y1,b3x0y0,b6x0y0,b7x2y0]
      ·rcases aK with ⟨b7x0y0,b7x0y1⟩|⟨b7x1y0,b7x1y1⟩|⟨b7x2y0,b7x2y1⟩
       ·exfalso;linarith only[a0,a11,a21,aB,ao,a3,ap,am,aD,av,al,a6,b2x1y0,b2x1y1,b3x0y0,b4x1y0,b6x1y0,b7x0y1]
       ·exfalso;linarith only[a0,a11,a21,aB,ao,a3,ap,am,aD,av,al,a6,b2x1y0,b2x1y1,b3x0y0,b4x1y0,b6x1y0,b7x1y0]
       ·exfalso;linarith only[a0,a10,a11,aI,aw,ao,aq,ap,am,a4,aF,aC,av,al,b2x1y0,b2x1y1,b4x1y0,b5x1y0,b6x1y0,b7x2y0]
   ·have y4:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·rcases aK with ⟨b6x0y0,b6x0y1⟩|⟨b6x1y0,b6x1y1⟩|⟨b6x2y0,b6x2y1⟩
      ·obtain b7x0y0|b7x1y0:=aP
       ·exfalso;linarith only[a0,a11,a12,a2,ao,aq,ap,am,a4,av,al,a8,b1x1y0,b2x1y0,b3x1y0,b5x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a11,a12,aq,ap,am,aF,av,al,a7,a8,b2x1y0,b2x1y1,b3x1y0,b4x0y0,b5x0y0,b6x0y0,b6x0y1,b7x1y0]
      ·have y7:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a16,a4,b2x1y0,b7x0y0]
       ·exfalso;linarith only[a0,a11,a12,a16,a2,ao,aM,ap,am,a4,av,al,a8,b1x1y0,b3x1y0,b5x0y0,b6x1y0,b7x1y0]
      ·obtain b7x0y0|b7x1y0:=aP
       ·exfalso;linarith only[a0,a11,a12,a2,ao,aq,ap,am,a4,av,al,a8,b1x1y0,b2x1y0,b3x1y0,b5x0y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a11,a12,ao,aq,a3,ap,am,aF,av,al,a7,a8,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b6x2y0,b7x1y0]
     ·have y6:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a16,a4,b2x1y0,b7x0y0]
       ·obtain b8x0y0|b8x1y0:=aQ
        ·exfalso;linarith only[a0,a11,a16,a21,aJ,aq,ap,am,aG,aC,av,al,a8,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x0y0,b7x1y0,b8x0y0]
        ·exfalso;linarith only[a0,a11,a16,a21,aJ,aq,ap,am,aG,aC,av,al,a8,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x0y0,b7x1y0,b8x1y0]
      ·exfalso;linarith only[a0,a10,a11,aB,aM,ap,am,aG,a4,aC,aN,av,al,b1x1y0,b2x1y1,b3x1y0,b5x1y0,b6x1y0]
    ·exfalso;linarith only[a0,a10,a11,a2,aM,ap,am,aG,a4,aC,aN,av,al,b2x1y0,b2x1y1,b3x1y0,b4x1y0]
private theorem aj (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0->0<n->0<g->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1->2<=r) (un:u=0) (np:0<n) :
 1946*c<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 obtain ⟨nr,pt⟩:=near un np gp
 have ndi:=nd un np gp
 have ch:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=by
  by_cases h:2*g+3*c<=r+i
  ·right;clear * - h np;omega
  by_cases hp:a+2*g<=w+r
  ·left;clear * - hp np;omega
  exact (strong gp (by omega) (by omega)).2.2
 by_contra! bad
 have a0:0<=i:=ii
 have a1:0<=v:=vn
 have a2:i+v<=1:=iv
 have a3:0<=e:=en
 have a4:e<=1:=eu
 have a5:0<=r:=rn
 have a7:0<=a:=an
 have a8:0<=z:=zn
 have a9:0<=c:=by clear * - cn;omega
 have a10:3*c<=r:=cr
 have a11:u=z+k-r+w:=ord
 have a12:4*v-3*i+3*c<=2*k-w:=by clear * - cw bn;omega
 have aD:4*c<=a:=by clear * - ca;omega
 have a15:c=0\/v=0:=cv
 have a16:r-e=2*((r-e)/2):=by clear * - er;omega
 have a17:e<=r:=by clear * - er en eu rn;omega
 have a18:2*(c/2)<=c:=by clear * - cn;omega
 have a21:3*c-2*(c/2)<=k+i:=by clear * - ck;omega
 have aR:4*v-3*i+4*c-2*(c/2)<=2*k-w:=by clear * - cw bn;omega
 have aQ:3*c+e-c+2*(c/2)<=r:=by clear * - er cr en eu;omega
 have aq:32*((g-z)/32)=g-z:=by clear * - gd zd;omega
 have aF:32<=g:=by clear * - gd ge;omega
 have av:z=0:=zz
 have al:u=0:=un
 have aJ:g-D<=r+i:=lg
 have aY:2*v<=r:=by clear * - vr vn iv ii rn;omega
 have aW:1<=n:=by clear * - np;omega
 have a40:e=0\/1<=e:=by clear * - en;omega
 have aN:n+e<=8*((n+e)/8)+1:=by clear * - nr;omega
 have aO:8*((n+e)/8)<=n+e:=by clear * - nr;omega
 have aw:n-1<=D:=by clear * - ndi;omega
 have aB:0<=D:=by clear * - np ndi;omega
 have aS:8*((n+e)/8)-2*e<=D:=by clear * - nr ndi en eu;omega
 have aX:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=ch
 have aM:4*c+2*g-w-r<=D+1\/2<=r+i-3*c\/g<=D:=by clear * - ch ndi ca gd;omega
 have aI:((e+u)/8)=0:=by clear * - tw un en eu;omega
 have aG:2*(((n+e)/8)/2)<=((n+e)/8):=by clear * - nr;omega
 have aP:((n+e)/8)<=2*(((n+e)/8)/2)+1:=by clear * - nr;omega
 have ap:2229*(2*(((g-z)/32)/2)+2*((-((g-z)/32))+((g-z)/32)))+1600*(((n+e)/8)/2)-200*e<=d:=by clear * - pt zz;omega
 have aU:0<=xx:=by clear * - xn;omega
 have aL:2*xx<=r+i:=xu
 have aH:y0<=1:=yu
 have aC : -xx-1<= χ :=xl
 have aT:D+u=(z+a+2*g-w-r+4*xx-e-y0)/\D+u<= χ+g\/ χ+g=D+u/\D+u<=(z+a+2*g-w-r+4*xx-e-y0)\/ χ+g=(z+a+2*g-w-r+4*xx-e-y0)/\(z+a+2*g-w-r+4*xx-e-y0)<=D+u:=tie
 have ao:((g-z)/32)<=2*(((g-z)/32)/2)+1:=by clear * - gd;omega
 have aK:4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8))<=d:=by clear * - pay zz;omega
 have aA:1<=((g-z)/32):=by clear * - gd ge zz;omega
 have am:522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c<= -1:=by clear * - bad;omega
 obtain b1x0y0|b1x1y0:=aX
 ·rcases aT with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a1,a11,a12,aD,aF,al,a4,aw,aB,aI,aL,aH,aC,ao,aK,aA,am,a8,b1x0y0,b2x0y0]
  ·exfalso;linarith only[a0,a1,a11,a12,aD,aF,al,a4,aw,aB,aI,aL,aC,ao,aK,aA,am,a8,b1x0y0,b2x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,aD,aF,al,a4,aw,aB,aI,aL,aH,aC,ao,aK,aA,am,a8,b1x0y0,b2x2y1]
 ·rcases aT with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·exfalso;linarith only[a0,a1,a11,a12,aD,aF,al,a4,aB,aI,aU,aH,aC,a7,ao,aK,aA,am,a8,b2x0y0]
  ·have y3:(((n+e)/8)/2)<=1\/2<=(((n+e)/8)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a0,a11,a12,a2,a3,aF,av,al,aN,aw,aP,ap,aL,aC,ao,aA,am,b1x1y0,b2x1y0,b3x0y0]
   ·have y4:((g-z)/32)<=1\/2<=((g-z)/32):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·obtain b5x0y0|b5x1y0:=a15
     ·obtain b6x0y0|b6x1y0|b6x2y0:=aM
      ·exfalso;linarith only[a0,a1,a11,a12,aq,al,a4,aB,ap,ao,aA,am,a8,a9,b2x1y0,b3x1y0,b6x0y0]
      ·have y7:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:w<=1\/2<=w:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a11,a16,a2,aq,av,al,aJ,a4,ap,ao,am,a9,b2x1y0,b3x1y0,b4x0y0,b6x1y0,b7x0y0,b8x0y0]
        ·exfalso;linarith only[a1,a11,a12,a16,a2,al,a4,a8,a9,b7x0y0,b8x1y0]
       ·have y8:v<=0\/1<=v:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a11,a12,a16,aq,av,al,a4,aO,aw,aG,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b7x1y0,b8x0y0]
        ·have y9:w<=0\/1<=w:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,a2,a3,aq,av,al,aO,aw,aG,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b7x1y0,b9x0y0]
         ·exfalso;linarith only[a11,a12,a2,aq,av,al,a4,aO,aw,aG,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b8x1y0,b9x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,a17,aq,av,al,aY,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x0y0,b6x2y0]
     ·obtain b6x0y0|b6x1y0:=a40
      ·exfalso;linarith only[a0,a10,a11,aR,aQ,aq,av,al,aJ,aS,aG,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x0y0]
      ·have y7:((r-e)/2)<=0\/1<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:w<=1\/2<=w:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·obtain b9x0y0|b9x1y0|b9x2y0:=aM
         ·exfalso;linarith only[a0,a11,aq,av,al,aJ,a4,a5,ap,ao,aA,am,b2x1y0,b3x1y0,b5x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a11,a16,a2,aq,av,al,aJ,a4,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b7x0y0,b8x0y0,b9x1y0]
         ·exfalso;linarith only[a0,a11,a17,a21,aR,aQ,aq,av,al,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x1y0,b9x2y0]
        ·exfalso;linarith only[a1,a11,a12,a16,a2,al,a4,a8,a9,b7x0y0,b8x1y0]
       ·obtain b8x0y0|b8x1y0|b8x2y0:=aM
        ·exfalso;linarith only[a0,a1,a11,a12,aq,al,a4,aB,ap,ao,aA,am,a8,a9,b2x1y0,b3x1y0,b8x0y0]
        ·have y9:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aV:c<=0\/1<=c:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aV
          ·exfalso;linarith only[a0,a11,a16,aR,aq,av,al,a4,aS,aG,ap,ao,am,b10x0y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b7x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a11,a21,aq,al,a4,aw,a5,ap,ao,am,a8,b10x1y0,b1x1y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a12,a18,aq,av,al,a4,aw,ap,ao,am,b1x1y0,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b8x1y0,b9x1y0]
        ·exfalso;linarith only[a0,a11,a12,a16,a21,aQ,aq,av,al,ap,ao,am,b2x1y0,b3x1y0,b4x0y0,b5x1y0,b6x1y0,b7x1y0,b8x2y0]
    ·exfalso;linarith only[a0,a10,a11,a12,a2,av,al,a4,aN,aw,a5,aP,ap,ao,am,b1x1y0,b2x1y0,b4x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,aD,aq,al,aW,a4,aN,aB,aP,ap,aU,aH,aC,a7,ao,aA,am,a8,b2x2y1]
private theorem ab (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0->0<n->0<g->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (wm:w=2*g+a-r) (wp:5*w<=4*g+4*r-2*e+5*i+2) :
 1946*c<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0:0<=i:=ii
 have a1:0<=v:=vn
 have a2:i+v<=1:=iv
 have a3:0<=e:=en
 have a4:e<=1:=eu
 have a5:0<=r:=rn
 have a7:0<=a:=an
 have a8:0<=z:=zn
 have a9:0<=c:=by clear * - cn;omega
 have a10:3*c<=r:=cr
 have a11:u=z+k-r+w:=ord
 have a12:4*v-3*i+3*c<=2*k-w:=by clear * - cw bn;omega
 have aA:4*c<=a:=by clear * - ca;omega
 have a15:c=0\/v=0:=cv
 have a16:r-e=2*((r-e)/2):=by clear * - er;omega
 have a18:2*(c/2)<=c:=by clear * - cn;omega
 have aZ:c<=2*(c/2)+1:=by clear * - cn;omega
 have a20:5*c-2*(c/2)<=a:=by clear * - ca;omega
 have aG:4*v-3*i+4*c-2*(c/2)<=2*k-w:=by clear * - cw bn;omega
 have bl:3*c+e-c+2*(c/2)<=r:=by clear * - er cr en eu;omega
 have aB : -1<=D:=by clear * - lo;omega
 have aI : -e-e-u+8*((e+u)/8)<=D:=by clear * - tw lo en eu;omega
 have av:e+e+u-8*((e+u)/8)-2<=D:=by clear * - tw lo en eu;omega
 have bj:8*((e+u)/8)<=e+u:=by clear * - tw;omega
 have aH:e+u<=8*((e+u)/8)+1:=by clear * - tw;omega
 have al:32*((g-z)/32)=g-z:=by clear * - gd zd;omega
 have bf:32<=g:=by clear * - gd ge;omega
 have aw:z=0:=zz
 have be:i<=e:=ni
 have aQ:v<=e:=by clear * - ve vn iv ii en;omega
 have ao:w=2*g+a-r:=wm
 have aF:5*w<=4*g+4*r-2*e+5*i+2:=wp
 have aT:2*xx<=r+i:=xu
 have b9:0<=y0:=yn
 have a40:y0<=1:=yu
 have aY : χ = 2*(χ/2):=by clear * - xe;omega
 have aC : -xx-1<= χ :=xl
 have aO:2*(xx/2)<=xx:=by clear * - xn;omega
 have aP:xx<=2*(xx/2)+1:=by clear * - xn;omega
 have bm:xx<=0\/g<=xx\/xx=2*(xx/2)\/ χ = -xx-1:=by clear * - odd;by_contra! h;exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have bo:D+u<= χ+g\/w+1<=2*g+a-r\/2*g+a-r+1<=w\/64<=g\/ -2*e<= χ :=by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have bq:D+u=(z+a+2*g-w-r+4*xx-e-y0)/\D+u<= χ+g\/ χ+g=D+u/\D+u<=(z+a+2*g-w-r+4*xx-e-y0)\/ χ+g=(z+a+2*g-w-r+4*xx-e-y0)/\(z+a+2*g-w-r+4*xx-e-y0)<=D+u:=tie
 have aq:((g-z)/32)<=2*(((g-z)/32)/2)+1:=by clear * - gd;omega
 have ap:4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8))<=d:=by clear * - pay zz;omega
 have aD:1<=((g-z)/32):=by clear * - gd ge zz;omega
 have am:522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c<= -1:=by clear * - bad;omega
 rcases bq with ⟨b1x0y0,b1x0y1⟩|⟨b1x1y0,b1x1y1⟩|⟨b1x2y0,b1x2y1⟩
 ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,av,a3,bf,ao,a40,aC,aq,ap,aD,am,a7,a8,b1x0y0,b1x0y1]
 ·have y2:((e+u)/8)<=2\/3<=((e+u)/8):=by clear * - cn;omega
  obtain b2x0y0|b2x1y0:=y2
  ·have y3:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[a1,a11,a12,a16,a2,aH,bf,ao,a4,a7,a8,a9,b2x0y0,b3x0y0]
   ·have y4:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5:((e+u)/8)<=1\/2<=((e+u)/8):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6:(c/2)<=1\/2<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a11,a12,aZ,a20,aH,a3,al,aQ,ao,aT,aC,aq,ap,aD,am,a8,b1x1y0,b5x0y0,b6x0y0]
      ·have y7:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,av,a3,al,ao,aT,aC,aq,ap,aD,am,a8,b1x1y0,b7x0y0]
       ·have y8:((r-e)/2)<=23\/24<=((r-e)/2):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:e<=0\/1<=e:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,av,al,be,ao,aq,ap,aD,am,a8,b1x1y0,b5x0y0,b6x1y0,b8x0y0,b9x0y0]
         ·have aK:d<= -139\/ -138<=d:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,av,al,ao,aq,ap,aD,am,a8,b10x0y0,b1x1y0,b5x0y0,b6x1y0,b8x0y0,b9x1y0]
          ·have aJ:i<=0\/1<=i:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,av,al,ao,a4,aD,am,a8,b10x1y0,b11x0y0,b1x1y0,b5x0y0,b6x1y0,b8x0y0]
           ·exfalso;linarith only[a1,a11,a12,aA,a16,av,al,ao,aT,aC,aq,ap,aD,am,a8,b11x1y0,b1x1y0,b5x0y0,b8x0y0,b9x1y0]
        ·have y9:(c/2)<=2\/3<=(c/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·obtain b10x0y0|b10x1y0:=a15
          ·exfalso;linarith only[a0,a11,a12,a16,a2,av,a3,al,aw,aT,aC,aq,ap,am,b10x0y0,b1x1y0,b4x0y0,b5x0y0,b8x1y0]
          ·have aJ:e<=0\/1<=e:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·exfalso;linarith only[a0,a11,a16,a20,aG,aB,aI,al,aw,ao,aq,ap,am,b10x1y0,b11x0y0,b1x1y0,b4x0y0,b7x1y0,b8x1y0,b9x0y0]
           ·exfalso;linarith only[a0,a11,a16,a20,aG,av,al,aw,ao,aT,aC,aq,ap,aD,am,b10x1y0,b11x1y0,b1x1y0,b5x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,aB,av,al,ao,a4,aq,ap,aD,am,a8,b1x1y0,b7x1y0,b9x1y0]
     ·have y6:(c/2)<=1\/2<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:((r-e)/2)<=18\/19<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:c<=0\/1<=c:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:v<=0\/1<=v:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·have aJ:e<=0\/1<=e:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·have aS:w<=32\/33<=w:=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aS
            ·exfalso;linarith only[a0,a11,a16,aI,al,aw,ao,aq,ap,am,a7,b10x0y0,b11x0y0,b12x0y0,b1x1y0,b3x1y0,b5x1y0,b9x0y0]
            ·have aN:((r-e)/2)<=16\/17<=((r-e)/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·exfalso;linarith only[a1,a11,a12,a16,aH,be,a8,a9,b11x0y0,b12x1y0,b13x0y0,b2x0y0]
             ·exfalso;linarith only[a0,a11,a12,a16,aB,a3,al,aw,aq,ap,am,b10x0y0,b12x1y0,b13x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
           ·have aS:i<=0\/1<=i:=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aS
            ·have aN:(xx/2)<=7\/8<=(xx/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·exfalso;linarith only[a0,a11,a12,a16,aH,al,aw,ao,aC,aP,aq,ap,am,a7,b10x0y0,b11x1y0,b13x0y0,b1x1y0,b2x0y0,b3x1y0,b9x0y0]
             ·obtain b14x0y0|b14x1y0|b14x2y0|b14x3y0:=bm
              ·exfalso;linarith only[a0,a11,a12,a16,av,al,aw,aC,aq,ap,am,b10x0y0,b11x1y0,b14x0y0,b1x1y0,b2x0y0,b3x1y0,b4x0y0,b9x0y0]
              ·exfalso;linarith only[a16,al,aT,a4,aD,a8,b12x0y0,b14x1y0,b7x0y0]
              ·have aM:(xx/2)<=8\/9<=(xx/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·have aL:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·exfalso;linarith only[aY,aC,b14x2y0,b15x0y0,b16x0y0]
                ·exfalso;linarith only[a0,a11,a12,a16,av,al,aw,aY,aq,ap,am,b10x0y0,b11x1y0,b16x1y0,b1x1y0,b2x0y0,b3x1y0,b4x0y0,b9x0y0]
               ·exfalso;linarith only[a0,a11,a12,aB,aI,al,aw,aT,a4,aO,aq,ap,am,b10x0y0,b15x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
              ·have aM:((r-e)/2)<=16\/17<=((r-e)/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·have aL:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·exfalso;linarith only[a16,aT,a4,aY,aC,b12x0y0,b15x0y0,b16x0y0]
                ·exfalso;linarith only[aY,aO,b13x1y0,b14x3y0,b16x1y0]
               ·exfalso;linarith only[a0,a11,a12,a16,aB,aI,al,aw,a4,aq,ap,am,b10x0y0,b15x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
            ·exfalso;linarith only[a11,a12,a16,aB,aI,al,aw,a4,aq,ap,am,b10x0y0,b12x1y0,b1x1y0,b3x1y0,b4x0y0,b5x1y0,b9x0y0]
          ·have aJ:((r-e)/2)<=16\/17<=((r-e)/2):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·have aS:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aS
            ·exfalso;linarith only[a11,a12,a16,a2,av,al,ao,a4,aY,aD,a7,a8,a9,b10x1y0,b11x0y0,b12x0y0,b1x1y0,b2x0y0]
            ·have aN:w<=31\/32<=w:=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·exfalso;linarith only[a0,a11,a16,a2,al,ao,aY,aq,ap,aD,am,a7,a8,b12x1y0,b13x0y0,b1x1y0,b3x1y0,b5x1y0,b9x0y0]
             ·exfalso;linarith only[a11,a12,a16,a2,aH,a8,a9,b10x1y0,b11x0y0,b13x1y0,b2x0y0]
           ·exfalso;linarith only[a0,a11,a12,a16,a2,aB,aI,al,aw,a4,aq,ap,am,b11x1y0,b1x1y0,b4x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a16,a20,aG,aB,av,al,ao,a4,aq,ap,am,a8,b1x1y0,b3x1y0,b5x1y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,a2,aH,al,ao,a4,aD,a8,b2x0y0,b7x0y0,b8x1y0]
       ·obtain b8x0y0|b8x1y0:=a15
        ·exfalso;linarith only[a0,a11,a12,a16,a2,aB,aI,al,aw,a4,aq,ap,am,b1x1y0,b4x0y0,b5x1y0,b7x1y0,b8x0y0]
        ·have y9:c<=2\/3<=c:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,a16,aG,aB,aI,al,aw,a4,aq,ap,am,b1x1y0,b4x0y0,b5x1y0,b6x0y0,b7x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a20,aG,aB,av,al,ao,a4,aq,ap,aD,am,a8,b1x1y0,b5x1y0,b6x0y0,b9x1y0]
      ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,aB,av,al,ao,a4,aq,ap,aD,am,a8,b1x1y0,b5x1y0,b6x1y0]
    ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,av,a3,ao,aT,aC,a5,ap,am,a7,a8,b1x1y0,b4x1y0]
  ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,av,al,ao,a4,aq,ap,aD,am,a7,a8,b1x1y0,b2x1y0]
 ·obtain b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0:=bo
  ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,av,a3,al,ao,a40,aC,aq,ap,aD,am,a7,a8,b1x2y0,b2x0y0]
  ·exfalso;linarith only[ao,b2x1y0]
  ·exfalso;linarith only[ao,b2x2y0]
  ·have y3:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[al,aw,aq,b2x3y0,b3x0y0]
   ·have y4:((g-z)/32)<=2\/3<=((g-z)/32):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·exfalso;linarith only[a0,a12,aA,a2,aB,av,al,aQ,ao,aF,a40,aC,ap,am,a7,a8,b1x2y0,b3x1y0,b4x0y0]
    ·have y5:((e+u)/8)<=15\/16<=((e+u)/8):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a1,a11,a12,aA,av,aH,al,aQ,ao,a40,aC,ap,am,a7,a8,b1x2y0,b3x1y0,b4x1y0,b5x0y0]
     ·have y6:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:((r-e)/2)<=32\/33<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:w<=128\/129<=w:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a0,a11,aA,aI,al,aQ,ao,b9,aC,aP,ap,am,a7,a8,b1x2y0,b3x1y0,b4x1y0,b5x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a16,a2,a20,aG,aB,av,aw,be,ao,aF,b9,aC,aP,ap,am,b1x2y0,b3x1y0,b6x0y0,b7x0y0,b8x0y0,b9x1y0]
        ·have y9:(((g-z)/32)/2)<=1\/2<=(((g-z)/32)/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:e<=0\/1<=e:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·exfalso;linarith only[a0,a20,aG,aB,av,al,aQ,ao,aF,a40,aO,aq,ap,am,a7,a8,b10x0y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
          ·have aJ:((e+u)/8)<=16\/17<=((e+u)/8):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·exfalso;linarith only[a0,a1,a11,a20,aG,av,al,ao,aF,a40,aO,aq,ap,am,a7,a8,b10x1y0,b11x0y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
           ·exfalso;linarith only[a0,a11,a2,a20,aG,aB,al,aw,ao,aF,a4,a40,aO,aq,ap,am,a7,b11x1y0,b1x2y0,b6x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a11,a16,a2,a20,aG,aB,ao,aF,a4,a40,aO,ap,am,a7,a8,b1x2y0,b5x1y0,b6x0y0,b7x0y0,b8x1y0,b9x1y0]
       ·have y8:(((g-z)/32)/2)<=1\/2<=(((g-z)/32)/2):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:e<=0\/1<=e:=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:((e+u)/8)<=16\/17<=((e+u)/8):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·have aJ:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·exfalso;linarith only[a0,a11,a16,a20,aG,aB,av,a3,al,aw,aQ,ao,aC,aP,aq,ap,am,b10x0y0,b11x0y0,b6x0y0,b7x1y0,b8x0y0]
           ·exfalso;linarith only[a0,a1,a11,a12,aA,aB,aH,al,ao,a40,aO,aq,ap,am,a7,a8,b10x0y0,b11x1y0,b1x2y0,b3x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a11,a16,aZ,aG,aB,av,a3,al,aw,aQ,ao,a40,aC,aq,ap,am,b10x1y0,b1x2y0,b6x0y0,b7x1y0,b8x0y0]
         ·exfalso;linarith only[a0,a16,aZ,a20,aG,aB,av,al,aw,aQ,ao,a40,aC,aq,ap,am,b1x2y0,b6x0y0,b7x1y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a0,aA,a2,aG,aB,av,a3,al,ao,aF,a40,aC,aq,ap,am,a7,a8,b1x2y0,b6x0y0,b8x1y0]
      ·have y7:(((g-z)/32)/2)<=1\/2<=(((g-z)/32)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:((e+u)/8)<=16\/17<=((e+u)/8):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:((r-e)/2)<=34\/35<=((r-e)/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,a2,aH,al,ao,a4,a8,b4x1y0,b6x1y0,b8x0y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,aA,a16,a18,av,a3,al,ao,a40,aC,ap,am,a8,b1x2y0,b3x1y0,b4x1y0,b6x1y0,b8x0y0,b9x1y0]
        ·have y9:((e+u)/8)<=20\/21<=((e+u)/8):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:(c/2)<=8\/9<=(c/2):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·have aJ:((e+u)/8)<=19\/20<=((e+u)/8):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·have aS:(c/2)<=6\/7<=(c/2):=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aS
            ·have aN:((e+u)/8)<=18\/19<=((e+u)/8):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·have a_:(c/2)<=4\/5<=(c/2):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=a_
              ·have aM:((e+u)/8)<=17\/18<=((e+u)/8):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·have aL:(c/2)<=2\/3<=(c/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·have aV:((r-e)/2)<=36\/37<=((r-e)/2):=by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=aV
                 ·have aX:e<=0\/1<=e:=by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=aX
                  ·exfalso;linarith only[a0,a11,aA,a16,aI,al,aw,aQ,ao,aF,a40,aC,aq,ap,am,b17x0y0,b18x0y0,b1x2y0,b7x0y0,b8x1y0]
                  ·have aR:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aR
                   ·exfalso;linarith only[al,ao,b9,aC,aP,b18x1y0,b19x0y0,b1x2y0,b4x1y0]
                   ·exfalso;linarith only[a0,a11,a12,aA,a2,aB,av,al,aw,ao,aF,a4,a40,aO,aq,ap,am,b19x1y0,b1x2y0,b7x0y0,b8x1y0]
                 ·have aX:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=aX
                  ·have aR:c<=4\/5<=c:=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aR
                   ·exfalso;linarith only[a0,a11,a16,a2,aG,aB,av,a3,al,aw,aC,aP,aq,ap,am,b16x0y0,b17x1y0,b18x0y0,b19x0y0,b7x0y0,b8x1y0]
                   ·exfalso;linarith only[a0,a1,a11,a20,aG,av,aH,a3,al,ao,aC,aP,ap,am,a8,b15x0y0,b16x0y0,b18x0y0,b19x1y0,b3x1y0,b4x1y0]
                  ·exfalso;linarith only[a0,a1,a11,a12,aA,a16,a18,av,a3,al,ao,a40,aO,aq,ap,am,a8,b15x0y0,b17x1y0,b18x1y0,b1x2y0,b6x1y0,b7x0y0]
                ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,a3,al,ao,a40,aC,ap,am,a8,b15x0y0,b16x1y0,b1x2y0,b3x1y0,b4x1y0]
               ·have aL:((r-e)/2)<=40\/41<=((r-e)/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·have aV:(c/2)<=3\/4<=(c/2):=by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=aV
                 ·obtain b18x0y0|b18x1y0:=a15
                  ·exfalso;linarith only[a18,b18x0y0,b6x1y0]
                  ·exfalso;linarith only[a0,a11,a12,aZ,a20,aB,al,aw,ao,aF,a4,a40,aC,aq,ap,am,b15x1y0,b17x0y0,b18x1y0,b1x2y0,b7x0y0]
                 ·exfalso;linarith only[a1,aA,a16,a18,a2,al,ao,aF,a4,a8,b16x0y0,b17x1y0,b4x1y0]
                ·have aV:e<=0\/1<=e:=by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=aV
                 ·have aX:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=aX
                  ·have aR:((r-e)/2)<=41\/42<=((r-e)/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aR
                   ·exfalso;linarith only[a0,a11,a16,a20,aI,al,aw,aQ,ao,aF,aC,aP,aq,ap,am,b14x0y0,b15x1y0,b17x0y0,b18x0y0,b19x0y0,b7x0y0]
                   ·exfalso;linarith only[a0,a11,aA,a16,a2,aG,aB,av,a3,al,ao,aC,aP,aq,ap,am,a8,b13x0y0,b14x0y0,b18x0y0,b19x1y0,b3x1y0]
                  ·exfalso;linarith only[a0,a11,aA,a16,a2,aG,aB,av,a3,al,ao,a40,aO,aq,ap,am,a8,b13x0y0,b14x0y0,b16x1y0,b18x1y0,b1x2y0,b7x0y0]
                 ·exfalso;linarith only[a0,a11,aA,a16,a2,aG,aB,av,al,ao,a40,aC,aq,ap,am,a8,b13x0y0,b14x0y0,b16x1y0,b17x1y0,b1x2y0,b7x0y0]
              ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,a3,al,ao,a40,aC,ap,am,a8,b13x0y0,b14x1y0,b1x2y0,b3x1y0,b4x1y0]
             ·obtain b14x0y0|b14x1y0:=a15
              ·exfalso;linarith only[a18,b14x0y0,b6x1y0]
              ·have aM:((r-e)/2)<=44\/45<=((r-e)/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·exfalso;linarith only[a0,a11,aA,a16,aI,al,aw,ao,aF,a4,a40,aC,aq,ap,am,b13x1y0,b14x1y0,b15x0y0,b1x2y0,b7x0y0]
               ·have aL:(xx/2)<=9\/10<=(xx/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·exfalso;linarith only[a0,a11,a12,a20,aG,aB,al,aw,ao,aF,b9,aC,aP,aq,ap,am,b12x0y0,b13x1y0,b14x1y0,b16x0y0,b1x2y0,b7x0y0]
                ·exfalso;linarith only[a0,a11,a16,a20,aG,aB,av,a3,al,aw,ao,a40,aO,aq,ap,am,b11x0y0,b12x0y0,b14x1y0,b15x1y0,b16x1y0,b1x2y0,b7x0y0]
            ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,a3,al,ao,a40,aC,ap,am,a8,b11x0y0,b12x1y0,b1x2y0,b3x1y0,b4x1y0]
           ·obtain b12x0y0|b12x1y0:=a15
            ·exfalso;linarith only[a18,b12x0y0,b6x1y0]
            ·have aN:(c/2)<=7\/8<=(c/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·exfalso;linarith only[a0,a11,a20,aG,aB,aI,al,aw,ao,aF,a4,a40,aC,aq,ap,am,b11x1y0,b12x1y0,b13x0y0,b1x2y0,b7x0y0]
             ·have a_:i<=0\/1<=i:=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=a_
              ·have aM:((r-e)/2)<=49\/50<=((r-e)/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,aH,al,ao,a4,a8,b13x1y0,b14x0y0,b15x0y0,b4x1y0,b9x0y0]
               ·exfalso;linarith only[a0,a11,a16,a20,aG,aB,av,al,aw,ao,aF,a40,aC,aq,ap,am,b10x0y0,b11x1y0,b12x1y0,b15x1y0,b1x2y0,b7x0y0]
              ·exfalso;linarith only[a11,a12,a20,aG,aB,al,aw,ao,aF,a4,a40,aC,aq,ap,am,b10x0y0,b11x1y0,b12x1y0,b14x1y0,b1x2y0,b7x0y0]
          ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,a3,al,ao,a40,aC,ap,am,a8,b10x1y0,b1x2y0,b3x1y0,b4x1y0,b9x0y0]
         ·obtain b10x0y0|b10x1y0:=a15
          ·exfalso;linarith only[a18,b10x0y0,b6x1y0]
          ·exfalso;linarith only[a0,a11,a12,aA,aB,av,a3,al,aw,ao,aF,a40,aC,aq,ap,am,b10x1y0,b1x2y0,b3x1y0,b9x1y0]
       ·exfalso;linarith only[a0,a12,aA,a18,a2,aB,av,a3,al,ao,aF,a40,aC,aq,ap,am,a8,b1x2y0,b6x1y0,b7x1y0]
  ·have y3:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4:((e+u)/8)<=5\/6<=((e+u)/8):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5:e<=0\/1<=e:=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·exfalso;linarith only[a0,a1,a11,a12,aA,av,aH,al,ao,aq,ap,aD,am,a7,a8,b2x4y0,b4x0y0,b5x0y0]
     ·have y6:((e+u)/8)<=4\/5<=((e+u)/8):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·exfalso;linarith only[a0,a1,a11,a12,aA,av,aH,al,ao,a4,aq,ap,aD,am,a7,a8,b2x4y0,b6x0y0]
      ·have y7:((r-e)/2)<=10\/11<=((r-e)/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a1,a11,a12,a16,a2,aH,al,ao,a4,aD,a7,a8,a9,b4x0y0,b7x0y0]
       ·have y8:v<=0\/1<=v:=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:c<=0\/1<=c:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·have aJ:w<=41\/42<=w:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·exfalso;linarith only[a0,a11,a16,aI,al,aw,ao,a4,aq,ap,am,a7,b10x0y0,b11x0y0,b2x4y0,b6x1y0,b7x1y0,b8x0y0]
           ·exfalso;linarith only[a0,a1,a11,a12,a16,av,al,aw,aq,ap,am,b10x0y0,b11x1y0,b2x4y0,b3x0y0,b4x0y0,b5x1y0,b7x1y0]
          ·exfalso;linarith only[a0,a1,a11,a16,a20,aG,av,al,ao,a4,aq,ap,aD,am,a8,b10x1y0,b2x4y0,b4x0y0,b7x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b2x4y0,b4x0y0,b9x1y0]
        ·obtain b9x0y0|b9x1y0:=a15
         ·have aK:((r-e)/2)<=11\/12<=((r-e)/2):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·exfalso;linarith only[a11,a12,aA,a16,a2,aH,al,ao,a4,aD,a8,a9,b10x0y0,b4x0y0,b8x1y0]
          ·exfalso;linarith only[a0,a11,a12,a16,av,al,ao,a4,aq,ap,aD,am,a7,a8,b10x1y0,b2x4y0,b4x0y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[b8x1y0,b9x1y0]
    ·obtain b5x0y0|b5x1y0:=a15
     ·exfalso;linarith only[a0,a11,a2,aI,al,aw,ao,aF,a4,aq,ap,am,a7,b2x4y0,b3x0y0,b4x1y0,b5x0y0]
     ·have y6:((e+u)/8)<=11\/12<=((e+u)/8):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:(c/2)<=11\/12<=(c/2):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·have y8:((e+u)/8)<=10\/11<=((e+u)/8):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·have y9:(c/2)<=9\/10<=(c/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aK:((e+u)/8)<=9\/10<=((e+u)/8):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aK
          ·have aJ:(c/2)<=7\/8<=(c/2):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aJ
           ·have aS:((e+u)/8)<=8\/9<=((e+u)/8):=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aS
            ·have aN:(c/2)<=5\/6<=(c/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·have a_:((e+u)/8)<=7\/8<=((e+u)/8):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=a_
              ·have aM:(c/2)<=4\/5<=(c/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·have aL:((r-e)/2)<=19\/20<=((r-e)/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·have aV:(c/2)<=3\/4<=(c/2):=by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=aV
                 ·have aX:((e+u)/8)<=6\/7<=((e+u)/8):=by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=aX
                  ·have aR:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aR
                   ·have ba:(c/2)<=1\/2<=(c/2):=by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=ba
                    ·have b7:d<= -125\/ -124<=d:=by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=b7
                     ·have aU:((r-e)/2)<=12\/13<=((r-e)/2):=by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=aU
                      ·exfalso;linarith only[a0,a11,a16,a20,av,al,aw,ao,aF,a4,aq,ap,am,b20x0y0,b21x0y0,b22x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                      ·have aW:c<=2\/3<=c:=by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=aW
                       ·exfalso;linarith only[a0,a11,a16,av,al,aw,aF,a4,aq,ap,am,b21x0y0,b22x1y0,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a0,a1,a11,a20,aG,av,aH,al,ao,a4,aq,ap,aD,am,a8,b18x0y0,b20x0y0,b23x1y0,b2x4y0]
                     ·have aU:((r-e)/2)<=12\/13<=((r-e)/2):=by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=aU
                      ·have aW:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=aW
                       ·exfalso;linarith only[a0,a11,a12,aZ,a20,aB,al,aw,ao,aF,a4,aq,ap,am,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a1,aA,a16,a18,a2,al,ao,aF,a4,aD,a8,b22x0y0,b23x1y0]
                      ·have aW:c<=2\/3<=c:=by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=aW
                       ·exfalso;linarith only[a0,a11,a16,aI,bj,al,aw,aF,a4,aq,am,b21x1y0,b22x1y0,b23x0y0,b2x4y0,b3x0y0,b4x1y0,b5x1y0]
                       ·exfalso;linarith only[a0,a1,a11,a20,aG,aB,av,al,ao,a4,aD,am,a8,b18x0y0,b20x0y0,b21x1y0,b23x1y0,b2x4y0]
                    ·have b7:i<=0\/1<=i:=by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=b7
                     ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,aH,al,ao,a4,aD,a8,b18x0y0,b19x0y0,b20x1y0,b21x0y0]
                     ·exfalso;linarith only[a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b18x0y0,b20x1y0,b21x1y0,b2x4y0]
                   ·exfalso;linarith only[a0,a1,a11,a12,aA,a16,aB,av,al,ao,a4,aq,ap,aD,am,a8,b18x0y0,b19x1y0,b2x4y0]
                  ·have aR:(c/2)<=2\/3<=(c/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aR
                   ·exfalso;linarith only[a0,a11,a12,a16,a20,aB,al,aw,ao,aF,a4,aq,ap,am,b16x0y0,b18x1y0,b19x0y0,b2x4y0,b3x0y0,b5x1y0]
                   ·have ba:((r-e)/2)<=16\/17<=((r-e)/2):=by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=ba
                    ·exfalso;linarith only[a1,aA,a16,a18,a2,al,ao,aF,a4,aD,a8,b19x1y0,b20x0y0]
                    ·have b7:i<=0\/1<=i:=by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=b7
                     ·have aU:w<=53\/54<=w:=by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=aU
                      ·exfalso;linarith only[a0,a11,a16,a20,aI,al,aw,ao,a4,aq,ap,aD,am,b17x0y0,b18x1y0,b20x1y0,b22x0y0,b2x4y0,b5x1y0]
                      ·have aW:((r-e)/2)<=17\/18<=((r-e)/2):=by clear * - cn;omega
                       obtain b23x0y0|b23x1y0:=aW
                       ·exfalso;linarith only[a16,al,aw,aF,a4,aq,b21x0y0,b22x1y0,b23x0y0,b3x0y0]
                       ·exfalso;linarith only[a0,a11,a16,a20,aG,aB,av,al,aw,ao,a4,aq,ap,am,b14x0y0,b17x0y0,b23x1y0,b2x4y0,b3x0y0,b5x1y0]
                     ·have aU:c<=6\/7<=c:=by clear * - cn;omega
                      obtain b22x0y0|b22x1y0:=aU
                      ·exfalso;linarith only[a11,a12,a16,aB,av,al,aw,a4,aq,ap,am,b18x1y0,b20x1y0,b21x1y0,b22x0y0,b2x4y0,b3x0y0,b5x1y0]
                      ·exfalso;linarith only[a1,a11,a20,aG,av,aH,al,ao,a4,aq,ap,aD,am,a8,b14x0y0,b17x0y0,b21x1y0,b22x1y0,b2x4y0]
                 ·exfalso;linarith only[a1,a11,a12,aA,a16,a18,a2,aH,al,ao,a4,aD,a8,b14x0y0,b16x0y0,b17x1y0]
                ·exfalso;linarith only[a0,a11,a12,a16,a20,aG,aB,av,al,aw,ao,a4,aq,ap,am,b14x0y0,b15x0y0,b16x1y0,b2x4y0,b5x1y0]
               ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b14x0y0,b15x1y0,b2x4y0]
              ·have aM:((r-e)/2)<=22\/23<=((r-e)/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aM
               ·have aL:c<=10\/11<=c:=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aL
                ·exfalso;linarith only[a0,a11,aA,aI,al,aw,ao,aF,a4,aq,ap,am,b14x1y0,b16x0y0,b2x4y0,b3x0y0,b5x1y0]
                ·exfalso;linarith only[a11,a16,a2,a20,aI,al,aw,ao,aF,a4,aq,ap,am,b13x0y0,b14x1y0,b15x0y0,b16x1y0,b2x4y0,b5x1y0]
               ·exfalso;linarith only[a0,a11,a12,a16,a20,aG,aB,av,al,aw,ao,a4,aq,ap,am,b12x0y0,b13x0y0,b15x1y0,b2x4y0,b5x1y0]
             ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b12x0y0,b13x1y0,b2x4y0]
            ·have aN:((r-e)/2)<=26\/27<=((r-e)/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aN
             ·exfalso;linarith only[a0,a11,a16,a20,aI,al,aw,ao,aF,a4,aq,ap,am,b11x0y0,b12x1y0,b13x0y0,b2x4y0,b3x0y0,b5x1y0]
             ·exfalso;linarith only[a0,a11,a12,a16,a20,aG,aB,av,al,aw,ao,a4,aq,ap,am,b10x0y0,b11x0y0,b13x1y0,b2x4y0,b5x1y0]
           ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b10x0y0,b11x1y0,b2x4y0]
          ·exfalso;linarith only[a0,a11,a20,aG,aB,aI,al,aw,ao,aF,a4,aq,ap,am,b10x1y0,b2x4y0,b3x0y0,b5x1y0,b9x0y0]
         ·exfalso;linarith only[a0,a1,a11,a12,aA,a18,av,aH,al,ao,a4,aq,ap,aD,am,a8,b2x4y0,b8x0y0,b9x1y0]
        ·exfalso;linarith only[a0,a11,a12,aA,a20,aB,av,al,aw,ao,aF,a4,aq,ap,am,b2x4y0,b5x1y0,b7x0y0,b8x1y0]
       ·exfalso;linarith only[a0,a1,a10,a11,a12,aA,a18,av,al,ao,a4,aq,ap,aD,am,a8,b2x4y0,b6x0y0,b7x1y0]
      ·exfalso;linarith only[a0,a11,a12,aA,a20,bl,aB,av,al,aw,ao,aF,a4,aq,ap,am,b2x4y0,b5x1y0,b6x1y0]
   ·exfalso;linarith only[a0,a12,aA,a2,aB,av,al,ao,aF,a4,a5,ap,aD,am,a8,b2x4y0,b3x1y0]
private theorem ak (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0->0<n->0<g->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ)
 (ge:4<=g) (zz:z=0) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r)
 (wi:w<=r+i) (wc:w<=2*r+i) (away:2*g+3*c<=r+i\/a+2*g<=w+r) :
 1946*c<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 obtain ⟨xx,y0,xn,xu,yn,yu,xe,xl,odd,tie⟩:=cuts
 dsimp only at tie
 have gp:0<g:=by clear * - ge;omega
 have ni:=no gp
 have large:=mid.large
 have sm:=mid.small
 by_contra! bad
 have a0:0<=i:=ii
 have a1:0<=v:=vn
 have a2:i+v<=1:=iv
 have a3:0<=e:=en
 have a4:e<=1:=eu
 have a5:0<=r:=rn
 have a6 : -i<=k:=ki
 have a7:0<=a:=an
 have a8:0<=z:=zn
 have a9:0<=c:=by clear * - cn;omega
 have a10:3*c<=r:=cr
 have a11:u=z+k-r+w:=ord
 have a12:4*v-3*i+3*c<=2*k-w:=by clear * - cw bn;omega
 have aD:4*c<=a:=by clear * - ca;omega
 have aN:2*c<=k+i:=by clear * - ck;omega
 have a15:c=0\/v=0:=cv
 have a16:r-e=2*((r-e)/2):=by clear * - er;omega
 have a18:2*(c/2)<=c:=by clear * - cn;omega
 have aY:c<=2*(c/2)+1:=by clear * - cn;omega
 have a20:5*c-2*(c/2)<=a:=by clear * - ca;omega
 have aC:4*v-3*i+4*c-2*(c/2)<=2*k-w:=by clear * - cw bn;omega
 have aw : -1<=D:=by clear * - lo;omega
 have aL : -e-e-u+8*((e+u)/8)<=D:=by clear * - tw lo en eu;omega
 have av:e+e+u-8*((e+u)/8)-2<=D:=by clear * - tw lo en eu;omega
 have aJ:e+u<=8*((e+u)/8)+1:=by clear * - tw;omega
 have am:32*((g-z)/32)=g-z:=by clear * - gd zd;omega
 have aW:32<=g:=by clear * - gd ge;omega
 have aF:z=0:=zz
 have b9:i<=e:=ni
 have aO:v<=e:=by clear * - ve vn iv ii en;omega
 have aI:g<=r:=gr
 have bl:2*g<=w+r\/2*g-i<=r:=far
 have aH:2*g+3*c<=r+i\/a+2*g<=w+r:=away
 have aB:2*xx<=r+i:=xu
 have aT:y0<=1:=yu
 have aG : χ = 2*(χ/2):=by clear * - xe;omega
 have aA : -xx-1<= χ :=xl
 have aX:2*(xx/2)<=xx:=by clear * - xn;omega
 have ba:xx<=2*(xx/2)+1:=by clear * - xn;omega
 have bf:xx<=0\/g<=xx\/xx=2*(xx/2)\/ χ = -xx-1:=by clear * - odd;by_contra! h;exact h.2.2.2 (odd (by omega) (by omega) (by omega))
 have a_:D+u<= χ+g\/z+a+g-w-r-e-5<=5*χ :=by clear * - tie xl yu;omega
 have bj:D+u<= χ+g\/w+1<=2*g+a-r\/2*g+a-r+1<=w\/64<=g\/ -2*e<= χ :=by
  by_contra! h
  have sg:g=32:=by clear * - ge gd h;omega
  have x7:xx=7:=by clear * - h sg tie en eu yn yu xl xe zz;omega
  have use:=odd (by clear * - x7;omega) (by clear * - x7 sg;omega) (by clear * - x7;omega)
  clear * - h sg tie en eu yn yu zz x7 use
  omega
 have bq:D+u=(z+a+2*g-w-r+4*xx-e-y0)/\D+u<= χ+g\/ χ+g=D+u/\D+u<=(z+a+2*g-w-r+4*xx-e-y0)\/ χ+g=(z+a+2*g-w-r+4*xx-e-y0)/\(z+a+2*g-w-r+4*xx-e-y0)<=D+u:=tie
 have be:2*(((g-z)/32)/2)<=((g-z)/32):=by clear * - gd;omega
 have ap:((g-z)/32)<=2*(((g-z)/32)/2)+1:=by clear * - gd;omega
 have ao:4458*(((g-z)/32)/2)-200*(e+u-8*((e+u)/8))<=d:=by clear * - pay zz;omega
 have aq:1<=((g-z)/32):=by clear * - gd ge zz;omega
 have al:522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d-1946*c<= -1:=by clear * - bad;omega
 have aK:w<=r+i:=wi
 obtain b1x0y0|b1x1y0:=bl
 ·rcases bq with ⟨b2x0y0,b2x0y1⟩|⟨b2x1y0,b2x1y1⟩|⟨b2x2y0,b2x2y1⟩
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a11,a12,a2,aw,av,aW,aI,a4,aT,aA,ap,ao,aq,al,aK,a7,b2x0y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=aH
    ·exfalso;linarith only[a0,a11,a12,aD,aw,av,aW,aI,a4,aT,aA,ap,ao,aq,al,aK,b2x0y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a11,a12,aD,aw,av,a3,aW,aT,aA,ap,ao,aq,al,aK,a8,b2x0y0,b2x0y1,b3x1y0,b4x1y0]
  ·have y3:((e+u)/8)<=2\/3<=((e+u)/8):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·have y4:(c/2)<=1\/2<=(c/2):=by clear * - cn;omega
    obtain b4x0y0|b4x1y0:=y4
    ·have y5:((r-e)/2)<=18\/19<=((r-e)/2):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·have y6:(c/2)<=0\/1<=(c/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·have y7:((e+u)/8)<=1\/2<=((e+u)/8):=by clear * - cn;omega
       obtain b7x0y0|b7x1y0:=y7
       ·exfalso;linarith only[a0,a11,aY,aC,aJ,aW,aF,aO,aI,aB,aA,ap,ao,aq,al,b1x0y0,b2x1y0,b6x0y0,b7x0y0]
       ·obtain b8x0y0|b8x1y0:=aH
        ·exfalso;linarith only[a1,a16,a2,aW,a4,a9,b5x0y0,b8x0y0]
        ·have y9:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aP:((r-e)/2)<=16\/17<=((r-e)/2):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aP
          ·have aS:d<= -3\/ -2<=d:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aS
           ·have aU:v<=0\/1<=v:=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aU
            ·have aR:i<=0\/1<=i:=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aR
             ·have aM:(xx/2)<=7\/8<=(xx/2):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=aM
              ·have aQ:c<=0\/1<=c:=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aQ
               ·have aV:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aV
                ·exfalso;linarith only[a16,am,aI,a4,aq,a8,b16x0y0]
                ·exfalso;linarith only[a0,a11,a16,aC,aJ,am,aF,aA,ba,ap,ao,al,aK,b12x0y0,b14x0y0,b15x0y0,b16x1y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
               ·exfalso;linarith only[a1,a11,a16,a20,aC,aJ,am,a4,aq,a8,b10x0y0,b13x0y0,b15x1y0,b3x0y0,b6x0y0,b8x1y0]
              ·obtain b15x0y0|b15x1y0|b15x2y0|b15x3y0:=bf
               ·exfalso;linarith only[aX,b14x1y0,b15x0y0]
               ·exfalso;linarith only[a16,am,a4,aB,aq,a8,b10x0y0,b13x0y0,b15x1y0]
               ·have aV:(xx/2)<=8\/9<=(xx/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aV
                ·have bm:c<=0\/1<=c:=by clear * - cn;omega
                 obtain b17x0y0|b17x1y0:=bm
                 ·have bo:d<= -139\/ -138<=d:=by clear * - cn;omega
                  obtain b18x0y0|b18x1y0:=bo
                  ·have aZ:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aZ
                   ·exfalso;linarith only[a1,a11,a16,aC,aJ,am,a4,aq,a7,a8,a9,b13x0y0,b19x0y0,b3x0y0,b6x0y0,b8x1y0]
                   ·have b7:e<=0\/1<=e:=by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=b7
                    ·exfalso;linarith only[a0,a11,a16,aL,am,aF,ap,ao,al,aK,b12x0y0,b17x0y0,b19x1y0,b20x0y0,b2x1y0,b7x1y0,b9x0y0]
                    ·exfalso;linarith only[a0,a11,a12,a16,av,am,aF,ap,ao,al,b12x0y0,b17x0y0,b18x0y0,b19x1y0,b20x1y0,b2x1y0,b7x1y0,b9x0y0]
                  ·have aZ:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
                   obtain b19x0y0|b19x1y0:=aZ
                   ·exfalso;linarith only[aG,aA,b15x2y0,b16x0y0,b19x0y0]
                   ·have b7:e<=0\/1<=e:=by clear * - cn;omega
                    obtain b20x0y0|b20x1y0:=b7
                    ·exfalso;linarith only[a0,a11,aL,am,aF,aI,aG,ap,ao,al,aK,b12x0y0,b17x0y0,b19x1y0,b20x0y0,b2x1y0,b7x1y0]
                    ·have bt:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
                     obtain b21x0y0|b21x1y0:=bt
                     ·exfalso;linarith only[a16,am,aI,a4,aq,a8,b21x0y0]
                     ·exfalso;linarith only[a0,a11,a12,a16,aJ,aF,aI,aG,al,b12x0y0,b17x0y0,b18x1y0,b19x1y0,b20x1y0,b21x1y0,b2x1y0,b3x0y0]
                 ·exfalso;linarith only[a1,a11,a16,a20,aC,aJ,am,a4,aq,a8,b10x0y0,b13x0y0,b17x1y0,b3x0y0,b6x0y0,b8x1y0]
                ·exfalso;linarith only[a16,a4,aB,aX,b10x0y0,b13x0y0,b16x1y0]
               ·have aV:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
                obtain b16x0y0|b16x1y0:=aV
                ·exfalso;linarith only[a16,a4,aB,aG,aA,b10x0y0,b13x0y0,b16x0y0]
                ·exfalso;linarith only[aG,aX,b14x1y0,b15x3y0,b16x1y0]
             ·have aM:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=aM
              ·exfalso;linarith only[av,am,aF,aG,ap,ao,b11x0y0,b14x0y0,b2x1y0,b7x1y0,b9x0y0]
              ·exfalso;linarith only[a11,a20,aC,av,am,b9,aI,aG,ap,ao,aq,al,a8,b12x0y0,b13x1y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
            ·have aR:(χ/2)<= -8\/ -7<=(χ/2):=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aR
             ·have aM:w<=31\/32<=w:=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=aM
              ·have aQ:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aQ
               ·exfalso;linarith only[a11,a12,a16,a2,av,am,a4,aG,aq,a7,a8,a9,b10x0y0,b12x1y0,b15x0y0,b2x1y0,b3x0y0,b8x1y0]
               ·exfalso;linarith only[a0,a11,aD,a2,am,a4,aG,ap,ao,aq,al,a7,a8,b14x0y0,b15x1y0,b2x1y0,b7x1y0,b8x1y0]
              ·exfalso;linarith only[a11,a16,a2,aC,av,a4,aG,a7,a8,a9,b10x0y0,b12x1y0,b13x0y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
             ·exfalso;linarith only[a11,a16,a2,aC,aJ,am,a4,aG,ap,ao,aq,al,a7,a8,b10x0y0,b12x1y0,b13x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
           ·have aU:((r-e)/2)<=15\/16<=((r-e)/2):=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aU
            ·exfalso;linarith only[a1,a11,a16,a2,aC,av,am,a4,aq,al,a7,a8,a9,b11x1y0,b12x0y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
            ·have aR:v<=0\/1<=v:=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aR
             ·have aM:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=aM
              ·have aQ:c<=0\/1<=c:=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aQ
               ·exfalso;linarith only[a11,a16,a2,aC,av,am,aF,aB,aG,aA,ap,ao,al,b10x0y0,b13x0y0,b14x0y0,b15x0y0,b2x1y0,b3x0y0,b6x0y0,b9x0y0]
               ·exfalso;linarith only[a1,a11,a16,a2,a20,aC,aw,aL,a4,aG,a8,b10x0y0,b14x0y0,b15x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
              ·have aQ:e<=0\/1<=e:=by clear * - cn;omega
               obtain b15x0y0|b15x1y0:=aQ
               ·exfalso;linarith only[a0,a11,a12,a16,a20,aL,aF,al,aK,a7,b10x0y0,b11x1y0,b13x0y0,b15x0y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
               ·exfalso;linarith only[a0,a11,a16,aY,a20,aC,av,aG,al,a8,b11x1y0,b12x1y0,b13x0y0,b14x1y0,b15x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
             ·have aM:(χ/2)<= -9\/ -8<=(χ/2):=by clear * - cn;omega
              obtain b14x0y0|b14x1y0:=aM
              ·exfalso;linarith only[a11,a12,a16,a2,av,am,a4,aG,aq,a7,a8,a9,b10x0y0,b13x1y0,b14x0y0,b2x1y0,b3x0y0,b8x1y0]
              ·exfalso;linarith only[a0,a11,a16,a20,aC,av,am,aO,aG,aq,al,a8,b11x1y0,b12x1y0,b13x1y0,b14x1y0,b2x1y0,b3x0y0,b6x0y0,b8x1y0]
          ·have aS:(xx/2)<=8\/9<=(xx/2):=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aS
           ·obtain b12x0y0|b12x1y0:=a15
            ·exfalso;linarith only[a0,a11,a16,a2,aC,aw,a3,am,aF,aA,ba,ap,ao,al,b10x1y0,b11x0y0,b12x0y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
            ·have aR:c<=0\/1<=c:=by clear * - cn;omega
             obtain b13x0y0|b13x1y0:=aR
             ·exfalso;linarith only[a0,a11,a16,aC,aw,aL,am,aF,a4,ap,ao,al,b10x1y0,b12x1y0,b13x0y0,b2x1y0,b6x0y0,b7x1y0,b9x0y0]
             ·exfalso;linarith only[a0,a1,a11,a20,aC,aw,av,am,a4,ap,ao,aq,al,a8,b13x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0]
           ·exfalso;linarith only[a0,a11,a2,a20,aC,aw,aL,am,aF,a4,aB,aX,ap,ao,al,b11x1y0,b2x1y0,b6x0y0,b7x1y0,b8x1y0,b9x0y0]
         ·exfalso;linarith only[a16,am,aI,a4,be,a8,b5x0y0,b9x1y0]
      ·obtain b7x0y0|b7x1y0:=aH
       ·exfalso;linarith only[a1,a16,a18,a2,am,a4,aq,a8,b5x0y0,b6x1y0,b7x0y0]
       ·exfalso;linarith only[a1,a11,a12,aD,a16,a18,a2,av,am,a4,ap,ao,aq,al,a8,b2x1y0,b3x0y0,b5x0y0,b6x1y0,b7x1y0]
     ·have y6:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
      obtain b6x0y0|b6x1y0:=y6
      ·obtain b7x0y0|b7x1y0:=aH
       ·exfalso;linarith only[a0,a11,a12,aN,a2,aw,aJ,am,a4,aB,aA,ap,ao,aq,al,a8,b2x1y0,b7x0y0]
       ·have y8:((e+u)/8)<=1\/2<=((e+u)/8):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a11,aY,a2,a20,aC,aJ,a3,am,aB,aA,ap,ao,aq,al,a8,b2x1y0,b4x0y0,b7x1y0,b8x0y0]
        ·obtain b9x0y0|b9x1y0:=a15
         ·exfalso;linarith only[a0,a11,a12,a16,a2,aw,aL,am,aF,a4,ap,ao,al,b2x1y0,b5x1y0,b6x0y0,b8x1y0,b9x0y0]
         ·have aP:c<=2\/3<=c:=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aP
          ·exfalso;linarith only[a0,a11,a16,aC,aw,aL,am,aF,a4,ap,ao,al,b10x0y0,b2x1y0,b4x0y0,b5x1y0,b6x0y0,b8x1y0,b9x1y0]
          ·exfalso;linarith only[a0,a1,a11,a20,aC,aw,av,am,a4,ap,ao,aq,al,a8,b10x1y0,b2x1y0,b4x0y0,b7x1y0,b8x1y0]
      ·exfalso;linarith only[a0,a11,a16,aY,a2,aC,aJ,a3,aF,aI,aB,aA,ao,al,b2x1y0,b3x0y0,b4x0y0,b5x1y0,b6x1y0]
    ·have y5:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
     obtain b5x0y0|b5x1y0:=y5
     ·obtain b6x0y0|b6x1y0:=a15
      ·exfalso;linarith only[a18,b4x1y0,b6x0y0]
      ·obtain b7x0y0|b7x1y0:=aH
       ·exfalso;linarith only[a0,a11,a12,aN,aw,av,a3,am,aB,aA,ap,ao,aq,al,a8,b2x1y0,b6x1y0,b7x0y0]
       ·have y8:((e+u)/8)<=0\/1<=((e+u)/8):=by clear * - cn;omega
        obtain b8x0y0|b8x1y0:=y8
        ·exfalso;linarith only[a0,a1,a11,a12,aD,aw,av,a3,am,aB,aA,ap,ao,aq,al,a8,b2x1y0,b7x1y0,b8x0y0]
        ·have y9:((r-e)/2)<=23\/24<=((r-e)/2):=by clear * - cn;omega
         obtain b9x0y0|b9x1y0:=y9
         ·have aP:((e+u)/8)<=1\/2<=((e+u)/8):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aP
          ·have aS:e<=0\/1<=e:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aS
           ·exfalso;linarith only[a1,a11,a12,aD,a16,a18,av,am,b9,ap,ao,aq,al,a8,b10x0y0,b11x0y0,b2x1y0,b4x1y0,b7x1y0,b9x0y0]
           ·have aU:i<=0\/1<=i:=by clear * - cn;omega
            obtain b12x0y0|b12x1y0:=aU
            ·exfalso;linarith only[a1,a11,a12,aD,a16,a18,aJ,am,a4,aq,a8,b10x0y0,b12x0y0,b4x1y0,b7x1y0,b9x0y0]
            ·exfalso;linarith only[a1,a11,a12,aD,a16,av,am,aB,aA,ap,ao,aq,al,a8,b10x0y0,b11x1y0,b12x1y0,b2x1y0,b7x1y0,b9x0y0]
          ·exfalso;linarith only[a0,a1,a10,a11,a12,aD,a18,aw,av,am,a4,ap,ao,al,a8,b10x1y0,b2x1y0,b4x1y0,b7x1y0]
         ·have aP:(c/2)<=2\/3<=(c/2):=by clear * - cn;omega
          obtain b10x0y0|b10x1y0:=aP
          ·have aS:e<=0\/1<=e:=by clear * - cn;omega
           obtain b11x0y0|b11x1y0:=aS
           ·exfalso;linarith only[a0,a11,a16,a20,aC,aw,aL,am,aF,ap,ao,al,b10x0y0,b11x0y0,b2x1y0,b5x0y0,b6x1y0,b7x1y0,b8x1y0,b9x1y0]
           ·exfalso;linarith only[a0,a11,a16,a20,aC,aw,av,am,aF,aB,aA,ap,ao,al,b10x0y0,b11x1y0,b2x1y0,b5x0y0,b6x1y0,b7x1y0,b9x1y0]
          ·exfalso;linarith only[a0,a1,a11,a12,aD,a18,aw,av,am,a4,ap,ao,aq,al,a8,b10x1y0,b2x1y0,b7x1y0,b8x1y0]
     ·obtain b6x0y0|b6x1y0:=a15
      ·exfalso;linarith only[a18,b4x1y0,b6x0y0]
      ·obtain b7x0y0|b7x1y0:=aH
       ·exfalso;linarith only[a0,a11,a12,aN,aw,aJ,am,a4,aB,aA,be,ao,al,a8,b2x1y0,b5x1y0,b6x1y0,b7x0y0]
       ·exfalso;linarith only[a0,a1,a10,a11,a12,aD,a18,aw,av,a3,aB,aA,ao,al,a8,b2x1y0,b4x1y0,b5x1y0,b7x1y0]
   ·obtain b4x0y0|b4x1y0:=aH
    ·exfalso;linarith only[a0,a11,a12,a2,aw,aL,am,a4,ap,ao,aq,al,a8,a9,b2x1y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a1,a11,a12,aD,aw,av,am,aI,a4,ap,ao,al,a7,a8,b2x1y0,b3x1y0,b4x1y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a12,a2,aw,av,a3,am,aI,aT,aA,ap,ao,aq,a6,al,a7,a8,b2x2y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=aH
    ·exfalso;linarith only[a0,a12,aD,aw,av,a3,am,aT,aA,a5,ap,ao,aq,a6,al,a8,b2x2y0,b3x1y0,b4x0y0]
    ·exfalso;linarith only[a0,a10,a12,aD,aw,av,a3,am,aT,aA,ap,ao,aq,al,aK,a8,b2x2y0,b3x1y0,b4x1y0]
 ·obtain b2x0y0|b2x1y0|b2x2y0|b2x3y0|b2x4y0:=bj
  ·obtain b3x0y0|b3x1y0:=aH
   ·exfalso;linarith only[a0,a11,a12,aN,a2,aw,av,am,aO,aB,aA,ap,ao,aq,al,a8,b2x0y0,b3x0y0]
   ·exfalso;linarith only[a0,a1,a11,a12,aD,aw,av,am,aO,aB,aA,ap,ao,aq,al,a8,b1x1y0,b2x0y0,b3x1y0]
  ·obtain b3x0y0|b3x1y0:=a15
   ·exfalso;linarith only[a0,a12,a2,aw,av,a3,am,aB,aA,ap,ao,aq,a6,al,a8,b1x1y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=aH
    ·obtain b5x0y0|b5x1y0:=a_
     ·exfalso;linarith only[a0,a11,a12,aN,aw,av,a3,am,aB,aA,ap,ao,aq,al,a8,b3x1y0,b4x0y0,b5x0y0]
     ·exfalso;linarith only[a0,a12,aN,aw,av,a3,am,aB,aA,ap,ao,aq,al,a8,b2x1y0,b3x1y0,b4x0y0,b5x1y0]
    ·exfalso;linarith only[b2x1y0,b4x1y0]
  ·obtain b3x0y0|b3x1y0:=a_
   ·exfalso;linarith only[a0,a1,a11,a12,aD,aw,av,a3,am,aB,aA,ap,ao,aq,al,a8,b1x1y0,b2x2y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a12,aD,a2,aw,av,am,aO,ap,ao,aq,al,aK,a8,b2x2y0,b3x1y0]
  ·have y3:(((g-z)/32)/2)<=0\/1<=(((g-z)/32)/2):=by clear * - cn;omega
   obtain b3x0y0|b3x1y0:=y3
   ·exfalso;linarith only[am,aF,ap,b2x3y0,b3x0y0]
   ·obtain b4x0y0|b4x1y0:=a_
    ·obtain b5x0y0|b5x1y0:=aH
     ·exfalso;linarith only[a0,a11,a12,aN,a2,aw,av,aO,aB,aA,ao,al,a8,b2x3y0,b3x1y0,b4x0y0,b5x0y0]
     ·exfalso;linarith only[a0,a1,a11,a12,aD,aw,av,aO,aB,aA,a5,ao,al,a7,a8,b3x1y0,b4x0y0,b5x1y0]
    ·obtain b5x0y0|b5x1y0:=aH
     ·exfalso;linarith only[a0,a12,aD,a2,aw,av,b9,ao,a6,al,a8,b1x1y0,b2x3y0,b3x1y0,b4x1y0,b5x0y0]
     ·exfalso;linarith only[a0,a10,a12,aD,a2,aw,av,aO,ao,al,aK,a8,b2x3y0,b3x1y0,b4x1y0,b5x1y0]
  ·obtain b3x0y0|b3x1y0:=aH
   ·exfalso;linarith only[a0,a12,aN,a2,aw,av,am,a4,ap,ao,aq,a6,al,a8,b2x4y0,b3x0y0]
   ·exfalso;linarith only[a0,a10,a12,aD,a2,aw,av,am,a4,ap,ao,aq,al,aK,a8,b2x4y0,b3x1y0]
theorem Kcx (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (pay:2229*((g-z)/32-((g-z)/32)%2+2*(z/32))-200*((e+u)%8)<=d)
 (near:u=0->0<n->0<g->(n+e)%8<=1/\
  2229*((g-z)/32-((g-z)/32)%2+2*(z/32))+800*((n+e)/8-((n+e)/8)%2)-200*e<=d)
 (cuts:ush i r e w g a z u D χ) :
 1946*c<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 have ii:=ft.st.ii
 have cs:=ft.cases
 have ord:=ft.ord
 simp only [pow_zero,one_mul,cond_true] at cs ord
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 · exact ai ft tw nd no ca cn ck cw cr cv mid strong pay near cuts g0 wi zero z3 zl
 have gp:0<g:=by omega
 have al:=aj ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 · by_cases away:2*g+3*c<=r+i\/a+2*g<=w+r
   · by_cases wi:w<=r+i
     · exact ak ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve gr far fd wi wc away
     have wm:=wf.resolve_left wi
     have wp:5*w<=4*g+4*r-2*e+5*i+2:=by
      have ml:=mid.large
      have en:=ft.st.en
      clear * - ml gr wi ge en
      omega
     exact ab ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have lo:=(nd un np gp).1
   exact al (by clear * - un ord zz;omega) (by clear * - gr ii lo np;omega) (by clear * - ge gr;omega) un np
 · exact al kn lg vr un np
 · exact ab ft tw nd no ca cn ck cw cr cv mid strong pay near cuts ge zz ve wm wp
end ProximityPrize.SubmissionBinaryLower.T60
