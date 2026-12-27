import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS202_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 29 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 v8)) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 10 (b 8 (l (L z0 (d z1 v6))) (b 9 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 12 (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5)))) (b 13 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v21))))))) (b 21 (b 17 (b 15 (l (L z0 v22)) (b 16 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v21))) (l (L z0 v23)))) (b 19 (b 18 (l (L z0 v9)) (l (L z0 (a (g v4) v24)))) (b 20 (l (L z0 (a v4 v24))) (l (L z0 (a (a v0 (m 3 v7)) v12)))))) (b 25 (b 23 (b 22 (l (A (L z0 (a (g v1) (m 2 v7))) (L z0 (a (d (a (d (g v1) v5) (m 2 v7)) (m 2 v14)) (m 2 v16))))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16))))) (b 24 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v23)) (L z0 (d (d (g v2) v12) v22))))))) (b 27 (b 26 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v22))))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17))))) (b 28 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18))))))))) (b 43 (b 36 (b 32 (b 30 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19))) (b 31 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v20))) (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))))) (b 34 (b 33 (l (A (L z0 (g v17)) (L z0 (g v18)))) (l (L z0 (d v19 v20)))) (b 35 (l (L z0 (d (a (a z1 v9) v13) v14))) (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v17) v18) v20)))))) (b 39 (b 37 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v24)))) (b 38 (l (L z0 (d z1 v25))) (l (L z0 (a (d (a v9 v13) v14) v25))))) (b 41 (b 40 (l (L z0 (d z1 v26))) (l (L z0 (a (a (d (a v9 v13) v14) v20) v26)))) (b 42 (l (A (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v26))) (L z0 (d (d v0 (m 2 v6)) (m 2 v26))))) (l (L z0 (d (a v9 v14) v25))))))) (b 50 (b 46 (b 44 (l (A (L z0 (g v22)) (L z0 (a (g z1) v22)))) (b 45 (l (A (L z0 (d (d (d (d (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v12))) (L z0 (a (a (a v0 (m 2 v5)) (m 4 v7)) (m 2 v12))))) (l (A (L z0 (a (a (d (a (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v25))) (L z0 (d (d (a (d (a v0 (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v25))))))) (b 48 (b 47 (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v24) v10) (m 2 (a v13 (m 2 v9)))))) (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v24)) (m 8 v10)) v12) (m 24 v13))))) (b 49 (l (L z0 (d z1 v7))) (l (A (L z0 (a (g v0) (n 2))) (L z0 (d v0 (n 4)))))))) (b 54 (b 52 (b 51 (l (A (L z0 (d (g v4) z1)) (L z0 v4))) (l (L z0 (a (a (d v27 v10) v12) v28)))) (b 53 (l (L z0 (d (n 4) v28))) (l (A (L z0 (d (g (n 4)) (d (d v10 v12) v28))) (L z0 (d (d (d v10 v12) v28) z0)))))) (b 56 (b 55 (l (A (L z0 (g v28)) (L z0 (d v28 (n 4))))) (l (L z0 (d v27 z0)))) (b 57 (l (A (L z0 (d v27 (n 8))) (L z0 (a (d (n 4) v10) v12)))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v24)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v27)) z0))))))))
def _p:IntSum67.Proof:=(s 41 (s 44 (u 13 9 0xc0e60f306a89c858605214a851c60) (s 32 (u 25 24 0x1ef2070cc1098acc885a7a4062b321d07910e032b86c2bc4721e4223027410033c87806e44c384a2701b915054e0b025f40ab642010e12148e0884411c45c2bc23706791100788bc136416) (u 24 24 0x1b240e0dcc2629c442c7840629c43a1094380d54361514721aa4460680400f243c02544c2f444e02545414a0580fe40ab3d40217a05232642212e45c2a246e08a44401445e033c24))) (s 24 (s 32 (u 26 20 0x123121e704000d33098e5bc0889f10180b241e02c90682c84724a540c008e040011d0d0ac04501d23030f0f402158014814c45c2c690a059046e2b010f800645e) (u 21 22 0x6891054000ca131f10224080c014120320f0090e00185c0641a0c2392900c0080805c4501ea06003041088042e0520722e1810a0608dc5c43e)) (s 24 (s 32 (u 27 21 0x1ac483399800153b0983f0204129542081c880c03d707807ae0d03d6472252a06025b810025ba1a0d2845013ef8185b3900834a029015f45c1e6a8501eb11b869421f002345e) (u 20 25 0x844857c00104140cc086842022442904062243a01c120bc1e1443811c2e0bc1a0c47268030280403c4502c40c544021e052224220e4281846e1a43e1a416)) (s 25 (u 21 24 0x618192390004084c1040838a21421018e287414c122e20e0530b82c8e45c03023a1e0a9140368181e44c0f22a21d0082a0a47142203a2e1090a0588dc0145e) (s 32 (s 50 (u 20 26 0xf0320c426264081d4420342c4e4061d43a3641e3641a064723c0300304001c341c43c014500f404064104f4180b40a12402008523a42237428b60640c46e1d444) (s 56 (u 23 24 0x3cb8003e90987a6041fe442ed080c7f90e91d20e124c1e2498342591c91d0180300400308687f90f0282053a24027f88448810a03523306a4681840e07f91100522f023416) (s 53 (u 22 22 0x8730007f41418109817c08c610191441c0430787f42e043068424724500c0d84502ad031954021b01481545c0690a1ff4687fc1a88446e3610f80345e) (s 44 (s 49 (u 18 26 0xc0c8440e11098a442050b1e406290e8841c09078241a091c940300c1001c34290f034043616064025108a94282018be064111984468291121416) (u 14 9 0x3400901941e506904030d1058618a070)) (s 54 (u 20 23 0x314000ec2608408084428c4060843a1b41c04438044360d4721b030084461d44c1d454160580240a5d402084220245c1a4661a06c0145e04c24) (s 49 (u 19 24 0x58902d0003204234429080c8d0ea0a0e034380686c1d1ca0818064463a878541605e052440280844750a028310d06a1a0d8391b8ea2206c24) (u 19 23 0x9123e2000b40e50885d9019421d4c41c108e5300c0582005c345087819060d82c0340a488054108934310e4661c8d0091b942220a424))))))) (s 43 (s 50 (u 14 8 0x20c8c1e3068c043041418815b064) (s 45 (s 21 (u 20 25 0x2d02a10426064082e4421e4062e43a5041c2543810c36084725003021446290400643c074501c44a0940a184020385212422424288a0641046e0e05a41416) (s 44 (u 15 15 0x40c841524424874907861c241a208090f0a02405640b090892141416) (u 21 26 0xf06401c4877e001c70507905431c261020432110a8880cc843a76a0e09f0e0368e50b030278202190f0848a007c0406e061151308a8a8578582d201084149908443646e))) (u 18 21 0x264001109824085910b0406590e9441c111c94030550f014502d130340a610080852b1088445c390a04064211b8585a))) (u 19 24 0x58902b00026130ac084c88521019321d12c1e088704b06832393703010080990f1b82b09c0a42805110893a1402466048d0291b8f22207416)))))))
end _IS202_0
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part0 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 25 (.branch 23 (.branch 22 (.leaf y) (.leaf g₁)) (.branch 24 (.leaf zd) (.leaf P))) (.branch 27 (.branch 26 (.leaf rA) (.leaf rB)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  _IS202_0._t
  _IS202_0._p
  ⟨⟨⟨⟨⟨M,⟨j4,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨b0,⟨b1,a1⟩⟩,⟨⟨n,x⟩,⟨rowX63,p⟩⟩⟩,⟨⟨⟨V,a3⟩,⟨b8,c⟩⟩,⟨⟨A,c7⟩,⟨b7,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨a8,⟨c8,r⟩⟩,⟨⟨c6,a2⟩,⟨q,c0⟩⟩⟩,⟨⟨F,⟨d7,d2⟩⟩,⟨⟨e0,c9⟩,⟨m6,e9⟩⟩⟩⟩,⟨⟨⟨g1,⟨g5,q4⟩⟩,⟨⟨old62,score62⟩,⟨plusaug20,plusaug96⟩⟩⟩,⟨⟨⟨plusintD,plusrcap⟩,⟨plusrhi,plusrootb156⟩⟩,⟨⟨plusrpair,plusrr4⟩,⟨plusrr8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS202_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 23 (b 11 (b 5 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 (a (g v7) v15))) (b 4 (l (L z0 v11)) (l (L z0 v3))))) (b 8 (b 6 (l (L z0 (d v3 v6))) (b 7 (l (L z0 (d z1 v6))) (l (L z0 v16)))) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (b 10 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5))))))) (b 17 (b 14 (b 12 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 13 (l (L z0 (d z1 v21))) (l (L z0 v22)))) (b 15 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v21))) (b 16 (l (L z0 v14)) (l (L z0 v23))))) (b 20 (b 18 (l (L z0 (a (g v4) v24))) (b 19 (l (L z0 (a v4 v24))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 21 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (b 22 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v23)) (L z0 (d (d (g v2) v12) v22))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17))))))))) (b 35 (b 29 (b 26 (b 24 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (b 25 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19))) (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))))) (b 27 (l (L z0 (a (g v18) v19))) (b 28 (l (L z0 (a (d (a (a z1 v9) v13) v14) v20))) (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v17) v18) v20)))))) (b 32 (b 30 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v24)))) (b 31 (l (L z0 (a (d (a v9 v13) v14) v25))) (l (L z0 (d z1 v26))))) (b 33 (l (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v26)))) (b 34 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (L z0 (d (a v9 v14) v25))))))) (b 41 (b 38 (b 36 (l (A (L z0 (d (d (d (d (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v12))) (L z0 (a (a (a v0 (m 2 v5)) (m 4 v7)) (m 2 v12))))) (b 37 (l (A (L z0 (d (d (d (g v0) (m 2 v5)) (m 4 v7)) (m 2 v10))) (L z0 (a (a (a (a (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v10))))) (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v24) v10) (m 2 (a v13 (m 2 v9)))))))) (b 39 (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v24)) (m 8 v10)) v12) (m 24 v13)))) (b 40 (l (L z0 (d z1 v7))) (l (A (L z0 (g v15)) (A (L z0 (d v22 z1)) (L z0 (a (g v5) (m 2 v4))))))))) (b 44 (b 42 (l (L z0 (a (a (d v27 v10) v12) v28))) (b 43 (l (L z0 (d (n 4) v28))) (l (A (L z0 (d (g (n 4)) (d (d v10 v12) v28))) (L z0 (d (d (d v10 v12) v28) z0)))))) (b 45 (l (A (L z0 (g v28)) (L z0 (d v28 (n 4))))) (b 46 (l (L z0 (d v27 z0))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v24)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v27)) z0))))))))
def _p:IntSum67.Proof:=(s 35 (u 13 9 0xc0c60e306287c846605310284dc4e) (s 36 (u 23 23 0x3690001c20607cc24142869fe901850a180a142e0a185831517050a1c0a843c1b287c2a11109a4230a98480fe815a7d008366200d044a3148b42850c80522600bc22) (s 43 (u 24 24 0x14a40c0c2c24068434ad84060684300d542e0da41e0a142c11d45c1424380e343c28c43e0e34441160480fe40a9694021464400c644a3f84543f805623a45a14243201444c04dc22) (s 44 (u 23 24 0x1aa86c1e903048a12072434fa880c1c90c03921703942c1748b81c90e03da1e1c143e0f68881c81181cc2410340abdc804383100052131744522e80b051d0c80a22607f422) (s 21 (u 18 23 0x443a110001c120b0a0c4061f040f42e3d0b0645cd00a9e43807039e43e0611a640aa9008f4406d098605618160c45a790c8d414) (s 21 (u 19 21 0x243a1a86c2903032124c420c080c2117260151b43c2e87c6d1108c231b40a488042f101b21339056720b0411686a1904422) (s 40 (u 17 21 0xc3a521b4103368081c24c2034d06848b9302ad21f04119b81494026a206d09b60a02056102c1116948641422) (s 40 (u 18 21 0x143a210d8540cc1018445c980a8c43c350f834163111098463d02924021b101b4260d13a6050211488454210c85422) (s 33 (u 17 21 0x54360e09110201850c406520d05171405570420a1f1c11868143402062005099c0a01056082c09168a8642422) (u 19 21 0xb4362e81969018e60d07c5c39054f6108761e2243e1d8883d0297601114405684c231387a290f4541686403130a20a0cc22))))))))))
end _IS202_1
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part1 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (a3:0≤ -2*l+4*i+3*m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (a2:0≤ -yr+uu)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (m6:0≤ -4-k+2*z+2*rB)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 25 (.branch 23 (.branch 22 (.leaf y) (.leaf g₁)) (.branch 24 (.leaf zd) (.leaf P))) (.branch 27 (.branch 26 (.leaf rA) (.leaf rB)) (.branch 28 (.leaf Pay) (.leaf rem67))))))
  _IS202_1._t
  _IS202_1._p
  ⟨⟨⟨⟨⟨M,j4⟩,⟨U,⟨a4,a0⟩⟩⟩,⟨⟨j,⟨N,d4⟩⟩,⟨a9,⟨Q,w⟩⟩⟩⟩,⟨⟨⟨e2,⟨b9,b0⟩⟩,⟨b1,⟨b3,a1⟩⟩⟩,⟨⟨x,⟨rowX63,p⟩⟩,⟨a3,⟨c,b7⟩⟩⟩⟩⟩,⟨⟨⟨⟨b2,⟨a8,r⟩⟩,⟨a2,⟨K,c0⟩⟩⟩,⟨⟨F,⟨d2,e0⟩⟩,⟨m6,⟨c2,e9⟩⟩⟩⟩,⟨⟨⟨g5,⟨g8,old62⟩⟩,⟨score62,⟨plusaug20,plusaug42⟩⟩⟩,⟨⟨plusrcap,⟨plusrhi,plusrootb156⟩⟩,⟨plusrpair,⟨plusrr4,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS202_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 (d z1 v15))) (l (L z0 v11)))) (b 6 (b 5 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3))) (b 7 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 12 (b 10 (b 9 (l (L z0 (d z1 v6))) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16)))) (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5))))) (b 14 (b 13 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v21)))) (b 15 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v21))) (l (L z0 v9)))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 (a (g v4) v23))) (l (L z0 (a v4 v23)))) (b 19 (l (A (L z0 (a (d (a v7 v10) v14) v23)) (L z0 (a (d (d (a (a (d (a (n 2) (m 2 v3)) (m 2 v5)) (m 2 v7)) (m 4 v10)) v16) (m 2 v21)) (m 4 v23))))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 22 (b 21 (l (A (L z0 (a (g v1) (m 2 v7))) (L z0 (a (d (a (d (g v1) v5) (m 2 v7)) (m 2 v14)) (m 2 v16))))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16))))) (b 23 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (L z0 (d (d (g v2) v12) v22)))))) (b 28 (b 26 (b 25 (l (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v22)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17))))) (b 27 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))))) (b 30 (b 29 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19)))) (b 31 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))) (b 32 (l (L z0 (d v17 v18))) (l (A (L z0 (a (g v17) v18)) (L z0 v18))))))))) (b 49 (b 41 (b 37 (b 35 (b 34 (l (A (L z0 (g v17)) (L z0 (g v18)))) (l (L z0 (a (g v18) v19)))) (b 36 (l (L z0 (d (a (a z1 v9) v13) v14))) (l (L z0 (a (d (a (a z1 v9) v13) v14) v20))))) (b 39 (b 38 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v23)))) (l (L z0 (d z1 v24)))) (b 40 (l (L z0 (a (d (a v9 v13) v14) v24))) (l (L z0 (a (a (d (a v9 v13) v14) v20) v25)))))) (b 45 (b 43 (b 42 (l (L z0 (d (d v0 (m 2 v6)) (m 2 v25)))) (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6))))) (b 44 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (L z0 (d (a v9 v14) v24))))) (b 47 (b 46 (l (A (L z0 (g v22)) (L z0 (a (g z1) v22)))) (l (L z0 (d (d (d (d (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v12))))) (b 48 (l (L z0 (a (a (a (a (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v10)))) (l (A (L z0 (a (a (d (a (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v24))) (L z0 (d (d (a (d (a v0 (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v24))))))))) (b 57 (b 53 (b 51 (b 50 (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v23) v10) (m 2 (a v13 (m 2 v9)))))) (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v23)) (m 8 v10)) v12) (m 24 v13))))) (b 52 (l (L z0 (d z1 v7))) (l (A (L z0 (d (a v0 (m 2 v7)) (n 4))) (L z0 (d (n 2) v16)))))) (b 55 (b 54 (l (A (L z0 (d (a v0 (m 2 v7)) (n 6))) (L z0 (d (n 4) v16)))) (l (A (L z0 (a (g v14) z1)) (L z0 (d v14 (n 2)))))) (b 56 (l (A (L z0 (a (g v0) (n 2))) (L z0 (d v0 (n 4))))) (l (A (L z0 (d (d v23 v4) (m 2 v14))) (L z0 (d (d v23 v4) (m 2 v22)))))))) (b 61 (b 59 (b 58 (l (A (L z0 (d (n 2) (d v23 v4))) (L z0 (d (d v23 v4) (n 4))))) (l (A (L z0 (d (n 4) (d v23 v4))) (L z0 (d (d v23 v4) (n 6)))))) (b 60 (l (A (L z0 (d (g v4) z1)) (L z0 v4))) (l (A (L z0 (g v0)) (L z0 (d v0 (n 2))))))) (b 63 (b 62 (l (L z0 (a (a (d v26 v10) v12) v27))) (l (L z0 (d (n 4) v27)))) (b 64 (l (L z0 (d v26 z0))) (b 65 (l (A (L z0 (d v26 (n 8))) (L z0 (a (d (n 4) v10) v12)))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v23)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v26)) z0)))))))))
def c:=u 25 20 0x3082001fc91103158551704063f921d127f0487f286c17448209120c0db51701100a8bdc4021c220f0e241aadd80d822007417423f124020070888c028464
def e:=u 21 22 0xa8940e4103022203b0a81880c6043a196090c10d80e858014822082b015138818b81105410a01029078520d52006c0683a0091f84a10002860
def f:=u 16 24 0x2028140a3444c406343a14361482a42e1040544ce05a545e240c34024426406a286e20705076247a247c508054462860
def h:=u 14 11 0x1828902b444d0ea41c70da41a9171426c1a1078
def i:=u 14 8 0x901941c506904230c945c61a2080
def _p:IntSum67.Proof:=(s 20 (s 59 (u 15 13 0x102848109028a22143a483850d861a241a68303170a1f6076) (u 16 18 0x240058287444743a6c3634341482345c9402141e643e24621426e076247a247c14466c16)) (s 32 (s 45 (u 18 27 0x13430111210400110409828511122406510e8b41c1f0d8b41a09209442e141002c324d013805a4317064021907a5426111e8447c19118443c390584420) (s 60 (u 16 24 0xc300c380c14082824226c0ae4061482a42e10400c3254500c04340e805a0c5c0c5e34022c52f426ac668878247e543c) (s 52 (s 56 (u 18 24 0x110c0444831000202825112a406250e82482510b89040130c8440405060405a11030640219078f4261e1a04070111e8447c19118443c) (s 64 (s 43 (s 57 (u 18 25 0x1343041121b4000d040982845113c406450e85c361120a842e3815860400d0c9340415030c4021107a7426481c0a072202004446410f02416) (u 20 26 0x234302644849400118280b40a25444e44062543a0841c03c360841a0e4828c42e1e0400f432234041c40c2a4022041e8d4261c0721247a1247c0a080204462643c)) (u 18 25 0x443011120c400080a0544489018543a09209442e3815850400b0c84404301681c5c110306402190796426101c0447a111f06446110f06416)) (u 18 22 0x90e0c4000d11264060d0e82482510b870400f0c8541870168545e110306402290787426261a04070111e8447c38200a446))) h))) (s 60 (u 15 10 0x1204140a18684100a2e145e287c909a2332878) (s 52 (s 56 (s 55 (u 17 22 0xa8602828320531113080cc43a061b0920a885cb0402a021b170e8bc440c32012907ba84d14665c37101c088fca446) (s 45 (u 23 24 0x182860589000304141f2c448b880c7cb0e811e0e099c360478341752085fc200c140404481cc101683122e02dc5e5ee8043850781de130880701748fc38511805232078c16) (s 64 (s 48 (u 26 23 0x72440a27e9113b1040627e90e8601c1c0fe50d8601c1a13b1208208040039703839144c0c97062a3dc0213590784f0c6211c1098396070140b1e8502c7c13562008674460722180043c64) (u 25 22 0xc038001b6c0a254a224ec10189528741534360d2241080c10009981c17b44e08660c385300889083c1a5c62012a1304c81c03578f41abc7c0ce440054911817b0c0016c64)) (s 43 (s 33 i (s 57 (s 53 (s 48 (s 18 (u 15 12 0x488830a921d1c12286d0091a2e306a40e181ca0402416) (u 21 24 0x3522205b0aa1080c6a43a1c20905d0706a86c164821121702e090628982205a0de2e2890081a83c5406a4f4382aa1c8588f42c47c0c8400f9118310c002464)) (u 22 25 0x234300f11283040ad4d1105342a4e101b5343a3590497c4360692088c42ec301585b04008d0100840e20913949c5c6d90090441e22a1ab01070e041c83447a0d11f041060)) (u 14 12 0x40a140ad11343a50d9040717145e81a886e41c1072)) (s 48 (u 23 23 0xf50c00f61c01e828f9080c299209f8a1703d04007a808a591307920c2fd05a66b8bc2c9031a12010c74261bf0dc4a41c8a623d14c47c8de100a59118a5830007464) (s 53 (s 54 (s 42 (s 58 e c) (u 26 22 0x2c790010c4444045b0ab45040643110e8343c1213650d845c4821c4810071240e0d9906005445e15e81523944022a31079a5806c19801c803447a00d11f088447e2a31118078464)) (u 22 25 0x43430f7f000434100860a01c444d810181c43a0390d84848262b0b843404451138394181fa16839c5e60100a2841e2881aa4f06c1fa1c89047a2411f1fb08022818003c64)) (u 17 23 0xb0c1580060282e0549111880d243a2a1b05209485c8040160215138e8b83c5e12060d009483ca4264c35081c048fc2860))))) (u 22 22 0x3110003a44401b0aa104060e90e813c120750d82c4821110b98c0561f11387c4581101681a45c5110085a4261101c05847a1611f03808001119098416))))) (s 64 (s 48 (u 22 25 0x3f43007e0a02040a1ad112884061ad0e85741c0c70d85741a0d9208b442e0201003f4041291302440c5e90083441e121188eb4260901c03647a0d91f0360801f911825060) (u 20 24 0x15430574000a8280140a37444d84063743a10c36124823c42e16040154040e44e0c40c7e4023841e184623b4260c0701247a1247c120801c44607060)) (s 59 (u 19 25 0x7430070503102852221840614874310700e1b0c41a04904510b838200740456830311782206064021483c181a020385a076088f4111f070400a446) (s 33 i (s 45 (s 48 (u 17 23 0x1d0c070509444c203250e928385c364a0d092084084740412267016948b9240222313509888f4447c10400911820c06416) (s 18 (u 21 26 0x9e860de40013c142991121080ca643a0420e0bf0d810834164821121711c100440484f4041f227468168928b8a24023e20f129098348f41a47c0923f07c180048c849416) (u 24 26 0x2b04307744000404101798285174447b040651743a0f241c189c3606c41a0a448220c42e2040400430242b040421444e8b405a2a545c42c40242841e37b42614847a14847c10a06000c46425c416))) (s 43 (s 54 (s 55 (u 15 10 0xa05144428744100e2e145e484d1199036186e) (s 48 (s 53 (s 18 (u 22 25 0x114303351102742a841018cd43a1910485e4360b12084442e02815811040110090114041211301a45805b1714440221e1aa2a06c1411e85047c0211f87c4460c418004464) (u 23 24 0x4348881870aa2e20321a43a2058241110707e21b05d4820440800880901120708144c0608b02cf1717ba0111306ac8c0d80241d85ba3d0b747c0068fc3851182c43000a464)) f) (s 42 (s 53 (s 58 e c) (u 20 24 0xe4303a8284040abb44430406bb43a36c36044822842e080564e0400e4041444e6145c3c45e0840c0c4022841e3f4266706a6c06c080700847e0a060)) (u 20 23 0x244a4444405c2a244064443a10c1210436034821a42ec5056240402440e0f44e5c4181a05a0f45c16c5e28054154021e41e8c06c0647e07860)))) (s 48 (s 55 (u 15 20 0x282820a32030c82a85dc168e2f140c3804b079213186870d861b8838287628f451f20402c46) (s 53 (u 17 24 0xa180d040882828289203050d83904f42e102105010c899105a462f13008383c406a44360c1c0b0ec347a1a3e48200f88c3060) f)) (u 17 20 0x8200090502050c4060a41290b8a89ce05a062f090306804a41e2213301b040e05076123d091f101002860))) (u 19 21 0x18c000888909018221d024360b904230b98c2b0bc4e178b06616946010441e1084c221c05a3d0b47c0e10011118063213416))))))) h))))
end _IS202_2
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part2 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b1:0≤ -a+2*o+i+y)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 24 (.branch 22 (.leaf y) (.branch 23 (.leaf g₁) (.leaf P))) (.branch 26 (.branch 25 (.leaf rA) (.leaf rB)) (.branch 27 (.leaf Pay) (.leaf rem67))))))
  _IS202_2._t
  _IS202_2._p
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨d0,a4⟩⟩,⟨⟨W,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨⟨N,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b1,n⟩⟩⟩⟩,⟨⟨⟨⟨x,rowX63⟩,⟨c5,p⟩⟩,⟨⟨V,a3⟩,⟨b8,c⟩⟩⟩,⟨⟨⟨A,c7⟩,⟨b7,b2⟩⟩,⟨⟨B,a8⟩,⟨r,⟨n3,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c6,a2⟩,⟨q,K⟩⟩,⟨⟨F,d7⟩,⟨d2,c9⟩⟩⟩,⟨⟨⟨m6,h5⟩,⟨c2,e9⟩⟩,⟨⟨g1,g5⟩,⟨g8,q4⟩⟩⟩⟩,⟨⟨⟨⟨old62,score62⟩,⟨plusaug20,plusaug32⟩⟩,⟨⟨plusaug33,plusaug75⟩,⟨plusaug96,pluscross67⟩⟩⟩,⟨⟨⟨pluseq67b23,pluseq67b27⟩,⟨plusintD,plusparK2⟩⟩,⟨⟨plusrcap,plusrhi⟩,⟨plusrr4,⟨plusrr8,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS202_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 31 (b 15 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 v8)) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 6 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 11 (b 9 (b 8 (l (L z0 v6)) (l (L z0 (d z1 v6)))) (b 10 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 13 (b 12 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5)))) (b 14 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v20))))))) (b 23 (b 19 (b 17 (b 16 (l (L z0 v21)) (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v20)))) (b 18 (l (L z0 v9)) (l (L z0 (a v4 v22))))) (b 21 (b 20 (l (A (L z0 (a (d (a v7 v10) v14) v22)) (L z0 (a (d (d (a (a (d (a (n 2) (m 2 v3)) (m 2 v5)) (m 2 v7)) (m 4 v10)) v16) (m 2 v20)) (m 4 v22))))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 22 (l (A (L z0 (a (g v1) (m 2 v7))) (L z0 (a (d (a (d (g v1) v5) (m 2 v7)) (m 2 v14)) (m 2 v16))))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16))))))) (b 27 (b 25 (b 24 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (L z0 (d (d (g v2) v12) v21)))) (b 26 (l (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v21)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))))) (b 29 (b 28 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18))))) (b 30 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19)))))))) (b 46 (b 38 (b 34 (b 32 (l (L z0 v17)) (b 33 (l (A (L z0 (a (g v17) v18)) (L z0 v18))) (l (A (L z0 (g v17)) (L z0 (g v18)))))) (b 36 (b 35 (l (L z0 (a (g v18) v19))) (l (L z0 (d (a (a z1 v9) v13) v14)))) (b 37 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v22)))) (l (L z0 (d z1 v23)))))) (b 42 (b 40 (b 39 (l (L z0 (a (d (a v9 v13) v14) v23))) (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6))))) (b 41 (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))) (l (L z0 (d (a v9 v14) v23))))) (b 44 (b 43 (l (A (L z0 (g v21)) (L z0 (a (g z1) v21)))) (l (L z0 (d (d (d (d (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v12))))) (b 45 (l (L z0 (a (a (a (a (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v10)))) (l (A (L z0 (a (a (d (a (d (d (g (n 4)) v0) (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v23))) (L z0 (d (d (a (d (a v0 (m 2 v5)) (m 2 v9)) (m 2 v10)) (m 2 v14)) (m 2 v23))))))))) (b 54 (b 50 (b 48 (b 47 (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v22) v10) (m 2 (a v13 (m 2 v9)))))) (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v22)) (m 8 v10)) v12) (m 24 v13))))) (b 49 (l (L z0 (d z1 v7))) (l (A (L z0 (d (a v0 (m 2 v7)) (n 6))) (L z0 (d (n 4) v16)))))) (b 52 (b 51 (l (A (L z0 (a (g v14) z1)) (L z0 (d v14 (n 2))))) (l (A (L z0 (a (g v0) (n 2))) (L z0 (d v0 (n 4)))))) (b 53 (l (A (L z0 (d (d v22 v4) (m 2 v14))) (L z0 (d (d v22 v4) (m 2 v21))))) (l (A (L z0 (d (n 2) (d v22 v4))) (L z0 (d (d v22 v4) (n 4)))))))) (b 58 (b 56 (b 55 (l (A (L z0 (d (n 4) (d v22 v4))) (L z0 (d (d v22 v4) (n 6))))) (l (A (L z0 (d (g v4) z1)) (L z0 v4)))) (b 57 (l (A (L z0 (g v0)) (L z0 (d v0 (n 2))))) (l (L z0 (a (a (d v24 v10) v12) v25))))) (b 60 (b 59 (l (L z0 (d (n 4) v25))) (l (L z0 (d v24 z0)))) (b 61 (l (A (L z0 (d v24 (n 8))) (L z0 (a (d (n 4) v10) v12)))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v22)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v24)) z0))))))))
def c:=u 22 25 0xa432101028bc44407b0b0304062f10f051c140e50e00447a0a10c04a0408900980a4040511311c4560210300c4020a1089360628701a8084720211d1ac07802816912418
def e:=u 20 25 0xa4322c4440ac2c304062c43c15c14114380447a284300a040840260a4040c44a344560840c0c402084225e0627c06a08472084746c078144460605a42418
def f:=u 23 20 0x3088006d11102861645c4063688783c70506d21c05d47a16e8ac0881397ba010e142217c0c52641904403609106e1748ec4901e070a2300a45e
def h:=u 21 22 0xa8900e4103022203b0b01880c6043c1960a0c10e00e85c0147a20828015130818ac1104e10a01029088520c520064068360091d84a0f00285a
def i:=u 16 26 0x54324410302a5444c406543c24202438147aa4309050104010265404544a4458204e340278625068706a2472247470785446285a
def j:=u 15 9 0x2408281430d8a2b1458287c90a22302870
def k:=u 15 10 0x120314202838410861a2c56685181b903c3418
def o:=u 15 10 0xa05144428784100e2b1458485111810321866
def _p:IntSum67.Proof:=(s 55 (s 42 (u 14 8 0x30c8c203070c04304941a815306e) (s 56 j (s 50 (u 16 13 0x240a24440c2c243c1c1424201438241c641a14568064c06e1070) (s 60 (s 21 (u 18 24 0x460a8a424790299444b1019943c59080cc38110d9641c151eb24307f06b205429030f40265088843ea50a3a06e111c84474181e19446) (s 32 (u 20 26 0x194320c82a144243c40a28444984062843c4242002c384241c0a47a644302304008434194046b41a1440c1e402324221343e62428fe06e02472024741207832446) (u 21 25 0x43432082240860a8188485440a582225a1019608786e42021e1c1b90703c8f50c4301482010d010a28342c40c5d2012590895c8518a06e132390991d02c0f096446))) (u 19 23 0x70c812120e40a01858310187e100fc1c028f4290c00e022441a080a8151601206034020a84414192503704070048e4091d0603c05446))))) (s 21 (s 60 (u 18 23 0x16400460a8a424210299444b1019943cc9078cc38110d8547ac90c0a40c3d0099422210fa9428781b84472111d0607865118cc18) (s 33 k (u 15 12 0x1054311061e0c20187030704211c56385101b883c2418))) (s 32 (s 53 (s 56 j (s 52 (u 15 13 0x140a68891019a1e30402868b158a2c143e4850c1a18350870) (s 42 (u 18 26 0x550c9040011040a82a611122406610f0f420230e0f41c091e944301c1002c3455013805453158640229088243ea50a04068111c84474291190418) (u 19 25 0x1432078745500004150340a0e889110183a1e0447a50860381002a1a01404680a8210306201144220887ca50a040342606e108e4211d0a2230a418)))) (u 18 26 0x150c8c4000a0a8844489018843c0d0800c380d070247a510c070400b0d0540413158440c19008a422090f99428101a9006e111c84474291188418)) (s 60 (s 19 (s 45 (u 25 25 0x19d43206741513b9113f9080c4ee43c0d461c0a991e8ce886019d04019a0130675010ab88940d040c96f20106e90882c88b8948428b4b0370ac91c85648e829a07838b2230ab81680488bcb87418) (u 20 24 0xf432454000782a0b40a35444d84063543c0dc381247a3c4301a0400c0260f4040a44c0c40c7e402344221845c3d428124721247412078204460505a)) (s 45 (u 17 25 0x2c321208060a8788984061e1e050803870247a521802100104c2c042a25310082844245c6614481b848e42474103c1911850b49c18) (s 52 (u 25 22 0x9ea80015d40a227e224ec101889f8781534380d223d06a610009981c0c844c70a6010e5508834b8b807ec2809903408641b83578e41abc740ce43c08151180c80b4016c5e) (u 20 24 0x15432574000a82a0140a37444d84063743c10c381247a3c43016040154040e44c0c40c7e402384221845c3b4280c0681247212474120781c4460705a)))) (s 42 (s 19 (u 23 25 0x1d14322c48003a20a95f62245c40657d8785df08090e1c177c1c0ba8f41ee100440131d140404481dd101510862b2f74021c284485f0a05aa390b547400a8ec3851180522f1ccc18) (u 24 25 0x3ba43234c4000404101fe82a5174447b040651743c30642020ec3828041c0a447a20c4300fa0400430263ba404cdc0543af45642c40221442258f42814847214847421444600c45e366418)) (s 53 (s 49 (s 50 (s 51 o (s 56 j (s 33 k (s 19 (s 45 e c) (s 40 (s 39 (s 54 (s 45 (s 52 (u 24 23 0x7c410506444108c2c8b840650643c30f41409142028343803e42e0ba47a0488261c244a2694560c004e5ee4023580628a10688b306a1744762a00781c24460e105a01445e) i) h) f) (u 23 22 0x15c222030c2c8b880cae10f037e0a0444201348701751e9fb82818404004404c6110390020d0a745615c8b05881397ba010e1422a320c82e91d870a2300a45e)) (u 22 24 0x3110000882a0c5112104060c50f0224200630e02c47a1110c2580500440985c44c1711484405415515944402081088954281611c8584741f01e02044601117920418)))))) (s 52 (u 13 3 0x41910d086a) (s 19 (s 45 e c) (s 39 (s 40 (s 45 i (u 17 21 0x1c328e00070402054c4060a10051e9486008260e021513080a80c0c1a0129088685038626032091d960f0285a)) (u 15 10 0xa001410182c30bb0281c56209c50a103c3418)) (u 16 21 0x64001c16102ac4061420147aa4300826a0542c58204e34025422342820627064306e2472247490785446))))) (s 52 (s 51 (u 15 11 0x5028a22143c20807158a2c242888c06198834106a) (u 14 12 0x40a940ad11343c50e10407159458818886641a106a)) (s 45 (s 51 (s 50 o (u 16 19 0x1416082a64060c7a54307054140c1c022c225428386418661068886e1472147410782c463418)) (u 16 24 0x202a140a3444c406343c1438147aa4301040544ae0545458240c34024428406228662068506e2472247450785446285a)) (u 16 23 0xa400482a640ad444c406d43c3c38147aa4306040544ce05444561c58240c3402a422942890622068506e2476285a)))) (s 45 (u 24 25 0x13043209802a16a444b6440616a43c01d4380f347a69643013004013040429544a1d605431bc5813640c45940216a4224224281be06a15f06e1e64721e64742e80783ff44614a85a00845e) (s 49 (s 50 (s 40 (s 39 (s 54 h f) (u 19 23 0x6111016160c406308781f050221c0147a148616c14080201040e0a898c1068502a05456178b0481381a010a422780c8081a8123b0285a)) (u 19 21 0x18c000888909018221e024380b8f4230c18c280bc4c178a42215146010442210850221a85a390b4740e0f011118062f13418)) (u 21 22 0x1fd80001444842030050f0018701647a28618129130a10a80845805a06229009288441c862498320921a87c0dc2c4721623a1e81e04a0b401c5e)) (u 16 23 0xa400482a640ad444c406d43c3c38147aa4306040544ca05444561c58240c3402a42294289062206a506e2476285a)))))))))
end _IS202_3
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part3 {k l s a d o z i b yy R H T v g e m xr yr uu y g₁ P rA Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (n:0≤ yy)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (n3:0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr)))) (.branch 22 (.branch 20 (.leaf uu) (.branch 21 (.leaf y) (.leaf g₁))) (.branch 24 (.branch 23 (.leaf P) (.leaf rA)) (.branch 25 (.leaf Pay) (.leaf rem67))))))
  _IS202_3._t
  _IS202_3._p
  ⟨⟨⟨⟨⟨M,⟨j4,d0⟩⟩,⟨⟨a4,W⟩,⟨a0,j⟩⟩⟩,⟨⟨⟨d1,N⟩,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,b9⟩⟩⟩⟩,⟨⟨⟨⟨b0,b1⟩,⟨n,rowX63⟩⟩,⟨⟨c5,p⟩,⟨V,a3⟩⟩⟩,⟨⟨⟨b8,c⟩,⟨A,c7⟩⟩,⟨⟨b7,b2⟩,⟨B,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨n3,⟨c4,c6⟩⟩,⟨⟨a2,q⟩,⟨F,d7⟩⟩⟩,⟨⟨⟨d2,h5⟩,⟨c2,e9⟩⟩,⟨⟨g1,g5⟩,⟨g8,q4⟩⟩⟩⟩,⟨⟨⟨⟨old62,score62⟩,⟨plusaug20,plusaug33⟩⟩,⟨⟨plusaug75,plusaug96⟩,⟨pluscross67,pluseq67b23⟩⟩⟩,⟨⟨⟨pluseq67b27,plusintD⟩,⟨plusparK2,plusrcap⟩⟩,⟨⟨plusrhi,plusrr4⟩,⟨plusrr8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part4 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases n3 with n3|n3
 ·exact tree70NrFourthRoot_part2 M j4 d0 a4 W a0 j d1 N a9 Q w e2 b9 b1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrr4 plusrr8 bad62
 ·exact tree70NrFourthRoot_part3 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 n rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 n3 c4 c6 a2 q F d7 d2 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug33 plusaug75 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part5 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases g8 with g8|g8
 ·rcases plusrpair with plusrpair|plusrpair
  ·linarith only[A,Q,rowX63,a0,a2,a4,a8,b1,b2,b8,b9,bad62,c,d0,e2,g5,g8,j,j4,n,old62,p,plusrcap,plusrpair,q]
  ·linarith only[Q,b1,b8,b9,g8,p,plusaug8,plusrootb156,plusrpair]
 ·exact tree70NrFourthRoot_part4 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part6 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases plusrootb156 with plusrootb156|plusrootb156
 ·linarith only[Q,b1,b8,b9,g5,p,plusaug8,plusrhi,plusrootb156]
 ·exact tree70NrFourthRoot_part5 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug8 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part7 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases c with c|c|c
 ·linarith only[F,K,M,rowX63,a0,a4,b1,b9,bad62,c,d2,e9,g5,j,j4,p,plusrr4,r,w]
 ·linarith only[F,Q,rowX63,a0,a1,a2,a4,a8,b1,b2,b8,b9,bad62,c,d2,e9,g5,j,j4,n,p,plusrr4,q,w]
 ·exact tree70NrFourthRoot_part6 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug8 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part8 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases A with A|A
 ·linarith only[A,a2,a3,a8,a9,b2,g5,p]
 ·exact tree70NrFourthRoot_part7 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug8 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
namespace _IS202_4
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 34 (b 17 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 6 (b 5 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 7 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 12 (b 10 (b 9 (l (L z0 v6)) (l (L z0 (d z1 v6)))) (b 11 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 14 (b 13 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5)))) (b 15 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 16 (l (L z0 v21)) (l (L z0 v14))))))) (b 25 (b 21 (b 19 (b 18 (l (L z0 v22)) (l (L z0 v9))) (b 20 (l (L z0 (a (g v4) v23))) (l (L z0 (a v4 v23))))) (b 23 (b 22 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (A (L z0 (a (g v1) (m 2 v7))) (L z0 (a (d (a (d (g v1) v5) (m 2 v7)) (m 2 v14)) (m 2 v16)))))) (b 24 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16)))))) (b 29 (b 27 (b 26 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v22)) (L z0 (d (d (g v2) v12) v21))))) (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v21)))))) (b 28 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))))) (b 31 (b 30 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18))))) (b 32 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v19))) (b 33 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v20))) (l (A (L z0 (d v17 v18)) (L z0 v17))))))))) (b 51 (b 42 (b 38 (b 36 (b 35 (l (A (L z0 (a (g v17) v18)) (L z0 v18))) (l (A (L z0 (g v17)) (L z0 (g v18))))) (b 37 (l (L z0 (a (g v18) v19))) (l (L z0 (d (a (a z1 v9) v13) v14))))) (b 40 (b 39 (l (L z0 (a (d (a (a z1 v9) v13) v14) v20))) (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v17) v18) v20)))) (b 41 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v23)))) (l (L z0 (a (d (a v9 v13) v14) v24)))))) (b 46 (b 44 (b 43 (l (L z0 (a (a (d (a v9 v13) v14) v20) v25))) (l (L z0 (d (d v0 (m 2 v6)) (m 2 v25))))) (b 45 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v4)) (L z0 (a (g z1) v4)))))) (b 48 (b 47 (l (L z0 (d (a v9 v14) v24))) (l (A (L z0 (g v21)) (L z0 (a (g z1) v21))))) (b 49 (l (L z0 (a (a (a v0 (m 2 v5)) (m 4 v7)) (m 2 v12)))) (b 50 (l (A (L z0 (d (d (d (g v0) (m 2 v5)) (m 4 v7)) (m 2 v10))) (L z0 (a (a (a (a (g (n 4)) v0) (m 2 v5)) (m 4 v7)) (m 2 v10))))) (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v23) v10) (m 2 (a v13 (m 2 v9))))))))))) (b 60 (b 55 (b 53 (b 52 (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v23)) (m 8 v10)) v12) (m 24 v13)))) (l (L z0 (d z1 v7)))) (b 54 (l (A (L z0 (d (a v0 (m 2 v7)) (n 4))) (L z0 (d (n 2) v16)))) (l (A (L z0 (g v15)) (A (L z0 (d v21 z1)) (L z0 (a (g v5) (m 2 v4)))))))) (b 57 (b 56 (l (A (L z0 (a (g v14) z1)) (L z0 (d v14 (n 2))))) (l (A (L z0 (a (g v4) z1)) (L z0 (d v4 (n 2)))))) (b 58 (l (A (L z0 (a (g v0) (n 2))) (L z0 (d v0 (n 4))))) (b 59 (l (A (L z0 (d (d v23 v4) (m 2 v14))) (L z0 (d (d v23 v4) (m 2 v21))))) (l (A (L z0 (d (g (n 2)) (d v1 v5))) (L z0 (d (d v1 v5) z0)))))))) (b 64 (b 62 (b 61 (l (A (L z0 (d (g v4) z1)) (L z0 v4))) (l (A (L z0 (g v0)) (L z0 (d v0 (n 2)))))) (b 63 (l (L z0 (a (a (d v26 v10) v12) v27))) (l (L z0 (d (n 4) v27))))) (b 66 (b 65 (l (A (L z0 (d (g (n 4)) (d (d v10 v12) v27))) (L z0 (d (d (d v10 v12) v27) z0)))) (l (A (L z0 (g v27)) (L z0 (d v27 (n 4)))))) (b 67 (l (L z0 (d v26 z0))) (b 68 (l (A (L z0 (d v26 (n 8))) (L z0 (a (d (n 4) v10) v12)))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v23)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v26)) z0)))))))))
def c:=u 16 23 0xd400382c140c5448a408543ea41e2c3a0c381488a0322c1c2c60240e340254241042242a4072247c247e544a2426
def e:=u 12 2 0x85e86c
def _p:IntSum67.Proof:=(s 25 (u 25 19 0x7f1422b480021bc283c66065041020358910a030322dd22a0f9f0400ec8a407645c053230258d0085ba8ac0b64642ae2150d61210b74880008466) (s 25 (u 21 21 0x9f4001020c0ad0a02681872422b420401b0c03c910720320822a159148338285645c1b2302e9008108ac0a42a1e242041100048cc07426) (s 49 (u 21 20 0x492000ad0a046819684083920f079220e40641345401a0814d148a68b85f460154312e9008138ac2a42a1e24204d100048cc07426) (s 64 (u 24 19 0x13c504824001b2c18b6440855841e0f34885580323b74521b2c1412741c3b745c2d28620e0c0e55e40291947e9190801e648400b466174c26) (s 57 (s 60 (u 18 18 0x3140944c0b0a0b40c61021341e09221303205151b41c3718010620b03894020315b807811210a440) (s 65 (u 25 23 0x13010001988500fa40c192a24686902064a87c22943a04b61c097d22025a89c033410044e30011c18a9c48041f84241d3a3201dd0a822a0f04be47c25f04107e112825a88000f466) (s 22 (s 55 (s 59 (s 33 (s 67 (u 18 22 0x67001f02c710330448c10fa1c1ec10e9843821222183271138c41c1503b040250109142a2a1c9187640219c44003198dc26) (u 18 25 0x374000a0b0840c49121243e79079243a250e03488780c844542d1487c1c2d170240e25008245648109042a4a1d8647c191f82086111006426)) (u 18 23 0x1982c45032d44809022d43e790796c3a230e03488780c87c1c1903894023d09110424d0a9e06e021c960805820864843d1286426)) (s 61 (s 33 (u 17 23 0x680b148146428aa065d122e87de41eba1d2f0e06911e0327a2a2504128047c56b821590a860f0e07a18400c208c908f440) (u 15 9 0x240a281830e0821242a88d0a1e90402082)) (u 17 23 0x400b04850540c6a2409021a87ca41e4a1d0b0e02910a0322a2705180481c34024037181d820f0587a08400420849085440))) (s 33 (u 19 24 0x3e0582503022240443e5a83c810e8f21c0a4885a06425138720e1ec601281cfd0089a1233042168c92c1b874391447c288fc4d1284a2009426) (s 54 (u 25 23 0x4e5d0108308180e444807221f01c90e845c8700ba48802220802450702bd8c05ee4020e12121170108b4685539706c06f03724861c8ce01006700820ba24207091280288cc110426) (s 54 (u 17 22 0x7058640c0a2461020287c0c3a1a1c0d223c0647c1c5a30190392804f42430214d0abc0d8e06e303919211e8946426) (u 18 23 0x1502c4d031e44889021e43ef1078f43a270e06488f00c8f460310392402790913042990a8f06c221c8e08038208c48479128c426))))) (s 26 (s 34 (s 61 (s 54 (u 17 21 0xc50da02070a1b81984089a0f092226064a45436080518128045456da156c1b240f4208010411121148801426) (s 54 (u 19 25 0x1a03408878650304a24524081287c112214019110441186c451504a0803452148380d170620108c5660854a01b0603d0108002104212108a2008426) (u 19 25 0x1a03408878650304a24524081287ca107822442803222088230d88a2a09410068a40d170620108c5660854281b0603d0108002104212108a2008426))) (s 67 (u 23 23 0x8200d0c522618a40c222891e9902088a1f17f41e01a8741e9220bf8190f70440f786c2850701720731e40246e8541721c80b23e01647e1bc10c62910004a330c7426) (u 18 21 0x1e034090f3340035123a408350f9441e092214032441108c3629148541c29170440e19008742a4e1e84484202184426))) (u 27 21 0x235e03400ce8a02931030b5da2445d84082d7687c14310e82e92440ca304404ae82039291480ee20e0e4a45c06dd8c0c60100825843906ee0800ddc1042e9121004f2330759426)) (s 59 (s 33 (s 67 (u 22 23 0x7944c62903111448e590211143e5fd0791143a2230e07a4885fc0c91144e2850702e40ec7900a3742a5821c9040760591f01647e3782198a440025198c7426) (s 61 (u 22 24 0x5290309d4482750f9a541e4830e9074203490e0464886940c9004542d9040164521fd0701645c5890088045669010a1d42a4e61d9f207a2312110044000d1987d426) (u 21 21 0x13bc002a2241510f8bb83c5443a1521c039220bb0643a4520da0e0e91702281c424022a0210350a8b50ec1d87a0e2420d0218018cc19c26))) (u 18 25 0xa034140b0740c69120e408690f8d43a230e04488a00c8a40611148445c21038c402410911042c10a94872301d92080482088484411288426)) (s 45 (s 34 (s 58 (s 47 (s 54 (u 17 25 0x70344a000e0b0c8916408321f030e82910a032482d14110586c54541a084817868042c564a151c1b040e8207608400420849085440) (s 54 e (u 20 24 0x443c014502a4003740c09448824080943e4e41e084884e032d205a1104408c36284541941036c601e402144567606c0d07408080080821048428440))) (u 20 24 0x843c1d44c1d40c08448904080843e0848850032180440c4360b4521441c0b45c5005e07c601040e184025642a09872100740347c0347e0d4841d440)) (s 47 (s 54 (u 16 25 0x7034344c9400382c6448e408643e2c3a1488a032905a10440c362454e05e34021456942a706c087220741080108224845440) (s 54 e (u 17 25 0x1034061e05130c800082c320639020c83c148850196c16820880c36222a0501848207c601a0109159e0d81080084109210a8802426))) (u 19 24 0x887855130420c0402c2a819c102042445003210088110d89a291441c268b9c01789e301040e30804f90a86c3910074168f82d1f82a4215440))) (u 20 23 0xf03408c3c0782c1040c0e448484080e43e064883c032a605a1f0440f4065341c364600c40e124021e4240a07626080260820c4841e44a0c426)) (s 67 (u 18 21 0x503431130282c1d0305448c1020543e0b0e84488500c8205a15018440e6100844647d0a8d4682c1c88086311004426) (s 53 (u 20 21 0x8448844080843e1141e0443a0b488110324305a174521745c0846051402084242086a1887216484240860844a014661641a11426) (s 61 (u 16 19 0x1418082c6408541e14200c885032885a2c522c5c140e1c02542a187a147c147e1086341a1426) (s 34 (u 18 22 0x110f0902c151220408150f8541e03220503282168d0441b0d82c520b170140e07009206a321d8b07a0521020863d0681426) (u 20 24 0xf0347382c3440cc244848408c243e3fc3a064883c0327a05a430440f4060c40e124021e424d806a2e0763607a6e0806e0820c4841e44a3d41a0c426))))))))))) (s 34 (s 22 (s 33 (u 16 24 0xd400882c1428240c9448943ea41e7c3a34381488a032244e1c1c1c60240e3402342440424872247c247e344a24401426) c) (s 26 (u 23 24 0x51a0681d1131cee0007440c2be8919f1020afa1f0b6c1e0318741612205b41912e04412e86c2411483220e09045c01681c9c1008a04390b047c1608fc1d110003e3308ac26) (s 45 (u 18 27 0x50340d13244000a0b0644889020643e030e82488500c9e05a141102c360515054063d07094600d03864020315864242c1c8447c111f8644a111004426) (s 44 (s 58 (u 24 25 0xd40340d444c5e340006a02c20d44892240820d43e02c43a07a4883500321b50440dac360d440601d41c09c40e22e40212e42423342a1a58720e00740f447c0f447e12e44a0d4440004466) (s 47 (s 67 (s 55 (u 22 23 0x8a44c1730007d40c221123264082210f81cc1e0730e8364880720c84f04409f0d80d4100bd071aa4021150a8d706e0891f02247e1282188a44001719850c26) (s 59 (u 23 26 0x7901a4e94000f2058759121c62041d643e2c88741e50e03a2443710321e489c3c9018532071ec402214848a890a88c03702b8742640ec3191f06323f0220862148943c910001a330adc26) (u 23 25 0x1c70340a387840113063a090e382c13a8917210204ea1f04648834a0645001105021b1c74068fa0bc1f4160b120101642443a8541f41d08e03b08c08602c89440110001a3314841a))) (s 35 (u 20 23 0x443c9040011412064486e4080643e2841e04488280322805a0e044110460fc36090580c40214424338720847c0847e2a0861444a0a41a08426) (u 20 23 0x443c9040011412064486e4080643e2841e04488280322805a1f044110460fc36090580c40214424338720847c0847e2a0861444a0a41a08426))) (u 18 24 0x90f0444c21000440c051222408050f82488500c8605a141102c3609071c05e0b180440e190086424490a84074111f0447e191284440))) (s 67 (u 18 25 0x503419130b4000a0b0544881020543e030e82488500c84044090d8540605040146014160640211091342a091f0247e08218444a191004426) (u 18 22 0x90f1a4000d12264080d0f9441e0922140322816870440f0d82c6010160640229090c42a1c1c8447c111f84086291284426)))))) (s 22 (s 33 (u 18 23 0x29400620b0642811031d448750f9e41e570e894380d221e032101101c1c13180640e25008f42448108d872111f0447e09210f44a) c) (s 26 (u 28 23 0x6054034017d45015ee4000eb740c3262448024fc2e8868408326243e06eec16061241e101543a0b5e4880612032123804403814101dd64521dd645c6108402000847c000847e16b448401204660ca5426) (s 45 (u 17 24 0x281a690002824282c2a2461020a87c0c3a1244500cbc0b440442a0319149e838645c5e300d038c804442434391121088944426) (s 47 (s 56 (s 65 (u 23 22 0xaa20001340c14e89117102053a1f03943a0ba9109041681a82202241000a8a4015170026302f74021b884800a1c85d23e0ba0821b88940291986c20d088426) (s 44 (s 55 (s 54 (u 17 24 0x481a49000c824482c5a2419021687c443a0644140c86089f05e282c070085848906c14373e1c090e4408020410521058941426) (s 54 e (u 15 13 0x10341058912121f0c3a2088501a02f106c40dd01c10402082))) (s 67 (u 22 23 0x3f0343410001f82c0450308d4488a10208d43e07b0e82e4882d40c80805a1401103f40611c178384600690391a4022790906d42a1702189e44a00d1984d426) (s 35 (u 17 22 0x3c8005412120c040b2c810a41e0a44280ca20b45046161b0c160680454243837261c848f8247e604315128c8342426) (u 17 22 0x1e80054123a0c0e0b18810a41e161d052214065b05a28230c160680454248837081c848f8247e60431512968342426)))) (s 54 (u 18 24 0x540d1f4001d048a82c6d12304086d0f86c3a11222803238112c05e1518010583100944247d0a9506c581c0c080302088484511288426) (s 54 e (u 17 22 0x28782c000e2431020387ca41e0a44280c870883c103630161606804542416152a1b200e03080184109210a8942426))))) (u 22 25 0x10342a30000082c02303054c488b902054c3e0750e82ec8806a1100140604504002c5200b1700405e5ef0086e42400f0a9278701751f05d47e1b9128054661c306844426)) (s 58 (u 23 22 0xd22816ec000ca8182891229a2040a243e03d8741bd2219cc1906f05a0ca0887bd148f7a2e33985e1ef8c023503930a0118442a1070e83791f06f23f002c66) (u 21 23 0xb0f0d38001340c072244b10201c87c194883741913416826088384521c22e30e178598c01140e49a01085090708542a8741923e0c91f84289401c66))))))))))))
end _IS202_4
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part9 {k l s a d o z i b yy R H T v g e m xr yr uu zz g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b0:0≤ g₁)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf xr) (.leaf yr)) (.branch 20 (.leaf uu) (.leaf zz)))) (.branch 24 (.branch 22 (.leaf g₁) (.branch 23 (.leaf zd) (.leaf P))) (.branch 26 (.branch 25 (.leaf rA) (.leaf rB)) (.branch 27 (.leaf Pay) (.leaf rem67))))))
  _IS202_4._t
  _IS202_4._p
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,d0⟩⟩,⟨⟨a4,W⟩,⟨a0,j⟩⟩⟩,⟨⟨⟨d1,N⟩,⟨d4,a9⟩⟩,⟨⟨Q,w⟩,⟨e2,⟨b0,b3⟩⟩⟩⟩⟩,⟨⟨⟨⟨a1,n⟩,⟨x,rowX63⟩⟩,⟨⟨p,V⟩,⟨a3,b8⟩⟩⟩,⟨⟨⟨c,A⟩,⟨c7,b7⟩⟩,⟨⟨b2,B⟩,⟨a8,⟨r,n3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,c6⟩,⟨a2,q⟩⟩,⟨⟨K,c0⟩,⟨F,d2⟩⟩⟩,⟨⟨⟨c9,m6⟩,⟨h5,c2⟩⟩,⟨⟨e9,g1⟩,⟨g5,⟨g8,old62⟩⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusaug20⟩,⟨plusaug32,plusaug42⟩⟩,⟨⟨plusaug75,plusaug84⟩,⟨plusaug96,⟨pluscross67,pluseq67b17⟩⟩⟩⟩,⟨⟨⟨plusintD,plusparK2⟩,⟨plusrcap,plusrhi⟩⟩,⟨⟨plusrootb156,plusrpair⟩,⟨plusrr4,⟨plusrr8,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part10 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases g5 with g5|g5
 ·exact tree70NrFourthRoot_part8 M j4 d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug75 plusaug8 plusaug96 pluscross67 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
 ·exact tree70NrFourthRoot_part9 M j4 U d0 a4 W a0 j d1 N d4 a9 Q w e2 b0 b3 a1 n x rowX63 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K c0 F d2 c9 m6 h5 c2 e9 g1 g5 g8 old62 score62 plusaug20 plusaug32 plusaug42 plusaug75 plusaug84 plusaug96 pluscross67 pluseq67b17 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part11 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases m6 with m6|m6
 ·exact tree70NrFourthRoot_part1 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p a3 c b7 b2 a8 r a2 K c0 F d2 e0 m6 c2 e9 g5 g8 old62 score62 plusaug20 plusaug42 plusrcap plusrhi plusrootb156 plusrpair plusrr4 bad62
 ·exact tree70NrFourthRoot_part10 M j4 U d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K c0 F d7 d2 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug42 plusaug75 plusaug8 plusaug84 plusaug96 pluscross67 pluseq67b17 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part12 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0))
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases a2 with a2|a2
 ·exact tree70NrFourthRoot_part0 M j4 d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p V a3 b8 c A c7 b7 b2 a8 c8 r c6 a2 q c0 F d7 d2 e0 c9 m6 e9 g1 g5 q4 old62 score62 plusaug20 plusaug96 plusintD plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
 ·exact tree70NrFourthRoot_part11 M j4 U d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 r n3 c4 c6 a2 q K c0 F d7 d2 e0 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug42 plusaug75 plusaug8 plusaug84 plusaug96 pluscross67 pluseq67b17 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
namespace _IS202_5
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 22 (b 11 (b 5 (b 2 (b 1 (l (L z0 v7)) (l (L z0 v8))) (b 3 (l (L z0 v11)) (b 4 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 8 (b 6 (l (L z0 v6)) (b 7 (l (L z0 (d z1 v6))) (l (L z0 v15)))) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v15))) (b 10 (l (L z0 (d (a v0 (m 2 v7)) v15))) (l (L z0 (a (m (-2) v4) v5))))))) (b 16 (b 13 (b 12 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v19)))) (b 14 (l (L z0 v20)) (b 15 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v19))) (l (L z0 v14))))) (b 19 (b 17 (l (L z0 v21)) (b 18 (l (L z0 (a (g v4) v22))) (l (L z0 (a v4 v22))))) (b 20 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v15)))) (b 21 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v15))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v21)) (L z0 (d (d (g v2) v12) v20)))))))))) (b 33 (b 27 (b 24 (b 23 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v16)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v16))))) (b 25 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v17)))) (b 26 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v18))) (l (A (L z0 (g v16)) (L z0 (g v17))))))) (b 30 (b 28 (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v16) v17) v18))) (b 29 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v22)))) (l (L z0 (a (d (a v9 v13) v14) v23))))) (b 31 (l (L z0 (d z1 v24))) (b 32 (l (L z0 (a (a (d (a v9 v13) v14) v18) v24))) (l (A (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v24))) (L z0 (d (d v0 (m 2 v6)) (m 2 v24))))))))) (b 38 (b 35 (b 34 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (L z0 (d (a v9 v14) v23)))) (b 36 (l (L z0 (a (d (a (d (a (d (a (a (a (d (d (m 4 v0) v1) (m 5 v2)) v3) v4) (m 2 v5)) v6) (m 16 v7)) (m 3 v8)) v22) v10) (m 2 (a v13 (m 2 v9)))))) (b 37 (l (L z0 (a (a (d (a (a (d (a (d (a (a (a (d (d (m 83 v0) (m 15 v1)) (m 93 v2)) (m 22 v3)) (m 27 v4)) (m 13 v5)) (m 22 v6)) (m 299 v7)) (m 48 v8)) (m 48 v9)) (m 5 v22)) (m 8 v10)) v12) (m 24 v13)))) (l (A (L z0 (d (g (n 2)) (d v1 v5))) (L z0 (d (d v1 v5) z0))))))) (b 41 (b 39 (l (A (L z0 (d (g v4) z1)) (L z0 v4))) (b 40 (l (A (L z0 (g v0)) (L z0 (d v0 (n 2))))) (l (L z0 (a (a (d v25 v10) v12) v26))))) (b 42 (l (L z0 (d (n 4) v26))) (b 43 (l (L z0 (a (d (g (n 4)) v10) v12))) (l (T (a (a (a (a (d (a (a (a (a (d (a (a (a (d (d (m 9 v0) (m 1 v1)) (m 10 v2)) (m 2 v3)) (m 3 v4)) (m 5 v5)) (m 2 v6)) (m 36 v7)) (m 3 v8)) (m 10 v9)) (m 2 v22)) (m 4 v10)) (m 12 v11)) (m 4 v12)) (m 5 v13)) (m 2 v25)) z0))))))))
def _p:IntSum67.Proof:=(s 26 (s 38 (u 23 24 0x1108485a901a3020201ec102ec8380f50c005a171764180c28ac1e90d83201a02240a0d687407b03909a0b06b44463680402111a508260c24501848a42e11503d21900a448) (s 33 (s 37 (s 21 (u 17 23 0x7500178243424120329010282024301217050a038acf02a221b0f0e9781c3c441a04130087094184c1a280d14868a84432) (s 21 (u 19 23 0x1df00062062441227848ff0817202014102b8609d078ae171bc28168acfe0a95a1b09c0e02084e5008c825164502c8a4571515a1900c48) (u 20 23 0x54387c4001e40c3d41204c261c40411c108241a234302342e324280e4568202a464360f40e07042484021404a1c4501c4529e454464320d422))) (u 22 20 0xf0e079400123092d0404055070154180e31581503402b0b08ac3a22b1101684277b0082f84a562130714501c51486b454019120e0414)) (u 23 23 0x3ad000256124604041168380f50c03d20f00b42e1168301851583d21b0640341428141ad0e835a2207f042636804021118612280c24521708a81e90c80522403dc22))) (s 39 (s 37 (u 23 22 0x1662000914240ae80d4d101053a08174c3009a83c3850b85d22b1c243624e06811102853a075ee40220509434c138ba2281744522c08a87090c80a22407f422) (s 32 (u 29 23 0x4410e01e098242200424981c20200977040594683804bb4301651a0c0656915812ec0683de243a08b120708cb50f07bc488819594086a172010465a1001d6e09432b4450195a2290c0011500568890154f414) (u 24 23 0x323c0008842402ac06a50404054c1003ec1c0a943003ec180dc45615203416043e18240a054c0e76e4020b00400fe44600f04a02a04e1b84501b84521ae45416043200a448))) (u 19 22 0xa20040404038201107032180641e0485c11060322b0443610068090e80e070341604888d900862230404e188a031148622a04432)))
end _IS202_5
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part13 {k l s a d o z i b yy R H T v g m xr yr zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (r:0≤ -a+o+yy-R+g-zz)
 (c6:0≤ -xr∨0≤ -yr)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (e9:0≤ yy+g-rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrr4:0≤ (-4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf g) (.leaf m))) (.branch 18 (.branch 17 (.leaf xr) (.leaf yr)) (.branch 19 (.leaf zz) (.leaf y)))) (.branch 23 (.branch 21 (.leaf g₁) (.branch 22 (.leaf zd) (.leaf P))) (.branch 25 (.branch 24 (.leaf rA) (.leaf rB)) (.branch 26 (.leaf Pay) (.leaf rem67))))))
  _IS202_5._t
  _IS202_5._p
  ⟨⟨⟨⟨⟨M,j4⟩,⟨a4,⟨a0,j⟩⟩⟩,⟨⟨d1,⟨N,d4⟩⟩,⟨a9,⟨Q,w⟩⟩⟩⟩,⟨⟨⟨e2,b9⟩,⟨b0,⟨b1,b3⟩⟩⟩,⟨⟨a1,⟨x,rowX63⟩⟩,⟨a3,⟨b8,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨c7,b7⟩,⟨b2,⟨r,c6⟩⟩⟩,⟨⟨c0,⟨F,d2⟩⟩,⟨e0,⟨c9,m6⟩⟩⟩⟩,⟨⟨⟨h5,e9⟩,⟨old62,⟨score62,pluseq67b17⟩⟩⟩,⟨⟨plusintD,⟨plusparK2,plusrcap⟩⟩,⟨plusrhi,⟨plusrr4,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NrFourthRoot_part14 {k l s a d o z i b yy R H T v g e m xr yr uu zz y g₁ zd P rA rB Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0)∨0≤ (-4)-R+T)
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T)
 (bad62:9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay<0) : False:=by
 rcases plusrr4 with plusrr4|plusrr4
 ·exact tree70NrFourthRoot_part12 M j4 U d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 c8 r n3 c4 c6 a2 q K c0 F d7 d2 e0 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug42 plusaug75 plusaug8 plusaug84 plusaug96 pluscross67 pluseq67b17 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
 ·exact tree70NrFourthRoot_part13 M j4 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 a3 b8 c c7 b7 b2 r c6 c0 F d2 e0 c9 m6 h5 e9 old62 score62 pluseq67b17 plusintD plusparK2 plusrcap plusrhi plusrr4 bad62
set_option maxHeartbeats 140000000 in
private theorem tree70NrFourthRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (W:0≤ 1-i-H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (c7:0≤ -k+2*a+4*R-4*H+2*xr)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ -a+o-2*R+T+2*g-uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (c4:0≤ -xr+yr∨0≤ yr)
 (c6:0≤ -xr∨0≤ -yr)
 (a2:0≤ uu-zz∨0≤ -yr+uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (m6:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (h5:0≤ -a+z∨0≤ -2+a-z)
 (c2:0≤ -d∨0≤ -1+d)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g1:0≤ -g₁∨0≤ -1+g₁)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (g8:0≤ -k-2*o-4*i-2*R∨0≤ -4+k+2*o+4*i+2*R)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug32:0≤ k+2*i-4∨0≤ 2-m)
 (plusaug33:0≤ k+2*i-6∨0≤ 4-m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug75:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusaug8:0≤ 1+o)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug96:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluseq67b17:0≤ -2-(l-o)∨0≤ (l-o)-(0))
 (pluseq67b23:0≤ 2-(P-d)∨0≤ (P-d)-(4))
 (pluseq67b27:0≤ 4-(P-d)∨0≤ (P-d)-(6))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparK2:0≤ -k∨0≤ k-2)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 4-rem67)
 (plusrootb156:0≤ -4-(R-T-rem67)∨0≤ (R-T-rem67)-(0))
 (plusrpair:0≤ -rem67∨0≤ rem67-4)
 (plusrr4:0≤ Pay-(0)∨0≤ (-4)-R+T)
 (plusrr8:0≤ Pay-(8)∨0≤ (4)-R+T):
 0≤9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·exact tree70NrFourthRoot_part14 M j4 U d0 a4 W a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 c5 p V a3 b8 c A c7 b7 b2 B a8 c8 r n3 c4 c6 a2 q K c0 F d7 d2 e0 c9 m6 h5 c2 e9 g1 g5 g8 q4 old62 score62 plusaug20 plusaug32 plusaug33 plusaug42 plusaug75 plusaug8 plusaug84 plusaug96 pluscross67 pluseq67b17 pluseq67b23 pluseq67b27 plusintD plusparK2 plusrcap plusrhi plusrootb156 plusrpair plusrr4 plusrr8 bad62
 ·linarith only[b3,d7,e9,n]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70NrFourthRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (even4:(R-T)%4=0) (rootLoc:R-T-(R-T)%8≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤9*k-1*l-10*s+2*a+3*d+5*o-2*(a%2)+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay:=by
 have old62:=row_r r pr
 simp only[grade] at old62
 have score62:=row62r r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine tree70NrFourthRoot (Pay:=Pay) (rem67:=((R-T)%8)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - even4 rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - even4 rootLoc r32 r30 r18 r45 na nb;omega
 ·clear * - r32;omega
 ·clear * - common67;omega
 ·clear * - r18 r30;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc even4 na;omega
 ·clear * - rootLoc na r32;omega
 ·clear * - rootLoc even4 na;omega
 ·clear * - rootLoc even4 na;omega
 ·clear * - rootLoc even4 na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
