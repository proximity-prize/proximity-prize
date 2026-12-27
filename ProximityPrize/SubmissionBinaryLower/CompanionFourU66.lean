import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.TopFour72
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
private def Za:Proof:=0x306a88d05182228444a486500c0617441e2824303878b
private def Zb:Proof:=(.d 53 0x10d54606083030684 0x21ab1a20c3078604)
private def Zc:Proof:=0xd4860d23f67e1a21e0b80944c1a2240d1102b48643f030076161750a8ba85019424ad20d04105aa88143440888a03175008a93
private def Zd:Proof:=0x892180547e0fd1900944c0291200a4409ad0c8ba8308800b823c2c2710a89c4280b90926b41a1910588440a029022ca406271008b13
private def Ze:Proof:=0x248602208547c241a04c620f1604c500f139444413101443e290f10036e10c92030170a85c28ed098842229068340a09022a40607010918
private def Zf:Proof:=0x9218447c081c8c06811188445810150445011139444411101443e290f12036e10c92030130a84c28f9098842209022a40607010917
private def Zg:Proof:=(.d 56 0x21c2150602 0x21e21c0602)
private def Zh:Proof:=0x1205c54143a020b0b2a8100c12220f490c88834146ce2181111b884c605a0831211a088802050202715058894
private def Zi:Proof:=0xa811081a2221f74121488480d10203c617066c104008382f50e01021a20d4361cc8608010603223c29043c020894039038a82290c440a16880404117a0d2204b806c1508b4041188b99
private def Zj:Proof:=0x1404908203220b146481a206c30a0708
private def Zk:Proof:=0xe8f0c64761dc3403d1980e8c81c45e0e2250211103887cb40321aa180070b81484c044220820e4910682083039c121120624d018a94
private def Zl:Proof:=0x501241a80c882c519206881b247630a0709
private def Zm:Proof:=0x1d1a049198ee1803d1781d1707115871110210f8710e2d00b8d50b0070a82909011082d107041069c106041058e70408902a4d010a15
private def Zn:Proof:=(.d 50 0x10c945c6083030684 0x219218a0bb070604)
private def Zo:Proof:=0x289821284222040806c90b84100c1e3820501078a
end
section UnitCompanionNrFlat67Part1
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycs k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ys (YG (YR (Y0 (Yad row68_6 (Y9 row68_27 row68_11)) (Y4 (Y7 row68_7 row68_4) (Y1 row68_5 row68_17))) (YX (YW row68_13 (YT row68_10 row68_2)) (YM (YY row68_3 row68_30) (YQ row68_21 row68_34)))) (Yy (YI (YD row68_26 (YC row68_38 row68_48)) (YO (YJ row68_49 row68_1) (YH row68_36 row68_20))) (YB (YF (Yw row68_39 row68_15) (Yi row68_19 row68_42)) (Yj (Yl row68_120 row68_14) (Yh row68_24 row68_23))))) (Yu (Yk (Yo (Yf row68_22 (Ym row68_37 row68_56)) (Yz (Yt row68_118 row68_44) (Yv row68_75 row68_148))) (Yn (Yg row68_45 (Yx row68_147 row68_52)) (Yp (Yr row68_84 (Yd (Yc Xa (Yb Xv Xe)))) (Yq row68_93 (Yd (Yc Xa (Yb (Yb (Ya XaB Xp) XB) Xbk))))))) (YS (YK (YA row68_126 (YE row68_560 row68_103)) (YP (YL row68_202 row68_99) (YN row68_12 row68_16))) (Y2 (YV (YU row68_67 row68_77) (YZ row68_183 row68_62)) (Y5 (Y3 row68_46 row68_57) (Y6 row68_184 row68_217)))))))
  (.d 24 0x31a20c0602 (.d 24 (.d 54 (.d 53 0x21ab188602 (.d 53 0x1472441b0906a611a04458211284446110f08432d00c0bc2e0b0b044241108b441e55040440e19030640a55018914 (.d 53 0x21b21a8602 (.d 53 Za (.d 53 0x311c82a4705d41b03f86a7491a00245c069150c8450421128024420b11002c43a0590e0644329900c088c2e0810826441e1530403440e3f1018b15 Zb))))) (.d 54 (.d 50 0x1d1c8491c0ee1903d1881d180711607111821108710f2d00c0d50b8070b02909011082d107841069c106041058e70408902a4d018a15 (.d 21 0x1d1c8ec1b0101903d1884718071160711182110819100710f0190e80d0e2d00c0c20a8c30988909011082d10781907047069c106047059750408902a4d018c3010a1a 0x1d1c8711c1a81b18e1903d18809180711607111821108710f2d00c0070b0de0a8df09811082d107841069c106041059fd0408902a4d019bd010a17)) (.d 21 (.d 53 0x21ab188602 (.d 53 0x451c85b06c15c1a8a64681111608844a1111180b4421110f0304329b00c01bc2e0530b07c02a1f10984442408d08a6c41e2c1061234100b9039654061f1010b17 (.d 53 0x28e4506c3c350d18818c044581225111182884443cd018030b0e054742622120508b483c1c1a820c07059e8200c0eaa031d010898 (.d 53 Za (.d 53 0x284721580d81121a87d23401845a0e08b03a11283822302c4420e08792280c02de170d502a1aa84c1c10900221048a41e380830031048e5e0803a40e69080c355010b97 Zb))))) 0xd04720f52380dbc1b072c8d00ab45a0f522c11691283d488c0c64420f521e03590caae6060336c2e0136160aa20a855184c043420ab9a0f17f1061a0082014c40e8882031545010c97))) (.d 50 0xe8e4c64701dc3203d1880e8c01c4580e22302110838878b40301aa170070b014848044200820d4910602082c39c101120524d018a94 (.d 54 (.d 53 0x21ab188602 (.d 53 0x14723238241a828d03864222c0915108944446221e210cba0602c2cda121108ba830440e220455018893 (.d 53 0x21b21a8602 (.d 53 0x111c1835446828c090ca0180c2e28243038789 (.d 53 0xd1caa88e0b406c1dc3547d1a0ab0c80645a05e2a00310828865540302821700f0b0098452c41802a070fd018a91 (.d 53 0x10d54606083030684 0x31c21ab1a20c3060605)))))) (.d 54 0x12390e4702e0d84e190923109460108b021118421e380300985c150b19212084220883561060220b0841418814a9018994 0x1d2391174701c80d809918031a2d0224580888940891180aa2102243c2508650fc0c01ae1634a42408c8449dd0602b20805b40e021819309018b94)))))
  ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨a4,j⟩,⟨N,d4⟩⟩⟩,⟨⟨a9,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨b3,⟨a1,x⟩⟩,⟨⟨rowX63,p⟩,⟨s3,L⟩⟩⟩,⟨⟨⟨d6,a3⟩,⟨b8,c⟩⟩,⟨⟨b4,b7⟩,⟨b2,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨r,n3⟩⟩,⟨⟨C,F⟩,⟨d2,c9⟩⟩⟩,⟨⟨e1,⟨j8,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨r7,⟨m4,score61⟩⟩,⟨⟨score62,plusaug18⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨⟨plusaug31,plusaug42⟩,⟨plusaug89,plusone62⟩⟩,⟨⟨plusparA2,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases j8 with j8|j8;exact tree67NrFlat_part0 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[c,plusaug89];linarith only[B,C,J,M,N,Q,rowX63,a1,a4,b1,b4,b8,b9,bad62,c,c9,d4,j8,m4,p,plusaug23,plusaug89,r];linarith only[B,C,J,N,rowX63,a4,b1,b4,b9,bad62,c,c9,j8,l9,m4,p,plusaug23,plusaug89,plusrootb157,r,w,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89;linarith only[B,C,F,J,M,Q,rowX63,a0,a4,a9,b0,b1,b9,bad62,c9,d4,j,j4,m4,plusaug89,plusrootb157,r,score62];exact tree67NrFlat_part1 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q2 with q2|q2;exact tree67NrFlat_part2 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,plusaug23,q2,r,w,x];linarith only[F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,plusaug20,plusaug23,q2,r,w,x];linarith only[F,Q,a3,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,plusaug20,plusaug23,plusrootb157,q2,r,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases l9 with l9|l9;exact tree67NrFlat_part3 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[B,C,F,J,M,a0,a3,a4,a9,b1,b4,b9,bad62,c,c9,e2,j,j4,l9,m4,old62,plusrootb157,r];linarith only[B,C,F,J,M,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,j,l9,m4,old62,plusrootb157,r,x];linarith only[B,C,F,J,M,N,a4,a9,b4,b8,bad62,c,j,j4,l9,old62,plusrootb157,w]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yz (YI (YW (Y7 (Y9 (Yad row68_6 row68_11) (Y0 row68_25 row68_7)) (Y1 (Y4 row68_8 row68_4) (YR row68_18 row68_5))) (YM (YX (YT row68_17 row68_13) (YY row68_2 row68_3)) (YG (YQ row68_30 row68_21) (YD row68_34 (YC row68_26 row68_0))))) (YB (Yy (YO (YJ row68_87 row68_98) (YH row68_1 row68_20)) (YF (Yw row68_88 row68_15) (Yi row68_113 row68_47))) (Ys (Yj (Yl row68_174 row68_120) (Yh row68_71 row68_14)) (Ym (Yf row68_24 row68_23) (Yo row68_22 (Yt row68_37 row68_56)))))) (YU (Yq (Yx (Yk (Yv row68_118 row68_58) (Yg row68_66 row68_74)) (Yr (Yn row68_82 row68_136) (Yp row68_480 row68_45))) (YK (YA (Yu row68_76 row68_52) (YE row68_137 row68_249)) (YP (YL row68_175 row68_361) (YN row68_126 (YS row68_561 row68_139))))) (Yaa (Y3 (YZ (YV row68_297 row68_54) (Y2 row68_99 row68_12)) (Y6 (Y5 row68_16 row68_218) (Y8 row68_53 row68_77))) (Yaf (Yac (Yab row68_216 row68_481) (Yae row68_46 row68_555)) (Yai (Yag row68_185 row68_186) (Yaj row68_298 (Yak row68_482 row68_299))))))))
  (.d 27 (.d 24 (.d 46 (.d 58 0x1486091f8d07411188d05c11140144c111008036690c83030030b2042605092a41a090480c1021031540635008914 (.d 58 0x11218211f8211f2a01d0bf1b04118888170411401113041100800d9a10c8300c0090b0130a8130a1b90981109039030490215101813008a16 0xa43091f858f880741a361a170289434480a2211100287c0c38401b710c920602c2cfa131108b88340c0c1e044d018896)) (.d 52 0x11218211f8691f0801a0411888817041140a111041100a10f8510f1000d9c10c8900c06f0a86f0a1090984108ac106881058e9029510181301011000a18 (.d 52 Zc (.d 52 0x11218211f8691f0801a0411880817041140a111041100a10f8510f1000d9c10c8900c06f0a86f0a1090984108ac106881058e9029510181301011000a18 (.d 64 0x1486082006c7c4e1a0885c11160444e29110a43e150f10036710c8903091098442271068841615030ec08550193c0205000916 0x1121820200691f0231b0411880817041140a111041100a10f8510f1000d9c10c8900c04f0a84f0a1890984108ac1068810586902881021510184f008a18))))) (.d 24 (.d 23 (.d 58 0x490c111f8223e13874108c4211401226084402006cd10c888180602e028581b0a836142642604849510685205104085480c69008996 (.d 58 0x490c111f8223e54074278d82118842280244c10880400d9a219110300c05c050b0361506c284c84c090905205104085480c1b008996 0x2486111f8247c201d02c6c211288440110e84438e10c9d030480b8742c0f0a83c28b90988424e1068c40a21021a4060f008916)) (.d 23 0x11218211f8231f0191b8b11b041188411401513041100880d9990c87a0c0800b8390a8390a1190980508a990680d0504d0295101839008a16 Zd)) 0x1a90c1d47c03a3706919002898464442321f08d0f05c06ce84326b81812f0a897850174227420d11d058668151140625e0107b000a94)) (.d 24 (.d 42 (.d 48 (.d 58 0x21218411f8891f2961d08118888182201508114081101000db810c9200c0510b06b0a86b0a3a90988108ba1068c102aa101a01008a15 (.d 58 0xd24303447e1448f91d01d0246360684623280a81a1140012260f44440d08803d10f83d21e2d44321bc0601e70a83ce1427e4260c48443090584d2050d040844480c1e7008b98 0x1486091f8647c201d01c6c0d188e0540d1401448291104440290f8543c710c89030130a84c28650984422a1068640a1d021540613008918)) (.d 52 0x21218411f8491f1001a08118888180811414111081101410f8a10f3810c9200c0770a8770a299098810882107b6106901058c102aa10188b01241000a18 (.d 52 0x22430847e640d041188d030104505088841101421f1443ce0864900c066150cc289484c41089420f4841a4082c610290204544061980563000998 (.d 52 0x1090c1047e1923e1001a0408c4020603c02a081140a0888204402821f0a10f1c0864480301ae150d70a10c84c20422ac20d101058e0814a840605602041000a98 0x124305c7c390d0111880c3004458040a81114022271444408880510f8521e0c03670864480c26a130842224834110588606084085480c43008998)))) (.d 60 (.d 52 0x9218447e0b1f150783a1a08462281508450511108440510f8a43c400db8432480c09c2a270a32426210882c1c610682c183103aa40639000919 (.d 52 0x19218311f80a1e1701a1b0150611295111061101510f8790f0310e0880daa10c8d80c07f0a87f0a2290986109029070810682906029050910293901819000a19 (.d 52 0x41218088fc2f47cb1c3c6401a0648c4324500722328111064880a043e2821e1e40d81c869c0432480182970a94b850404220721022106b6681c3d40aa820370d000a99 0xc860a3e061e0f0d014620a2c0415028a0144e2a2205100a87c2c3c241b390c89061442612110305098180c08560313008897))) (.d 60 (.d 45 (.d 57 0x21e21cb008603 (.d 57 (.d 61 0x9218111f8581e8901e2401c84016890150211287111021100710f8290f0110e0a80d8e10c8480c02b0a82b0a0b9098610882905031038690187f010a18 (.d 61 0x8090c0e11f85923e0e807a2400f03711880922f09805a1b88a0091139402220dc44050087c5010f12801b7004324800604670a88ce1462e4263308441210802420b18040ea8080c4db010b9a 0x1c860d1f82c7c241e8a8787c1c83c621a16850540f1402c483d11064403d0f87c3c4a0daa432360c06c2a1b0a25c2633089fc0631010918)) (.d 58 0x21e21d3008603 (.d 58 0x9218647c181e1807411188445011119444411101443e290f0c036e10c920301f0a87c28c9098242419088442009058440e2102aa40613010919 0x21d21c8602)))) (.d 52 0x1c860d1f82c7c2a1e0c8680f188605a141503c500b120f44419100f43e1f0f06036a90c8d8301b0a86c289709ac41a25039fc0631010918 (.d 52 0x19218311f8181e1701a060169b0150611295111061101510f8790f0310e0880daa10c8d80c07f0a87f0a2290982907141068290602905091029390180b010a19 (.d 52 0x290c2c7cec3c641a048c4085a122c09140489ca4441220290f8a8787836e219240c14854a4281e111d06b981c2c0aaa035b010898 (.d 57 0x21e21cb008603 (.d 57 (.d 65 0x1921804208291f0181e0501c8901a0051883516050150051403513829120f11102d100f10f8790f0c00daa10c8d80c02b0a82b0a2e909861089f901807010a19 Ze) Zf)))))) (.d 60 (.d 46 0x9218223f12078400b89015042251c44410880710f8521e044381406ce10c8901802c2a058513909842120441c2083411060120a1440c3480c1f010999 (.d 52 0x19218091fa701e20a1a02919011189b8170a015011140a111011100a10f8510f0860d9d90c8380c0a50a8a50a0130902708a21029f9019ed01239000a18 (.d 52 Zc (.d 52 0x7218347ca81e23868031902c620b16020540b1402c4e391102c40390f8743c2e0da7c322e0c0e42a390a05c220f06ac40a7f01a1404ab000919 (.d 57 0xc860a3e061c8f0d014620a2c0415028a0144e2a2205100a87c2c3c241b390c89061442612110305098180c08560313008897 (.d 57 (.d 65 0x1a4303882240f1181c9383400c62138b088150062809c4e048948111016202043e1e878050e1381b5443236061c509862110f4142a818ed018998 Ze) Zf)))))) (.d 60 (.d 61 0x21ea1e0602 (.d 61 (.d 64 0x22430a0801d8f8701e88231104505088841101421f1443c1d06c490d38219240301d8543b0a3221308c240f84413072920d04c183081d51018998 (.d 58 0x41218081002f47c1e83d0de1d0648c4324500722328111064880a043e2821e1e40d81c869c0432480181070a8838519042620211039081108346040ea82030cd000a99 (.d 58 0x9218647c201e9807411188445011119444411101443e290f0c036e10c920301f0a87c28c9098242419088442009058c40ea90184c0419000919 0x2490c080801a23e1081e8740e82c4480e2232d111058880b443e2d21e1580dbf0864a20301e6150f30a38484c484220e210281068d881d7a4060ce020f1000a98))) 0x184861211f09007a1881e050462009178504500111380c4463c1110504403c10f87843c2c80d81c434a810c8d803018b0a862c2895909860422051080e041a7e10184fc04139000b1a)) (.d 60 0x19218311f9701e1b0150611295111061101510f8790f0310e0880daa10c8d80c07f0a87f0a229098610902907081068290602905091029390180b01019000a19 (.d 60 (.d 52 (.d 56 0x19218311f83c1e11a1c1441a0611885015061140151305111061100510f8290f0340da790c8600c05f0a85f0a1e1098250883d073290687d039f90181d000a19 Zg) (.d 52 0x9218447e121e1f86890150844a711108440710f8a43c110e0a836e10c920302b0a8ac28b90986c24070884c1c39068141431028240869018919 (.d 52 (.d 56 0x41218088fc2f47cb1c386401a0648c4324500722328111064880a043e2821e1e40d81c869c0432480182970a94b850404220721022106b6681c3d40aa820370d000a99 Zg) (.d 56 0xc860a3e061c0f0d014620a2c0415028a0144e2a2205100a87c2c3c241b390c89061442612110305098180c08560313008897 Zg)))) (.d 60 (.d 58 (.d 52 0x19218311f8151f0501e0de1d0b81a06118861140151305111061100510f8290f0840da790c8600c05f0a85f0a1e109825089e90687d039f90181d000a18 (.d 52 0x1490c1447e1903c04e1d0f00d084054032260a1128b8888284402e21f0690f02887042036862190d80c05d8542ec2861213059090088341a40e0e205209018a98 (.d 52 0x14861a3e041e2d0e9906822311114148884440521f150f1006c2434e219240c15854ac2822112106b681c440aaa0371000897 0xc860a3e021e030e878680a310516020a814500a27151102880543e161e120d9c8644830a2130908898180c08560313008897))) (.d 58 0x9218647c601d04462111404446511104440510f8a43c300db8432480c07c2a1f0a3242609090642211080241611038840aa90184c0419000919 0x21e21d0602)) (.d 52 0x19218311f9381e0a01a0411893015041140211291111061101110f8790f0110e2a10c8d80c0770a8770a2490986108ba1068c105891029b90182b01019000a19 (.d 52 0x9218447e281e1806890150844a711108440710f8a43c110e08036e10c920302b0a8ac28b9098842461068c40a690182c0213000917 (.d 52 (.d 64 0x190c10803c3c0a1a048c470541228151104880543e161e090d1c864483016150b0a1484c2422920d0d058181c540a560305000898 (.d 58 0x1321810400d47cc60e9c21a05a310b4500e88cb51105a202d43e2d878820dbf219288305c854b90a0921107420508340f05bda0710c0abd80dff000999 (.d 58 0x24860c8f8401e2803a0c068108c421140a222084402887c290f0221a38432240602f0a85e14264261084439058c2052a4060180809000997 0x372180c1002747c30c3c1b01d08f0d02146210a280551190e8882144043a1f10f0f2f48647983023e1511f0a21484c364220aa107f90680b81c9340a8de0304d000a99))) (.d 65 0xc8604410a1e090d00c620e2c1415018a01c4e2a2203100a87c2c3c201b390c890600c2a06144509848441c0c560305008897 Ze)))))))))))) (.d 24 (.d 23 0x2486111f88462211408440380db84324c0c1202e150b04c2a130a3242609090642281068c40a09022a40627010914 (.d 23 (.d 42 0x11218211f8231f0191b8b11b04118888150411401513041101990c87a0c0800b8390a8390a1190980508a990680d0504d0295101839008a16 0x9218447e491b80c6c90150844a711108440710f8a43c110e08036e10ca2030140b8ac2a2b0a2e42621090541c61068541831029a4060b008919) Zd)) 0x244861711f0fc46e005198064641b11886c4504f91106c4404f90f89f43c3c40d832434dd50cb1903051f0a947c28215088fd41a12d0387140abd101856c022a3000b18)))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,a4⟩⟩,⟨⟨a0,j⟩,⟨d1,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨w,e2⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,n⟩⟩⟩⟩⟩,⟨⟨⟨⟨x,rowX63⟩,⟨p,L⟩⟩,⟨⟨d6,a3⟩,⟨c1,I⟩⟩⟩,⟨⟨⟨c,b4⟩,⟨A,b7⟩⟩,⟨⟨b2,B⟩,⟨J,⟨r,n3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨C,q⟩,⟨K,c0⟩⟩,⟨⟨F,d2⟩,⟨c9,e1⟩⟩⟩,⟨⟨⟨j8,n9⟩,⟨e9,r9⟩⟩,⟨⟨l9,q4⟩,⟨r7,⟨m4,score61⟩⟩⟩⟩⟩,⟨⟨⟨⟨score62,plusadv12⟩,⟨plusaug18,plusaug20⟩⟩,⟨⟨plusaug23,plusaug40⟩,⟨plusaug41,plusaug42⟩⟩⟩,⟨⟨⟨pluscross67,pluslocal67⟩,⟨plusparA2,pluspolar62⟩⟩,⟨⟨plusrootb157,plusrootb158⟩,⟨plusrootb159,⟨plusrootb160,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q4 with q4|q4
 ·exact FastSum72.sumFalse
    (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
    (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Ys (YG (YR Xti (YX XhW XHd)) (Yy (YI (YD Xau (YC X1 XcB)) XMC) (YB (YF (Yw XO XdM) (Yi Xa6 Xf9)) (Yj (Yl Xdi Xa5) Xte)))) (Yu (Yk (Yo (Yf X4 (Ym Xac Xak)) (Yz (Yt Xay XbD) (Yv Xbt Xa9))) (Yn (Yg XaZ (Yx Xbs XcJ)) (Yp (Yr XiS Xaf) (Yq XtV Xhs)))) (YS (YK (YA (Yd (Yc Xa (Ya XnZ XY))) (YE Xrp Xdh)) (YP (YL Xeh Xc9) (YN Xz XH))) (Y2 (YV (YU XbS XbE) (YZ Xbf XiP)) (Y5 (Y3 Xe2 Xrj) (Y6 Xi0 XrA)))))))
    (.d 23 (.d 26 (.d 52 0x91c84470131b9686811158844c091288444800d34430180b8142a0f0a03c26a90902422d10683c122902aa40669008915 (.d 52 0x5423905411c04cc8dd5500683a5e3004711601848ac11c44e0c2226030112830888809044208e21f02410f009087490803487021805a00b83998501ccc2665521201810806608142384086e42030733008c9a 0x711c8384701911b870068287180324561911300c4461911100c43e6400d3104303f00b84642a05b0a016c26bb909070422c41068a840a0310224c40605b008b17)) (.d 42 0x211c8411c02d1b86116009158c015061138111301111811110b1108710f8b10f0590e8d00d3810c1200b8250a83b0a03b09be90903108851081c106aa101897010a1a (.d 54 0x111c842380a46e1f0d821158302a1044c20888a1109421e1443a38069c10c120170ec281d84d9909082110241c0483031050d2070440aa880c09008999 (.d 54 (.d 51 0x21b219b008603 (.d 51 0x223908470148dc501b2803308456340a84113082222844250878510e9801a704304805c4f0a09e1352424208404105182070240aa880c73010998 0x2472111c0546e041b07066051603c560a150144e1d130744451108143e510f0a43a3c0d38430480b87c281f09b342421088d40e0702aa4061f01091a)) (.d 54 0x1111c83c2380a246e3780d80411683c22b06a0541e08983c11114422128843c2888747200d39021822402e1d78503af09b392121004220188380310605c20a1f240ab2880c373010b99 (.d 54 (.d 52 0x111c842380a46e140d8561a0422b06054208984111142212843c28874700d382182402e1d8503b09b3212044221884021070420c1e40ea880c21008999 (.d 52 0x68e4251b86c362c068198c0091602a2b0244e1489829110f2210243e3c8783d0e8481a06432a88606c0b84a1409426a084831088360e06c182481cfd01899a (.d 41 (.d 51 0x91c84470151b8a86c2c1a1106611158605221130844451109443c290e8b034e10c1202e1b0a06c26d9090e420270709c183103aa40633008919 (.d 51 0x51c8091c00b1b8681b0bc1a3d4198091586c1511e148111301111029108290f0150e8820d0710c0240b8290a0290992f080670706706085038550185b010a19 0x21a2198602)) 0x311c8308e01e46e050360611582c0a830052182260c1110f08847843c1e21d1600d2a08606c02e166140b309a5c8480441c2820d011060508285e40e7e2030af010a99))) (.d 54 0x51c848e1e86c122b6c15088984444381a710c1205c2c2a3e141f09888440c1c060c0d050d81dac0aaa0303008895 (.d 54 (.d 52 0x111c842380a46e100d8561a0422b06054208984111142212843c28874700d382182402e1d8503b09b3212044221884021070a2070a40aa880c21008999 (.d 52 0x68e4251b834362c068198c0091602a2b0244e1489829110f2210243e3c8783d0e8481a06432a88606c0b84a1409426a084831088360e04c0e1b814fd01899a (.d 41 (.d 51 0x91c84470151b8986c2c1a1106611158605221130844451109443c290e8b034e10c1202e1b0a06c26d9090e420270701c0e2b02aa40633008919 (.d 51 0x51c8091c00b1b8661b0bc1a3d4198091586c1511e148111301111029108290f0150e8820d0710c0240b8290a0290992f080670701d03869028550185b010a19 0x21a2198602)) 0x311c8308e01e46e020360611582c0a830052182260c1110f08847843c1e21d1600d2a08606c02e166140b309a5c8480441c2820d0a1050a881c0a40a7e2030af010a99))) (.d 54 0x211c8411c0511b8681b0091603d1582c15009138791307911141108090f9410f0a10e8e80d3810c1200b8770a07709b31090810880907009060d10381d02aa101873010a1b 0x4472108e0291b8a03608456340a84113082222844250878510e8e01a704304805c4f0a09e13524242084011058e2071640aa880c23010997))))))))) (.d 23 (.d 22 (.d 52 0x48e4111c0bc34084581089c09128421f344303a05c180b00a1506c280d84c9909012110441ca8834110605205144085480c79008996 (.d 52 0x48e4111c2c0340dc60108b021138421f384304205c480b02a1504c280984cc909042110441c08830210586205144085480c13008996 0x2472111c0246e201a02c6021120843e110e04436e10c1d02e480b0742a0f0a03c26b90908422e1068c40a21021a4060f008916)) (.d 22 (.d 40 0xc60814082c3070c185058706 0x91c82238034622c8c02116080280844e05894210f99a181c02e200581d0a03a1323424018454d068520a09c0a5480c1d008995) 0x891c8054700fd1680944a0291180a43e9ad0c0ba82e8800b023c2a2710a09c4260b908a6b41a1910588440a029022ca406271008b13)) (.d 26 0xe91c81f23807c46e2278c00d91681f22b07c44c0668941f1110f801a4e44307bc05c0410a8a4614148c260328453910680e20b0f340a98480c523008b95 0x231c8171c0271b8331882f168171582d1300d1282d11099108990f04d0e88e0d2bb0c2680b8db0a0db09837080830688f0380502acb0184d008a17)))
    ⟨⟨⟨⟨⟨M,⟨U,d0⟩⟩,⟨⟨a4,a0⟩,⟨j,d1⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨⟨w,e2⟩,⟨b9,b0⟩⟩⟩⟩,⟨⟨⟨b1,⟨b3,x⟩⟩,⟨⟨rowX63,p⟩,⟨L,d6⟩⟩⟩,⟨⟨⟨a3,c1⟩,⟨I,c⟩⟩,⟨⟨b4,A⟩,⟨b7,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨J,r⟩⟩,⟨⟨n3,C⟩,⟨q,K⟩⟩⟩,⟨⟨c0,⟨F,d7⟩⟩,⟨⟨c9,e1⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨q4,⟨m4,score61⟩⟩,⟨⟨score62,plusaug18⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨⟨plusaug31,plusaug41⟩,⟨plusaug42,pluscross67⟩⟩,⟨⟨pluslocal67,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree67NrFlat_part5 M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug40 plusaug41 plusaug42 pluscross67 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluspolar62 with pluspolar62|pluspolar62
 ·exact tree67NrFlat_part6 M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 pluscross67 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact FastSum72.sumFalse
    (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
    (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yj (YQ (Y1 XIH (YT Xj1 XsO)) (YH (YC (YG Xao XHv) (YJ (YI XC XcB) XA2)) (YF (Yy Xag Xwc) (YB (Yi Xa6 Xf9) (Yl Xdi Xa5))))) (Yp (Yz (Yf (Yh XT XBA) (Yo (Ym Xak XbD) (Yt Xbt XaZ))) (Yg (Yv Xbs (Yk XcJ Xc8)) (Yn (Yx XiS Xaf) (Yr XtV Xxm)))) (YP (YA (Yq Xrp (Yu XmW Xdh)) (YK (YE Xeh XaU) (YL Xc9 Xz))) (YU (YN XH (YS XbE XiP)) (YZ (YV Xjt (Yd (Yau (Yc Xa (Yb (Yb (Yb (Yb XgJ XI) Xo) Xp) Xs)) (Yc Xa (Ya (Ya (Ya (Ya (Yb XeJ XN) XI) Xo) Xp) Xs))))) (Y2 Xi0 XrA)))))))
    (.d 45 0x191b0a11a9391a079180c0168611486112811110710f8610f0710e8390e2010ca810c07f0a87f0a1f9098310884907849068b105881041f90204301839000a19 (.d 45 0x91b2846a811a12460b81688442710f8843c710e8a438110d9c432e10c13c2a4f0a2e42621090641631030c40a690213c0427000917 (.d 23 (.d 49 (.d 45 (.d 50 0x151b0ea340b064880c43d182f82d064560288821101b2196c4300f8586d0a8da14084200483c09068360976410d2811a5000995 0x1a3615468100c8ac1885a303b05a088ac111014219404300b858410a88214044200a83c150680609494107e81111000994) (.d 50 (.d 39 0x1a222140403859a50202609224320a8d9510c01a010a454a884c44168803109064228d020138990 (.d 40 Zh 0xd8171d4000e828490103e163f4080b824b90c81a36544300889041082a2131205a100c8711a04220020500809c0d058994)) (.d 39 0x1c4443012a40807079043207068246c850c01c0e0d008445485098805a221883064211a0384e0d058912 (.d 40 Zh 0x48173d00028286404161655020182524320a36710c088908420e2131816880c8c468102805058892)))) (.d 49 0x91b0823530468a00c42114842250c43e10878310e8321c5443270860480b812160ac2a15850c909842110841e108346905862082a4081580863000999 (.d 45 (.d 38 0x44440b850170100a167e4083283cc90c8ca0d0646cc8860170ab2026214182881819008622a4e426498bc651a0993 (.d 40 0x91b09c682e188e05a091502050081304446091104440550caa430190a86428490983c1e0f0680c1259042a40821018915 (.d 50 0x911b121c68024191008621a0168180500c11202d444181101cb432e590c03602e1a10a8684287d9098c042005b04911c10007032f440821f000b15 0x1f110240b8470a065000b9041f90200d049390c8191b2650c025120470a8850814d09846168ae18806190c71a03d10012140a14))) (.d 50 0xf46c2da3404c190500c44305a0722b02511040880a6432a62180640b8198594c42610210021078108340dc129da0410d010a93 0x288d881468010321e41884b8bc5605a0622b05911070880e6432e42180330a819851964261c21003d0781e83407412d220418b010a94)))) (.d 23 0x290e1c43eb80b9c43a4f0a09c004f010842431029a408710c84436091b38430211093c2a31032e426491820468a11a8843c19058917 (.d 50 0x5112f8171b4284a8005d040da0207c2cd28101b048120f3643204834151b362181b42a108403d18058321d4681088019158995 0x1d817104283280039040820205c2c7e810030482a0f284320a8340d1b202181042a088402d1804032154680888011158994)))))
    ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨d0,⟨a4,a0⟩⟩⟩,⟨⟨j,⟨d1,N⟩⟩,⟨⟨a9,Q⟩,⟨w,e2⟩⟩⟩⟩,⟨⟨⟨b9,⟨b0,b1⟩⟩,⟨⟨n,x⟩,⟨rowX63,p⟩⟩⟩,⟨⟨L,⟨d6,a3⟩⟩,⟨⟨I,c⟩,⟨b4,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨B,J⟩⟩,⟨⟨r,C⟩,⟨q,c0⟩⟩⟩,⟨⟨F,⟨d7,d2⟩⟩,⟨⟨c9,e1⟩,⟨r9,q4⟩⟩⟩⟩,⟨⟨⟨m4,⟨old62,score61⟩⟩,⟨⟨score62,plusadv12⟩,⟨plusaug18,plusaug20⟩⟩⟩,⟨⟨plusaug23,⟨plusaug41,pluscross67⟩⟩,⟨⟨pluscut3,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases d6 with d6|d6
 ·exact FastSum72.sumFalse
    (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB)
    (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YF (YY (Y4 (Y9 XfU Xtk) (YW XCA (YT Xaz XfV))) (YI (YG (YM Xao XHn) (YD XcB (YC Xdz Xx))) (YH (YJ Xag (YO Xd2 XO)) (Yy XdM (Yw Xf9 Xdi))))) (Yv (Ys (Yl (Yi XT (YB Xas X4)) (Yj Xac (Yh Xak XbD))) (Yo (Yf XaZ (Ym Xbs XiS)) (Yt Xaf (Yz XtV Xhs)))) (Yp (Yx (Yk Xrp (Yg Xdh Xeh)) (Yn Xz (Yr XH XbS))) (YA (Yq Xbf (Yu XaH Xc6)) (YE XbC (YK Xi0 XrA)))))))
    (.d 44 (.d 34 (.d 40 0x822e065168470b07b8501322701d1201a8783243a2e21c0c90d8b8868154320ca1760d0a8fc8487e4220920f60d0601882891c10262053b1010a96 (.d 43 0x743c1e820a901bd20200c0eee830210680a180142e1082c19171ba150243a2087c3f030d20410446a0841501584a2d124360689011048997 (.d 41 0x222e021168fa0ac97052288280191382088c130440821f0150f02086ce342a146120a3088b28400141c0460d48d0601182c034122a20225d008a96 (.d 41 0xb0f05108803078a9010110681105809171c30a8210f8510902611021118b30812b1300d138a014242148f615811168210d809048a15 (.d 33 (.d 32 0x10404293150683 (.d 20 0xd0896821241e0a030f099a80824301217051738854443a48140d090c089242014281014820b0245a221b38108895 (.d 20 0x708b441e1509aa40409173842a3a0a0843e070910040301108446f9080cc4c491392050111688436b0108913 0x122e0345a1c89c0512032230643e0c86ccd0a9701404c261e8483d0883a0f0341a968300d058420a02c0c16810a9010994))) 0x21088a50403b09a61012e5060110c0110b8211720d0a8210e82109068111890802513061138321405414808160210d86c10805128a15))))) 0x3432210e0143c210d0c422290290c100907a64049d060142e09172742a090e8c42411050cc083a11028580516824360d120916) 0xa864e438721a2f088a800440a3a0805079a8081c1a7216090b8382c145ce215110e97848240882102513a00b1445a221b0d070898)
    ⟨⟨⟨⟨⟨M,U⟩,⟨a4,⟨a0,j⟩⟩⟩,⟨⟨N,⟨d4,a9⟩⟩,⟨Q,⟨w,e2⟩⟩⟩⟩,⟨⟨⟨b9,⟨b0,b1⟩⟩,⟨x,⟨rowX63,p⟩⟩⟩,⟨⟨L,⟨d6,a3⟩⟩,⟨c1,⟨c,b4⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨b2,B⟩⟩,⟨J,⟨r,C⟩⟩⟩,⟨⟨c0,⟨F,c9⟩⟩,⟨e1,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨m4,⟨score61,score62⟩⟩,⟨plusaug20,⟨plusaug23,plusaug31⟩⟩⟩,⟨⟨plusaug42,⟨plusaug8,plusaug89⟩⟩,⟨pluspolar62,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree67NrFlat_part7 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases c with c|c|c;linarith only[F,M,Q,a0,a4,a9,b0,b1,b2,b7,b9,bad62,c,c0,c9,d4,j,m4,p,plusrootb157,r,score61,w];linarith only[F,N,Q,rowX63,a1,a3,a4,a9,b1,b8,b9,bad62,c,j,n,p,plusaug20,plusrootb157,q,score61];exact tree67NrFlat_part8 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part10 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157;exact tree67NrFlat_part4 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;exact tree67NrFlat_part9 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part11 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yf (YD (YR (Y0 (Yad row68_6 (Y9 row68_27 row68_11)) (Y4 (Y7 row68_7 row68_8) (Y1 row68_4 row68_5))) (YY (YT (YW row68_17 row68_13) (YX row68_10 row68_2)) (YQ (YM row68_3 row68_149) (YG row68_50 row68_145)))) (Yw (YJ (YC row68_26 (YI row68_21 row68_87)) (YH (YO row68_98 row68_1) (Yy row68_36 row68_20))) (Yl (Yi (YF row68_39 row68_15) (YB row68_19 row68_146)) (Yh (Yj row68_483 row68_14) (Ys row68_24 row68_23))))) (YE (Yg (Yt (Ym row68_171 (Yo row68_244 row68_121)) (Yv (Yz row68_118 row68_82) (Yk row68_73 row68_136))) (Yp (Yn (Yx row68_353 row68_45) (Yr row68_76 row68_52)) (Yu (Yq row68_137 (Yd (Yc Xa (Yb Xv Xc)))) (YA row68_232 row68_175)))) (YZ (YN (YL (YK row68_423 row68_264) (YP row68_702 row68_139)) (YU (YS row68_297 row68_12) (YV row68_16 row68_67))) (Y6 (Y3 (Y2 row68_362 row68_78) (Y5 row68_250 row68_62)) (Yaa (Y8 row68_46 row68_57) (Yab row68_184 row68_299)))))))
  (.d 25 0x1911e00823101045e1508b4541148082250344445408850691014821e0bd43841a86c0810d25c0190e64300f185c2910910020e2004183ee82419b040072070c440a0688102d1008b99 (.d 56 0x319a1c0602 (.d 25 (.d 52 0x1d1e0491d8ee1a03d1981d190711787112821110710fad00c8d50c0070b8290981108ad108041071c106841060e7048890324d018a15 (.d 54 Zi (.d 56 (.d 22 (.d 38 0x40d821a1232404c406430c1210141c2830905878a 0x190315412250104424b10802c2e55019041a0b0c01478b00c8444a240b0804c1117844261c1a1006c241c0443e250a0915) Zj) (.d 56 (.d 22 (.d 57 0x21c21c8602 (.d 57 0x1c4784be1c9798680f119889c641c11787044a081111264401c10f89343824d0dad003213f0b8c202c3090a07042604108ad042049907889c1c70106889c183e50488840c309010b1a 0x14447a091d0102849a42006175501a0834241c120c051e34064444a381611178884c14641a33021a100e05072221f1d0a0897)) Zj) (.d 56 0x9080c3080c946421a206c41c0707 (.d 56 (.d 22 (.d 43 0xdb1102b7030963012459080ab90187150681ed0700710e00e10780710d81ed0600991e24580c82611289620b02611780e110026109803d1992c41a156c1b06ec1c02610f81361589630a0109088c1a (.d 40 (.d 53 0x1730442018d1101d940c5dfd0109ce42000bd0b865641a4841070b984362d330c121041801b91e09ce03257610f015844a2e6114815845e5cc110255a05005510980cc4662f661a177f06a173116807b0560011188d1a (.d 53 0x4d11067d030bad04a349080c430b89850712990e12990d88710c09850602bd1e23480c80711284f105807117a5311010f41401d519a18a1a36a81aa5311500710f87dc158071188c18 0x988843e1030eca095204203ac85cb01068caa0e2a8438aa083cb390d8ab6181954180c88f14800c81e21e01044a04c8a404117ace2203040501088cd3fe1a07003501345a2800ac041188b9a)) 0x18d11076503173104a7390800bd0b99590682b1070a6b0c02b10601b91e27380c8561128a9303856117a41814055109813d1903311985610f81ec158011188c15)) Zj) (.d 56 0x1824c0ea3221c0684 0x30820ca1b21c0604))))))) (.d 56 (.d 52 Zk (.d 39 (.d 54 Zi 0x28f0a47648380c1b090d0445e402711128887c8434f819050c0585d942622127d0688820240c220555018894) 0x211106840c019048804242a90b8c741c3f10e1244343f10d805c3031d060304789200cb1c04e7e1100e6426081191fd8685691d808462129050b15)) (.d 52 Zk (.d 54 Zi (.d 56 (.d 57 0x21c21c8602 (.d 22 0x48f0591d8bc38100680c8cc45190422f0844a04888210f9a0190142e0d0581b0a13213024240883951068220c0a40c5480c1b010996 Zl)) (.d 56 0x304121a0c3080645192036307088ec5050789 (.d 56 (.d 22 0x323c5591d8800e0ce06c58834025198308bc1844a03e220610face0645882c2c6140a5098038480c41ce3a0d0310600c8281cc0c3f203163010a96 Zl) (.d 56 0x1824c0ea3221c0684 0x306a0ca1b21c31d8605))))))))))
  ⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨a4,a0⟩,⟨j,N⟩⟩⟩,⟨⟨⟨d4,a9⟩,⟨Q,w⟩⟩,⟨⟨e2,b9⟩,⟨b0,b1⟩⟩⟩⟩,⟨⟨⟨b3,⟨a1,x⟩⟩,⟨⟨rowX63,p⟩,⟨s3,L⟩⟩⟩,⟨⟨⟨d6,a3⟩,⟨b8,c⟩⟩,⟨⟨b4,b7⟩,⟨b2,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨c8,⟨r,n3⟩⟩,⟨⟨C,F⟩,⟨d7,d2⟩⟩⟩,⟨⟨⟨c9,e1⟩,⟨j8,n9⟩⟩,⟨⟨e9,q2⟩,⟨r9,l9⟩⟩⟩⟩,⟨⟨⟨⟨q4,r7⟩,⟨m4,score61⟩⟩,⟨⟨score62,plusaug20⟩,⟨plusaug23,plusaug31⟩⟩⟩,⟨⟨⟨plusaug42,plusaug89⟩,⟨pluscross67,plusone62⟩⟩,⟨⟨plusparA2,pluspolar62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part12 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·exact tree67NrFlat_part11 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·exact FastSum72.sumFalse
    (ProximityPrize.SubmissionBinaryLower.ContextRows67.YcF k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB)
    (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yl (YQ (Y1 (Y0 XfA XCh) (YT Xme (YY XfV (YM Xb4 Xaw)))) (YO (YC (YG XcH (YD X5 XC)) XHF) (Yw (YH XaY Xv8) (Yi XIc (YB Xuj XT))))) (Yn (Yo (Ys (Yj X4 (Yh Xda Xhy)) (Yf Xct (Ym XbD Xbs))) (Yv (Yt XcJ (Yz Xc8 XEo)) (Yg (Yk Xaf XbX) (Yx XdQ (Yd (Yc Xa (Yb Xv Xc))))))) (YK (Yq (Yr XDO (Yp Xhs (Yd (Yc Xa (Ya XnZ XY))))) (YA (Yu XEb (Yd (Yc Xa (Yb (Yb XnG Xa4) Xj)))) (YE Xdh Xeh))) (YN (YL Xz (YP XH XbS)) (YU (YS Xc6 Xcj) (YV Xf8 XrA)))))))
    (.d 36 (.d 49 0x2b48d152806201522d05e11581708a417044a5c802405e111016e87c2e043c718a1d05a10d82e0868718c320be2181f4b0b029c84827142217420c20cf04051681c2ec40c1e4a043239000c98 (.d 23 0x218a0b8602 (.d 23 (.d 48 Zm (.d 20 (.d 50 0x2193178602 (.d 50 0xb2340c306440a0c47421802c22b0b00480b08880030f873a1d0584380e78642b10c23601703642a2dd0505bb0982c212056c228d8838021060abe0805740e1078145bb008b98 (.d 50 0xa91a14c06497a1800445a1211582c0481211101f43e6e50e8484383730cae602e0350a99b02866d098444240dd08ae641c06506920418065058f3c1002d0388540a66d008b19 (.d 50 0x4192062218145c80b8c2c9070707 (.d 50 0x1523402246622b0c92a818acf83000445a0908ac2401202422201f43e3728741210e06e61979002e01a854b380a16721302242406e845e410709020c02440e10a814b39008b98 Zn))))) 0x2062818145c80b8828309a41c5008708)) (.d 48 0xe8d0c64661dc3003d1780e8b81c4560e2220210f838870b402e1aa160070a814848044200820d4910602082c39c101120524d010a94 (.d 20 (.d 50 0x2193178602 (.d 50 0x28d0a46648320c18890c0445640241111088708430f817050b05855942422117d060881c240a220455010894 (.d 50 0xa84683e5233193e19171a0c021345c00822d048115824088807c43e37221d04810e06e4864b9802e01a21515e20a0af184c4de42406e211024106a03083009041610a20515e3008c97 (.d 50 0x11199832406228b890c20170c2c28243038789 (.d 50 0xa91a1ec91984561912a818967c18001116812115824012012111007d0f86e50e81210e03730c9e400b80350a8b380a0b390980890900dd08a2c1060091038215028b39008c17 (.d 50 0x10c945c6083030684 0x319a19218a0bb060605)))))) 0x188d1ae4668d0317aa180188bc0245a1e0240f10f0fc8743c4360f21a0fd0c8fc861b002e4c0142610984c8443c41e5a20c0950488e8202ec0e0e2044c1008a98))))) (.d 23 0x22468009168584562c01205844408d0f96543a1610e0b2c322c10c2b802e23f0b0564240550885841a161058724123470404240c1f50209e406521000b16 (.d 23 (.d 49 0x22468d8031009168b08acb00482c22208d0faca87458438596192c10c21005cd1c2c2b21205508a108385841a2c20b1c9049a38207d4080d203311000a97 (.d 20 (.d 48 Zm (.d 50 0x2193178602 (.d 50 0x51a09064401885060111588048111104438210c2c02e030b02c2a240a09426110904422b1070441a11059541019029540425008917 (.d 50 0x391a1010c8a98600f22f0e1158e0090384440821f24d0e87087049c32382185a00b8068548e828476130e1090108456841c1c20d0e1058808247cc102220523b008a99 (.d 50 0x4192062218145c80b8c2c9070707 (.d 50 0x191a00a8cc368646b03139c180128bc18456180240611100f87c3f43a0c21c07f0c8608616f02e39c141cf0982684801c22b7a0e0610683082c1e4120e6051cf008a99 Zn)))))) 0x191a0611983c1882517861158c0120611101f0f8610e0c10c2a00b8450b0580a0590980708aa1070610686105879049a5040290284b021f9010b1008a18)) 0x23d1a1fe1198a2d1788f115af801208f11101a90f85950e88f10e02cb0caf810c3b400b82470aa4510903f90890590690590595710486d30407b502840d0223c5010c16)))
    ⟨⟨⟨⟨⟨M,⟨U,a4⟩⟩,⟨a0,⟨j,N⟩⟩⟩,⟨⟨d4,⟨a9,Q⟩⟩,⟨⟨w,e2⟩,⟨b9,b0⟩⟩⟩⟩,⟨⟨⟨b1,⟨a1,n⟩⟩,⟨x,⟨rowX63,p⟩⟩⟩,⟨⟨s3,⟨d6,a3⟩⟩,⟨⟨b8,c⟩,⟨b4,b7⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨c8,r⟩⟩,⟨n3,⟨C,F⟩⟩⟩,⟨⟨d7,⟨d2,c9⟩⟩,⟨⟨e1,j8⟩,⟨e9,q2⟩⟩⟩⟩,⟨⟨⟨r9,⟨l9,q4⟩⟩,⟨⟨r7,m4⟩,⟨score61,score62⟩⟩⟩,⟨⟨plusaug20,⟨plusaug23,plusaug31⟩⟩,⟨⟨plusaug89,plusone62⟩,⟨plusrootb157,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part13 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q2 with q2|q2;exact tree67NrFlat_part12 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[B,C,F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,d7,j,m4,p,plusaug23,q2,q4,r,x];linarith only[F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,plusaug20,plusaug23,q2,r,w,x];linarith only[B,C,F,Q,rowX63,a4,a9,b3,b8,bad62,c,c9,e9,j,m4,p,plusaug20,plusaug23,plusrootb157,q2,q4,r,x]

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part14 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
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
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157;exact tree67NrFlat_part13 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62;rcases c with c|c|c;linarith only[B,C,F,M,Q,rowX63,a0,a4,b1,b7,b9,bad62,c,c0,c8,d4,d7,j,n,p,plusaug23,plusrootb157,q4];linarith only[B,C,F,N,Q,rowX63,a1,a4,a9,b1,b8,b9,bad62,c,c8,j,n,p,plusaug20,plusrootb157,q,score61];rcases r9 with r9|r9;rcases d6 with d6|d6;linarith only[B,C,L,N,Q,rowX63,a4,b1,b7,b9,bad62,c,c0,c8,d6,e2,e9,j,n,p,plusaug20,plusaug23,plusrootb157,q4,r9];rcases pluspolar62 with pluspolar62|pluspolar62;linarith only[B,C,L,N,U,rowX63,a4,b0,b1,b4,b7,b9,bad62,c,c0,c8,d6,d7,j,n,p,plusaug23,pluspolar62,plusrootb157,q4,w];linarith only[B,C,L,N,U,rowX63,a4,a9,b1,b4,b9,bad62,c,c8,d6,d7,e2,n,p,plusaug23,pluspolar62,plusrootb157,q4,score61,x];linarith only[B,C,N,a4,a9,b0,b1,b4,b8,b9,bad62,c,c8,e9,p,plusaug20,plusaug23,plusrootb157,q4,r9,score61,score62,w]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionNrFlat67Part1

section UnitCompanionPb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree68pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (r:0≤ z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (M:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (e7:0≤ 1+4*T+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (j0:0≤ 6*k+4*a+2*d-4*z+22*i-2*b+4*v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (b2:0≤ -a+z∨0≤ -2+a-z)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug44:0≤ -(xr)+(0)∨0≤ (xr)-(1))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusbs:0≤ i-b)
 (plusparK2:0≤ -k∨0≤ k-2)
 (pluspbc113:0≤ (a+R)-3∨0≤ 2-(a+R))
 (pluspbc129:0≤ (o)-3∨0≤ 2-(o))
 (pluspbc13:0≤ (R-a-rA+o) - (-4)∨0≤ -6-(R-a-rA+o)):
 0≤11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (Yw (YY (Y4 (Y9 (Yad row68_6 row68_11) (Y0 row68_7 (Y7 row68_9 row68_32))) (YW (Y1 row68_18 (YR row68_5 row68_17)) (YT row68_13 (YX row68_10 row68_3)))) (YC (YQ (YM row68_33 row68_26) (YG row68_35 (YD row68_1 row68_36))) (YO (YI row68_20 (YJ row68_39 row68_15)) (YH row68_29 (Yy row68_14 row68_24))))) (Yt (Yj (Yi (YF row68_56 row68_70) (YB row68_433 (Yl row68_60 Xyh))) (Yf (Yh row68_729 (Ys row68_30 row68_131)) (Ym row68_142 (Yo row68_371 row68_52)))) (Yn (Yk (Yz row68_504 (Yv row68_164 row68_12)) (Yg row68_67 (Yx row68_730 row68_187))) (Yq (Yr row68_69 (Yp row68_424 (Yd (Ye (Yc Xa (Yb XiB XeK)) (Yc Xa (Yb Xu XiB)))))) (Yu XoQ (YA (Yd (Ye (Yc Xa (Yb (Ya (Yb (Yb Xd Xp) Xc) Xq) XX)) (Yc Xa (Yb XhH (Ya (Yb (Yb Xd Xp) Xc) Xq))))) (Yd (Yah (Ya (Yb (Ya (Yb (Ya (Yb (Ya (Ya (Ya XK6 Xdd) X2) Xbc) Xaa) (.mulL 51 Xo)) XLa) XaT) Xd3) Xps) Xa)))))))))
  (.d 30 0x30d8a0781c58121a03108188d244e060507010889 (.d 31 (.d 23 0x1c87017098701f0c43604800270383a2c0741404818210c058175d44e138240507098e (.d 17 0x1b90a8f04381b9068dc418082088f003e0650d8164000440f025c580130500b4320830801640c3210c0dc02e80f13841412083070b13 (.d 32 (.d 42 0x18854310e02a0d184181807c230001e1204c5806828030c84606244303005d0b1385c2a09404158247f070992 (.d 38 (.d 43 0x7a150790e014834378401281f07f0d81c8000683c03e0800b090278b010c1400a190790c03c05d0344e0382b02b070a92 0x8d0a80b009190e0790680a088ce0f8030d8470400b090251600d0c80b0808b031190c1180b850132031384a15843010cd070a14) 0x1c50a9a88705041a0e20c3500f86382010c240f22c01905010864f0430710170d01336489c620541e202349070a91)) 0xb442a4610e0b441a2810600c8221ea1011803e0f50001f03c0c90400cc080dd160014140490c80cc200f5031b84305a00bb1544e53d070b14))) (.d 36 0x403e280110e862c3414582c50310247c4e2808f07078b (.d 32 (.d 17 (.d 22 (.d 40 (.d 34 0x2854b00920c40401078309060a202c28503059422184820a0302878e (.d 34 0x7162889c3044062112100586c1416060603000889 0x7942a0320108208b780802803c0320f0f3090288b064c147901606b080f28502ec160c218089109e4088f68489622700c140a93)) 0xc5840a1f13a01f443a7838b059a0a140c2809500078b) 0x3b008cc114c8402007c410e8941e07c082c83c09160620a2c02c07840590a0520b330483c89c3b028991) (.d 22 0x450a86c02890605022fc100b83c070788c240b160dc14880b03c20450a07c16190c03c42b61225c4e1b028913 0xd60305c022a044900f10e041241e048b01105100160342020850210c01221540483c89c81028990)) (.d 17 (.d 38 (.d 41 0x4101a00240e18b0505060b340c88608133e2740524824f07078d (.d 37 0x509a820240e20783160a0a24301884812be2720524824d07078d (.d 40 0x410186044a040101f090e8607834081a0f071608828342816211812ad89c8050320921070891 0x1040807d500221d0c586828b058a067c4e40a0f07078b))) 0x81120402810507862c1414182d10c08267c4e4824f07078c) 0x2089020103c2810307862c1414486031088247c4e2824d07078d)))))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨r,⟨h8,b0⟩⟩,⟨b3,⟨x,c7⟩⟩⟩⟩,⟨⟨⟨h,Q⟩,⟨M,⟨y,b7⟩⟩⟩,⟨⟨e7,⟨rowX63,b9⟩⟩,⟨N,⟨f1,B⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,p⟩,⟨j,⟨e4,j0⟩⟩⟩,⟨⟨a4,⟨L,a9⟩⟩,⟨b2,⟨a2,a0⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusaug2,plusaug26⟩⟩,⟨plusaug37,⟨plusaug44,plusaug90⟩⟩⟩,⟨⟨plusbs,⟨plusparK2,pluspbc113⟩⟩,⟨pluspbc129,⟨pluspbc13,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤11*k+3*a+2*d+1*o-2*(a%2)+51*i-15*b+2*H-1*T+8*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree68pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPb68

section UnitCompanionPbPlus66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66bpb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (r:0≤ z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (d1:0≤ -g∨0≤ -yy)
 (M:0≤ -l+2*s-o)
 (b6:0≤ 1+2*d+i)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b1:0≤ 2*a+2*i+4*R+m)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug80:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusparK:0≤ -k-2∨0≤ k)
 (plusparK2:0≤ -k∨0≤ k-2):
 0≤1*k+2*o+4*i-2*T+2*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycr k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YO (YT (Y7 (Y9 (Yad row68_6 row68_27) (Y0 row68_11 row68_9)) (Y1 (Y4 row68_32 row68_8) (YR row68_18 (YW row68_17 row68_10)))) (YG (YY (YX row68_3 row68_33) (YM row68_26 (YQ row68_79 row68_35))) (YC (YD row68_178 row68_36) (YI row68_39 (YJ row68_19 row68_114))))) (Ys (Yi (Yy (YH row68_24 row68_22) (Yw row68_37 (YF row68_154 row68_433))) (Yl (YB row68_60 row68_30) (Yj row68_131 (Yh row68_45 row68_371)))) (Yz (Ym (Yf row68_52 row68_504) (Yo row68_164 (Yt row68_99 row68_12))) (Yk (Yv row68_67 row68_78) (Yg row68_107 (Yx row68_424 (Yd (Yah (Ya (Yb (Ya (Ya Xna XW) XbQ) XJ) XM) Xa)))))))))
  (.d 28 0xa1940e1844c4ca173040686 (.d 32 0x1038a1a30398994148203040687 (.d 31 (.d 27 0x206cc0460e20f8684 (.d 34 0x81c50d1899412a0a2110686 (.d 37 (.d 16 (.d 18 0x2036208103850d24083078c4c305183e2101044209070c 0x321284840ba0f89036030c0502415068a416070500c0c51021ac040500890d) Zo) 0x1038a0050d1899412a0a2128687))) (.d 31 0x20fa100602 (.d 12 0x20620f8602 (.d 34 0x81c50d1899412a0a2110686 (.d 37 (.d 27 (.d 36 (.d 35 (.d 18 (.d 22 0x480c90a120e444c282480610161414485490f101f54425090209078e 0x1848811a02c90a9426209141a8061410503940a901870c) 0x2406806c306881c143468383130a0a103e208c209078b) 0x2c0d8b8240c300e0a6b109408c7848060605008889) 0x203640e14345070c4c50494142120708) (.d 22 0x40d9070c2861a71328248184165051854c2e61e20f868d (.d 35 0x309a03630694003038c4c406102c50a942e4101046304070d (.d 16 (.d 29 (.d 18 0x201b1404204100e881c1434283c313102020441094409078c 0x25c0d86b010650686a081900e86b078d51300b0c089051a90b8c80f8c4100d411026128640900b03015008a11) 0x7d0185820920e85c0817078b44c17048143023051642e2c111404610128140c0900890f) Zo)))) 0x1038a0050d1899412a0a2128687)))))))
  ⟨⟨⟨⟨⟨a6,u⟩,⟨I,A⟩⟩,⟨⟨b5,P⟩,⟨r,⟨b0,x⟩⟩⟩⟩,⟨⟨⟨c7,h⟩,⟨Q,⟨d1,M⟩⟩⟩,⟨⟨b6,b7⟩,⟨rowX63,⟨b1,q⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,a8⟩,⟨h9,⟨f2,j⟩⟩⟩,⟨⟨e4,L⟩,⟨a9,⟨D,a2⟩⟩⟩⟩,⟨⟨⟨a0,old62⟩,⟨plusaug2,⟨plusaug24,plusaug26⟩⟩⟩,⟨⟨plusaug37,plusaug80⟩,⟨plusparK,⟨plusparK2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66bpb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤1*k+2*o+4*i-2*T+2*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree66bpb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionPbPlus66

section UnitCompanionFourU66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (e4:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (d9:0≤ -i∨0≤ -1+i)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (l1:0≤ -k-2*z+rA∨0≤ -4+k+2*z-rA)
 (old62:0≤ 14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug128:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(8))
 (plusaug99:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plusplY:0≤ -(yr)∨0≤ (yr)-8):
 0≤3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v:=by
 by_contra! bad62
 exact FastSum72.sumFalse
  (ProximityPrize.SubmissionBinaryLower.ContextRows67.Ycx k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee)
  (open ProximityPrize.SubmissionBinaryLower.ContextRows67 in (YF (YY (Y4 (Y9 (Yad row68_6 row68_27) (Y0 row68_25 (Y7 row68_7 row68_9))) (YW (Y1 row68_32 (YR row68_4 row68_5)) (YT row68_17 (YX row68_13 row68_10)))) (YI (YG (YM row68_2 (YQ row68_33 row68_26)) (YD row68_0 (YC row68_79 row68_35))) (YH (YJ row68_80 (YO row68_1 row68_15)) (Yy row68_19 (Yw row68_81 row68_29))))) (Yz (Yh (YB (Yi row68_14 row68_24) (Yl row68_23 (Yj row68_22 row68_37))) (Ym (Ys row68_154 (Yf row68_222 row68_155)) (Yo row68_86 (Yt row68_229 row68_131)))) (Yr (Yg (Yv row68_117 (Yk row68_63 row68_310)) (Yx row68_641 (Yn row68_269 row68_219))) (Yu (Yp (Yd (Ye XKw XKR)) (Yq row68_271 (Yd (Ye XkW (Yc Xa (Yb Xds Xah)))))) (YA row68_487 (YE (Yd (Ye XkV (Yc Xa (Yb Xg Xah)))) (Yd (Yah (Ya (Ya (Ya (Yb (Yb (Ya Xzj Xcd) Xfu) XcN) XgD) Xgc) XdS) Xa)))))))))
  (.d 34 0x2828c2062d411182cc06a083138688 (.d 36 (.d 44 0x1430584090f061f244028309168c2214164090301902c7c0ef800906878f (.d 29 (.d 43 (.d 40 0x1685823080921e044320187c180e8a22d228441e82ceb01842010144c100a058158402c7bc0e24849ef000992 (.d 15 0x307207a140603 (.d 28 0x31030d20e30da122140606 0x50c030b0b08090f030f89100916880e08110905890d881208078b018415a303a3000811))) 0x860a14420308781f0b8221f0c44004830611688614124082482c30120782b3c40e1884939000990) 0x705090f030c8910060e8916870a0611050588120901841625038d09250009068810)) (.d 42 (.d 43 (.d 29 0x30b0a11103a28845168c22241c2090d01882b540e4849500078d (.d 37 (.d 35 (.d 41 0x30c860e89108916821105058c1190120901881286148415250909068d03080f 0x30814403168c16301904a4148c4e9000709) 0x3080c5a305a0463018c4e9038707) 0x38582c200619030f810744442222d0d059180c404a082a0c15a381c54248e0005030890)) (.d 40 (.d 15 (.d 21 0x23840290c9d01504c2e0787c91109222d364160f82490123600f02c260f80c50150482b61c0e9084987000992 0xb0808878302a1e17030f97814445a0e142505b003c5c0406131c159381c44244e0005030891) (.d 21 0xa884027432680150510b908884a045a7820b08b04908091e001e05e13061018e08040e44cd4028138150500ada840e842126a1000a94 0x31080510f0560a8610b941028611681b0a0fd05ad007895010150984100809132b0140c0158e903851090e900019030a13)) (.d 29 0x705061724224074910922d1c288838812082b440e8849100078d 0x7050b08190f030f91088c0e9916870a09059907130198142b03b1092b0009030810))) 0x34306610310f0587ce422622d06110882c4c06302a4303988490c00320d0503088f)))
  ⟨⟨⟨⟨⟨w,m2⟩,⟨g9,⟨j,c6⟩⟩⟩,⟨⟨b3,⟨y,t⟩⟩,⟨p9,⟨f3,C⟩⟩⟩⟩,⟨⟨⟨d6,⟨b6,x⟩⟩,⟨f,⟨g6,J⟩⟩⟩,⟨⟨a8,⟨u,h6⟩⟩,⟨c1,⟨rowX63,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨a0,A⟩,⟨P,⟨c0,e4⟩⟩⟩,⟨⟨c4,⟨b2,L⟩⟩,⟨a5,⟨b0,b4⟩⟩⟩⟩,⟨⟨⟨d0,⟨d9,g0⟩⟩,⟨l1,⟨old62,score62⟩⟩⟩,⟨⟨plusaug128,⟨plusaug99,plusmiY⟩⟩,⟨plusplX,⟨plusplY,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤3*k-1*l+1*a-1*d-3*(a%2)+12*i+1*H+1*v:=by
 have old62:=row_k r pr
 simp only[grade] at old62
 have score62:=row62k r pr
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree66fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionFourU66
