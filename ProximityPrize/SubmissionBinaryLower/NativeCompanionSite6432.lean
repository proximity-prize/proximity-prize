import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeRatio53
import ProximityPrize.SubmissionBinaryLower.Frame53Part0
import ProximityPrize.SubmissionBinaryLower.Frame53Part1
import ProximityPrize.SubmissionBinaryLower.Frame52Even
import ProximityPrize.SubmissionBinaryLower.Frame53Part4
import ProximityPrize.SubmissionBinaryLower.Frame53Part16
import ProximityPrize.SubmissionBinaryLower.Local50F
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.Local49R
import ProximityPrize.SubmissionBinaryLower.Local49Q
import ProximityPrize.SubmissionBinaryLower.Local48R
import ProximityPrize.SubmissionBinaryLower.Local47R
import ProximityPrize.SubmissionBinaryLower.Local47T
import ProximityPrize.SubmissionBinaryLower.Local47P
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OH" a:arg b:arg c:arg d:arg e:arg f:arg g:arg => (by clear * - a b c d e f g;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem Myj {o g a y m k l R d ANn KZ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i<=e)
  (s6:H>=0)
  (s9:y>=0)
  (s15:(a%2)<=1)
  (s16:(a%2)<=a)
  (s18:m>=0)
  (s19:2*(o+2*g)>=m)
  (s20:k>=m-2*i)
  (s22:d>= -i)
  (s24:zd>=0)
  (s27:4*ANn<=KZ+1-y)
  (s31:9*k-l-10*ANn+2*a+4*d-o-3*(a%2)+31*i+3*H>=0)
  (s32:17*k-l-20*ANn+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H>=0)
  (s37:KZ<=2*m+a+3*i\/KZ<=4*m+4*i-e)
  (s39:4*R>=m-2*i-2*a\/2*R>=o+2*g-m-i-a)
  (s43:ANn<=0\/l=2*ANn-o)
  (s44:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (s47:i=0/\b=0\/i=1/\(b=0\/b=1))
  (s61:(a%2)=0\/k= -2\/k=2\/k>=6):
  0<=17*k-22*ANn+5*a+6*d-5*(a%2)+58*i-8*b+zd+2*R+5*H:=by
 lia
theorem SF5 {o g a y m k l R d ANn zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i<=e)
  (s7:H+i<=1)
  (s10:y<=1)
  (s11:g>=0)
  (s16:(a%2)<=a)
  (s18:m>=0)
  (s19:2*(o+2*g)>=m)
  (s20:k>=m-2*i)
  (s31:2*k-3*ANn+a+2*d-(a%2)+8*i-b+2*zd+v>=0)
  (s32:10*k-2*l-10*ANn+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H>=0)
  (s34:3*k-5*ANn+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v>=0)
  (s39:l<=2*i\/l<=2*m-(o+2*g)+2*i)
  (s41:a>=1\/k>=m-2*i+b)
  (s42:ANn<=0\/l=2*ANn-o)
  (s43:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (s44:(a%2)=0\/(a%2)=1)
  (s46:i=0/\b=0\/i=1/\(b=0\/b=1))
  (s53:d= -1\/d=0\/d>=1)
  (s55:zd=0\/zd>=1)
  (K6:e=0\/g=0/\y=0\/g>=1/\y=1)
  (s63:2*(o+2*g)>=3*m\/2*R=o+2*g-m-i-a)
  (s74:g-zd=v\/g-zd=v+2)
  (s77:k+2*(a%2)-4*v<=12\/k+2*(a%2)-4*v>=16)
  (s79:v<= -4\/v>=0)
  (K3:d<=2\/d>=3)
  (s83:k+2*(a%2)-4*v<=16\/k+2*(a%2)-4*v>=20)
  (LI:d<=5\/d>=6)
  (s94:zd<=1\/zd>=2):
  0<=11*k-16*ANn+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v:=by
 rcases s42 with s42 | s42
 .rcases s46 with s46 | s46
  .clear * - s18 s20 s31 s42 s44 s46; lia
  .clear * - s18 s20 s31 s42 s44 s46; lia
 .rcases s83 with s83 | s83
  .rcases s94 with s94 | s94
   .rcases s79 with s79 | s79
    .clear * - s11 s74 s79 s94; lia
    .rcases s39 with s39 | s39
     .rcases s46 with s46 | s46
      .rcases s53 with s53 | s53 | s53
       .clear * - s0 s7 s10 s31 s32 s34 s39 s42 s44 s46 s53 s79; lia
       .clear * - s0 s7 s10 s31 s32 s34 s39 s42 s44 s46 s53 s79; lia
       .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; lia
      .rcases s53 with s53 | s53 | s53
       .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; lia
       .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; lia
       .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; lia
     .rcases s44 with s44 | s44
      .rcases s63 with s63 | s63
       .rcases s46 with s46 | s46
        .rcases s53 with s53 | s53 | s53
         .clear * - s0 s7 s10 s20 s31 s32 s34 s39 s42 s44 s46 s53 s63 s79; lia
         .clear * - s0 s7 s10 s20 s31 s32 s34 s39 s42 s44 s46 s53 s63 s79; lia
         .clear * - s0 s7 s10 s16 s20 s32 s39 s42 s44 s46 s53 s55 s63 s79; lia
        .clear * - s0 s7 s10 s16 s20 s32 s34 s39 s42 s44 s46 s55 s63 s79; lia
       .rcases s46 with s46 | s46
        .rcases s74 with s74 | s74
         .rcases s53 with s53 | s53 | s53
          .clear * - s0 s10 s19 s20 s31 s39 s42 s44 s46 s53; lia
          .clear * - s0 s19 s20 s31 s34 s39 s42 s43 s44 s46 s53 s63 s74; lia
          .clear * - s0 s7 s16 s19 s32 s39 s42 s43 s44 s46 s53 s55 s63 s74; lia
         .rcases s77 with s77 | s77
          .clear * - s20 s34 s39 s42 s44 s46 s74 s77; lia
          .rcases s55 with s55 | s55
           .clear * - s0 s16 s19 s20 s39 s42 s43 s44 s46 s55 s63 s74 s77 s83 LI; lia
           .clear * - s0 s16 s19 s20 s39 s42 s43 s44 s46 s55 s63 s74 s77 K3 s83 s94; lia
        .rcases s74 with s74 | s74
         .clear * - s0 s7 s16 s19 s32 s34 s39 s42 s43 s44 s46 s63 s74; lia
         .rcases K6 with K6 | K6 | K6
          .clear * - s4 s46 K6; lia
          .clear * - s55 K6 s74 s79; lia
          .rcases s41 with s41 | s41
           .rcases s53 with s53 | s53 | s53
            .clear * - s0 s7 s10 s19 s32 s34 s39 s42 s44 s46 s53 s74 s94; lia
            .rcases s55 with s55 | s55
             .clear * - s0 s7 s10 s19 s32 s34 s39 s42 s44 s46 s53 s55 s74; lia
             .clear * - s0 s7 s32 s39 s41 s42 s43 s44 s46 s53 s55 K6 s63 s74; lia
            .rcases s43 with s43 | s43
             .clear * - s0 s7 s32 s34 s39 s42 s43 s44 s46 s53 s55 K6 s63 s74; lia
             .rcases s55 with s55 | s55
              .clear * - s0 s7 s32 s34 s39 s41 s42 s43 s44 s46 s55 s63 s74 K3; lia
              .clear * - s0 s7 s32 s39 s41 s42 s43 s44 s46 s53 s55 s63 s74; lia
           .clear * - s0 s7 s16 s19 s32 s34 s39 s41 s42 s43 s44 s46 s63 s74; lia
      .rcases s63 with s63 | s63
       .rcases s46 with s46 | s46
        .clear * - s0 s7 s10 s16 s20 s32 s34 s39 s42 s44 s46 s55 s63 s79; lia
        .rcases s55 with s55 | s55
         .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s44 s46 s55 s63 s74 s79; lia
         .clear * - s0 s7 s10 s16 s32 s34 s39 s42 s44 s46 s55 s63 s74 s79; lia
       .rcases s46 with s46 | s46
        .clear * - s0 s16 s19 s20 s34 s39 s42 s43 s44 s46 s63 s74 s83; lia
        .rcases s77 with s77 | s77
         .clear * - s7 s32 s34 s42 s44 s46 s77; lia
         .rcases s43 with s43 | s43
          .clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s77; lia
          .clear * - s0 s7 s16 s32 s34 s39 s42 s43 s44 s46 s63 s74 s77; lia
   .rcases s46 with s46 | s46
    .clear * - s7 s31 s32 s42 s44 s46 s83 s94; lia
    .clear * - s7 s31 s32 s42 s44 s46 s83 s94; lia
  .rcases s39 with s39 | s39
   .rcases s46 with s46 | s46
    .clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; lia
    .rcases s44 with s44 | s44
     .clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; lia
     .clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; lia
   .rcases s63 with s63 | s63
    .rcases s46 with s46 | s46
     .clear * - s0 s10 s11 s16 s20 s39 s42 s46 s63 s74 s83; lia
     .clear * - s0 s10 s11 s16 s20 s39 s42 s46 s63 s74 s83; lia
    .rcases s43 with s43 | s43
     .rcases s46 with s46 | s46
      .clear * - s0 s7 s19 s20 s32 s39 s42 s43 s44 s46 s63 s74 s83; lia
      .rcases s44 with s44 | s44
       .clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s83; lia
       .clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s83; lia
     .rcases s46 with s46 | s46
      .clear * - s0 s16 s20 s39 s42 s43 s46 s63 s74 s83; lia
      .clear * - s0 s16 s20 s39 s42 s43 s46 s63 s74 s83; lia
theorem SF6 {o g a y m k l R T d ANn zd i b v H:ℤ}
  (s0:o=2*d+y)
  (s1:i>=0)
  (s3:b>=0)
  (s6:H>=0)
  (s10:y<=1)
  (s15:(a%2)<=1)
  (s16:(a%2)<=a)
  (s17:(a%2)<=d+y+i)
  (s20:k>=m-2*i)
  (s21:2*o+y-a>= -i)
  (s23:l<=2*ANn-o)
  (s24:zd>=0)
  (s25:4*R>= -m-2*i-2*a)
  (LL:15*k-20*ANn+3*a+6*d+2*o-(a%2)+50*i-2*b>=0)
  (s33:17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T>=0)
  (s35:4*k-2*l+a+13*i+zd+2*v>=0)
  (s36:v>=T-1)
  (s37:4*v>=4*T+k+4*H-(o+2*g)+l-4)
  (s39:ANn<=0\/ANn<= -zd-R\/ANn<= -g-T):
  0<=4*k-2*l+a-(a%2)+14*i+zd+2*v:=by
 lia
theorem SF7 {o g a y m k R T d ANn KZ i e b v:ℤ}
  (s0:o=2*d+y)
  (s1:i>=0)
  (s2:b<=i)
  (s4:i<=e)
  (s5:e<=1)
  (s18:m>=0)
  (s20:k>=m-2*i)
  (s21:2*o+y-a>= -i)
  (s26:T+k+3*i>=0)
  (s28:4*T>= -KZ-1)
  (s29:4*R>= -KZ-1+e)
  (s32:21*k-20*ANn+6*a+4*d+68*i-4*b+8*v>=0)
  (s36:2*v>=R+T-2)
  (s37:KZ<=2*m+a+3*i\/KZ<=4*m+4*i-e)
  (s39:4*R>=m-2*i-2*a\/2*R>=o+2*g-m-i-a)
  (s42:a>=1\/k>=m-2*i+b)
  (s44:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (s46:y=0\/y=1)
  (s52:(a%2)=0\/a>=1)
  (s53:(a%2)=1\/a=0\/a>=2)
  (s54:d= -1\/d=0\/d>=1)
  (s55:g=0\/g>=1)
  (s61:(a%2)=0\/k= -2\/k=2\/k>=6)
  (s62:(a%2)=1\/k=0\/k>=4)
  (K3:v-T<= -2\/v-T>=0)
  (K4:v-T<=0\/v-T>=2):
  0<=6*k-3*ANn+2*a+d+22*i-4*b+5*v:=by
 rcases s52 with s52 | s52
 .rcases s62 with s62 | s62 | s62
  .clear * - s52 s62; lia
  .rcases s53 with s53 | s53 | s53
   .clear * - s52 s53; lia
   .rcases s42 with s42 | s42
    .clear * - s42 s53; lia
    .rcases s54 with s54 | s54 | s54
     .rcases s46 with s46 | s46
      .clear * - s0 s4 s5 s21 s46 s53 s54; lia
      .clear * - s0 s2 s4 s20 s21 s28 s29 s32 s36 s37 s42 s46 s53 s54 s62 K3; lia
     .clear * - s1 s2 s4 s5 s20 s26 s28 s29 s32 s36 s37 s42 s53 s54 s62 K3; lia
     .clear * - s1 s2 s4 s20 s26 s28 s29 s32 s36 s37 s42 s53 s54 s62 K3; lia
   .rcases s54 with s54 | s54 | s54
    .clear * - s0 s4 s5 s21 s46 s53 s54; lia
    .clear * - s1 s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 K3; lia
    .clear * - s1 s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 K3; lia
  .rcases s53 with s53 | s53 | s53
   .clear * - s52 s53; lia
   .rcases s44 with s44 | s44
    .rcases s39 with s39 | s39
     .clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; lia
     .clear * - s0 s1 s2 s4 s5 s20 s21 s26 s32 s36 s39 s44 s46 s53 s62 K4; lia
    .rcases s42 with s42 | s42
     .clear * - s42 s53; lia
     .rcases s39 with s39 | s39
      .clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; lia
      .clear * - s0 s1 s2 s21 s26 s32 s36 s39 s42 s44 s46 s53 s62 K4; lia
   .rcases s39 with s39 | s39
    .clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; lia
    .rcases s46 with s46 | s46
     .clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62; lia
     .rcases s55 with s55 | s55
      .clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62; lia
      .clear * - s0 s1 s2 s4 s5 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 K4; lia
 .rcases s37 with s37 | s37
  .rcases s54 with s54 | s54 | s54
   .clear * - s0 s4 s5 s21 s46 s52 s54; lia
   .clear * - s1 s2 s4 s5 s18 s20 s28 s29 s32 s36 s37 s52 s54 K3; lia
   .clear * - s1 s2 s4 s5 s18 s20 s26 s28 s29 s32 s36 s37 s52 s54 K3; lia
  .rcases K4 with K4 | K4
   .rcases s61 with s61 | s61 | s61 | s61
    .rcases s53 with s53 | s53 | s53
     .clear * - s53 s61; lia
     .clear * - s52 s53; lia
     .rcases s62 with s62 | s62 | s62
      .clear * - s61 s62; lia
      .rcases s54 with s54 | s54 | s54
       .clear * - s0 s4 s5 s21 s46 s53 s54; lia
       .clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 K3; lia
       .clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 K3; lia
      .rcases s39 with s39 | s39
       .clear * - s1 s2 s4 s20 s28 s32 s36 s37 s39 s53 s54 s62; lia
       .rcases s44 with s44 | s44
        .clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 K4; lia
        .clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 K4; lia
    .rcases s54 with s54 | s54 | s54
     .clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 K3; lia
     .clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 K3; lia
     .clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 K3; lia
    .rcases s55 with s55 | s55
     .rcases K3 with K3 | K3
      .clear * - s0 s1 s2 s4 s20 s21 s29 s32 s36 s37 s44 s52 s55 s61 K3; lia
      .rcases s54 with s54 | s54 | s54
       .clear * - s0 s4 s5 s21 s46 s52 s54; lia
       .clear * - s0 s2 s4 s21 s26 s28 s32 s36 s37 s44 s46 s52 s54 s55 s61 K3 K4; lia
       .clear * - s2 s4 s26 s28 s32 s36 s37 s44 s46 s52 s54 s55 s61 K3; lia
     .rcases s54 with s54 | s54 | s54
      .clear * - s0 s4 s5 s21 s46 s52 s54; lia
      .clear * - s0 s1 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s46 s52 s54 s55 s61 K4; lia
      .clear * - s0 s1 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s52 s54 s55 s61; lia
    .rcases s39 with s39 | s39
     .clear * - s0 s1 s2 s4 s20 s21 s28 s32 s36 s37 s39 s46 s61 K4; lia
     .clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s61 K4; lia
   .rcases s54 with s54 | s54 | s54
    .clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 K4; lia
    .clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 K4; lia
    .clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 K4; lia
theorem SF8 {o a m k l R T d ANn KZ i e b v:ℤ}
  (s1:i>=0)
  (s2:b<=i)
  (s4:i<=e)
  (s15:(a%2)<=1)
  (s18:m>=0)
  (s20:k>=m-2*i)
  (s25:4*R>= -m-2*i-2*a)
  (s26:T+k+3*i>=0)
  (s29:4*R>= -KZ-1+e)
  (s31:9*k-4*ANn+3*a+2*d-(a%2)+30*i-2*b+4*v>=0)
  (s32:12*k-l-6*ANn+4*a-o-(a%2)+40*i-3*b+4*v>=0)
  (s33:6*k+3*a-(a%2)+20*i-2*b+4*v>=0)
  (s35:v>=R+T-1)
  (s36:KZ<=2*m+a+3*i\/KZ<=4*m+4*i-e)
  (s42:ANn<=0\/l=2*ANn-o):
  0<=9*k-4*ANn+3*a+d-(a%2)+30*i-2*b+4*v:=by
 lia
def score (flag:Bool) (t:AML) (k l ANn a d o z i b zd v Ex rho H:ℤ):ℤ:=
 match t with
 | .even=>if flag then 9*k-l-2*ANn+3*a+3*d-2*o-z+33*i-5*b+zd+8*v else 6*k-ANn+2*a+23*i-5*b+7*v+Ex
 | .eighth52=>if flag then 9*k-l-10*ANn+2*a+4*d-o-3*z+31*i+3*H else 17*k-l-20*ANn+5*a+10*d-3*o-3*z+56*i-8*b+zd+2*rho+4*H
 | .mX=>if flag then 9*k-l-10*ANn+2*a+4*d-o-3*z+31*i+3*H else 10*k-2*l-7*ANn+3*a+5*d-3*o-2*z+33*i-4*b+2*zd+v+rho+2*H
 | .root41=>if flag then 10*k-2*l-10*ANn+3*a+6*d-2*o-z+34*i-2*b+4*zd+2*v+H else 10*k-7*l-ANn+4*a+9*d-7*o-2*z+39*i-6*b+10*zd+5*v
 | .DFG=>if flag then 3*k-l-2*ANn+a+4*d-2*o+9*i+zd else 3*k-l-2*ANn+a+6*d-3*o+z+10*i-2*b+2*zd
 | .product=>if flag then 12*k-l-6*ANn+4*a-o-z+40*i-3*b+4*v else 6*k+3*a-z+20*i-2*b+4*v
 | .quotient=>if flag then k-2*ANn+a+2*d-z+6*i-2*b+4*zd+2*v else 7*k-4*l-2*ANn+2*a+4*d-3*o+25*i-3*b+4*zd+2*v
 | .logarithm=>k-l+d+5*i-b+zd+v
def ufZ (flag:Bool) (t:AML) (k l ANn a d z i b zd v H rho T:ℤ):ℤ:=
 match t with
 | .mX=>if flag then 9*k-12*ANn+2*a+4*d-2*z+30*i+2*H else 17*k-22*ANn+5*a+6*d-5*z+58*i-8*b+zd+2*rho+5*H
 | .eighth52=>if flag then 7*k-2*l-5*ANn+2*a-2*z+24*i-8*b+rho else 17*k-22*ANn+5*a+6*d-5*z+58*i-8*b+zd+2*rho+5*H
 | .root41=>if flag then 3*k-l-3*ANn+2*a+2*d-3*z+13*i-b+6*zd+3*v else 11*k-16*ANn+4*a+8*d-2*z+40*i-4*b+8*zd+4*v
 | .product=>if flag then 6*k+4*a+2*d-4*z+22*i-2*b+4*v else 9*k-4*ANn+3*a+d-z+30*i-2*b+4*v
 | .DFG=>if flag then 4*k-2*l+a-z+14*i+zd+2*v else 10*k-3*l+6*a+2*d-4*z+36*i-13*b+5*zd+8*v+4*rho
 | .even=>if flag then 3*k-4*ANn+2*a+2*d-4*z+12*i else 6*k-3*ANn+2*a+d+22*i-4*b+5*v
 | _=>0
def uey (L6:Bool) (kM:AML) (k l s a d o oddBit i b t R H v V:ℤ):ℤ:=
 match kM with
 | .mX=>8*k-l-4*s+4*a+4*d-3*o-2*oddBit+26*i-8*b+2*t+2*R+2*v
 | .eighth52=>22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H
 | .root41=>13*k-20*s+6*a+12*d-4*oddBit+52*i-8*b+16*t+8*v
 | .even=>27*k-l-6*s+9*a+6*d-3*o-5*oddBit+86*i+28*v
 | .product=>6*k+2*a-oddBit+20*i-b+3*H+4*v
 | .quotient=>if L6 then 5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V else 41*k-8*l-39*s+8*a+19*d-5*o+6*oddBit+137*i-14*b+6*t+3*v
 | .DFG=>3*k-2*l+a+2*d-o-2*oddBit+11*i
 | _=>0
section
variable {o g a h y m k Q l R T θ B6e j d ANn KZ zd i e b:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ B6e j d ANn KZ zd i e
set_option maxHeartbeats 4500000 in
private theorem combine (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=B6e) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<B6e then 1 else 0))
  (rel:l<=2*ANn-o) (par:l%2=y) (z0:0<=ANn)
  (K2:b=1 ->(a=0\/0<m) ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->ANn=1 ->2<=k) (H:ℤ) (hn:0<=H)
  (Ex:ℤ) (ex:0<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex) (tp:0<=T+k+3*i)
  (ro: -KZ-1+e<=4*R)
  (hc:H+i<=1) (hex:H<=Ex)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (Qw:0<ANn ->l=2*ANn-o):
  0<=15*k-20*ANn+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i/\
  ∀ (flag:Bool) (t:AML) (v J W:ℤ),2*J=o-l+2*zd-2*a ->2*W=k+4*H-2*a ->
   t.jJ (g-zd) J W R T v ->0<=score flag t k l ANn a d o (a%2) i b zd v Ex R H/\
   0<=ufZ flag t k l ANn a d (a%2) i b zd v H R T:=by
 have Ov:b=1 ->a=0 ->m+1<=k+2*i:=fun h u=>K2 h (.inl u)
 have AQr:a%2<=o-d+i:=by
  have hh:=p.middle
  have ha:=p.leading
  have hf:=p.factor
  have ho:=p.Zd
  have hs:=p.source
  have hi:=p.site
  clear * - hh ha hf ho hs hi yy
  by_cases hz:0<a<;>lia
 refine ⟨LST p bs g0 gg yy AcL rel par z0 Ov AYf,AQr,?_⟩
 intro flag t v J W je we pt
 constructor
 .cases t with
  | even=>
   obtain ⟨we0,rt,go,ju,U,eq,u⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; lia
   have AAo:=OuA p bs g0 gg yy AcL rel par z0 Ov AYf even
   have Ag7:=STR p g0 gg yy (fun e=>(AcL e).1) AAo even WW
   cases flag
   .have ha:=p.leading
    have hh:=p.middle
    have hm:=p.Sk
    have hf:=p.factor
    have ho:=p.Zd
    have hw:=p.tX
    have hu:=p.AD6
    have kd:=p.oA
    have hy:=p.source
    have hz:=p.Px
    have pl:=p.AEc
    have ft:=p.mX
    have hp:=p.Uu
    have bo:=p.AJY
    have hq:=p.ADu
    have pc:=p.AFy
    have hi:=p.site
    have AE6:=p.ALS
    let vn:ℤ:=T+U-U%2
    have de:vn=T+U-U%2:=rfl
    have vb:vn<=v:=u
    suffices cur:0<=6*k-ANn+2*a+23*i-5*b+7*vn+Ex by
     change 0<=6*k-ANn+2*a+23*i-5*b+7*v+Ex
     clear * - cur vb; lia
    apply SGA (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H) (Ex:=Ex)
    .clear * - ho yy; lia
    .clear * - hi; lia
    .clear * - bs; lia
    .clear * - hi; lia
    .clear * - hn; lia
    .clear * - hex; lia
    .clear * - ha; lia
    .clear * - ha; lia
    .clear * - hm; lia
    .clear * - hu hw; lia
    .clear * - kd; lia
    .clear * - hf hh; lia
    .clear * - hz; lia
    .clear * - tp; lia
    .clear * - ft; lia
    .clear * - ro; lia
    .exact M4h (U:=U) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even eq (show T+U-U%2<=vn from le_rfl)
    .clear * - de eq; lia
    .clear * - hp hm hh; lia
    .clear * - pl hw; lia
    .clear * - Qw; lia
    .clear * - bo hw hq gg ho yy; lia
    .clear * - hy; lia
    .clear * - ha hh hf ho hy hi yy; lia
    .have nod:=fun (h:e=1) => (AcL h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at nod<;>lia
    .clear * - even kd hi hm; lia
    .clear * - even kd hi hm; lia
    .clear * - pc yy; lia
    .clear * - site hi ha; lia
    .clear * - hm AE6; lia
    .clear * - bs hi hm K2; lia
    .clear * - hn; lia
    .clear * - hn; lia
    .clear * - hn; lia
    .clear * - de; lia
    .clear * - ho yy je ju go; lia
    .clear * - de; lia
    .clear * - hn; lia
   .exact O38 (U:=U) p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even eq u (by clear * - je ju; lia) go
  | eighth52=>
   obtain ⟨we0,_,flat,_,go,AKY,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; lia
   cases flag
   .exact GZB p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .exact FpP p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
  | mX=>
   obtain ⟨we0,_,flat,deep,go,AKY,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; lia
   cases flag
   .have ha:=p.leading
    have hh:=p.middle
    have hm:=p.Sk
    have ho:=p.Zd
    have hw:=p.tX
    have hu:=p.AD6
    have kd:=p.oA
    have hy:=p.source
    have hz:=p.Px
    have pl:=p.AEc
    have ft:=p.mX
    have hp:=p.Uu
    have bo:=p.AJY
    have hq:=p.ADu
    have pc:=p.AFy
    have hi:=p.site
    let vn:ℤ:=R+T-(R-T)%8
    have de:vn=R+T-(R-T)%8:=rfl
    have vb:vn<=v:=deep
    suffices cur:0<=10*k-2*l-7*ANn+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+vn+R+2*H by
     change 0<=10*k-2*l-7*ANn+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H
     clear * - cur vb; lia
    apply SGB (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    .clear * - ho yy; lia
    .clear * - hi; lia
    .clear * - hn; lia
    .clear * - hy; lia
    .clear * - hy; lia
    .clear * - ha; lia
    .clear * - hn; lia
    .clear * - ha; lia
    .clear * - AQr ho yy; lia
    .clear * - hu hw; lia
    .clear * - kd; lia
    .clear * - rel; lia
    .clear * - hz; lia
    .clear * - pl hw hu hm; lia
    .clear * - tp; lia
    .by_cases pos:0<ANn
     .have Kw:=(pc pos).2; clear * - Kw ft hz yy hy; lia
     .clear * - pos hp hi ha hy; lia
    .clear * - ft; lia
    .clear * - ro; lia
    .exact FpP p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
    .exact GZB p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
    .have c:=M4f p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
     linarith only[c]
    .exact Iml p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
    .clear * - de flat; lia
    .clear * - hp hm hh; lia
    .clear * - pc gg; lia
    .clear * - bo hw hq gg ho yy; lia
    .clear * - hi bs; lia
    .clear * - even kd hm; lia
    .clear * - hn; lia
    .clear * - hn; lia
    .clear * - hn; lia
    .clear * - til je; lia
    .clear * - til je go; lia
    .clear * - de; lia
    .clear * - de; lia
   .exact FpP p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
  | root41=>
   obtain ⟨we0,flat,go,KX⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; lia
   cases flag
   .have ha:=p.leading
    have hh:=p.middle
    have hm:=p.Sk
    have hf:=p.factor
    have ho:=p.Zd
    have hw:=p.tX
    have hu:=p.AD6
    have kd:=p.oA
    have hy:=p.source
    have hz:=p.Px
    have po:=p.polar
    have pl:=p.AEc
    have ft:=p.mX
    have hp:=p.Uu
    have bo:=p.AJY
    have hq:=p.ADu
    have pc:=p.AFy
    have hi:=p.site
    let vn:ℤ:=g-zd-(g-zd)%4
    have de:vn=g-zd-(g-zd)%4:=rfl
    have vb:vn<=v:=KX
    suffices cur:0<=10*k-7*l-ANn+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*vn by
     change 0<=10*k-7*l-ANn+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v
     clear * - cur vb; lia
    apply SF9 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    .clear * - ho yy; lia
    .clear * - hi; lia
    .clear * - bs; lia
    .clear * - hi; lia
    .clear * - hn; lia
    .clear * - hc; lia
    .clear * - g0; lia
    .clear * - hf hh; lia
    .clear * - rel; lia
    .clear * - pl hw hu hm; lia
    .clear * - tp; lia
    .clear * - ft; lia
    .exact LYS (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    .exact Imk (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    .exact M4g (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    .exact LYT (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
    .clear * - hp hm hh; lia
    .clear * - pc gg; lia
    .clear * - bo hw hq gg ho yy; lia
    .clear * - hn; lia
    .clear * - hy; lia
    .clear * - ha; lia
    .clear * - ha hh hf ho hy hi yy; lia
    .clear * - hz; lia
    .clear * - even kd hi hm; lia
    .clear * - po hw; lia
    .clear * - kd; lia
    .clear * - bs hi hm K2; lia
    .clear * - de go; lia
    .clear * - flat de; lia
    .clear * - de; lia
    .clear * - even; lia
    .clear * - hn; lia
   .exact Imk p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go KX
  | DFG=>
   obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; lia
   cases flag
   .exact O39 p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even go
     (LYR (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - xe we; lia) (by clear * - ye je; lia) lc lv)
   .exact LYR (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - xe we; lia) (by clear * - ye je; lia) lc lv
  | product=>
   have ke:k%2=0:=by clear * - we; lia
   have AAo:=Rsp p bs g0 gg yy AcL rel par z0 Ov AYf ke v pt
   cases flag
   .exact LYU p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW ke pt
   .exact LYQ p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW ke pt
  | quotient=>
   have even:k%2=0:=by clear * - we; lia
   have b1:=OY7 p bs g0 gg yy AcL rel par z0 Ov AYf even v pt.1 pt.2
   have b2:=Rsq p bs g0 gg yy AcL rel par z0 Ov AYf even v pt.1 pt.2
   cases flag
   .exact O37 p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even pt.1 pt.2
   .exact Jrp p bs g0 gg yy AcL rel par z0 Ov AYf even v pt.1 pt.2
  | logarithm=>
   have dw:W-W%2-J-g+zd<=v:=by
    have h:W-W%2-J-(g-zd)<=v:=pt.2.1
    clear * - h
    lia
   exact O4B p bs g0 gg yy AcL rel par z0 Ov AYf v J W H hn je
    (by clear * - we; lia) pt.1 dw pt.2.2
 cases t with
 | mX=>
  obtain ⟨we0,_,flat,_,go,AKY,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; lia
  cases flag
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hw:=p.tX
   have hu:=p.AD6
   have kd:=p.oA
   have hy:=p.source
   have hz:=p.Px
   have pl:=p.AEc
   have ft:=p.mX
   have hp:=p.Uu
   have bo:=p.AJY
   have hq:=p.ADu
   have pc:=p.AFy
   have hi:=p.site
   apply Myj (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - hn; lia
   .clear * - hy; lia
   .clear * - hn; lia
   .clear * - ha; lia
   .clear * - hm; lia
   .clear * - hu hw; lia
   .clear * - kd; lia
   .clear * - hi hy ha hf ho hh yy; lia
   .clear * - hz; lia
   .by_cases pos:0<ANn
    .have Kw:=(pc pos).2; clear * - Kw ft hz yy hy; lia
    .clear * - pos hp hi ha hy; lia
   .exact FpP p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .exact GZB p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .clear * - hp hm hh; lia
   .clear * - pl hw; lia
   .clear * - Qw; lia
   .clear * - bo hw hq gg ho yy; lia
   .clear * - hi bs; lia
   .clear * - even kd hi hm; lia
  .have c:=M4f p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   change 0<=9*k-12*ANn+2*a+4*d-2*(a%2)+30*i+2*H
   linarith only[c]
 | eighth52=>
  obtain ⟨we0,_,flat,deep,go,AKY,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; lia
  cases flag
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hw:=p.tX
   have hu:=p.AD6
   have kd:=p.oA
   have hy:=p.source
   have hz:=p.Px
   have pl:=p.AEc
   have ft:=p.mX
   have hp:=p.Uu
   have bo:=p.AJY
   have hq:=p.ADu
   have pc:=p.AFy
   have hi:=p.site
   apply Myj (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - hn; lia
   .clear * - hy; lia
   .clear * - hn; lia
   .clear * - ha; lia
   .clear * - hm; lia
   .clear * - hu hw; lia
   .clear * - kd; lia
   .clear * - hi hy ha hf ho hh yy; lia
   .clear * - hz; lia
   .by_cases pos:0<ANn
    .have Kw:=(pc pos).2; clear * - Kw ft hz yy hy; lia
    .clear * - pos hp hi ha hy; lia
   .exact FpP p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .exact GZB p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .clear * - hp hm hh; lia
   .clear * - pl hw; lia
   .clear * - Qw; lia
   .clear * - bo hw hq gg ho yy; lia
   .clear * - hi bs; lia
   .clear * - even kd hi hm; lia
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hw:=p.tX
   have hu:=p.AD6
   have kd:=p.oA
   have hy:=p.source
   have hz:=p.Px
   have po:=p.polar
   have pl:=p.AEc
   have ft:=p.mX
   have hp:=p.Uu
   have bo:=p.AJY
   have hq:=p.ADu
   have pc:=p.AFy
   have hi:=p.site
   change 0<=7*k-2*l-5*ANn+2*a-2*(a%2)+24*i-8*b+R
   apply SGC (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - hc; lia
   .clear * - hy; lia
   .clear * - hn; lia
   .clear * - ha; lia
   .clear * - AQr ho yy; lia
   .clear * - hf hh; lia
   .clear * - rel; lia
   .clear * - hz; lia
   .clear * - pl hw hu hm; lia
   .clear * - tp; lia
   .clear * - ft; lia
   .clear * - ro; lia
   .exact GZB p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .exact Oyz p g0 gg yy even (fun e => (AcL e).1) WW bs Ov one flat tp ro H hn hc (by clear * - AKY we; lia)
   .exact Iml p g0 gg yy bs (fun e => (AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (by clear * - AKY we; lia) (by clear * - til je; lia) Qw
   .clear * - hp hm hh; lia
   .clear * - pc gg; lia
   .clear * - bs hi K2 kd hm; lia
   .clear * - Qw; lia
   .clear * - bo hw hq gg ho yy; lia
   .clear * - hi bs; lia
   .clear * - even kd hm; lia
   .have nod:=fun (h:e=1) => (AcL h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at nod<;>lia
   .clear * - even kd hi hm; lia
   .clear * - po hw; lia
   .clear * - par; lia
   .clear * - hn; lia
   .clear * - til je; lia
   .clear * - deep; lia
 | root41=>
  obtain ⟨we0,flat,go,KX⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; lia
  cases flag
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hw:=p.tX
   have hu:=p.AD6
   have kd:=p.oA
   have hl:=p.ADp
   have hy:=p.source
   have hz:=p.Px
   have po:=p.polar
   have bo:=p.AJY
   have hq:=p.ADu
   have hi:=p.site
   let vn:ℤ:=g-zd-(g-zd)%4
   have de:vn=g-zd-(g-zd)%4:=rfl
   have vb:vn<=v:=KX
   suffices cur:0<=11*k-16*ANn+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*vn by
    change 0<=11*k-16*ANn+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v
    clear * - cur vb; lia
   apply SF5 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (ANn:=ANn) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - hc; lia
   .clear * - hy; lia
   .clear * - g0; lia
   .clear * - ha; lia
   .clear * - hm; lia
   .clear * - hu hw; lia
   .clear * - kd; lia
   .exact LYS (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   .exact Imk p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   .exact LYT p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (show g-zd-(g-zd)%4<=vn from le_rfl)
   .clear * - hl hw; lia
   .clear * - ha bs hi K2 kd; lia
   .clear * - Qw; lia
   .clear * - bo hw hq gg ho yy; lia
   .clear * - hn; lia
   .clear * - hi bs; lia
   .clear * - ha hh hf ho hy hi yy; lia
   .clear * - hz; lia
   .have nod:=fun (h:e=1) => (AcL h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only[hg,ite_true,ite_false] at nod<;>lia
   .clear * - po hw; lia
   .clear * - de go; lia
   .clear * - de even; lia
   .clear * - de; lia
   .clear * - hn; lia
   .clear * - de even; lia
   .clear * - hn; lia
   .clear * - hn; lia
  .exact M4g p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go KX
 | product=>
  have ke:k%2=0:=by clear * - we; lia
  cases flag
  .have hh:=p.middle
   have hm:=p.Sk
   have hu:=p.AD6
   have kd:=p.oA
   have pl:=p.AEc
   have hp:=p.Uu
   have hi:=p.site
   change R+T-(R+T)%2<=v at pt
   apply SF8 (o:=o) (a:=a) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (i:=i) (e:=e) (b:=b) (v:=v)
   .clear * - hi; lia
   .clear * - bs; lia
   .clear * - hi; lia
   .clear * - hn; lia
   .clear * - hm; lia
   .clear * - kd; lia
   .clear * - pl hu hm; lia
   .clear * - tp; lia
   .clear * - ro; lia
   .exact O36 p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW ke pt
   .exact LYQ p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW ke pt
   .exact LYU p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 K2 AYf hn hc ex hex site tp ro one WW ke pt
   .clear * - pt; lia
   .clear * - hp hm hh; lia
   .clear * - Qw; lia
  .exact Sfa p yy bs ke (SfZ p yy bs ke tp Ov (fun e=>(AcL e).1) ro pt)
 | even=>
  obtain ⟨we0,rt,go,ju,U,eq,u⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; lia
  cases flag
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hw:=p.tX
   have kd:=p.oA
   have hy:=p.source
   have pl:=p.AEc
   have ft:=p.mX
   have hp:=p.Uu
   have bo:=p.AJY
   have hq:=p.ADu
   have hi:=p.site
   let vn:ℤ:=T+U-U%2
   have de:vn=T+U-U%2:=rfl
   have vb:vn<=v:=u
   suffices cur:0<=6*k-3*ANn+2*a+d+22*i-4*b+5*vn by
    change 0<=6*k-3*ANn+2*a+d+22*i-4*b+5*v
    clear * - cur vb; lia
   apply SF7 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (KZ:=KZ) (i:=i) (e:=e) (b:=b) (v:=vn)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - bs; lia
   .clear * - hi; lia
   .clear * - hi; lia
   .clear * - hm; lia
   .clear * - kd; lia
   .clear * - hf hh; lia
   .clear * - tp; lia
   .clear * - ft; lia
   .clear * - ro; lia
   .exact M4h (U:=U) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even eq (show T+U-U%2<=vn from le_rfl)
   .clear * - de eq; lia
   .clear * - hp hm hh; lia
   .clear * - pl hw; lia
   .clear * - ha bs hi K2 kd; lia
   .clear * - bo hw hq gg ho yy; lia
   .clear * - hy; lia
   .clear * - ha; lia
   .clear * - ha; lia
   .clear * - ha hh hf ho hy hi yy; lia
   .clear * - g0; lia
   .clear * - even kd hi hm; lia
   .clear * - even kd hi hm; lia
   .clear * - de; lia
   .clear * - de; lia
  .exact Sj7 (U:=U) p g0 gg yy bs (fun e=>(AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even eq u
 | DFG=>
  obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; lia
  have hθ:=p.tX
  cases flag
  .exact Sj6 (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (AcL e).1) rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go (by clear * - xe we; lia) (by clear * - ye je; lia) lc lv
  .have ha:=p.leading
   have hh:=p.middle
   have hm:=p.Sk
   have hf:=p.factor
   have ho:=p.Zd
   have hu:=p.AD6
   have kd:=p.oA
   have hy:=p.source
   have hz:=p.Px
   have pl:=p.AEc
   have pc:=p.AFy
   have hi:=p.site
   apply SF6 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (ANn:=ANn) (zd:=zd) (i:=i) (b:=b) (v:=v) (H:=H)
   .clear * - ho yy; lia
   .clear * - hi; lia
   .clear * - bs; lia
   .clear * - hn; lia
   .clear * - hy; lia
   .clear * - hn; lia
   .clear * - ha; lia
   .clear * - AQr ho yy; lia
   .clear * - kd; lia
   .clear * - hf hh; lia
   .clear * - rel; lia
   .clear * - hz; lia
   .clear * - pl hu hm; lia
   .exact LST p bs g0 gg yy AcL rel par z0 Ov AYf
   .exact S2J p yy gg.symm g0 rel par even tp WW (fun e => (AcL e).1) flat go H ξ ψ hn hc (by clear * - xe we; lia) (by clear * - ye je hθ; lia) lc lv
   .exact DFG p yy gg.symm g0 rel par even tp WW (fun e => (AcL e).1) flat go H ξ ψ hn hc (by clear * - xe we; lia) (by clear * - ye je hθ; lia) lc lv
   .clear * - lc; lia
   .clear * - lv xe we ye je hθ; lia
   .clear * - pc gg; lia
 | _=>exact le_rfl
set_option maxHeartbeats 22500000 in
private theorem L8 (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=B6e) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<B6e then 1 else 0))
  (rel:l<=2*ANn-o) (par:l%2=y) (z0:0<=ANn)
  (K2:b=1 ->(a=0\/0<m) ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->ANn=1 ->2<=k) (H:ℤ) (hn:0<=H)
  (Ex:ℤ) (ex:0<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex) (tp:0<=T+k+3*i)
  (ro: -KZ-1+e<=4*R)
  (hc:H+i<=1) (hex:H<=Ex)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (Qw:0<ANn ->l=2*ANn-o)
  (tri:min (2*a+4*R) (θ-l)<=k+4*H)
  (AIl:0<g ->m+i-e<=a+2*Q)
  (reduced:g=0\/zd=0)
  (Kj:l<= -o-2*(zd+R)\/l<= -o-2*(g+T))
  (LC:-o-2*(zd+R)<=l\/zd+R>=g+T)
  (L5:-o-2*(g+T)<=l\/g+T>=zd+R):
  0<=15*k-20*ANn+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i/\
  ∀ (flag:Bool) (t:AML) (v J W:ℤ),2*J=o-l+2*zd-2*a ->2*W=k+4*H-2*a ->
   t.jJ (g-zd) J W R T v ->(0<=score flag t k l ANn a d o (a%2) i b zd v Ex R H/\
   0<=ufZ flag t k l ANn a d (a%2) i b zd v H R T)/\
   ∀ (aux:Bool) (ww:ℤ),(t=.quotient->Jra aux R T ww) ->
   0<=uey aux t k l ANn a d o (a%2) i b zd R H v ww:=by
 have yL:=combine p bs g0 gg yy AcL rel par z0 K2 AYf H hn Ex ex site tp ro hc hex one WW Qw
 refine ⟨yL.1,yL.2.1,?_⟩
 intro flag t v J W je we pt
 refine ⟨yL.2.2 flag t v J W je we pt,?_⟩
 intro aux ww step
 have first:=yL.1
 have AQr:=yL.2.1
 have Ov:b=1 ->a=0 ->m+1<=k+2*i:=fun h u=>K2 h (.inl u)
 have hi:=p.site
 have ha:=p.leading
 have hh:=p.middle
 have hm:=p.Sk
 have hf:=p.factor
 have ho:=p.Zd
 have hw:=p.tX
 have hu:=p.AD6
 have kd:=p.oA
 have hy:=p.source
 have hj:=p.ABq
 have hz:=p.Px
 have pl:=p.AEc
 have ft:=p.mX
 have hp:=p.Uu
 have hl:=p.ADp
 have hq:=p.ADu
 have ke:k%2=0:=OB we
 have pe0:m<=a+e-i\/(a+e-i-m)%2=0:=by
  by_cases lim:m<=a+e-i
  .exact Or.inl lim
  exact Or.inr (p.ALS (OD ha hi lim) (by omega))
 have OJ:=or_iff_not_imp_left.mpr (fun nn:¬ANn<=0=>Qw (lt_of_not_ge nn))
 have EOT:2*θ>=3*m\/θ-m-i-a=2*R:=by
  by_cases lim:2*θ>=3*m
  .exact Or.inl lim
  exact Or.inr (p.polar (OB lim))
 have nd:e≠1\/y=(if 0<g then 1 else 0):=or_iff_not_imp_left.mpr (fun h=>(AcL (not_not.mp h)).1)
 have K7:b≠1\/a≠0\/m+1<=k+2*i:=by
  by_cases hb:b=1
  .exact Or.inr (or_iff_not_imp_left.mpr (fun h=>K2 hb (.inl (not_not.mp h))))
  exact Or.inl hb
 have K5:b≠1\/m<=0\/m+1<=k+2*i:=by
  by_cases hb:b=1
  .exact Or.inr (or_iff_not_imp_left.mpr (fun h=>K2 hb (.inr (lt_of_not_ge h))))
  exact Or.inl hb
 have oo:b≠1\/a≠1\/k≠-2\/0<=R:=by
  by_cases hb:b=1
  .by_cases ha1:a=1
   .exact Or.inr (Or.inr (or_iff_not_imp_left.mpr fun h=>one hb ha1 (not_not.mp h)))
   exact Or.inr (Or.inl ha1)
  exact Or.inl hb
 have sc:=or_iff_not_imp_left.mpr (fun nn:¬ANn<=0=>p.AFy (lt_of_not_ge nn))
 have K8:=or_iff_not_imp_left.mpr (fun nn:¬g<=0=>AIl (lt_of_not_ge nn))
 cases t with
 | logarithm=>exact le_rfl
 | DFG=>
  change 0<=3*k-2*l+a+2*d-o-2*(a%2)+11*i
  apply Rpz (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (e:=e)
  .exact OB hi
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OC ho hj
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB ha
  .exact OB rel
  .exact OB AQr
  .exact OB first
  .exact OB hi
  .exact OB hi
 | mX=>
  let vn:ℤ:=R+T-(R-T)%8
  have de:vn=R+T-(R-T)%8:=rfl
  obtain ⟨we0,er,flat,deep,go,AKY,til⟩:=pt
  have vb:vn<=v:=deep
  have can:AML.mX.jJ (g-zd) J W R T vn:=⟨we0,er,flat,le_rfl,go,AKY,til⟩
  have even:(k+2*a)%4=0:=OC we we0
  have ar:=yL.2.2 true .mX vn J W je we can
  have br:=yL.2.2 false .mX vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=8*k-l-4*ANn+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*v
  suffices cur:0<=8*k-l-4*ANn+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*vn by clear * - cur vb;omega
  apply Rpv (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ) (J:=J) (W:=W)
  .exact OB hi
  .exact OB bs
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OB hn
  .exact OB hc
  .exact OC ho hj
  .exact OC ho hj
  .exact OB g0
  .exact OB ha
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB hn
  .exact OB ha
  .exact OB hm
  .exact OC hu hw
  .exact OB kd
  .exact OB z0
  .exact OB hz
  .exact OB tp
  .exact OB ro
  .exact OB ft
  .exact OB rel
  .exact OD pl hu hm
  .exact OC kd hm
  .exact OH ho hj hf yy hh ha hi
  .exact OD pl hu hm
  .exact OB AQr
  .exact OB first
  .exact OB je
  .exact OB je
  .exact OB we
  .exact OB we
  .exact OB u0
  .exact OB u3
  .exact OB u1
  .exact OB u2
  .exact OC de flat
  .exact OB OJ
  .exact OE hp hf ho yy
  .exact OD hp hm hh
  .exact OC hl hw
  .exact OC pl hw
  .exact OC EOT hw
  .exact OF nd ho yy hi g0
  .exact OE K7 bs hi ha
  .exact OE K5 bs hi hm
  .exact OH oo bs hi ha ke kd hm
  .exact OB pe0
  .exact OC sc gg
  .exact OC sc ho
  .exact OG WW hw hq gg ho yy
  .exact OD K8 hq gg
  .exact OG pe0 bs hi K5 ke ha
  .exact OE pe0 kd ke hi
  .exact OC de flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OH we0 even AKY til go flat de
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .clear * - par yy ho we0 even AKY til go flat; omega
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .clear * - par yy ho we0 even AKY til go flat; omega
  .exact OG we0 even AKY til go flat
  .exact OH pe0 we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .clear * - par yy ho we0 even AKY til go flat; omega
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OH we0 even AKY til go flat de
  .exact OH pe0 we0 even go AKY til flat
  .exact OH we0 even AKY til go flat de
  .exact OH we0 even AKY til go flat de
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .clear * - par yy ho we0 even AKY til go flat; omega
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .clear * - par yy ho we0 even AKY til go flat; omega
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH pe0 we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .clear * - ke we0 even AKY til go flat de; omega
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH pe0 we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH pe0 we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH we0 even AKY til go flat de
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even AKY til go flat
  .exact OH pe0 we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OH ke we0 even AKY til go flat
  .exact OH we0 even AKY til go flat de
  .exact OH pe0 we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
  .exact OG we0 even AKY til go flat
  .exact OG we0 even go AKY til flat
 | eighth52=>
  let vn:ℤ:=v
  have de:vn=v:=rfl
  obtain ⟨we0,er,flat,deep,go,AKY,til⟩:=pt
  have can:AML.eighth52.jJ (g-zd) J W R T vn:=⟨we0,er,flat,deep,go,AKY,til⟩
  have even:(k+2*a)%4=0:=OC we we0
  have ar:=yL.2.2 true .eighth52 vn J W je we can
  have br:=yL.2.2 false .eighth52 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=22*k-9*l-10*ANn+9*a+14*d-12*o+69*i-30*b+zd+4*R+4*H
  apply Rpw (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (C:=KZ) (W:=W)
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OB hn
  .exact OB hc
  .exact OC ho hj
  .exact OC ho hj
  .exact OB g0
  .exact OB ha
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB hn
  .exact OB ha
  .exact OB hm
  .exact OC hu hw
  .exact OB kd
  .exact OB z0
  .exact OB hz
  .exact OB tp
  .exact OB ro
  .exact OB ft
  .exact OB rel
  .exact OD pl hu hm
  .exact OC kd hm
  .exact OH ho hj hf yy hh ha hi
  .exact OD pl hu hm
  .exact OB first
  .exact OB we
  .exact OB we
  .exact OB u0
  .exact OB u3
  .exact OB u1
  .exact OB u2
  .exact OB OJ
  .exact OE hp hf ho yy
  .exact OD hp hm hh
  .exact OC hl hw
  .exact OC pl hw
  .exact OC EOT hw
  .exact OF nd ho yy hi g0
  .exact OE K7 bs hi ha
  .exact OE K5 bs hi hm
  .exact OH oo bs hi ha ke kd hm
  .exact OB pe0
  .exact OC sc gg
  .exact OG WW hw hq gg ho yy
  .exact OG pe0 bs hi K5 ke ha
  .exact OC tri hw
  .exact OB Kj
  .exact OB reduced
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even go AKY til flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .clear * - ke we0 even AKY til go flat deep; omega
  .clear * - ke we0 even AKY til go flat deep; omega
  .clear * - par yy ho we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .clear * - pe0 we0 even AKY til go flat deep; omega
  .exact OH we0 even go AKY til flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even go AKY til flat deep
  .clear * - pe0 we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .exact OH we0 even AKY til go flat deep
  .clear * - pe0 we0 even AKY til go flat deep; omega
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even AKY til go flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
  .clear * - ke we0 even AKY til go flat deep; omega
  .exact OH we0 even go AKY til flat deep
  .exact OH we0 even AKY til go flat deep
  .clear * - ke we0 even AKY til go flat deep; omega
 | root41=>
  let vn:ℤ:=g-zd-(g-zd)%4
  have de:vn=g-zd-(g-zd)%4:=rfl
  obtain ⟨we0,flat,go,deep⟩:=pt
  have vb:vn<=v:=deep
  have can:AML.root41.jJ (g-zd) J W R T vn:=⟨we0,flat,go,le_rfl⟩
  have even:(k+2*a)%4=0:=OC we we0
  have ar:=yL.2.2 true .root41 vn J W je we can
  have br:=yL.2.2 false .root41 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=13*k-20*ANn+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*v
  suffices cur:0<=13*k-20*ANn+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*vn by clear * - cur vb;omega
  apply Rpy (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ) (J:=J) (W:=W)
  .exact OB hi
  .exact OB bs
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OB hn
  .exact OB hc
  .exact OC ho hj
  .exact OC ho hj
  .exact OB g0
  .exact OB ha
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB hn
  .exact OB ha
  .exact OB hm
  .exact OC hu hw
  .exact OB kd
  .exact OB z0
  .exact OB hz
  .exact OB tp
  .exact OB ft
  .exact OB rel
  .exact OD pl hu hm
  .exact OC kd hm
  .exact OH ho hj hf yy hh ha hi
  .exact OE hf hh ha hy
  .exact OD pl hu hm
  .exact OB AQr
  .exact OB first
  .exact OB je
  .exact OB je
  .exact OB we
  .exact OB we
  .exact OB u0
  .exact OB u2
  .exact OB u1
  .exact OB u3
  .exact OC de go
  .exact OB OJ
  .exact OE hp hf ho yy
  .exact OC hl hw
  .exact OC EOT hw
  .exact OF nd ho yy hi g0
  .exact OE K5 bs hi hm
  .exact OB pe0
  .exact OC sc gg
  .exact OC sc ho
  .exact OG WW hw hq gg ho yy
  .exact OD K8 hq gg
  .exact OG pe0 bs hi K5 ke ha
  .exact OE pe0 kd ke hi
  .exact OE we0 even go flat
  .exact OD we0 even flat
  .exact OE we0 even flat de
  .exact OE ke we0 even flat
  .exact OE ke we0 even flat
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OE pe0 we0 even flat
  .exact OF ke we0 even go flat
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OF we0 even go flat de
  .exact OF ke we0 even go flat
  .exact OH ke par yy ho we0 even flat
  .exact OE we0 even flat de
  .exact OE we0 even go flat
  .exact OE ke we0 even flat
  .exact OE ke we0 even flat
  .exact OE pe0 we0 even flat
  .exact OF ke we0 even go flat
  .exact OE we0 even go flat
  .exact OE pe0 we0 even flat
  .exact OE ke we0 even flat
  .exact OE we0 even flat de
  .exact OF ke we0 even flat de
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OF ke we0 even go flat
  .exact OE pe0 we0 even flat
  .exact OD we0 even flat
  .exact OE we0 even go flat
  .exact OF ke we0 even go flat
  .exact OE we0 even go flat
  .exact OE we0 even go flat
  .exact OE pe0 we0 even flat
  .exact OD we0 even flat
  .exact OE pe0 we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OE ke we0 even flat
  .exact OE pe0 we0 even flat
  .exact OE we0 even flat de
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OF ke we0 even go flat
  .exact OF ke we0 even go flat
  .exact OE we0 even go flat
  .exact OE we0 even go flat
  .exact OE pe0 we0 even flat
  .exact OF ke we0 even go flat
  .exact OF ke we0 even go flat
  .exact OF ke we0 even go flat
  .exact OD we0 even flat
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OF ke we0 even go flat
  .exact OE we0 even flat de
  .exact OE ke we0 even flat
  .exact OD we0 even flat
  .exact OF we0 even go flat de
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OF ke we0 even flat de
  .exact OE we0 even flat de
  .exact OF we0 even go flat de
  .exact OD we0 even flat
  .exact OF ke we0 even flat de
  .exact OE we0 even go flat
  .exact OF we0 even go flat de
  .exact OF we0 even go flat de
  .exact OF we0 even go flat de
  .exact OE we0 even go flat
  .exact OE we0 even go flat
  .exact OD we0 even flat
  .exact OD we0 even flat
  .exact OF ke we0 even go flat
  .exact OD we0 even flat
  .exact OF ke we0 even flat de
  .exact OD we0 even flat
  .exact OF ke we0 even go flat
  .exact OE we0 even flat de
  .exact OE we0 even go flat
 | even=>
  obtain ⟨we0,flat,go,ju,U,eq,deep⟩:=pt
  let vn:ℤ:=T+U-U%2
  have de:vn=T+U-U%2:=rfl
  have vb:vn<=v:=deep
  have can:AML.even.jJ (g-zd) J W R T vn:=⟨we0,flat,go,ju,U,eq,le_rfl⟩
  have even:(k+2*a)%4=0:=OC we we0
  have ar:=yL.2.2 true .even vn J W je we can
  have br:=yL.2.2 false .even vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=27*k-l-6*ANn+9*a+6*d-3*o-5*(a%2)+86*i+28*v
  suffices cur:0<=27*k-l-6*ANn+9*a+6*d-3*o-5*(a%2)+86*i+28*vn by clear * - cur vb;omega
  apply Rp0 (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ) (J:=J) (W:=W)
  .exact OB hi
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OB hn
  .exact OB hc
  .exact OC ho hj
  .exact OC ho hj
  .exact OB g0
  .exact OB ha
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB hn
  .exact OB ha
  .exact OB hm
  .exact OC hu hw
  .exact OB kd
  .exact OB z0
  .exact OB hz
  .exact OB tp
  .exact OB ro
  .exact OB ft
  .exact OB rel
  .exact OD pl hu hm
  .exact OC kd hm
  .exact OH ho hj hf yy hh ha hi
  .exact OE hf hh ha hy
  .exact OD pl hu hm
  .exact OB AQr
  .exact OB first
  .exact OB je
  .exact OB je
  .exact OB we
  .exact OB we
  .exact OB u0
  .exact OB u1
  .exact OB u3
  .exact OC de eq
  .exact OB OJ
  .exact OE hp hf ho yy
  .exact OD hp hm hh
  .exact OC hl hw
  .exact OC pl hw
  .exact OC EOT hw
  .exact OF nd ho yy hi g0
  .exact OB pe0
  .exact OC sc gg
  .exact OC sc ho
  .exact OG WW hw hq gg ho yy
  .exact OD K8 hq gg
  .exact OE pe0 kd ke hi
  .exact OB L5
  .exact OB LC
  .exact OC tri hw
  .exact OB Kj
  .exact OB reduced
  .exact OG we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .clear * - par yy ho we0 even ju flat eq; omega
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG we0 even go ju flat eq
  .clear * - par yy ho we0 even ju flat eq; omega
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OH pe0 we0 even go ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OH ke we0 even ju flat eq de
  .exact OF we0 even ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OF we0 even ju flat eq
  .clear * - par yy ho we0 even ju flat eq; omega
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .clear * - par yy ho we0 even go ju flat eq; omega
  .clear * - par yy ho we0 even ju flat eq de; omega
  .exact OH we0 even go ju flat eq de
  .exact OH pe0 we0 even ju flat eq de
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OF we0 even ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OH we0 even go ju flat eq de
  .exact OH we0 even go ju flat eq de
  .exact OH ke we0 even ju flat eq de
  .exact OH ke we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .clear * - ke par yy ho we0 even ju flat eq; omega
  .exact OG ke we0 even ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .clear * - pe0 par yy ho we0 even ju flat eq; omega
  .exact OH pe0 we0 even go ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .exact OH ke we0 even go ju flat eq
  .exact OG pe0 we0 even ju flat eq
  .exact OH pe0 we0 even go ju flat eq
  .clear * - pe0 we0 even go ju flat eq de; omega
  .exact OH pe0 we0 even go ju flat eq
  .exact OH pe0 we0 even ju flat eq de
  .exact OH ke we0 even go ju flat eq
  .exact OG we0 even go ju flat eq
  .exact OG ke we0 even ju flat eq
  .exact OG we0 even ju flat eq de
  .exact OG we0 even go ju flat eq
  .exact OG we0 even ju flat eq de
 | product=>
  let vn:ℤ:=R+T-(R+T)%2
  have de:vn=R+T-(R+T)%2:=rfl
  have vb:vn<=v:=pt
  have can:AML.product.jJ (g-zd) J W R T vn:=le_rfl
  have ar:=yL.2.2 true .product vn J W je we can
  have br:=yL.2.2 false .product vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0<=6*k+2*a-(a%2)+20*i-b+3*H+4*v
  suffices cur:0<=6*k+2*a-(a%2)+20*i-b+3*H+4*vn by clear * - cur vb;omega
  apply Rp1 (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ)
  .exact OB hi
  .exact OB bs
  .exact OB bs
  .exact OB hi
  .exact OB hi
  .exact OB hn
  .exact OB hc
  .exact OC ho hj
  .exact OC ho hj
  .exact OB g0
  .exact OE ho yy hf hh
  .exact OB hn
  .exact OB hn
  .exact OB ha
  .exact OB hm
  .exact OB kd
  .exact OB tp
  .exact OB ro
  .exact OB ft
  .exact OB rel
  .exact OD pl hu hm
  .exact OC kd hm
  .exact OB AQr
  .exact OB first
  .exact OB u2
  .exact OB u0
  .exact OB u1
  .exact OB u3
  .exact OB de
  .exact OC tri hw
  .exact OE hp hf ho yy
  .exact OD hp hm hh
  .exact OE K5 bs hi hm
  .exact OB pe0
  .exact OB de
  .exact OB hn
  .exact OB hn
  .exact OB de
  .exact OB hn
  .exact OB ke
  .exact OB ke
  .exact OB ke
  .exact OB ke
  .exact OB de
  .exact OB hn
  .exact OB ke
  .exact OB de
  .exact OB hn
 | quotient=>
  cases aux with
  | false=>
   have flat:(R-T)%4=0:=step rfl
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain ⟨er,deep⟩:=pt
   have vb:vn<=v:=deep
   have can:AML.quotient.jJ (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=yL.2.2 true .quotient vn J W je we can
   have br:=yL.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0<=41*k-8*l-39*ANn+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*v
   suffices cur:0<=41*k-8*l-39*ANn+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*vn by clear * - cur vb;omega
   apply Rp2 (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ) (W:=W)
   .exact OB hi
   .exact OB bs
   .exact OB bs
   .exact OB hi
   .exact OB hi
   .exact OB hn
   .exact OB hc
   .exact OC ho hj
   .exact OC ho hj
   .exact OB g0
   .exact OB ha
   .exact OE ho yy hf hh
   .exact OB hn
   .exact OB hm
   .exact OC hu hw
   .exact OB kd
   .exact OB hz
   .exact OB tp
   .exact OB ro
   .exact OB ft
   .exact OB rel
   .exact OD pl hu hm
   .exact OC kd hm
   .exact OH ho hj hf yy hh ha hi
   .exact OB first
   .exact OB we
   .exact OB we
   .exact OB u0
   .exact OB u2
   .exact OB de
   .exact OB OJ
   .exact OE hp hf ho yy
   .exact OD hp hm hh
   .exact OC hl hw
   .exact OC EOT hw
   .exact OF nd ho yy hi g0
   .exact OE K7 bs hi ha
   .exact OE K5 bs hi hm
   .exact OH oo bs hi ha ke kd hm
   .exact OB pe0
   .exact OC sc gg
   .exact OC sc ho
   .exact OG WW hw hq gg ho yy
   .exact OB L5
   .exact OC tri hw
   .exact OB reduced
   .exact OC flat de
   .exact OB flat
   .exact OC flat de
   .exact OB flat
   .exact OB flat
   .exact OB flat
   .exact OB flat
   .exact OB flat
   .exact OC ke flat
   .exact OB flat
   .exact OC ke flat
   .exact OB flat
   .exact OB flat
   .exact OC pe0 flat
   .exact OB flat
   .exact OC ke flat
   .exact OC ke flat
   .exact OC ke flat
   .exact OC flat de
   .exact OB flat
   .exact OB flat
   .exact OB flat
   .exact OC ke flat
   .exact OB flat
   .exact OC pe0 flat
   .exact OC flat de
   .exact OB flat
  | true=>
   have uu:∃ u:ℤ,2*u=R-T/\T+u-u%2<=ww:=step rfl
   obtain ⟨U,eq,ub⟩:=uu
   let wn:=T+U-U%2
   have de2:wn=T+U-U%2:=rfl
   have wb:wn<=ww:=ub
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain ⟨er,deep⟩:=pt
   have vb:vn<=v:=deep
   have can:AML.quotient.jJ (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=yL.2.2 true .quotient vn J W je we can
   have br:=yL.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only[score,ufZ,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0<=5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+v+ww
   suffices cur:0<=5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+vn+wn by clear * - cur vb wb;omega
   apply Rpx (k:=k) (l:=l) (s:=ANn) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=KZ) (V:=wn)
   .exact OB hi
   .exact OB bs
   .exact OB hi
   .exact OB hi
   .exact OB hn
   .exact OB hc
   .exact OC ho hj
   .exact OC ho hj
   .exact OB g0
   .exact OE ho yy hf hh
   .exact OB hn
   .exact OC hu hw
   .exact OB kd
   .exact OB hz
   .exact OB tp
   .exact OB ro
   .exact OB ft
   .exact OB rel
   .exact OD pl hu hm
   .exact OC kd hm
   .exact OH ho hj hf yy hh ha hi
   .exact OD pl hu hm
   .exact OB first
   .exact OB u0
   .exact OB u2
   .exact OB de
   .exact OC de2 eq
   .exact OE hp hf ho yy
   .exact OC hl hw
   .exact OC EOT hw
   .exact OF nd ho yy hi g0
   .exact OE K5 bs hi hm
   .exact OC sc gg
   .exact OG WW hw hq gg ho yy
   .exact OD er eq de2
   .exact OC er eq
   .exact OC er eq
   .exact OC er eq
   .exact OD er eq de
   .exact OC er eq
   .exact OC er eq
   .exact OC er eq
   .exact OD er eq de
   .exact OD er eq de2
   .exact OC er eq
end
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
attribute [local irreducible] LY
noncomputable def F9h (D:Mt):Finset L:=
 (ujU D).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def uwp (D:Mt) (x:L):ℤ:=
 if x∈F9h D then 1 else 0
theorem SCA (D:Mt) (s:Finset L):
  (∑ x∈s,uwp D x)<=(ucu.sK D:ℤ):=by
 unfold uwp
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:s.filter (·∈F9h D) ⊆ F9h D:=fun _ h=>(Finset.mem_filter.mp h).2
 have n:=Finset.card_le_card sub
 have sz:(F9h D).card=ucu.sK D:=by
  unfold F9h ucu.sK
  rw[Finset.card_map,urY]
 exact Int.ofNat_le.mpr (le_trans n (le_of_eq sz))
private theorem L9 {D:Mt} (Kw:∀ i,D.k i<=3) (x:L)
  (me:ord x (ext (KT LY))=1) (ix:oM D x=0)
  (ADK:0<ord x (ext (KT (D.gj 2)))):
  1<=uwp D x+udQ D x:=by
 have node:∃ j:I,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  have m:=usX x h
  exact one_ne_zero (me.symm.trans m)
 obtain ⟨j,hj⟩:=node
 have hi:2<=D.k j:=by
  by_contra! h
  have e:x∈uxJ D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hj.symm⟩
  rw[oM,if_pos e] at ix
  exact one_ne_zero ix
 have nz:0<=uwp D x:=by unfold uwp;split<;>decide
 rw[upg D j x hj]
 by_cases three:D.k j=3
 .rw[if_pos three];omega
 have two:D.k j=2:=by have:=Kw j;omega
 rw[hj,ucj,<-eq_rootMultiplicity_map (jK).injective] at ADK
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=
  (rootMultiplicity_pos D.ucc).mp (by exact_mod_cast ADK)
 have ex:x∈F9h D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,hj.symm⟩
 rw[uwp,if_pos ex,if_neg three]
 decide
private theorem G3y (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (KT p))=0\/ord x (ext (KT q))=0:=by
 rw[ucj,ucj]
 by_contra! KG
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem site {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let l:= -ord x (ext (ud5 s q r))
  let ANn:=max 0 (-ord x (ext (A.Akq B)))
  let i:=oM D x
  let a:=ord x (ext (KT (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.Ow.next)
  let b:=uem D x
  let zd:=ord x (ext (KT B.den))
  let g:=ord x (ext (KT A.G))
  (A.P≠0 ->0<=6*k-4*l-2*ANn+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P))/\
  (A.P=0 ->
   0<=15*k-20*ANn+3*a+6*d+2*o-a%2+50*i-2*b/\a%2<=o-d+i/\
   ∀ (flag:Bool) (t:AML) (v J W:ℤ),2*J=o-l+2*zd-2*a ->
    2*W=ord x (ext (udG p q r))-2*a ->
    t.jJ (g-zd) J W (ord x (ext R)) (ord x (ext T)) v ->
    (0<=score flag t k l ANn a d o (a%2) i b zd v (uwp D x+udQ D x) (ord x (ext R)) (udQ D x)/\
    0<=ufZ flag t k l ANn a d (a%2) i b zd v (udQ D x) (ord x (ext R)) (ord x (ext T)))/\
    ∀ (aux:Bool) (ww:ℤ),(t=.quotient->Jra aux (ord x (ext R)) (ord x (ext T)) ww) ->
     0<=uey aux t k l ANn a d o (a%2) i b zd (ord x (ext R)) (udQ D x) v ww):=by
 obtain ⟨e,m,A2Q,data,WW,D1X,AIl,me,KX,node,Ov⟩:=Jpe A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width Kw ADn x
 have Cmi:=(_root_.map_ne_zero ext).mpr (A.EYc r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.Dzf r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have A6w:=congrArg (ord x) ueq
 rw[Tp x ((_root_.map_ne_zero ext).mpr A.Ow.next_ne) (pow_ne_zero 2 Cmi),Vj x Cmi] at A6w
 have bs:=u0v D x
 have fact:=data.Zd
 have src:=data.ABq
 have g0:0<=ord x (ext (KT A.G)):=by rw[ucj];positivity
 have par:(-ord x (ext (ud5 s q r)))%2=
   ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
  clear * - fact src A6w
  omega
 refine ⟨?_,?_⟩
 .intro Pn
  have AFX:=A.B07 B
  have Wn:ext (KT (A.AFX B))≠0:=by
   intro z
   have aux:=congrArg ext AFX
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (KT (A.AFX B))):=by
   have h:=congrArg ext AFX
   simp only[map_mul,map_pow] at h
   rw[h,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),Vj x Wn]
   rfl
  have pos:0<=ord x (ext (KT (A.AFX B))):=by rw[ucj];positivity
  have g1:0<=ord x (ext (KT (A.WT B))):=by
   rw[ucj];positivity
  exact OfU data bs g0 g1 node par (le_max_left _ _) (fun b z=>Ov b (.inl z)) _ _ pos order (KX Pn)
 .intro Bfg
  obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.u1t B Bfg
  have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (KT (C u)))=0:=uiZ x u
  have Gn:ext (KT A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=>qn ((IsFractionRing.injective K[X] E) (by
    have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
    rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic A.Ow.coprime).ne_zero)
  have gEq:ord x (ext (KT A.G))=ord x (ext (KT (A.WT B))):=by
   rw[Gprop,map_mul,map_mul,Tp x uN Gn,u0,zero_add]
  have yEq:ord x (ext (KT A.Y))=ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,Tp x (pow_ne_zero _ uN) Yn,Vj x uN,u0,mul_zero,zero_add]
  have Dou:ord x (ext (A.Akq B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,Tp x uN Cmi,u0,zero_add]
  have rel: -ord x (ext (ud5 s q r))<=
    2*max 0 (-ord x (ext (A.Akq B)))-ord x (ext A.Ow.next):=OC A6w Dou
  have h0:0<=udQ D x:=by unfold udQ;split<;>decide
  have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
    3*oM D x>=0:=by
   have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
   change max 0 (-ord x (ext T))+4*udQ D x<=
    ord x (ext (udG p q r))+3*oM D x at low
   clear * - low
   omega
  have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
  have un:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
  have zn:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ucP.ue4.2.1))
  have an:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
  have rn:=(_root_.map_ne_zero ext).mpr Rn
  have qn':=(_root_.map_ne_zero ext).mpr (nz _ qn)
  have eq:=congrArg ext (utn s p q r p2 q2 r2 R T norm)
  simp only[map_add,map_mul,map_pow] at eq
  have h:=(u44 x kn
   (mul_ne_zero (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
   (mul_ne_zero qn' un) eq.symm).2.2
  rw[Tp x qn' un,Tp x (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
   Tp x zn (pow_ne_zero 2 an),Vj x an,Vj x rn,uiZ] at h
  have gn:ext (KT (A.WT B))≠0:=by
   rw[Gprop,map_mul,map_mul]
   exact mul_ne_zero uN Gn
  have K9:=(_root_.map_ne_zero ext).mpr (nz _ B.ASI)
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have L7:=(_root_.map_ne_zero ext).mpr Φn
  have red:=G3y x (A.WT B) B.den (fun hz=>gn (by rw[hz,map_zero,map_zero])) B.ASI (A.u8l B)
  have mix:=u44 x (mul_ne_zero K9 rn) (mul_ne_zero gn tn) L7
   (show ext (KT B.den)*ext R+ext (KT (A.WT B))*ext T=ext (A.Akq B) by
     unfold Ym.Akq
     rw[map_add,map_mul,map_mul])
  rw[Tp x K9 rn,Tp x gn tn,<-gEq,Dou] at mix
  rw[<-gEq] at red
  have comb:=L8 data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) Ov
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.tX
    have OJ:=data.AEc
    apply IEC s p0 p q r qn p2 q2 r2 R T Rn norm ADn x a3<;>
     clear * - g0 i0 m0 a3 h1 z1 rel f so wr OJ<;>omega)
   _ h0 (uwp D x+udQ D x)
   (add_nonneg (by unfold uwp;split<;>decide) h0)
   (fun he hi ha=>L9 Kw x (me.trans he) hi ha)
   (OB te) D1X
   (by
    unfold oM
    split
    .rename_i low
     obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
     have l:=(Finset.mem_filter.mp hj).2
     rw[upg D j x hx.symm,if_neg (by omega)]
     decide
    .unfold udQ;split<;>decide)
   (by
     have z:0<=uwp D x:=by unfold uwp;split<;>decide
     exact le_add_of_nonneg_left z)
   (ICz A qn r p2 q2 r2 Rn x) WW (by intro hp; clear * - Dou A6w hp; omega)
   (OB h) AIl red
   (OC mix A6w)
   (OC mix A6w)
   (OC mix A6w)
  refine ⟨comb.1,comb.2.1,?_⟩
  intro flag t v J W je we pt
  exact comb.2.2 flag t v J W je (by rw[sub_add_cancel];exact we) pt
