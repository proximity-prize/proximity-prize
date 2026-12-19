import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeRatio53
import ProximityPrize.SubmissionBinaryLower.Frame53Part0
import ProximityPrize.SubmissionBinaryLower.Frame53Part1
import ProximityPrize.SubmissionBinaryLower.Frame53Part2
import ProximityPrize.SubmissionBinaryLower.Frame53Part3
import ProximityPrize.SubmissionBinaryLower.Frame53Part4
import ProximityPrize.SubmissionBinaryLower.Frame53Part5
import ProximityPrize.SubmissionBinaryLower.Frame53Part6
import ProximityPrize.SubmissionBinaryLower.Frame53Part16
import ProximityPrize.SubmissionBinaryLower.Frame52Fourth
import ProximityPrize.SubmissionBinaryLower.Frame52Eighth
import ProximityPrize.SubmissionBinaryLower.Frame52Even
import ProximityPrize.SubmissionBinaryLower.Frame52Root
import ProximityPrize.SubmissionBinaryLower.Local50F
import ProximityPrize.SubmissionBinaryLower.BlockLocal50P
import ProximityPrize.SubmissionBinaryLower.Local49R
import ProximityPrize.SubmissionBinaryLower.Local49Q
import ProximityPrize.SubmissionBinaryLower.Local48R
import ProximityPrize.SubmissionBinaryLower.Local47R
import ProximityPrize.SubmissionBinaryLower.Local47T
import ProximityPrize.SubmissionBinaryLower.Local47P
import ProximityPrize.SubmissionBinaryLower.Local47E1
import ProximityPrize.SubmissionBinaryLower.Local47E2
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossZero41
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem frame510 {o g a y m k l R d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s6:H≥0)
  (s9:y≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s22:d ≥ -i)
  (s24:zd≥0)
  (s27:4*pole₀≤π₀+1-y)
  (s31:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H≥0)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧(b=0∨b=1))
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6) :
  0≤17*k-22*pole₀+5*a+6*d-5*(a%2)+58*i-8*b+zd+2*R+5*H:=by
 omega
theorem frame511 {o g a y m k l R d pole₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s7:H+i≤1)
  (s10:y≤1)
  (s11:g≥0)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s31:2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v≥0)
  (s32:10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H≥0)
  (s34:3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v≥0)
  (s39:l≤2*i∨l≤2*m-(o+2*g)+2*i)
  (s41:a≥1∨k≥m-2*i+b)
  (s42:pole₀≤0∨l=2*pole₀-o)
  (s43:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s44:(a%2)=0∨(a%2)=1)
  (s46:i=0∧b=0∨i=1∧(b=0∨b=1))
  (s53:d = -1∨d=0∨d≥1)
  (s55:zd=0∨zd≥1)
  (s58:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s63:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s74:g-zd=v∨g-zd=v+2)
  (s77:k+2*(a%2)-4*v≤12∨k+2*(a%2)-4*v≥16)
  (s79:v ≤ -4∨v≥0)
  (s81:d≤2∨d≥3)
  (s83:k+2*(a%2)-4*v≤16∨k+2*(a%2)-4*v≥20)
  (s87:d≤5∨d≥6)
  (s94:zd≤1∨zd≥2) :
  0≤11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v:=by
 rcases s42 with s42 | s42
 ·rcases s46 with s46 | s46
  ·clear * - s18 s20 s31 s42 s44 s46; omega
  ·clear * - s18 s20 s31 s42 s44 s46; omega
 ·rcases s83 with s83 | s83
  ·rcases s94 with s94 | s94
   ·rcases s79 with s79 | s79
    ·clear * - s11 s74 s79 s94; omega
    ·rcases s39 with s39 | s39
     ·rcases s46 with s46 | s46
      ·rcases s53 with s53 | s53 | s53
       ·clear * - s0 s7 s10 s31 s32 s34 s39 s42 s44 s46 s53 s79; omega
       ·clear * - s0 s7 s10 s31 s32 s34 s39 s42 s44 s46 s53 s79; omega
       ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; omega
      ·rcases s53 with s53 | s53 | s53
       ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; omega
       ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; omega
       ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s46 s53 s55 s79; omega
     ·rcases s44 with s44 | s44
      ·rcases s63 with s63 | s63
       ·rcases s46 with s46 | s46
        ·rcases s53 with s53 | s53 | s53
         ·clear * - s0 s7 s10 s20 s31 s32 s34 s39 s42 s44 s46 s53 s63 s79; omega
         ·clear * - s0 s7 s10 s20 s31 s32 s34 s39 s42 s44 s46 s53 s63 s79; omega
         ·clear * - s0 s7 s10 s16 s20 s32 s39 s42 s44 s46 s53 s55 s63 s79; omega
        ·clear * - s0 s7 s10 s16 s20 s32 s34 s39 s42 s44 s46 s55 s63 s79; omega
       ·rcases s46 with s46 | s46
        ·rcases s74 with s74 | s74
         ·rcases s53 with s53 | s53 | s53
          ·clear * - s0 s10 s19 s20 s31 s39 s42 s44 s46 s53; omega
          ·clear * - s0 s19 s20 s31 s34 s39 s42 s43 s44 s46 s53 s63 s74; omega
          ·clear * - s0 s7 s16 s19 s32 s39 s42 s43 s44 s46 s53 s55 s63 s74; omega
         ·rcases s77 with s77 | s77
          ·clear * - s20 s34 s39 s42 s44 s46 s74 s77; omega
          ·rcases s55 with s55 | s55
           ·clear * - s0 s16 s19 s20 s39 s42 s43 s44 s46 s55 s63 s74 s77 s83 s87; omega
           ·clear * - s0 s16 s19 s20 s39 s42 s43 s44 s46 s55 s63 s74 s77 s81 s83 s94; omega
        ·rcases s74 with s74 | s74
         ·clear * - s0 s7 s16 s19 s32 s34 s39 s42 s43 s44 s46 s63 s74; omega
         ·rcases s58 with s58 | s58 | s58
          ·clear * - s4 s46 s58; omega
          ·clear * - s55 s58 s74 s79; omega
          ·rcases s41 with s41 | s41
           ·rcases s53 with s53 | s53 | s53
            ·clear * - s0 s7 s10 s19 s32 s34 s39 s42 s44 s46 s53 s74 s94; omega
            ·rcases s55 with s55 | s55
             ·clear * - s0 s7 s10 s19 s32 s34 s39 s42 s44 s46 s53 s55 s74; omega
             ·clear * - s0 s7 s32 s39 s41 s42 s43 s44 s46 s53 s55 s58 s63 s74; omega
            ·rcases s43 with s43 | s43
             ·clear * - s0 s7 s32 s34 s39 s42 s43 s44 s46 s53 s55 s58 s63 s74; omega
             ·rcases s55 with s55 | s55
              ·clear * - s0 s7 s32 s34 s39 s41 s42 s43 s44 s46 s55 s63 s74 s81; omega
              ·clear * - s0 s7 s32 s39 s41 s42 s43 s44 s46 s53 s55 s63 s74; omega
           ·clear * - s0 s7 s16 s19 s32 s34 s39 s41 s42 s43 s44 s46 s63 s74; omega
      ·rcases s63 with s63 | s63
       ·rcases s46 with s46 | s46
        ·clear * - s0 s7 s10 s16 s20 s32 s34 s39 s42 s44 s46 s55 s63 s79; omega
        ·rcases s55 with s55 | s55
         ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s44 s46 s55 s63 s74 s79; omega
         ·clear * - s0 s7 s10 s16 s32 s34 s39 s42 s44 s46 s55 s63 s74 s79; omega
       ·rcases s46 with s46 | s46
        ·clear * - s0 s16 s19 s20 s34 s39 s42 s43 s44 s46 s63 s74 s83; omega
        ·rcases s77 with s77 | s77
         ·clear * - s7 s32 s34 s42 s44 s46 s77; omega
         ·rcases s43 with s43 | s43
          ·clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s77; omega
          ·clear * - s0 s7 s16 s32 s34 s39 s42 s43 s44 s46 s63 s74 s77; omega
   ·rcases s46 with s46 | s46
    ·clear * - s7 s31 s32 s42 s44 s46 s83 s94; omega
    ·clear * - s7 s31 s32 s42 s44 s46 s83 s94; omega
  ·rcases s39 with s39 | s39
   ·rcases s46 with s46 | s46
    ·clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; omega
    ·rcases s44 with s44 | s44
     ·clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; omega
     ·clear * - s0 s7 s10 s11 s16 s31 s32 s39 s42 s44 s46 s74 s83; omega
   ·rcases s63 with s63 | s63
    ·rcases s46 with s46 | s46
     ·clear * - s0 s10 s11 s16 s20 s39 s42 s46 s63 s74 s83; omega
     ·clear * - s0 s10 s11 s16 s20 s39 s42 s46 s63 s74 s83; omega
    ·rcases s43 with s43 | s43
     ·rcases s46 with s46 | s46
      ·clear * - s0 s7 s19 s20 s32 s39 s42 s43 s44 s46 s63 s74 s83; omega
      ·rcases s44 with s44 | s44
       ·clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s83; omega
       ·clear * - s0 s7 s19 s32 s39 s42 s43 s44 s46 s63 s74 s83; omega
     ·rcases s46 with s46 | s46
      ·clear * - s0 s16 s20 s39 s42 s43 s46 s63 s74 s83; omega
      ·clear * - s0 s16 s20 s39 s42 s43 s46 s63 s74 s83; omega
theorem frame512 {o g a y m k l R T d pole₀ zd i b v H:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s3:b≥0)
  (s6:H≥0)
  (s10:y≤1)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s30:15*k-20*pole₀+3*a+6*d+2*o-(a%2)+50*i-2*b≥0)
  (s33:17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T≥0)
  (s35:4*k-2*l+a+13*i+zd+2*v≥0)
  (s36:v≥T-1)
  (s37:4*v≥4*T+k+4*H-(o+2*g)+l-4)
  (s39:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T) :
  0≤4*k-2*l+a-(a%2)+14*i+zd+2*v:=by
 omega
theorem frame513 {o g a y m k R T d pole₀ π₀ i e b v:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s5:e≤1)
  (s18:m≥0)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v≥0)
  (s36:2*v≥R+T-2)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s42:a≥1∨k≥m-2*i+b)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s46:y=0∨y=1)
  (s52:(a%2)=0∨a≥1)
  (s53:(a%2)=1∨a=0∨a≥2)
  (s54:d = -1∨d=0∨d≥1)
  (s55:g=0∨g≥1)
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s81:v-T ≤ -2∨v-T≥0)
  (s88:v-T≤0∨v-T≥2) :
  0≤6*k-3*pole₀+2*a+d+22*i-4*b+5*v:=by
 rcases s52 with s52 | s52
 ·rcases s62 with s62 | s62 | s62
  ·clear * - s52 s62; omega
  ·rcases s53 with s53 | s53 | s53
   ·clear * - s52 s53; omega
   ·rcases s42 with s42 | s42
    ·clear * - s42 s53; omega
    ·rcases s54 with s54 | s54 | s54
     ·rcases s46 with s46 | s46
      ·clear * - s0 s4 s5 s21 s46 s53 s54; omega
      ·clear * - s0 s2 s4 s20 s21 s28 s29 s32 s36 s37 s42 s46 s53 s54 s62 s81; omega
     ·clear * - s1 s2 s4 s5 s20 s26 s28 s29 s32 s36 s37 s42 s53 s54 s62 s81; omega
     ·clear * - s1 s2 s4 s20 s26 s28 s29 s32 s36 s37 s42 s53 s54 s62 s81; omega
   ·rcases s54 with s54 | s54 | s54
    ·clear * - s0 s4 s5 s21 s46 s53 s54; omega
    ·clear * - s1 s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 s81; omega
    ·clear * - s1 s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 s81; omega
  ·rcases s53 with s53 | s53 | s53
   ·clear * - s52 s53; omega
   ·rcases s44 with s44 | s44
    ·rcases s39 with s39 | s39
     ·clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; omega
     ·clear * - s0 s1 s2 s4 s5 s20 s21 s26 s32 s36 s39 s44 s46 s53 s62 s88; omega
    ·rcases s42 with s42 | s42
     ·clear * - s42 s53; omega
     ·rcases s39 with s39 | s39
      ·clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; omega
      ·clear * - s0 s1 s2 s21 s26 s32 s36 s39 s42 s44 s46 s53 s62 s88; omega
   ·rcases s39 with s39 | s39
    ·clear * - s0 s1 s2 s18 s21 s26 s32 s36 s39 s46 s53 s62; omega
    ·rcases s46 with s46 | s46
     ·clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62; omega
     ·rcases s55 with s55 | s55
      ·clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62; omega
      ·clear * - s0 s1 s2 s4 s5 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 s88; omega
 ·rcases s37 with s37 | s37
  ·rcases s54 with s54 | s54 | s54
   ·clear * - s0 s4 s5 s21 s46 s52 s54; omega
   ·clear * - s1 s2 s4 s5 s18 s20 s28 s29 s32 s36 s37 s52 s54 s81; omega
   ·clear * - s1 s2 s4 s5 s18 s20 s26 s28 s29 s32 s36 s37 s52 s54 s81; omega
  ·rcases s88 with s88 | s88
   ·rcases s61 with s61 | s61 | s61 | s61
    ·rcases s53 with s53 | s53 | s53
     ·clear * - s53 s61; omega
     ·clear * - s52 s53; omega
     ·rcases s62 with s62 | s62 | s62
      ·clear * - s61 s62; omega
      ·rcases s54 with s54 | s54 | s54
       ·clear * - s0 s4 s5 s21 s46 s53 s54; omega
       ·clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 s81; omega
       ·clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s53 s54 s62 s81; omega
      ·rcases s39 with s39 | s39
       ·clear * - s1 s2 s4 s20 s28 s32 s36 s37 s39 s53 s54 s62; omega
       ·rcases s44 with s44 | s44
        ·clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 s88; omega
        ·clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s53 s55 s62 s88; omega
    ·rcases s54 with s54 | s54 | s54
     ·clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 s81; omega
     ·clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 s81; omega
     ·clear * - s2 s4 s5 s20 s26 s29 s32 s36 s37 s52 s54 s61 s81; omega
    ·rcases s55 with s55 | s55
     ·rcases s81 with s81 | s81
      ·clear * - s0 s1 s2 s4 s20 s21 s29 s32 s36 s37 s44 s52 s55 s61 s81; omega
      ·rcases s54 with s54 | s54 | s54
       ·clear * - s0 s4 s5 s21 s46 s52 s54; omega
       ·clear * - s0 s2 s4 s21 s26 s28 s32 s36 s37 s44 s46 s52 s54 s55 s61 s81 s88; omega
       ·clear * - s2 s4 s26 s28 s32 s36 s37 s44 s46 s52 s54 s55 s61 s81; omega
     ·rcases s54 with s54 | s54 | s54
      ·clear * - s0 s4 s5 s21 s46 s52 s54; omega
      ·clear * - s0 s1 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s46 s52 s54 s55 s61 s88; omega
      ·clear * - s0 s1 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s52 s54 s55 s61; omega
    ·rcases s39 with s39 | s39
     ·clear * - s0 s1 s2 s4 s20 s21 s28 s32 s36 s37 s39 s46 s61 s88; omega
     ·clear * - s0 s1 s2 s20 s21 s26 s32 s36 s39 s44 s46 s61 s88; omega
   ·rcases s54 with s54 | s54 | s54
    ·clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 s88; omega
    ·clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 s88; omega
    ·clear * - s0 s2 s4 s5 s20 s21 s26 s28 s32 s36 s37 s39 s44 s52 s54 s88; omega
theorem frame514 {o a m k l R T d pole₀ π₀ i e b v:ℤ}
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s15:(a%2)≤1)
  (s18:m≥0)
  (s20:k≥m-2*i)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s29:4*R ≥ -π₀-1+e)
  (s31:9*k-4*pole₀+3*a+2*d-(a%2)+30*i-2*b+4*v≥0)
  (s32:12*k-l-6*pole₀+4*a-o-(a%2)+40*i-3*b+4*v≥0)
  (s33:6*k+3*a-(a%2)+20*i-2*b+4*v≥0)
  (s35:v≥R+T-1)
  (s36:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s42:pole₀≤0∨l=2*pole₀-o) :
  0≤9*k-4*pole₀+3*a+d-(a%2)+30*i-2*b+4*v:=by
 omega
def score (flag:Bool) (t:Route) (k l pole₀ a d o z i b zd v Ex rho H:ℤ):ℤ :=
 match t with
 | .even => if flag then 9*k-l-2*pole₀+3*a+3*d-2*o-z+33*i-5*b+zd+8*v else 6*k-pole₀+2*a+23*i-5*b+7*v+Ex
 | .eighth52 => if flag then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 17*k-l-20*pole₀+5*a+10*d-3*o-3*z+56*i-8*b+zd+2*rho+4*H
 | .fourth => if flag then 9*k-l-10*pole₀+2*a+4*d-o-3*z+31*i+3*H else 10*k-2*l-7*pole₀+3*a+5*d-3*o-2*z+33*i-4*b+2*zd+v+rho+2*H
 | .root41 => if flag then 10*k-2*l-10*pole₀+3*a+6*d-2*o-z+34*i-2*b+4*zd+2*v+H else 10*k-7*l-pole₀+4*a+9*d-7*o-2*z+39*i-6*b+10*zd+5*v
 | .tilt41 => if flag then 3*k-l-2*pole₀+a+4*d-2*o+9*i+zd else 3*k-l-2*pole₀+a+6*d-3*o+z+10*i-2*b+2*zd
 | .product => if flag then 12*k-l-6*pole₀+4*a-o-z+40*i-3*b+4*v else 6*k+3*a-z+20*i-2*b+4*v
 | .quotient => if flag then k-2*pole₀+a+2*d-z+6*i-2*b+4*zd+2*v else 7*k-4*l-2*pole₀+2*a+4*d-3*o+25*i-3*b+4*zd+2*v
 | .logarithm => k-l+d+5*i-b+zd+v
def bonus43 (flag:Bool) (t:Route) (k l pole₀ a d z i b zd v H rho T:ℤ):ℤ :=
 match t with
 | .fourth => if flag then 9*k-12*pole₀+2*a+4*d-2*z+30*i+2*H else 17*k-22*pole₀+5*a+6*d-5*z+58*i-8*b+zd+2*rho+5*H
 | .eighth52 => if flag then 7*k-2*l-5*pole₀+2*a-2*z+24*i-8*b+rho else 17*k-22*pole₀+5*a+6*d-5*z+58*i-8*b+zd+2*rho+5*H
 | .root41 => if flag then 3*k-l-3*pole₀+2*a+2*d-3*z+13*i-b+6*zd+3*v else 11*k-16*pole₀+4*a+8*d-2*z+40*i-4*b+8*zd+4*v
 | .product => if flag then 6*k+4*a+2*d-4*z+22*i-2*b+4*v else 9*k-4*pole₀+3*a+d-z+30*i-2*b+4*v
 | .tilt41 => if flag then 4*k-2*l+a-z+14*i+zd+2*v else 10*k-3*l+6*a+2*d-4*z+36*i-13*b+5*zd+8*v+4*rho
 | .even => if flag then 3*k-4*pole₀+2*a+2*d-4*z+12*i else 6*k-3*pole₀+2*a+d+22*i-4*b+5*v
 | _ => 0
/-- Extra bounds on the normalized companion. Only the quotient route
needs the second valuation. -/
def extra53 (rootTest:Bool) (route:Route) (k l s a d o oddBit i b t R H v V:ℤ):ℤ:=
 match route with
 | .fourth => 8*k-l-4*s+4*a+4*d-3*o-2*oddBit+26*i-8*b+2*t+2*R+2*v
 | .eighth52 => 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H
 | .root41 => 13*k-20*s+6*a+12*d-4*oddBit+52*i-8*b+16*t+8*v
 | .even => 27*k-l-6*s+9*a+6*d-3*o-5*oddBit+86*i+28*v
 | .product => 6*k+2*a-oddBit+20*i-b+3*H+4*v
 | .quotient => if rootTest then 5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V else 41*k-8*l-39*s+8*a+19*d-5*o+6*oddBit+137*i-14*b+6*t+3*v
 | .tilt41 => 3*k-2*l+a+2*d-o-2*oddBit+11*i
 | _ => 0
section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e
set_option maxHeartbeats 4500000 in
private theorem combine (p:Rows) (bs:0≤b∧b ≤ i)
  (g0:0≤g) (gg:g=g₂) (yy:y=j)
  (at_node:e=1 → y=(if 0<g then 1 else 0)∧j=(if 0<g₂ then 1 else 0))
  (rel:l≤2*pole₀-o) (par:l%2=y) (z0:0≤pole₀)
  (boost48:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2≤k) (H:ℤ) (hn:0≤H)
  (Ex:ℤ) (ex:0≤Ex) (site:e=1 → i=0 → 0< a → 1≤Ex) (tp:0≤T+k+3*i)
  (ro : -π₀-1+e≤4*R)
  (hc:H+i≤1) (hex:H≤ Ex)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (pole:0< pole₀ → l=2*pole₀-o) :
  0  ≤  15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b∧a%2≤o-d+i ∧
  ∀ (flag:Bool) (t:Route) (v J W:ℤ),2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
   t.point (g-zd) J W R T v → 0  ≤  score flag t k l pole₀ a d o (a%2) i b zd v Ex R H ∧
   0≤bonus43 flag t k l pole₀ a d (a%2) i b zd v H R T:=by
 have boost:b=1 → a=0 → m+1≤ k+2*i:=fun h u => boost48 h (.inl u)
 have cheap:a%2≤o-d+i:=by
  have hh:=p.middle
  have ha:=p.leading
  have hf:=p.factor
  have ho:=p.second_factor
  have hs:=p.source
  have hi:=p.site
  clear * - hh ha hf ho hs hi yy
  by_cases hz:0<a<;>omega
 refine ⟨rowBase p bs g0 gg yy at_node rel par z0 boost tiny,cheap, ?_⟩
 intro flag t v J W je we pt
 constructor
 ·cases t with
  | even =>
   obtain ⟨we0,rt,go,ju,U,eq,u⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; omega
   have prior:=rowEven p bs g0 gg yy at_node rel par z0 boost tiny even
   have debt:=noDebt40 p g0 gg yy (fun e => (at_node e).1) prior even sharp
   cases flag
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have hf:=p.factor
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have pl:=p.polar_lower
    have ft:=p.fourth
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have hi:=p.site
    have parity:=p.parity37
    let vn:ℤ:=T+U-U%2
    have de:vn=T+U-U%2:=rfl
    have vb:vn≤v:=u
    suffices cur:0≤6*k-pole₀+2*a+23*i-5*b+7*vn+Ex by
     change 0≤6*k-pole₀+2*a+23*i-5*b+7*v+Ex
     clear * - cur vb; omega
    apply frame523 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H) (Ex:=Ex)
    ·clear * - ho yy; omega
    ·clear * - hi; omega
    ·clear * - bs; omega
    ·clear * - hi; omega
    ·clear * - hn; omega
    ·clear * - hex; omega
    ·clear * - ha; omega
    ·clear * - ha; omega
    ·clear * - hm; omega
    ·clear * - hu hw; omega
    ·clear * - kd; omega
    ·clear * - hf hh; omega
    ·clear * - hz; omega
    ·clear * - tp; omega
    ·clear * - ft; omega
    ·clear * - ro; omega
    ·exact row47E2 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq (show T+U-U%2≤vn from le_rfl)
    ·clear * - de eq; omega
    ·clear * - hp hm hh; omega
    ·clear * - pl hw; omega
    ·clear * - pole; omega
    ·clear * - bo hw hq gg ho yy; omega
    ·clear * - hy; omega
    ·clear * - ha hh hf ho hy hi yy; omega
    ·have nod:=fun (h:e=1) => (at_node h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only [hg,ite_true,ite_false] at nod<;>omega
    ·clear * - even kd hi hm; omega
    ·clear * - even kd hi hm; omega
    ·clear * - pc yy; omega
    ·clear * - site hi ha; omega
    ·clear * - hm parity; omega
    ·clear * - bs hi hm boost48; omega
    ·clear * - hn; omega
    ·clear * - hn; omega
    ·clear * - hn; omega
    ·clear * - de; omega
    ·clear * - ho yy je ju go; omega
    ·clear * - de; omega
    ·clear * - hn; omega
   ·exact row50E (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even eq u (by clear * - je ju; omega) go
  | eighth52 =>
   obtain ⟨we0,_,flat,_,go,angle,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; omega
   cases flag
   ·exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
  | fourth =>
   obtain ⟨we0,_,flat,deep,go,angle,til⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; omega
   cases flag
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have pl:=p.polar_lower
    have ft:=p.fourth
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have hi:=p.site
    let vn:ℤ:=R+T-(R-T)%8
    have de:vn=R+T-(R-T)%8:=rfl
    have vb:vn≤v:=deep
    suffices cur:0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+vn+R+2*H by
     change 0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H
     clear * - cur vb; omega
    apply frame524 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    ·clear * - ho yy; omega
    ·clear * - hi; omega
    ·clear * - hn; omega
    ·clear * - hy; omega
    ·clear * - hy; omega
    ·clear * - ha; omega
    ·clear * - hn; omega
    ·clear * - ha; omega
    ·clear * - cheap ho yy; omega
    ·clear * - hu hw; omega
    ·clear * - kd; omega
    ·clear * - rel; omega
    ·clear * - hz; omega
    ·clear * - pl hw hu hm; omega
    ·clear * - tp; omega
    ·by_cases pos:0<pole₀
     ·have cap:=(pc pos).2; clear * - cap ft hz yy hy; omega
     ·clear * - pos hp hi ha hy; omega
    ·clear * - ft; omega
    ·clear * - ro; omega
    ·exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
    ·exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
    ·have c:=row46FC p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
     linarith only [c]
    ·exact row48F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
    ·clear * - de flat; omega
    ·clear * - hp hm hh; omega
    ·clear * - pc gg; omega
    ·clear * - bo hw hq gg ho yy; omega
    ·clear * - hi bs; omega
    ·clear * - even kd hm; omega
    ·clear * - hn; omega
    ·clear * - hn; omega
    ·clear * - hn; omega
    ·clear * - til je; omega
    ·clear * - til je go; omega
    ·clear * - de; omega
    ·clear * - de; omega
   ·exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
  | root41 =>
   obtain ⟨we0,flat,go,pay⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; omega
   cases flag
   ·have ha:=p.leading
    have hh:=p.middle
    have hm:=p.plane
    have hf:=p.factor
    have ho:=p.second_factor
    have hw:=p.wronskian
    have hu:=p.plane_upper
    have kd:=p.determinant
    have hy:=p.source
    have hz:=p.denominator
    have po:=p.polar
    have pl:=p.polar_lower
    have ft:=p.fourth
    have hp:=p.quartic
    have bo:=p.leading_odd
    have hq:=p.second_wronskian
    have pc:=p.second_companion
    have hi:=p.site
    let vn:ℤ:=g-zd-(g-zd)%4
    have de:vn=g-zd-(g-zd)%4:=rfl
    have vb:vn≤v:=pay
    suffices cur:0≤10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*vn by
     change 0≤10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v
     clear * - cur vb; omega
    apply frame521 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
    ·clear * - ho yy; omega
    ·clear * - hi; omega
    ·clear * - bs; omega
    ·clear * - hi; omega
    ·clear * - hn; omega
    ·clear * - hc; omega
    ·clear * - g0; omega
    ·clear * - hf hh; omega
    ·clear * - rel; omega
    ·clear * - pl hw hu hm; omega
    ·clear * - tp; omega
    ·clear * - ft; omega
    ·exact row48R (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
    ·exact row47R (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
    ·exact row46RB (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
    ·exact row49R (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
    ·clear * - hp hm hh; omega
    ·clear * - pc gg; omega
    ·clear * - bo hw hq gg ho yy; omega
    ·clear * - hn; omega
    ·clear * - hy; omega
    ·clear * - ha; omega
    ·clear * - ha hh hf ho hy hi yy; omega
    ·clear * - hz; omega
    ·clear * - even kd hi hm; omega
    ·clear * - po hw; omega
    ·clear * - kd; omega
    ·clear * - bs hi hm boost48; omega
    ·clear * - de go; omega
    ·clear * - flat de; omega
    ·clear * - de; omega
    ·clear * - even; omega
    ·clear * - hn; omega
   ·exact row47R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
  | tilt41 =>
   obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
   have even:(k+2*a)%4=0:=by clear * - we we0; omega
   cases flag
   ·exact row50T p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even go
     (row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv)
   ·exact row47T (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv
  | product =>
   have ke:k%2=0:=by clear * - we; omega
   have prior:=cutProduct37 p bs g0 gg yy at_node rel par z0 boost tiny ke v pt
   cases flag
   ·exact row50P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp ke pt
   ·exact row47P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
  | quotient =>
   have even:k%2=0:=by clear * - we; omega
   have b1:=rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
   have b2:=cutQuotient37 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
   cases flag
   ·exact row49Q p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even pt.1 pt.2
   ·exact shortBound41 p bs g0 gg yy at_node rel par z0 boost tiny even v pt.1 pt.2
  | logarithm =>
   have dw:W-W%2-J-g+zd≤v:=by
    have h:W-W%2-J-(g-zd)≤v:=pt.2.1
    clear * - h
    omega
   exact rowLog p bs g0 gg yy at_node rel par z0 boost tiny v J W H hn je
    (by clear * - we; omega) pt.1 dw pt.2.2
 cases t with
 | fourth =>
  obtain ⟨we0,_,flat,_,go,angle,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; omega
  cases flag
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have ft:=p.fourth
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have hi:=p.site
   apply frame510 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - hn; omega
   ·clear * - hy; omega
   ·clear * - hn; omega
   ·clear * - ha; omega
   ·clear * - hm; omega
   ·clear * - hu hw; omega
   ·clear * - kd; omega
   ·clear * - hi hy ha hf ho hh yy; omega
   ·clear * - hz; omega
   ·by_cases pos:0<pole₀
    ·have cap:=(pc pos).2; clear * - cap ft hz yy hy; omega
    ·clear * - pos hp hi ha hy; omega
   ·exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·clear * - hp hm hh; omega
   ·clear * - pl hw; omega
   ·clear * - pole; omega
   ·clear * - bo hw hq gg ho yy; omega
   ·clear * - hi bs; omega
   ·clear * - even kd hi hm; omega
  ·have c:=row46FC p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   change 0≤9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H
   linarith only [c]
 | eighth52 =>
  obtain ⟨we0,_,flat,deep,go,angle,til⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; omega
  cases flag
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have ft:=p.fourth
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have hi:=p.site
   apply frame510 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - hn; omega
   ·clear * - hy; omega
   ·clear * - hn; omega
   ·clear * - ha; omega
   ·clear * - hm; omega
   ·clear * - hu hw; omega
   ·clear * - kd; omega
   ·clear * - hi hy ha hf ho hh yy; omega
   ·clear * - hz; omega
   ·by_cases pos:0<pole₀
    ·have cap:=(pc pos).2; clear * - cap ft hz yy hy; omega
    ·clear * - pos hp hi ha hy; omega
   ·exact row49F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·clear * - hp hm hh; omega
   ·clear * - pl hw; omega
   ·clear * - pole; omega
   ·clear * - bo hw hq gg ho yy; omega
   ·clear * - hi bs; omega
   ·clear * - even kd hi hm; omega
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have po:=p.polar
   have pl:=p.polar_lower
   have ft:=p.fourth
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have pc:=p.second_companion
   have hi:=p.site
   change 0≤7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R
   apply frame528 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (H:=H)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - hc; omega
   ·clear * - hy; omega
   ·clear * - hn; omega
   ·clear * - ha; omega
   ·clear * - cheap ho yy; omega
   ·clear * - hf hh; omega
   ·clear * - rel; omega
   ·clear * - hz; omega
   ·clear * - pl hw hu hm; omega
   ·clear * - tp; omega
   ·clear * - ft; omega
   ·clear * - ro; omega
   ·exact row50F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·exact cutC45 p g0 gg yy even (fun e => (at_node e).1) sharp bs boost one flat tp ro H hn hc (by clear * - angle we; omega)
   ·exact row48F p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - angle we; omega) (by clear * - til je; omega) pole
   ·clear * - hp hm hh; omega
   ·clear * - pc gg; omega
   ·clear * - bs hi boost48 kd hm; omega
   ·clear * - pole; omega
   ·clear * - bo hw hq gg ho yy; omega
   ·clear * - hi bs; omega
   ·clear * - even kd hm; omega
   ·have nod:=fun (h:e=1) => (at_node h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only [hg,ite_true,ite_false] at nod<;>omega
   ·clear * - even kd hi hm; omega
   ·clear * - po hw; omega
   ·clear * - par; omega
   ·clear * - hn; omega
   ·clear * - til je; omega
   ·clear * - deep; omega
 | root41 =>
  obtain ⟨we0,flat,go,pay⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; omega
  cases flag
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hl:=p.companion
   have hy:=p.source
   have hz:=p.denominator
   have po:=p.polar
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have hi:=p.site
   let vn:ℤ:=g-zd-(g-zd)%4
   have de:vn=g-zd-(g-zd)%4:=rfl
   have vb:vn≤v:=pay
   suffices cur:0≤11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*vn by
    change 0≤11*k-16*pole₀+4*a+8*d-2*(a%2)+40*i-4*b+8*zd+4*v
    clear * - cur vb; omega
   apply frame511 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (d:=d) (pole₀:=pole₀) (zd:=zd) (i:=i) (e:=e) (b:=b) (v:=vn) (H:=H)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - hc; omega
   ·clear * - hy; omega
   ·clear * - g0; omega
   ·clear * - ha; omega
   ·clear * - hm; omega
   ·clear * - hu hw; omega
   ·clear * - kd; omega
   ·exact row48R (H:=H) (Ex:=Ex) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
   ·exact row47R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
   ·exact row49R p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (show g-zd-(g-zd)%4≤vn from le_rfl)
   ·clear * - hl hw; omega
   ·clear * - ha bs hi boost48 kd; omega
   ·clear * - pole; omega
   ·clear * - bo hw hq gg ho yy; omega
   ·clear * - hn; omega
   ·clear * - hi bs; omega
   ·clear * - ha hh hf ho hy hi yy; omega
   ·clear * - hz; omega
   ·have nod:=fun (h:e=1) => (at_node h).1; clear * - nod hi g0; by_cases hg:0<g<;>simp only [hg,ite_true,ite_false] at nod<;>omega
   ·clear * - po hw; omega
   ·clear * - de go; omega
   ·clear * - de even; omega
   ·clear * - de; omega
   ·clear * - hn; omega
   ·clear * - de even; omega
   ·clear * - hn; omega
   ·clear * - hn; omega
  ·exact row46RB p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go pay
 | product =>
  have ke:k%2=0:=by clear * - we; omega
  cases flag
  ·have hh:=p.middle
   have hm:=p.plane
   have hu:=p.plane_upper
   have kd:=p.determinant
   have pl:=p.polar_lower
   have hp:=p.quartic
   have hi:=p.site
   change R+T-(R+T)%2≤v at pt
   apply frame514 (o:=o) (a:=a) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (i:=i) (e:=e) (b:=b) (v:=v)
   ·clear * - hi; omega
   ·clear * - bs; omega
   ·clear * - hi; omega
   ·clear * - hn; omega
   ·clear * - hm; omega
   ·clear * - kd; omega
   ·clear * - pl hu hm; omega
   ·clear * - tp; omega
   ·clear * - ro; omega
   ·exact row46P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
   ·exact row47P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp ke pt
   ·exact row50P p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost48 tiny hn hc ex hex site tp ro one sharp ke pt
   ·clear * - pt; omega
   ·clear * - hp hm hh; omega
   ·clear * - pole; omega
  ·exact product45 p yy bs ke (product41 p yy bs ke tp boost (fun e => (at_node e).1) ro pt)
 | even =>
  obtain ⟨we0,rt,go,ju,U,eq,u⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; omega
  cases flag
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hw:=p.wronskian
   have kd:=p.determinant
   have hy:=p.source
   have pl:=p.polar_lower
   have ft:=p.fourth
   have hp:=p.quartic
   have bo:=p.leading_odd
   have hq:=p.second_wronskian
   have hi:=p.site
   let vn:ℤ:=T+U-U%2
   have de:vn=T+U-U%2:=rfl
   have vb:vn≤v:=u
   suffices cur:0≤6*k-3*pole₀+2*a+d+22*i-4*b+5*vn by
    change 0≤6*k-3*pole₀+2*a+d+22*i-4*b+5*v
    clear * - cur vb; omega
   apply frame513 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (π₀:=π₀) (i:=i) (e:=e) (b:=b) (v:=vn)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - bs; omega
   ·clear * - hi; omega
   ·clear * - hi; omega
   ·clear * - hm; omega
   ·clear * - kd; omega
   ·clear * - hf hh; omega
   ·clear * - tp; omega
   ·clear * - ft; omega
   ·clear * - ro; omega
   ·exact row47E2 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq (show T+U-U%2≤vn from le_rfl)
   ·clear * - de eq; omega
   ·clear * - hp hm hh; omega
   ·clear * - pl hw; omega
   ·clear * - ha bs hi boost48 kd; omega
   ·clear * - bo hw hq gg ho yy; omega
   ·clear * - hy; omega
   ·clear * - ha; omega
   ·clear * - ha; omega
   ·clear * - ha hh hf ho hy hi yy; omega
   ·clear * - g0; omega
   ·clear * - even kd hi hm; omega
   ·clear * - even kd hi hm; omega
   ·clear * - de; omega
   ·clear * - de; omega
  ·exact row47E1 (U:=U) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even eq u
 | tilt41 =>
  obtain ⟨we0,flat,go,ξ,ψ,xe,ye,lc,lv⟩:=pt
  have even:(k+2*a)%4=0:=by clear * - we we0; omega
  have hθ:=p.wronskian
  cases flag
  ·exact row46TB (ξ:=ξ) (ψ:=ψ) p g0 gg yy bs (fun e => (at_node e).1) rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go (by clear * - xe we; omega) (by clear * - ye je; omega) lc lv
  ·have ha:=p.leading
   have hh:=p.middle
   have hm:=p.plane
   have hf:=p.factor
   have ho:=p.second_factor
   have hu:=p.plane_upper
   have kd:=p.determinant
   have hy:=p.source
   have hz:=p.denominator
   have pl:=p.polar_lower
   have pc:=p.second_companion
   have hi:=p.site
   apply frame512 (o:=o) (g:=g) (a:=a) (y:=y) (m:=m) (k:=k) (l:=l) (R:=R) (T:=T) (d:=d) (pole₀:=pole₀) (zd:=zd) (i:=i) (b:=b) (v:=v) (H:=H)
   ·clear * - ho yy; omega
   ·clear * - hi; omega
   ·clear * - bs; omega
   ·clear * - hn; omega
   ·clear * - hy; omega
   ·clear * - hn; omega
   ·clear * - ha; omega
   ·clear * - cheap ho yy; omega
   ·clear * - kd; omega
   ·clear * - hf hh; omega
   ·clear * - rel; omega
   ·clear * - hz; omega
   ·clear * - pl hu hm; omega
   ·exact rowBase p bs g0 gg yy at_node rel par z0 boost tiny
   ·exact tiltplus45 p yy gg.symm g0 rel par even tp sharp (fun e => (at_node e).1) flat go H ξ ψ hn hc (by clear * - xe we; omega) (by clear * - ye je hθ; omega) lc lv
   ·exact tilt41 p yy gg.symm g0 rel par even tp sharp (fun e => (at_node e).1) flat go H ξ ψ hn hc (by clear * - xe we; omega) (by clear * - ye je hθ; omega) lc lv
   ·clear * - lc; omega
   ·clear * - lv xe we ye je hθ; omega
   ·clear * - pc gg; omega
 | _ => exact le_rfl
set_option maxHeartbeats 22500000 in
private theorem combine53 (p:Rows) (bs:0≤b∧b ≤ i)
  (g0:0≤g) (gg:g=g₂) (yy:y=j)
  (at_node:e=1 → y=(if 0<g then 1 else 0)∧j=(if 0<g₂ then 1 else 0))
  (rel:l≤2*pole₀-o) (par:l%2=y) (z0:0≤pole₀)
  (boost48:b=1 → (a=0∨0< m) → m+1≤k+2*i)
  (tiny:i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2≤k) (H:ℤ) (hn:0≤H)
  (Ex:ℤ) (ex:0≤Ex) (site:e=1 → i=0 → 0< a → 1≤Ex) (tp:0≤T+k+3*i)
  (ro : -π₀-1+e≤4*R)
  (hc:H+i≤1) (hex:H≤ Ex)
  (one:b=1 → a=1 → k= -2 → 0≤ R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q)
  (pole:0< pole₀ → l=2*pole₀-o)
  (tri:min (2*a+4*R) (θ-l)≤k+4*H)
  (sharper:0<g → m+i-e≤a+2*Q)
  (reduced:g=0∨zd=0)
  (ph0:l≤ -o-2*(zd+R)∨l≤ -o-2*(g+T))
  (ph1:-o-2*(zd+R)≤l∨zd+R≥g+T)
  (ph2:-o-2*(g+T)≤l∨g+T≥zd+R) :
  0  ≤  15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b∧a%2≤o-d+i ∧
  ∀ (flag:Bool) (t:Route) (v J W:ℤ),2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
   t.point (g-zd) J W R T v → (0  ≤  score flag t k l pole₀ a d o (a%2) i b zd v Ex R H ∧
   0≤bonus43 flag t k l pole₀ a d (a%2) i b zd v H R T) ∧
   ∀ (aux:Bool) (ww:ℤ),(t=.quotient→secondPoint53 aux R T ww) →
   0≤extra53 aux t k l pole₀ a d o (a%2) i b zd R H v ww:=by
 have old:=combine p bs g0 gg yy at_node rel par z0 boost48 tiny H hn Ex ex site tp ro hc hex one sharp pole
 refine ⟨old.1,old.2.1,?_⟩
 intro flag t v J W je we pt
 refine ⟨old.2.2 flag t v J W je we pt,?_⟩
 intro aux ww step
 have first:=old.1
 have cheap:=old.2.1
 have boost:b=1 → a=0 → m+1≤ k+2*i:=fun h u => boost48 h (.inl u)
 have hi:=p.site
 have ha:=p.leading
 have hh:=p.middle
 have hm:=p.plane
 have hf:=p.factor
 have ho:=p.second_factor
 have hw:=p.wronskian
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hy:=p.source
 have hj:=p.second_source
 have hz:=p.denominator
 have pl:=p.polar_lower
 have ft:=p.fourth
 have hp:=p.quartic
 have hl:=p.companion
 have hq:=p.second_wronskian
 have ke:k%2=0:=by clear * - we;omega
 have pe0:m≤a+e-i∨(a+e-i-m)%2=0:=by
  by_cases lim:m≤a+e-i
  ·exact Or.inl lim
  exact Or.inr (p.parity37 (by clear * - ha hi lim;omega) (by omega))
 have pol:=or_iff_not_imp_left.mpr (fun nn:¬pole₀≤0=>pole (lt_of_not_ge nn))
 have pol0:2*θ≥3*m∨θ-m-i-a=2*R:=by
  by_cases lim:2*θ≥3*m
  ·exact Or.inl lim
  exact Or.inr (p.polar (by clear * - lim;omega))
 have nd:e≠1∨y=(if 0<g then 1 else 0):=or_iff_not_imp_left.mpr (fun h=>(at_node (not_not.mp h)).1)
 have bo0:b≠1∨a≠0∨m+1≤k+2*i:=by
  by_cases hb:b=1
  ·exact Or.inr (or_iff_not_imp_left.mpr (fun h=>boost48 hb (.inl (not_not.mp h))))
  exact Or.inl hb
 have bo1:b≠1∨m≤0∨m+1≤k+2*i:=by
  by_cases hb:b=1
  ·exact Or.inr (or_iff_not_imp_left.mpr (fun h=>boost48 hb (.inr (lt_of_not_ge h))))
  exact Or.inl hb
 have oo:b≠1∨a≠1∨k≠-2∨0≤R:=by
  by_cases hb:b=1
  ·by_cases ha1:a=1
   ·exact Or.inr (Or.inr (or_iff_not_imp_left.mpr fun h=>one hb ha1 (not_not.mp h)))
   exact Or.inr (Or.inl ha1)
  exact Or.inl hb
 have sc:=or_iff_not_imp_left.mpr (fun nn:¬pole₀≤0=>p.second_companion (lt_of_not_ge nn))
 have pm0:=or_iff_not_imp_left.mpr (fun nn:¬g≤0=>sharper (lt_of_not_ge nn))
 cases t with
 | logarithm => exact le_rfl
 | tilt41 =>
  change 0≤3*k-2*l+a+2*d-o-2*(a%2)+11*i
  apply companionFrame53_3 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (e:=e)
  ·clear * - hi; omega
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - ho hj; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - rel; omega
  ·clear * - cheap; omega
  ·clear * - first; omega
  ·clear * - hi;omega
  ·clear * - hi;omega
 | fourth =>
  let vn:ℤ:=R+T-(R-T)%8
  have de:vn=R+T-(R-T)%8:=rfl
  obtain ⟨we0,er,flat,deep,go,angle,til⟩:=pt
  have vb:vn≤v:=deep
  have can:Route.fourth.point (g-zd) J W R T vn:=⟨we0,er,flat,le_rfl,go,angle,til⟩
  have even:(k+2*a)%4=0:=by clear * - we we0;omega
  have ar:=old.2.2 true .fourth vn J W je we can
  have br:=old.2.2 false .fourth vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0≤8*k-l-4*pole₀+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*v
  suffices cur:0≤8*k-l-4*pole₀+4*a+4*d-3*o-2*(a%2)+26*i-8*b+2*zd+2*R+2*vn by clear * - cur vb;omega
  apply companionFrame53_0 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear * - hi; omega
  ·clear * - bs; omega
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - hn; omega
  ·clear * - hc; omega
  ·clear * - ho hj; omega
  ·clear * - ho hj; omega
  ·clear * - g0; omega
  ·clear * - ha; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - hm; omega
  ·clear * - hu hw; omega
  ·clear * - kd; omega
  ·clear * - z0; omega
  ·clear * - hz; omega
  ·clear * - tp; omega
  ·clear * - ro; omega
  ·clear * - ft; omega
  ·clear * - rel; omega
  ·clear * - pl hu hm; omega
  ·clear * - kd hm; omega
  ·clear * - ho hj hf yy hh ha hi; omega
  ·clear * - pl hu hm; omega
  ·clear * - cheap; omega
  ·clear * - first; omega
  ·clear * - je; omega
  ·clear * - je; omega
  ·clear * - we; omega
  ·clear * - we; omega
  ·clear * - u0; omega
  ·clear * - u3; omega
  ·clear * - u1; omega
  ·clear * - u2; omega
  ·clear * - de flat; omega
  ·clear * - pol; omega
  ·clear * - hp hf ho yy; omega
  ·clear * - hp hm hh; omega
  ·clear * - hl hw; omega
  ·clear * - pl hw; omega
  ·clear * - pol0 hw; omega
  ·clear * - nd ho yy hi g0; omega
  ·clear * - bo0 bs hi ha; omega
  ·clear * - bo1 bs hi hm; omega
  ·clear * - oo bs hi ha ke kd hm; omega
  ·clear * - pe0; omega
  ·clear * - sc gg; omega
  ·clear * - sc ho; omega
  ·clear * - sharp hw hq gg ho yy; omega
  ·clear * - pm0 hq gg; omega
  ·clear * - pe0 bs hi bo1 ke ha; omega
  ·clear * - pe0 kd ke hi; omega
  ·clear * - de flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - par yy ho we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - par yy ho we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - par yy ho we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - pe0 we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - par yy ho we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - par yy ho we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat de; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - ke we0 even angle til go flat; omega
  ·clear * - we0 even angle til go flat de; omega
  ·clear * - pe0 we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
  ·clear * - we0 even angle til go flat; omega
  ·clear * - we0 even go angle til flat; omega
 | eighth52 =>
  let vn:ℤ:=v
  have de:vn=v:=rfl
  obtain ⟨we0,er,flat,deep,go,angle,til⟩:=pt
  have can:Route.eighth52.point (g-zd) J W R T vn:=⟨we0,er,flat,deep,go,angle,til⟩
  have even:(k+2*a)%4=0:=by clear * - we we0;omega
  have ar:=old.2.2 true .eighth52 vn J W je we can
  have br:=old.2.2 false .eighth52 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0≤22*k-9*l-10*pole₀+9*a+14*d-12*o+69*i-30*b+zd+4*R+4*H
  apply companionFrame53_1 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (C:=π₀) (W:=W)
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - hn; omega
  ·clear * - hc; omega
  ·clear * - ho hj; omega
  ·clear * - ho hj; omega
  ·clear * - g0; omega
  ·clear * - ha; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - hm; omega
  ·clear * - hu hw; omega
  ·clear * - kd; omega
  ·clear * - z0; omega
  ·clear * - hz; omega
  ·clear * - tp; omega
  ·clear * - ro; omega
  ·clear * - ft; omega
  ·clear * - rel; omega
  ·clear * - pl hu hm; omega
  ·clear * - kd hm; omega
  ·clear * - ho hj hf yy hh ha hi; omega
  ·clear * - pl hu hm; omega
  ·clear * - first; omega
  ·clear * - we; omega
  ·clear * - we; omega
  ·clear * - u0; omega
  ·clear * - u3; omega
  ·clear * - u1; omega
  ·clear * - u2; omega
  ·clear * - pol; omega
  ·clear * - hp hf ho yy; omega
  ·clear * - hp hm hh; omega
  ·clear * - hl hw; omega
  ·clear * - pl hw; omega
  ·clear * - pol0 hw; omega
  ·clear * - nd ho yy hi g0; omega
  ·clear * - bo0 bs hi ha; omega
  ·clear * - bo1 bs hi hm; omega
  ·clear * - oo bs hi ha ke kd hm; omega
  ·clear * - pe0; omega
  ·clear * - sc gg; omega
  ·clear * - sharp hw hq gg ho yy; omega
  ·clear * - pe0 bs hi bo1 ke ha; omega
  ·clear * - tri hw; omega
  ·clear * - ph0;omega
  ·clear * - reduced;omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even go angle til flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - par yy ho we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - pe0 we0 even angle til go flat deep; omega
  ·clear * - we0 even go angle til flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even go angle til flat deep; omega
  ·clear * - pe0 we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - pe0 we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
  ·clear * - we0 even go angle til flat deep; omega
  ·clear * - we0 even angle til go flat deep; omega
  ·clear * - ke we0 even angle til go flat deep; omega
 | root41 =>
  let vn:ℤ:=g-zd-(g-zd)%4
  have de:vn=g-zd-(g-zd)%4:=rfl
  obtain ⟨we0,flat,go,deep⟩:=pt
  have vb:vn≤v:=deep
  have can:Route.root41.point (g-zd) J W R T vn:=⟨we0,flat,go,le_rfl⟩
  have even:(k+2*a)%4=0:=by clear * - we we0;omega
  have ar:=old.2.2 true .root41 vn J W je we can
  have br:=old.2.2 false .root41 vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0≤13*k-20*pole₀+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*v
  suffices cur:0≤13*k-20*pole₀+6*a+12*d-4*(a%2)+52*i-8*b+16*zd+8*vn by clear * - cur vb;omega
  apply companionFrame53_2 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear * - hi; omega
  ·clear * - bs; omega
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - hn; omega
  ·clear * - hc; omega
  ·clear * - ho hj; omega
  ·clear * - ho hj; omega
  ·clear * - g0; omega
  ·clear * - ha; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - hm; omega
  ·clear * - hu hw; omega
  ·clear * - kd; omega
  ·clear * - z0; omega
  ·clear * - hz; omega
  ·clear * - tp; omega
  ·clear * - ft; omega
  ·clear * - rel; omega
  ·clear * - pl hu hm; omega
  ·clear * - kd hm; omega
  ·clear * - ho hj hf yy hh ha hi; omega
  ·clear * - hf hh ha hy; omega
  ·clear * - pl hu hm; omega
  ·clear * - cheap; omega
  ·clear * - first; omega
  ·clear * - je; omega
  ·clear * - je; omega
  ·clear * - we; omega
  ·clear * - we; omega
  ·clear * - u0; omega
  ·clear * - u2; omega
  ·clear * - u1; omega
  ·clear * - u3; omega
  ·clear * - de go; omega
  ·clear * - pol; omega
  ·clear * - hp hf ho yy; omega
  ·clear * - hl hw; omega
  ·clear * - pol0 hw; omega
  ·clear * - nd ho yy hi g0; omega
  ·clear * - bo1 bs hi hm; omega
  ·clear * - pe0; omega
  ·clear * - sc gg; omega
  ·clear * - sc ho; omega
  ·clear * - sharp hw hq gg ho yy; omega
  ·clear * - pm0 hq gg; omega
  ·clear * - pe0 bs hi bo1 ke ha; omega
  ·clear * - pe0 kd ke hi; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - ke par yy ho we0 even flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - we0 even go flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - ke we0 even flat de; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - pe0 we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - ke we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat de; omega
  ·clear * - we0 even flat de; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat de; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - we0 even go flat de; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even go flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even flat de; omega
  ·clear * - we0 even flat; omega
  ·clear * - ke we0 even go flat; omega
  ·clear * - we0 even flat de; omega
  ·clear * - we0 even go flat; omega
 | even =>
  obtain ⟨we0,flat,go,ju,U,eq,deep⟩:=pt
  let vn:ℤ:=T+U-U%2
  have de:vn=T+U-U%2:=rfl
  have vb:vn≤v:=deep
  have can:Route.even.point (g-zd) J W R T vn:=⟨we0,flat,go,ju,U,eq,le_rfl⟩
  have even:(k+2*a)%4=0:=by clear * - we we0;omega
  have ar:=old.2.2 true .even vn J W je we can
  have br:=old.2.2 false .even vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0≤27*k-l-6*pole₀+9*a+6*d-3*o-5*(a%2)+86*i+28*v
  suffices cur:0≤27*k-l-6*pole₀+9*a+6*d-3*o-5*(a%2)+86*i+28*vn by clear * - cur vb;omega
  apply companionFrame53_4 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (J:=J) (W:=W)
  ·clear * - hi; omega
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - hn; omega
  ·clear * - hc; omega
  ·clear * - ho hj; omega
  ·clear * - ho hj; omega
  ·clear * - g0; omega
  ·clear * - ha; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - hm; omega
  ·clear * - hu hw; omega
  ·clear * - kd; omega
  ·clear * - z0; omega
  ·clear * - hz; omega
  ·clear * - tp; omega
  ·clear * - ro; omega
  ·clear * - ft; omega
  ·clear * - rel; omega
  ·clear * - pl hu hm; omega
  ·clear * - kd hm; omega
  ·clear * - ho hj hf yy hh ha hi; omega
  ·clear * - hf hh ha hy; omega
  ·clear * - pl hu hm; omega
  ·clear * - cheap; omega
  ·clear * - first; omega
  ·clear * - je; omega
  ·clear * - je; omega
  ·clear * - we; omega
  ·clear * - we; omega
  ·clear * - u0; omega
  ·clear * - u1; omega
  ·clear * - u3; omega
  ·clear * - de eq; omega
  ·clear * - pol; omega
  ·clear * - hp hf ho yy; omega
  ·clear * - hp hm hh; omega
  ·clear * - hl hw; omega
  ·clear * - pl hw; omega
  ·clear * - pol0 hw; omega
  ·clear * - nd ho yy hi g0; omega
  ·clear * - pe0; omega
  ·clear * - sc gg; omega
  ·clear * - sc ho; omega
  ·clear * - sharp hw hq gg ho yy; omega
  ·clear * - pm0 hq gg; omega
  ·clear * - pe0 kd ke hi; omega
  ·clear * - ph2;omega
  ·clear * - ph1;omega
  ·clear * - tri hw; omega
  ·clear * - ph0;omega
  ·clear * - reduced;omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - par yy ho we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - par yy ho we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq de; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - par yy ho we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - par yy ho we0 even go ju flat eq; omega
  ·clear * - par yy ho we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq de; omega
  ·clear * - pe0 we0 even ju flat eq de; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq de; omega
  ·clear * - we0 even go ju flat eq de; omega
  ·clear * - ke we0 even ju flat eq de; omega
  ·clear * - ke we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - ke par yy ho we0 even ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - pe0 par yy ho we0 even ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even go ju flat eq de; omega
  ·clear * - pe0 we0 even go ju flat eq; omega
  ·clear * - pe0 we0 even ju flat eq de; omega
  ·clear * - ke we0 even go ju flat eq; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - ke we0 even ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
  ·clear * - we0 even go ju flat eq; omega
  ·clear * - we0 even ju flat eq de; omega
 | product =>
  let vn:ℤ:=R+T-(R+T)%2
  have de:vn=R+T-(R+T)%2:=rfl
  have vb:vn≤v:=pt
  have can:Route.product.point (g-zd) J W R T vn:=le_rfl
  have ar:=old.2.2 true .product vn J W je we can
  have br:=old.2.2 false .product vn J W je we can
  have u0:=ar.1
  have u1:=ar.2
  have u2:=br.1
  have u3:=br.2
  simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
  change 0≤6*k+2*a-(a%2)+20*i-b+3*H+4*v
  suffices cur:0≤6*k+2*a-(a%2)+20*i-b+3*H+4*vn by clear * - cur vb;omega
  apply companionFrame53_5 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀)
  ·clear * - hi; omega
  ·clear * - bs; omega
  ·clear * - bs; omega
  ·clear * - hi; omega
  ·clear * - hi; omega
  ·clear * - hn; omega
  ·clear * - hc; omega
  ·clear * - ho hj; omega
  ·clear * - ho hj; omega
  ·clear * - g0; omega
  ·clear * - ho yy hf hh; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - ha; omega
  ·clear * - hm; omega
  ·clear * - kd; omega
  ·clear * - tp; omega
  ·clear * - ro; omega
  ·clear * - ft; omega
  ·clear * - rel; omega
  ·clear * - pl hu hm; omega
  ·clear * - kd hm; omega
  ·clear * - cheap; omega
  ·clear * - first; omega
  ·clear * - u2; omega
  ·clear * - u0; omega
  ·clear * - u1; omega
  ·clear * - u3; omega
  ·clear * - de; omega
  ·clear * - tri hw; omega
  ·clear * - hp hf ho yy; omega
  ·clear * - hp hm hh; omega
  ·clear * - bo1 bs hi hm; omega
  ·clear * - pe0; omega
  ·clear * - de; omega
  ·clear * - hn; omega
  ·clear * - hn; omega
  ·clear * - de; omega
  ·clear * - hn; omega
  ·clear * - ke; omega
  ·clear * - ke; omega
  ·clear * - ke; omega
  ·clear * - ke; omega
  ·clear * - de; omega
  ·clear * - hn; omega
  ·clear * - ke; omega
  ·clear * - de; omega
  ·clear * - hn; omega
 | quotient =>
  cases aux with
  | false =>
   have flat:(R-T)%4=0:=step rfl
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain ⟨er,deep⟩:=pt
   have vb:vn≤v:=deep
   have can:Route.quotient.point (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=old.2.2 true .quotient vn J W je we can
   have br:=old.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0≤41*k-8*l-39*pole₀+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*v
   suffices cur:0≤41*k-8*l-39*pole₀+8*a+19*d-5*o+6*(a%2)+137*i-14*b+6*zd+3*vn by clear * - cur vb;omega
   apply companionFrame53_6 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (W:=W)
   ·clear * - hi; omega
   ·clear * - bs; omega
   ·clear * - bs; omega
   ·clear * - hi; omega
   ·clear * - hi; omega
   ·clear * - hn; omega
   ·clear * - hc; omega
   ·clear * - ho hj; omega
   ·clear * - ho hj; omega
   ·clear * - g0; omega
   ·clear * - ha; omega
   ·clear * - ho yy hf hh; omega
   ·clear * - hn; omega
   ·clear * - hm; omega
   ·clear * - hu hw; omega
   ·clear * - kd; omega
   ·clear * - hz; omega
   ·clear * - tp; omega
   ·clear * - ro; omega
   ·clear * - ft; omega
   ·clear * - rel; omega
   ·clear * - pl hu hm; omega
   ·clear * - kd hm; omega
   ·clear * - ho hj hf yy hh ha hi; omega
   ·clear * - first; omega
   ·clear * - we; omega
   ·clear * - we; omega
   ·clear * - u0; omega
   ·clear * - u2; omega
   ·clear * - de; omega
   ·clear * - pol; omega
   ·clear * - hp hf ho yy; omega
   ·clear * - hp hm hh; omega
   ·clear * - hl hw; omega
   ·clear * - pol0 hw; omega
   ·clear * - nd ho yy hi g0; omega
   ·clear * - bo0 bs hi ha; omega
   ·clear * - bo1 bs hi hm; omega
   ·clear * - oo bs hi ha ke kd hm; omega
   ·clear * - pe0; omega
   ·clear * - sc gg; omega
   ·clear * - sc ho; omega
   ·clear * - sharp hw hq gg ho yy; omega
   ·clear * - ph2;omega
   ·clear * - tri hw; omega
   ·clear * - reduced;omega
   ·clear * - flat de; omega
   ·clear * - flat; omega
   ·clear * - flat de; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - ke flat; omega
   ·clear * - flat; omega
   ·clear * - ke flat; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - pe0 flat; omega
   ·clear * - flat; omega
   ·clear * - ke flat; omega
   ·clear * - ke flat; omega
   ·clear * - ke flat; omega
   ·clear * - flat de; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - flat; omega
   ·clear * - ke flat; omega
   ·clear * - flat; omega
   ·clear * - pe0 flat; omega
   ·clear * - flat de; omega
   ·clear * - flat; omega
  | true =>
   have uu: ∃ u:ℤ,2*u=R-T∧T+u-u%2≤ww:=step rfl
   obtain ⟨U,eq,ub⟩:=uu
   let wn:=T+U-U%2
   have de2:wn=T+U-U%2:=rfl
   have wb:wn≤ww:=ub
   let vn:ℤ:=g-zd-(g-zd)%2
   have de:vn=g-zd-(g-zd)%2:=rfl
   obtain ⟨er,deep⟩:=pt
   have vb:vn≤v:=deep
   have can:Route.quotient.point (g-zd) J W R T vn:=⟨er,le_rfl⟩
   have ar:=old.2.2 true .quotient vn J W je we can
   have br:=old.2.2 false .quotient vn J W je we can
   have u0:=ar.1
   have u1:=ar.2
   have u2:=br.1
   have u3:=br.2
   simp only [score,bonus43,Bool.false_eq_true,ite_true,ite_false] at u0 u1 u2 u3
   change 0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+v+ww
   suffices cur:0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*zd+vn+wn by clear * - cur vb wb;omega
   apply companionFrame53_16 (k:=k) (l:=l) (s:=pole₀) (a:=a) (d:=d) (o:=o) («Z»:=(a%2)) (i:=i) (b:=b) (t:=zd) (R:=R) (H:=H) (T:=T) (v:=vn) (g:=g) (e:=e) (m:=m) (C:=π₀) (V:=wn)
   ·clear * - hi; omega
   ·clear * - bs; omega
   ·clear * - hi; omega
   ·clear * - hi; omega
   ·clear * - hn; omega
   ·clear * - hc; omega
   ·clear * - ho hj; omega
   ·clear * - ho hj; omega
   ·clear * - g0; omega
   ·clear * - ho yy hf hh; omega
   ·clear * - hn; omega
   ·clear * - hu hw; omega
   ·clear * - kd; omega
   ·clear * - hz; omega
   ·clear * - tp; omega
   ·clear * - ro; omega
   ·clear * - ft; omega
   ·clear * - rel; omega
   ·clear * - pl hu hm; omega
   ·clear * - kd hm; omega
   ·clear * - ho hj hf yy hh ha hi; omega
   ·clear * - pl hu hm; omega
   ·clear * - first; omega
   ·clear * - u0; omega
   ·clear * - u2; omega
   ·clear * - de; omega
   ·clear * - de2 eq; omega
   ·clear * - hp hf ho yy; omega
   ·clear * - hl hw; omega
   ·clear * - pol0 hw; omega
   ·clear * - nd ho yy hi g0; omega
   ·clear * - bo1 bs hi hm; omega
   ·clear * - sc gg; omega
   ·clear * - sharp hw hq gg ho yy; omega
   ·clear * - er eq de2; omega
   ·clear * - er eq; omega
   ·clear * - er eq; omega
   ·clear * - er eq; omega
   ·clear * - er eq de; omega
   ·clear * - er eq; omega
   ·clear * - er eq; omega
   ·clear * - er eq; omega
   ·clear * - er eq de; omega
   ·clear * - er eq de2; omega
   ·clear * - er eq; omega
end
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
noncomputable def exSites37 (D:KerD45Data):Finset L :=
 (nativeExceptionalTwoSites D).map
  ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def exCredit37 (D:KerD45Data) (x:L):ℤ :=
 if x∈exSites37 D then 1 else 0
theorem exSum37 (D:KerD45Data) (s:Finset L) :
  (∑ x∈s,exCredit37 D x)≤(B6407H16Total.nativeExceptional D:ℤ):=by
 unfold exCredit37
 rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:s.filter (·∈exSites37 D) ⊆ exSites37 D:=fun _ h => (Finset.mem_filter.mp h).2
 have n:=Finset.card_le_card sub
 have sz:(exSites37 D).card=B6407H16Total.nativeExceptional D:=by
  unfold exSites37 B6407H16Total.nativeExceptional
  rw [Finset.card_map,nativeExceptionalTwoSites_fibre]
 exact Int.ofNat_le.mpr (le_trans n (le_of_eq sz))
private theorem highRoot37 {D:KerD45Data} (cap:∀ i,D.k i≤3) (x:L)
  (me:ord x (ext (planeMap Ndom))=1) (ix:squarePolarAllowance D x=0)
  (lead:0<ord x (ext (planeMap (D.gj 2)))) :
  1≤exCredit37 D x+alphaThreeCredit D x:=by
 have node:∃ j:I,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  have m:=square_polar_order_locator_exterior x h
  exact one_ne_zero (me.symm.trans m)
 obtain ⟨j,hj⟩:=node
 have hi:2≤D.k j:=by
  by_contra! h
  have e:x∈squarePolarLowNodes D :=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hj.symm⟩
  rw [squarePolarAllowance,if_pos e] at ix
  exact one_ne_zero ix
 have nz:0≤exCredit37 D x:=by unfold exCredit37; split<;>decide
 rw [alphaThreeCredit_at D j x hj]
 by_cases three:D.k j=3
 ·rw [if_pos three]; omega
 have two:D.k j=2:=by have:=cap j; omega
 rw [hj,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at lead
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0 :=
  (rootMultiplicity_pos D.g2_ne_zero).mp (by exact_mod_cast lead)
 have ex:x∈exSites37 D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,hj.symm⟩
 rw [exCredit37,if_pos ex,if_neg three]
 decide
private theorem reduced54 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw [extended_polynomial_order,extended_polynomial_order]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem site {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<482481)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) :
  let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
  let l := -ord x (ext (nativeShiftedQuotient s q r))
  let pole₀:=max 0 (-ord x (ext (A.secondPhi B)))
  let i:=squarePolarAllowance D x
  let a:=ord x (ext (planeMap (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.layer.next)
  let b:=orderOneCredit D x
  let zd:=ord x (ext (planeMap B.den))
  let g:=ord x (ext (planeMap A.G))
  (A.P≠0 → 0≤6*k-4*l-2*pole₀+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) ∧
  (A.P=0 →
   0≤15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b∧a%2≤o-d+i ∧
   ∀ (flag:Bool) (t:Route) (v J W:ℤ),2*J=o-l+2*zd-2*a →
    2*W=ord x (ext (nativeDeterminantValue p q r))-2*a →
    t.point (g-zd) J W (ord x (ext R)) (ord x (ext T)) v →
    (0 ≤ score flag t k l pole₀ a d o (a%2) i b zd v (exCredit37 D x+alphaThreeCredit D x) (ord x (ext R)) (alphaThreeCredit D x) ∧
    0≤bonus43 flag t k l pole₀ a d (a%2) i b zd v (alphaThreeCredit D x) (ord x (ext R)) (ord x (ext T))) ∧
    ∀ (aux:Bool) (ww:ℤ),(t=.quotient→secondPoint53 aux (ord x (ext R)) (ord x (ext T)) ww) →
     0≤extra53 aux t k l pole₀ a d o (a%2) i b zd (ord x (ext R)) (alphaThreeCredit D x) v ww):=by
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,boost⟩:=native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw [map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=one_allowance6430 D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0≤ord x (ext (planeMap A.G)):=by rw [extended_polynomial_order]; positivity
 have par:(-ord x (ext (nativeShiftedQuotient s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 refine ⟨?_,?_⟩
 ·intro Pn
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
   intro z
   have aux:=congrArg ext cross
   simp only [map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
   have h:=congrArg ext cross
   simp only [map_mul,map_pow] at h
   rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
   rfl
  have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw [extended_polynomial_order]; positivity
  have g1:0≤ord x (ext (planeMap (A.secondG B))):=by
   rw [extended_polynomial_order]; positivity
  exact rowNonzero data bs g0 g1 node par (le_max_left _ _) (fun b z=>boost b (.inl z)) _ _ pos order (pay Pn)
 ·intro Pzero
  obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.cross_zero_proportional B Pzero
  have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (planeMap (C u)))=0:=extended_constant_order x u
  have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z => qn ((IsFractionRing.injective K[X] E) (by
    have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
    rw [h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
  have gEq:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw [Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have yEq:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw [Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have phiEq:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw [phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
  have rel : -ord x (ext (nativeShiftedQuotient s q r)) ≤
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear * - uord phiEq; omega
  have h0:0≤alphaThreeCredit D x:=by unfold alphaThreeCredit; split<;>decide
  have te:ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
    3*squarePolarAllowance D x≥0:=by
   have low:=native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
   change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
    ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
   clear * - low
   omega
  have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have un:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have zn:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr B6407ExteriorNative.locator_structure.2.1))
  have an:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have rn:=(_root_.map_ne_zero ext).mpr Rn
  have qn':=(_root_.map_ne_zero ext).mpr (nz _ qn)
  have eq:=congrArg ext (native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm)
  simp only [map_add,map_mul,map_pow] at eq
  have h:=(ord_triangle_of_add x kn
   (mul_ne_zero (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
   (mul_ne_zero qn' un) eq.symm).2.2
  rw [ord_mul x qn' un,ord_mul x (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
   ord_mul x zn (pow_ne_zero 2 an),ord_pow x an,ord_pow x rn,extended_constant_order] at h
  have gn:ext (planeMap (A.secondG B))≠0:=by
   rw [Gprop,map_mul,map_mul]
   exact mul_ne_zero uN Gn
  have denN:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne)
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have combN:=(_root_.map_ne_zero ext).mpr Φn
  have red:=reduced54 x (A.secondG B) B.den (fun hz=>gn (by rw [hz,map_zero,map_zero])) B.den_ne (A.second_G_reduced B)
  have mix:=ord_triangle_of_add x (mul_ne_zero denN rn) (mul_ne_zero gn tn) combN
   (show ext (planeMap B.den)*ext R+ext (planeMap (A.secondG B))*ext T=ext (A.secondPhi B) by
     unfold NativeAlphaData.secondPhi
     rw [map_add,map_mul,map_mul])
  rw [ord_mul x denN rn,ord_mul x gn tn,←gEq,phiEq] at mix
  rw [←gEq] at red
  have comb:=combine53 data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) boost
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.wronskian
    have pol:=data.polar_lower
    apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;>
     clear * - g0 i0 m0 a3 h1 z1 rel f so wr pol<;>omega)
   _ h0 (exCredit37 D x+alphaThreeCredit D x)
   (add_nonneg (by unfold exCredit37; split<;>decide) h0)
   (fun he hi ha => highRoot37 cap x (me.trans he) hi ha)
   (by clear * - te; omega) right41
   (by
    unfold squarePolarAllowance
    split
    ·rename_i low
     obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
     have l:=(Finset.mem_filter.mp hj).2
     rw [alphaThreeCredit_at D j x hx.symm,if_neg (by omega)]
     decide
    ·unfold alphaThreeCredit; split<;>decide)
   (by
     have z:0≤exCredit37 D x:=by unfold exCredit37; split<;>decide
     exact le_add_of_nonneg_left z)
   (one_regular39 A qn r p2 q2 r2 Rn x) sharp (by intro hp; clear * - phiEq uord hp; omega)
   (by clear * - h;omega) sharper red
   (by clear * - mix uord; omega)
   (by clear * - mix uord; omega)
   (by clear * - mix uord; omega)
  refine ⟨comb.1,comb.2.1, ?_⟩
  intro flag t v J W je we pt
  exact comb.2.2 flag t v J W je (by rw [sub_add_cancel]; exact we) pt
