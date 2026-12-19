import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 16507500 in
theorem companionFrame53_2 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (s0:0 ≤ i)
  (s1:0≤b)
  (s2:0 ≤ i-b)
  (s3:0 ≤ -i+e)
  (s4:0≤1-e)
  (s5:0≤H)
  (s6:0≤1-i-H)
  (s8:0 ≤ -2*d+o)
  (s9:0≤1+2*d-o)
  (s10:0≤g)
  (s11:0≤a)
  (s12:0 ≤ -a-2*d+3*o+i)
  (s13:0≤Z)
  (s14:0≤1-Z)
  (s15:0≤a-Z)
  (s16:0 ≤ m)
  (s17:0≤2*o+4*g-m)
  (s18:0≤k+2*i-m)
  (s19:0 ≤ s)
  (s20:0≤t)
  (s21:0≤k+3*i+T)
  (s23:0≤1+4*T+C)
  (s24:0 ≤ -l+2*s-o)
  (s25:0≤2*a+2*i+4*R+m)
  (s26:0≤k+2*i)
  (s27:0≤1+2*d+i)
  (s28:0≤1+2*o+i)
  (s29:0≤a+i+2*R+m)
  (s30:0 ≤ -d+o-Z+i)
  (s31:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32:0≤l+2*a-o-2*t+2*J)
  (s33:0 ≤ -l-2*a+o+2*t-2*J)
  (s34:0 ≤ -k+2*a-4*H+2*W)
  (s35:0≤k-2*a+4*H-2*W)
  (s40:0≤10*k-2*l-10*s+3*a+6*d-2*o-Z+34*i-2*b+4*t+H+2*v)
  (s41:0≤10*k-7*l-s+4*a+9*d-7*o-2*Z+39*i-6*b+10*t+5*v)
  (s42:0≤3*k-l-3*s+2*a+2*d-3*Z+13*i-b+6*t+3*v)
  (s43:0≤11*k-16*s+4*a+8*d-2*Z+40*i-4*b+8*t+4*v)
  (s44:0≤2+t+v-g)
  (s50:0 ≤ -s∨0≤l-2*s+o)
  (s51:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (s53:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (s55:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (s56:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (s58:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (s60:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (s61:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (s62:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (s63:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s65:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (s67:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (s68:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (s81:0≤t-g∨0 ≤ -2-t+g)
  (s82:0 ≤ -R+T∨0 ≤ -4+R-T)
  (s83:0 ≤ -4-v∨0≤v)
  (s93:0 ≤ -W∨0 ≤ -2+W)
  (s94:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (s95:0 ≤ -k∨0 ≤ -2+k)
  (s97:0 ≤ -1-d∨0≤d)
  (s115:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (s120:0 ≤ -4+R-T-2*W∨0 ≤ -R+T+2*W)
  (s126:0 ≤ -H∨0 ≤ -1+H)
  (s130:0 ≤ -1-R∨0≤R)
  (s146:0 ≤ -Z∨0 ≤ -1+Z)
  (s147:0 ≤ -a∨0 ≤ -1+a)
  (s153:0 ≤ -4-4*d+R-T∨0≤4*d-R+T)
  (s158:0≤2*d-o∨0 ≤ -1-2*d+o)
  (s162:0 ≤ -i∨0 ≤ -1+i)
  (s164:0 ≤ -e∨0 ≤ -1+e)
  (s166:0 ≤ -d∨0 ≤ -1+d)
  (s176:0 ≤ -2-R∨0≤1+R)
  (s215:0≤2-a+Z∨0 ≤ -4+a-Z)
  (s231:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (s241:0≤2*g-W∨0 ≤ -2-2*g+W)
  (s254:0 ≤ -2*d-W∨0 ≤ -2+2*d+W)
  (s275:0 ≤ -4*d+R-T∨0 ≤ -4+4*d-R+T)
  (s283:0 ≤ -4-2*t-v+2*g∨0≤2*t+v-2*g)
  (s307:0 ≤ -2-k-2*J∨0≤k+2*J)
  (s310:0 ≤ -k+l-o∨0 ≤ -2+k-l+o)
  (s321:0 ≤ -v∨0 ≤ -4+v)
  (s326:0 ≤ -t∨0 ≤ -1+t)
  (s327:0 ≤ -k-2*Z+R-T∨0 ≤ -4+k+2*Z-R+T)
  (s345:0 ≤ -k-2*Z+2*W∨0 ≤ -4+k+2*Z-2*W)
  (s352:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (s354:0 ≤ -k-2*Z+4*g∨0 ≤ -4+k+2*Z-4*g)
  (s357:0 ≤ -R+T+4*g∨0 ≤ -4+R-T-4*g)
  (s388:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (s425:0 ≤ -4-4*d+2*W∨0≤4*d-2*W)
  (s474:0 ≤ -4*d-v∨0 ≤ -4+4*d+v)
  (s485:0 ≤ -R+T-v+2*W∨0 ≤ -4+R-T+v-2*W)
  (s511:0 ≤ -d-H∨0 ≤ -1+d+H)
  (s534:0 ≤ -a+Z+2*H∨0 ≤ -2+a-Z-2*H)
  (s560:0≤k-2*d+2*J∨0 ≤ -2-k+2*d-2*J)
  (s577:0≤10+a-i+e-m∨0 ≤ -12-a+i-e+m)
  (s588:0 ≤ -2+a+Z∨0 ≤ -a-Z)
  (s621:0≤R-T-4*g∨0 ≤ -4-R+T+4*g)
  (s636:0 ≤ -4-k-2*Z+4*g∨0≤k+2*Z-4*g)
  (s639:0 ≤ i-t∨0 ≤ -1-i+t)
  (s641:0 ≤ -t+e∨0 ≤ -1+t-e)
  (s678:0≤14+a-i+e-m∨0 ≤ -16-a+i-e+m)
  (s691:0 ≤ -d-R∨0 ≤ -1+d+R)
  (s696:0≤8+a-i+e-m∨0 ≤ -10-a+i-e+m)
  (s706:0≤a-d∨0 ≤ -1-a+d)
  (s711:0 ≤ -1-a-R∨0≤a+R)
  (s731:0 ≤ -d+Z∨0 ≤ -1+d-Z)
  (s754:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (s865:0≤12+a-i+e-m∨0 ≤ -14-a+i-e+m)
  (s919:0 ≤ -4*i-v∨0 ≤ -4+4*i+v)
  (s922:0 ≤ -2*d+W∨0 ≤ -2+2*d-W)
  (s964:0≤2-d∨0 ≤ -3+d)
  (s999:0 ≤ -k-2*Z-4*R∨0 ≤ -4+k+2*Z+4*R)
  (s1002:0 ≤ -1-i-R∨0 ≤ i+R)
  (s1032:0 ≤ -2+k-2*d-2*R+2*J∨0 ≤ -k+2*d+2*R-2*J)
  (s1042:0 ≤ -2+k+2*J∨0 ≤ -k-2*J)
  (s1070:0 ≤ -1+d-t∨0 ≤ -d+t)
  (s1097:0 ≤ -4-4*d+4*g∨0≤4*d-4*g)
  (s1156:0≤16+a-i+e-m∨0 ≤ -18-a+i-e+m)
  (s1177:0 ≤ -4+k-2*Z-4*g∨0 ≤ -k+2*Z+4*g)
  (s1222:0 ≤ -4+4*g-2*W∨0 ≤ -4*g+2*W)
  (s1223:0 ≤ -2*k-4*Z+4*g+2*W∨0 ≤ -4+2*k+4*Z-4*g-2*W)
  (s1254:0 ≤ -1+a-i∨0 ≤ -a+i)
  (s1298:0 ≤ -4*d+4*R+2*W∨0 ≤ -4+4*d-4*R-2*W)
  (s1394:0 ≤ -3*d+o∨0 ≤ -1+3*d-o)
  (s1487:0 ≤ -4-4*d+4*R-4*g+4*W∨0≤4*d-4*R+4*g-4*W)
  (s1493:0≤4*d-5*R+T-v∨0 ≤ -4-4*d+5*R-T+v)
  (s1542:0 ≤ -4-4*R-2*W∨0≤4*R+2*W)
  (s1625:0 ≤ -4+a-3*Z∨0≤2-a+3*Z)
  (s1736:0 ≤ -4*d-2*t-2*v+2*g∨0 ≤ -4+4*d+2*t+2*v-2*g)
  (s1737:0≤4-4*d∨0 ≤ -8+4*d)
  (s1763:0 ≤ -4*d+4*H∨0 ≤ -4+4*d-4*H)
  (s1770:0≤2*a-8*d-2*Z∨0 ≤ -4-2*a+8*d+2*Z)
  (s1870:0≤4*v-2*W∨0 ≤ -4-4*v+2*W)
  (s1921:0≤4*a+4*R+4*v∨0 ≤ -4-4*a-4*R-4*v)
  (s1965:0 ≤ -4-2*t-2*v+2*g∨0≤2*t+2*v-2*g)
  (s1985:0 ≤ -5*R+T∨0 ≤ -4+5*R-T)
  (s2063:0 ≤ -4+4*d+4*v-2*W∨0 ≤ -4*d-4*v+2*W)
  (s2134:0 ≤ i-2*t∨0 ≤ -1-i+2*t)
  (s2162:0 ≤ -4*d-v+4*g∨0 ≤ -4+4*d+v-4*g)
  (s2290:0 ≤ -4-6*t-2*v+2*g∨0≤6*t+2*v-2*g)
  (s2464:0≤4*t+4*R+4*v∨0 ≤ -4-4*t-4*R-4*v)
  (s2653:0 ≤ -4*R-4*g∨0 ≤ -4+4*R+4*g)
  (s2676:0 ≤ -1+d+i-2*t∨0 ≤ -d-i+2*t)
  (s2942:0 ≤ -4-4*d-3*R-T∨0≤4*d+3*R+T)
  (s3063:0 ≤ -2*a-R∨0 ≤ -1+2*a+R)
  (s3211:0 ≤ -4-4*d-4*J+2*W∨0≤4*d+4*J-2*W)
  (s3317:0 ≤ -a-R∨0 ≤ -1+a+R)
  (s3893:0 ≤ -4+4*o+4*v-2*W∨0 ≤ -4*o-4*v+2*W)
  (s3928:0 ≤ -2+3*d-o∨0≤1-3*d+o)
  (s5023:0 ≤ -4*R-8*g+2*W∨0 ≤ -4+4*R+8*g-2*W)
  (s5223:0≤4*R+4*v∨0 ≤ -4-4*R-4*v)
  (s5433:0 ≤ -3*R-T-8*g∨0 ≤ -4+3*R+T+8*g) :
    0≤13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v:=by
 by_contra! hneg
 have hc:13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v ≤ -1:=by clear * - hneg; omega
 rcases s83 with s83 | s83
 ·rcases s93 with s93 | s93
  ·rcases s97 with s97 | s97
   ·linarith only [hc,s2,s3,s4,s5,s9,s12,s15,s16,s17,s34,s43,s44,s83,s93,s97]
   ·rcases s61 with s61 | s61 | s61
    ·linarith only [hc,s0,s2,s10,s15,s16,s18,s43,s44,s61,s83,s97]
    ·linarith only [hc,s2,s9,s10,s18,s25,s26,s30,s43,s44,s61,s83,s97]
    ·rcases s51 with s51 | s51 | s51
     ·linarith only [hc,s2,s9,s10,s15,s23,s30,s43,s44,s51,s61,s83,s97]
     ·rcases s62 with s62 | s62 | s62
      ·linarith only [hc,s0,s2,s10,s15,s21,s43,s44,s61,s62,s83,s97]
      ·linarith only [hc,s2,s3,s4,s5,s9,s10,s14,s17,s18,s34,s43,s44,s51,s62,s83,s93]
      ·rcases s50 with s50 | s50
       ·linarith only [hc,s0,s2,s10,s15,s21,s30,s43,s44,s50,s62,s83,s97]
       ·rcases s60 with s60 | s60
        ·linarith only [hc,s2,s4,s9,s10,s15,s21,s23,s41,s42,s44,s50,s51,s60,s62,s83]
        ·rcases s68 with s68 | s68
         ·linarith only [s60,s68]
         ·rcases s146 with s146 | s146
          ·linarith only [hc,s5,s10,s34,s41,s44,s50,s83,s93,s146]
          ·rcases s115 with s115 | s115
           ·linarith only [hc,s2,s4,s5,s9,s17,s23,s34,s42,s44,s50,s51,s60,s62,s68,s83,s93,s115,s146]
           ·rcases s56 with s56 | s56 | s56
            ·rcases s231 with s231 | s231
             ·linarith only [hc,s0,s2,s9,s17,s23,s42,s44,s50,s51,s56,s62,s68,s83,s146,s231]
             ·linarith only [hc,s2,s3,s5,s9,s10,s14,s17,s34,s43,s44,s56,s83,s93,s231]
            ·linarith only [hc,s2,s3,s5,s6,s10,s14,s17,s23,s34,s43,s44,s51,s56,s61,s83,s93,s115]
            ·linarith only [hc,s5,s14,s34,s41,s44,s50,s56,s83,s93]
     ·linarith only [hc,s2,s10,s15,s17,s18,s23,s30,s43,s44,s51,s61,s83,s97]
  ·rcases s61 with s61 | s61 | s61
   ·rcases s56 with s56 | s56 | s56
    ·rcases s95 with s95 | s95
     ·linarith only [hc,s2,s3,s6,s10,s15,s19,s35,s43,s44,s56,s83,s93,s95]
     ·linarith only [hc,s0,s2,s9,s10,s11,s12,s15,s44,s61,s83,s95]
    ·linarith only [hc,s2,s6,s10,s11,s16,s17,s30,s35,s43,s44,s56,s61,s83,s93]
    ·linarith only [hc,s1,s2,s9,s11,s15,s27,s31,s44,s56,s61,s83]
   ·linarith only [hc,s1,s2,s6,s9,s10,s12,s18,s19,s29,s30,s35,s44,s61,s83,s93]
   ·rcases s50 with s50 | s50
    ·rcases s95 with s95 | s95
     ·linarith only [hc,s2,s6,s10,s11,s15,s19,s35,s43,s44,s83,s93,s95]
     ·linarith only [hc,s1,s2,s9,s10,s11,s15,s28,s44,s50,s83,s95]
    ·rcases s51 with s51 | s51 | s51
     ·linarith only [hc,s1,s2,s6,s9,s10,s15,s23,s35,s41,s42,s44,s50,s51,s61,s83,s93]
     ·rcases s60 with s60 | s60
      ·linarith only [hc,s2,s4,s9,s10,s15,s23,s41,s42,s43,s44,s50,s51,s60,s61,s83]
      ·rcases s55 with s55 | s55
       ·linarith only [hc,s1,s2,s3,s9,s10,s11,s15,s23,s43,s44,s51,s55,s60,s61,s83]
       ·rcases s63 with s63 | s63
        ·linarith only [hc,s1,s2,s3,s11,s21,s23,s41,s42,s43,s44,s50,s51,s55,s60,s61,s63,s83]
        ·linarith only [hc,s1,s2,s3,s11,s15,s23,s43,s44,s51,s55,s60,s61,s63,s83]
     ·linarith only [hc,s2,s6,s9,s10,s11,s17,s18,s23,s35,s41,s42,s44,s50,s51,s61,s83,s93]
 ·rcases s50 with s50 | s50
  ·rcases s162 with s162 | s162
   ·rcases s95 with s95 | s95
    ·linarith only [hc,s2,s9,s15,s19,s20,s30,s43,s83,s95,s162]
    ·linarith only [hc,s1,s2,s9,s11,s12,s15,s20,s50,s83,s95]
   ·linarith only [hc,s2,s9,s11,s12,s15,s16,s18,s20,s50,s83,s162]
  ·rcases s61 with s61 | s61 | s61
   ·linarith only [hc,s1,s2,s9,s15,s20,s41,s42,s43,s50,s61,s83]
   ·linarith only [hc,s2,s9,s15,s18,s20,s25,s41,s42,s43,s50,s61,s83]
   ·rcases s51 with s51 | s51 | s51
    ·linarith only [hc,s2,s9,s10,s15,s20,s23,s41,s42,s43,s50,s51,s61,s83]
    ·rcases s60 with s60 | s60
     ·linarith only [hc,s2,s4,s9,s10,s15,s20,s23,s41,s42,s43,s50,s51,s60,s61,s83]
     ·rcases s94 with s94 | s94
      ·linarith only [hc,s15,s20,s41,s50,s83,s94]
      ·rcases s55 with s55 | s55
       ·linarith only [hc,s1,s2,s3,s9,s15,s20,s21,s23,s43,s51,s55,s60,s61,s83,s94]
       ·rcases s53 with s53 | s53
        ·linarith only [hc,s1,s2,s3,s9,s15,s18,s20,s43,s50,s53,s60,s83,s94]
        ·rcases s82 with s82 | s82
         ·linarith only [hc,s0,s2,s3,s9,s10,s11,s15,s17,s18,s20,s25,s60,s61,s82,s83]
         ·rcases s67 with s67 | s67 | s67
          ·rcases s231 with s231 | s231
           ·linarith only [hc,s0,s4,s9,s14,s18,s20,s23,s43,s50,s51,s53,s55,s67,s82,s83,s231]
           ·rcases s81 with s81 | s81
            ·rcases s63 with s63 | s63
             ·linarith only [hc,s0,s3,s11,s15,s41,s42,s43,s50,s53,s55,s63,s67,s81,s83,s231]
             ·linarith only [hc,s0,s3,s11,s15,s43,s50,s53,s55,s63,s67,s81,s83,s231]
            ·rcases s283 with s283 | s283
             ·rcases s352 with s352 | s352
              ·linarith only [hc,s0,s4,s9,s12,s13,s18,s20,s42,s50,s53,s67,s81,s83,s352]
              ·rcases s153 with s153 | s153
               ·rcases s254 with s254 | s254
                ·linarith only [hc,s5,s9,s20,s34,s41,s42,s50,s67,s83,s254]
                ·rcases s321 with s321 | s321
                 ·rcases s166 with s166 | s166
                  ·rcases s215 with s215 | s215
                   ·rcases s120 with s120 | s120
                    ·linarith only [hc,s3,s4,s5,s9,s21,s23,s34,s40,s42,s44,s50,s51,s55,s67,s120,s166,s215,s254,s321]
                    ·rcases s326 with s326 | s326
                     ·linarith only [hc,s3,s6,s9,s13,s18,s35,s42,s50,s55,s61,s67,s81,s120,s166,s215,s321,s326,s352]
                     ·rcases s307 with s307 | s307
                      ·rcases s588 with s588 | s588
                       ·linarith only [hc,s0,s9,s17,s41,s42,s44,s50,s53,s67,s166,s326,s588]
                       ·rcases s162 with s162 | s162
                        ·rcases s354 with s354 | s354
                         ·linarith only [hc,s9,s13,s32,s41,s42,s44,s50,s67,s162,s307,s321,s354,s588]
                         ·linarith only [hc,s0,s9,s11,s17,s42,s50,s53,s67,s166,s354,s588]
                        ·linarith only [hc,s9,s13,s42,s43,s50,s67,s162,s166,s588]
                      ·linarith only [hc,s0,s9,s11,s15,s18,s33,s50,s53,s67,s81,s83,s166,s307,s326]
                   ·linarith only [hc,s6,s9,s12,s13,s17,s35,s41,s44,s50,s53,s67,s166,s215,s254,s321]
                  ·rcases s130 with s130 | s130
                   ·rcases s588 with s588 | s588
                    ·rcases s146 with s146 | s146
                     ·rcases s711 with s711 | s711
                      ·rcases s310 with s310 | s310
                       ·rcases s56 with s56 | s56 | s56
                        ·rcases s696 with s696 | s696
                         ·linarith only [s23,s51,s56,s153,s166,s696,s711]
                         ·rcases s326 with s326 | s326
                          ·rcases s63 with s63 | s63
                           ·linarith only [s0,s3,s17,s23,s44,s51,s55,s63,s146,s153,s321,s326,s588,s696]
                           ·linarith only [hc,s3,s13,s17,s23,s42,s44,s50,s51,s55,s56,s63,s67,s153,s310,s321,s326,s696]
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s8,s21,s41,s44,s50,s53,s55,s61,s63,s67,s146,s166,s326]
                           ·linarith only [hc,s0,s3,s21,s41,s44,s50,s53,s55,s61,s63,s67,s146,s326,s588]
                        ·linarith only [s20,s56,s81]
                        ·rcases s326 with s326 | s326
                         ·rcases s63 with s63 | s63
                          ·linarith only [s44,s56,s63,s166,s321,s326,s711]
                          ·linarith only [hc,s3,s21,s44,s50,s53,s55,s56,s63,s67,s146,s153,s166,s321,s326,s588,s711]
                         ·rcases s63 with s63 | s63
                          ·linarith only [hc,s0,s21,s41,s44,s50,s53,s55,s56,s61,s63,s67,s146,s166,s321,s711]
                          ·linarith only [hc,s0,s3,s21,s41,s44,s50,s53,s55,s61,s63,s67,s146,s326,s588]
                       ·rcases s63 with s63 | s63
                        ·linarith only [hc,s0,s9,s21,s44,s50,s63,s67,s146,s153,s310,s321,s588,s711]
                        ·linarith only [hc,s0,s3,s9,s21,s44,s50,s53,s55,s63,s67,s146,s153,s310,s321,s588,s711]
                      ·linarith only [hc,s0,s9,s20,s21,s41,s44,s50,s53,s55,s67,s146,s153,s166,s321,s711]
                     ·rcases s68 with s68 | s68
                      ·linarith only [s68,s231]
                      ·rcases s388 with s388 | s388
                       ·linarith only [hc,s0,s4,s9,s14,s21,s23,s41,s44,s50,s51,s53,s55,s67,s153,s166,s321,s388]
                       ·rcases s63 with s63 | s63
                        ·rcases s326 with s326 | s326
                         ·linarith only [hc,s3,s9,s17,s21,s23,s42,s44,s50,s51,s55,s63,s67,s146,s153,s321,s326,s388]
                         ·linarith only [hc,s0,s18,s41,s42,s44,s50,s53,s55,s63,s67,s166,s326]
                        ·linarith only [hc,s0,s9,s15,s21,s42,s44,s50,s53,s55,s61,s63,s67,s68,s146,s153,s321]
                    ·rcases s696 with s696 | s696
                     ·rcases s162 with s162 | s162
                      ·linarith only [hc,s4,s13,s18,s42,s50,s55,s67,s81,s130,s162,s166,s321,s588,s696]
                      ·linarith only [hc,s4,s11,s20,s43,s50,s53,s67,s81,s83,s162,s166,s588,s696]
                     ·rcases s691 with s691 | s691
                      ·rcases s560 with s560 | s560
                       ·linarith only [hc,s0,s3,s9,s11,s18,s33,s50,s55,s67,s81,s83,s560,s588,s691,s696]
                       ·rcases s162 with s162 | s162
                        ·rcases s326 with s326 | s326
                         ·linarith only [hc,s3,s9,s13,s21,s23,s32,s42,s44,s50,s51,s55,s67,s153,s162,s321,s326,s560,s588]
                         ·rcases s354 with s354 | s354
                          ·linarith only [hc,s11,s13,s21,s44,s61,s67,s162,s166,s326,s354]
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s8,s42,s50,s53,s55,s63,s67,s166,s354,s588]
                           ·rcases s1097 with s1097 | s1097
                            ·linarith only [hc,s0,s3,s11,s43,s44,s50,s53,s55,s63,s67,s321,s354,s588,s1097]
                            ·linarith only [s3,s8,s13,s23,s51,s63,s81,s153,s162,s326,s588,s691,s1097]
                        ·rcases s56 with s56 | s56 | s56
                         ·linarith only [s3,s56,s162]
                         ·linarith only [s20,s56,s81]
                         ·rcases s636 with s636 | s636
                          ·linarith only [hc,s3,s5,s6,s11,s13,s18,s23,s44,s51,s61,s67,s166,s321,s636,s696]
                          ·rcases s1002 with s1002 | s1002
                           ·rcases s63 with s63 | s63
                            ·linarith only [hc,s11,s44,s50,s53,s55,s56,s63,s67,s162,s166,s321,s588,s636]
                            ·linarith only [hc,s3,s6,s11,s40,s44,s50,s53,s55,s56,s63,s67,s162,s321,s588,s636,s1002]
                           ·linarith only [hc,s3,s4,s9,s11,s44,s50,s53,s55,s67,s321,s588,s636,s691,s696,s1002]
                      ·linarith only [hc,s0,s3,s9,s11,s21,s23,s43,s44,s50,s51,s53,s55,s67,s153,s321,s588,s691]
                   ·linarith only [hc,s0,s9,s11,s15,s18,s21,s44,s50,s53,s55,s67,s130,s153,s166,s321]
                 ·rcases s1156 with s1156 | s1156
                  ·linarith only [hc,s0,s4,s9,s15,s20,s41,s42,s43,s50,s53,s67,s283,s321,s1156]
                  ·rcases s65 with s65 | s65
                   ·linarith only [s20,s65,s81]
                   ·rcases s68 with s68 | s68
                    ·linarith only [s68,s1156]
                    ·rcases s146 with s146 | s146
                     ·rcases s354 with s354 | s354
                      ·rcases s166 with s166 | s166
                       ·rcases s162 with s162 | s162
                        ·rcases s147 with s147 | s147
                         ·rcases s999 with s999 | s999
                          ·linarith only [hc,s9,s13,s18,s41,s42,s50,s55,s67,s147,s162,s354,s999]
                          ·linarith only [hc,s0,s9,s11,s13,s18,s42,s50,s53,s55,s67,s166,s999]
                         ·rcases s115 with s115 | s115
                          ·linarith only [s115,s146,s147]
                          ·rcases s754 with s754 | s754
                           ·linarith only [hc,s9,s12,s13,s18,s20,s44,s50,s53,s55,s67,s162,s354,s754]
                           ·linarith only [hc,s0,s9,s13,s18,s20,s44,s50,s53,s55,s67,s115,s166,s754]
                        ·rcases s1254 with s1254 | s1254
                         ·rcases s63 with s63 | s63
                          ·linarith only [hc,s18,s20,s41,s42,s44,s50,s53,s55,s63,s67,s146,s162,s1254]
                          ·linarith only [hc,s3,s20,s41,s43,s44,s50,s53,s55,s63,s67,s146,s162,s1254]
                         ·linarith only [hc,s9,s13,s42,s43,s50,s67,s162,s166,s1254]
                       ·rcases s162 with s162 | s162
                        ·rcases s147 with s147 | s147
                         ·rcases s1493 with s1493 | s1493
                          ·linarith only [hc,s13,s18,s21,s42,s44,s50,s55,s61,s67,s147,s162,s166,s354,s1493]
                          ·linarith only [hc,s0,s9,s11,s13,s18,s20,s21,s42,s50,s53,s55,s67,s166,s1493]
                         ·linarith only [hc,s13,s18,s20,s44,s50,s53,s67,s147,s162,s166,s354]
                        ·rcases s56 with s56 | s56 | s56
                         ·linarith only [s3,s56,s162]
                         ·linarith only [s20,s56,s81]
                         ·rcases s115 with s115 | s115
                          ·rcases s485 with s485 | s485
                           ·linarith only [hc,s4,s6,s11,s13,s35,s43,s44,s55,s56,s61,s65,s67,s162,s166,s354,s485]
                           ·linarith only [hc,s4,s5,s9,s20,s23,s34,s40,s50,s51,s55,s61,s67,s68,s115,s485]
                          ·linarith only [hc,s13,s20,s43,s44,s67,s115,s162,s166,s354]
                      ·rcases s166 with s166 | s166
                       ·linarith only [hc,s0,s4,s9,s17,s42,s50,s53,s65,s67,s146,s166,s354]
                       ·rcases s63 with s63 | s63
                        ·rcases s1737 with s1737 | s1737
                         ·rcases s1770 with s1770 | s1770
                          ·rcases s326 with s326 | s326
                           ·rcases s56 with s56 | s56 | s56
                            ·rcases s1921 with s1921 | s1921
                             ·linarith only [hc,s0,s18,s20,s41,s44,s50,s53,s55,s63,s67,s146,s354,s1921]
                             ·linarith only [hc,s3,s13,s18,s25,s42,s44,s50,s56,s63,s67,s326,s1921]
                            ·linarith only [s20,s56,s81]
                            ·linarith only [hc,s0,s20,s41,s44,s50,s53,s55,s56,s63,s67,s146,s166,s354]
                           ·linarith only [hc,s0,s17,s41,s44,s50,s53,s55,s63,s67,s146,s166,s326,s1770]
                          ·linarith only [hc,s0,s8,s42,s50,s53,s55,s63,s67,s146,s354,s1737,s1770]
                         ·linarith only [hc,s0,s8,s20,s21,s41,s44,s50,s53,s55,s61,s63,s67,s146,s1737]
                        ·rcases s1965 with s1965 | s1965
                         ·rcases s639 with s639 | s639
                          ·rcases s115 with s115 | s115
                           ·rcases s162 with s162 | s162
                            ·rcases s964 with s964 | s964
                             ·linarith only [hc,s9,s13,s42,s50,s67,s115,s162,s354,s639,s964,s1965]
                             ·rcases s158 with s158 | s158
                              ·rcases s1921 with s1921 | s1921
                               ·linarith only [hc,s0,s20,s21,s43,s50,s53,s55,s61,s67,s146,s158,s1921]
                               ·rcases s1032 with s1032 | s1032
                                ·linarith only [hc,s0,s3,s11,s18,s33,s44,s50,s55,s63,s67,s146,s158,s354,s639,s1032]
                                ·linarith only [s1,s8,s24,s32,s42,s44,s53,s55,s115,s162,s639,s1032,s1921]
                              ·rcases s1921 with s1921 | s1921
                               ·rcases s1032 with s1032 | s1032
                                ·linarith only [hc,s0,s9,s11,s18,s33,s50,s55,s63,s67,s68,s146,s639,s1032,s1921]
                                ·linarith only [s20,s21,s24,s32,s53,s55,s61,s115,s146,s158,s162,s1032]
                               ·linarith only [s3,s11,s44,s55,s63,s158,s162,s639,s964,s1921]
                            ·linarith only [hc,s3,s6,s11,s20,s40,s44,s50,s53,s55,s63,s67,s146,s162,s354]
                           ·rcases s706 with s706 | s706
                            ·linarith only [hc,s0,s3,s20,s44,s50,s53,s55,s63,s67,s68,s146,s354,s706]
                            ·linarith only [hc,s0,s13,s18,s20,s44,s50,s53,s55,s63,s67,s68,s115,s706]
                          ·rcases s2653 with s2653 | s2653
                           ·linarith only [hc,s0,s3,s8,s43,s44,s50,s53,s55,s63,s67,s146,s354,s639,s2653]
                           ·rcases s2676 with s2676 | s2676
                            ·linarith only [hc,s0,s3,s11,s43,s44,s50,s53,s55,s63,s67,s146,s639,s2676]
                            ·linarith only [hc,s0,s9,s11,s43,s44,s50,s53,s55,s67,s146,s354,s2653,s2676]
                         ·linarith only [hc,s0,s11,s20,s43,s50,s53,s55,s63,s65,s67,s146,s354,s1965]
                     ·rcases s63 with s63 | s63
                      ·rcases s1625 with s1625 | s1625
                       ·rcases s164 with s164 | s164
                        ·linarith only [hc,s0,s9,s17,s20,s42,s44,s50,s53,s55,s63,s67,s68,s146,s164]
                        ·rcases s56 with s56 | s56 | s56
                         ·linarith only [s56,s164]
                         ·linarith only [s20,s56,s81]
                         ·rcases s1736 with s1736 | s1736
                          ·rcases s2134 with s2134 | s2134
                           ·rcases s1177 with s1177 | s1177
                            ·linarith only [hc,s9,s12,s17,s42,s44,s50,s53,s67,s146,s1177,s1736,s2134]
                            ·linarith only [hc,s4,s9,s12,s20,s21,s44,s50,s53,s61,s67,s68,s146,s1177,s1625]
                           ·linarith only [hc,s0,s12,s14,s41,s44,s50,s53,s55,s56,s63,s67,s1625,s2134]
                          ·linarith only [hc,s0,s14,s18,s20,s43,s44,s50,s53,s55,s56,s63,s67,s1736]
                       ·linarith only [hc,s0,s9,s18,s41,s42,s50,s53,s55,s63,s67,s146,s1625]
                      ·rcases s241 with s241 | s241
                       ·linarith only [hc,s0,s5,s9,s18,s20,s34,s42,s44,s50,s53,s55,s63,s67,s68,s146,s241]
                       ·rcases s2464 with s2464 | s2464
                        ·linarith only [hc,s0,s9,s15,s18,s20,s43,s50,s53,s55,s67,s146,s2464]
                        ·rcases s115 with s115 | s115
                         ·linarith only [hc,s0,s9,s18,s42,s44,s50,s53,s55,s63,s67,s68,s115,s146,s2464]
                         ·linarith only [hc,s0,s6,s18,s20,s35,s44,s50,s53,s55,s63,s67,s68,s115,s146,s241]
               ·rcases s696 with s696 | s696
                ·rcases s63 with s63 | s63
                 ·rcases s146 with s146 | s146
                  ·linarith only [hc,s0,s8,s20,s21,s43,s50,s53,s55,s61,s63,s67,s83,s146,s153]
                  ·rcases s388 with s388 | s388
                   ·linarith only [hc,s0,s4,s12,s14,s20,s21,s41,s50,s53,s55,s61,s67,s81,s83,s153,s388]
                   ·rcases s68 with s68 | s68
                    ·linarith only [s68,s388]
                    ·rcases s56 with s56 | s56 | s56
                     ·linarith only [hc,s0,s17,s20,s42,s44,s50,s53,s55,s56,s61,s63,s67,s68,s146,s153,s388]
                     ·linarith only [s20,s56,s81]
                     ·linarith only [hc,s0,s14,s18,s20,s43,s44,s50,s53,s55,s56,s61,s63,s67,s68,s153,s388]
                 ·linarith only [hc,s0,s9,s18,s20,s21,s23,s42,s50,s51,s55,s61,s63,s67,s81,s83,s153,s696]
                ·rcases s711 with s711 | s711
                 ·rcases s577 with s577 | s577
                  ·rcases s56 with s56 | s56 | s56
                   ·linarith only [hc,s0,s8,s18,s20,s25,s42,s50,s55,s56,s61,s67,s81,s83,s153,s577,s711]
                   ·linarith only [s20,s56,s81]
                   ·linarith only [hc,s0,s4,s18,s20,s25,s42,s50,s55,s56,s61,s67,s81,s83,s153,s577,s711]
                  ·rcases s176 with s176 | s176
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s3,s8,s14,s18,s20,s25,s44,s55,s61,s63,s67,s153,s577,s711]
                    ·rcases s321 with s321 | s321
                     ·rcases s326 with s326 | s326
                      ·linarith only [s3,s8,s44,s63,s176,s321,s326,s577,s711]
                      ·linarith only [hc,s0,s3,s14,s15,s42,s43,s44,s50,s53,s55,s61,s63,s67,s83,s153,s326]
                     ·linarith only [hc,s0,s3,s14,s15,s20,s42,s43,s44,s50,s53,s55,s61,s63,s67,s153,s321]
                   ·rcases s162 with s162 | s162
                    ·rcases s327 with s327 | s327
                     ·linarith only [s11,s13,s21,s162,s327,s711]
                     ·linarith only [hc,s0,s9,s15,s20,s43,s50,s53,s55,s61,s67,s83,s176,s327,s711]
                    ·linarith only [hc,s3,s6,s9,s11,s15,s20,s23,s40,s44,s50,s51,s55,s61,s67,s83,s153,s162,s176]
                 ·rcases s68 with s68 | s68
                  ·linarith only [s68,s696]
                  ·rcases s146 with s146 | s146
                   ·rcases s241 with s241 | s241
                    ·rcases s321 with s321 | s321
                     ·rcases s326 with s326 | s326
                      ·rcases s922 with s922 | s922
                       ·linarith only [hc,s0,s3,s6,s18,s35,s44,s61,s67,s146,s153,s241,s321,s326,s696,s711,s922]
                       ·rcases s63 with s63 | s63
                        ·linarith only [s0,s3,s8,s44,s55,s63,s321,s326,s696]
                        ·linarith only [hc,s0,s3,s5,s20,s21,s34,s44,s50,s53,s55,s61,s63,s67,s83,s146,s241,s922]
                      ·linarith only [hc,s0,s9,s34,s40,s44,s50,s53,s55,s61,s67,s83,s146,s153,s241,s326,s711]
                     ·linarith only [hc,s0,s6,s9,s18,s20,s40,s50,s53,s55,s67,s146,s321,s711]
                    ·rcases s425 with s425 | s425
                     ·linarith only [hc,s0,s6,s9,s18,s20,s35,s50,s53,s55,s67,s83,s146,s283,s425,s711]
                     ·rcases s126 with s126 | s126
                      ·rcases s1487 with s1487 | s1487
                       ·linarith only [hc,s0,s9,s11,s20,s35,s40,s50,s53,s55,s67,s83,s126,s146,s711,s1487]
                       ·rcases s115 with s115 | s115
                        ·linarith only [hc,s5,s20,s21,s34,s40,s50,s61,s67,s83,s115,s146,s711,s1487]
                        ·rcases s63 with s63 | s63
                         ·linarith only [hc,s0,s20,s35,s40,s50,s53,s55,s63,s67,s83,s115,s126,s241,s711]
                         ·linarith only [hc,s0,s3,s13,s20,s35,s40,s44,s50,s53,s55,s63,s67,s115,s126,s241]
                      ·rcases s63 with s63 | s63
                       ·linarith only [hc,s0,s3,s6,s18,s20,s35,s50,s53,s55,s63,s67,s83,s146,s241,s425,s696,s711]
                       ·rcases s865 with s865 | s865
                        ·rcases s115 with s115 | s115
                         ·linarith only [hc,s0,s4,s18,s20,s34,s50,s53,s67,s83,s115,s126,s146,s283,s425,s865]
                         ·linarith only [hc,s0,s13,s20,s21,s34,s44,s50,s53,s55,s61,s63,s67,s68,s83,s115,s126,s425]
                        ·rcases s1223 with s1223 | s1223
                         ·linarith only [hc,s0,s6,s11,s13,s20,s21,s35,s44,s61,s67,s68,s425,s865,s1223]
                         ·rcases s115 with s115 | s115
                          ·rcases s922 with s922 | s922
                           ·linarith only [hc,s0,s6,s9,s20,s35,s50,s53,s55,s67,s81,s83,s115,s146,s711,s922,s1223]
                           ·linarith only [hc,s0,s3,s11,s20,s34,s43,s44,s50,s53,s55,s63,s67,s83,s126,s146,s922]
                          ·linarith only [hc,s0,s9,s13,s20,s21,s44,s50,s53,s55,s61,s63,s67,s68,s115,s711,s865]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s14,s18,s20,s43,s44,s50,s53,s55,s61,s63,s67,s68,s153,s696,s711]
                    ·rcases s577 with s577 | s577
                     ·linarith only [hc,s0,s9,s18,s20,s42,s50,s53,s55,s63,s67,s81,s146,s577]
                     ·rcases s130 with s130 | s130
                      ·rcases s321 with s321 | s321
                       ·rcases s326 with s326 | s326
                        ·linarith only [hc,s0,s21,s42,s44,s50,s53,s55,s61,s63,s67,s68,s130,s146,s321,s326,s577]
                        ·linarith only [hc,s0,s9,s14,s21,s43,s50,s53,s55,s61,s67,s83,s326,s711]
                       ·linarith only [hc,s0,s9,s14,s20,s21,s43,s50,s53,s55,s61,s67,s321,s711]
                      ·linarith only [hc,s0,s9,s15,s18,s20,s50,s53,s55,s63,s67,s68,s83,s130,s146]
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s0,s9,s11,s20,s27,s30,s31,s50,s53,s55,s63,s67,s81,s283]
              ·linarith only [hc,s0,s3,s6,s9,s11,s15,s20,s31,s40,s50,s53,s55,s63,s67,s81,s283]
          ·linarith only [s3,s60,s67]
          ·rcases s58 with s58 | s58 | s58
           ·rcases s352 with s352 | s352
            ·rcases s231 with s231 | s231
             ·linarith only [hc,s0,s4,s9,s14,s20,s21,s23,s43,s50,s51,s53,s55,s58,s82,s83,s231]
             ·rcases s81 with s81 | s81
              ·rcases s63 with s63 | s63
               ·linarith only [hc,s0,s3,s11,s15,s41,s42,s43,s50,s53,s55,s58,s63,s81,s83,s231]
               ·linarith only [hc,s0,s3,s11,s15,s43,s50,s53,s55,s58,s63,s81,s83,s231]
              ·linarith only [hc,s0,s4,s9,s12,s13,s18,s20,s23,s42,s50,s51,s58,s61,s81,s83,s352]
            ·rcases s81 with s81 | s81
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s0,s3,s11,s15,s41,s42,s43,s50,s53,s55,s58,s63,s81,s83,s352]
              ·linarith only [hc,s0,s3,s11,s15,s43,s50,s53,s55,s58,s63,s81,s83,s352]
             ·rcases s474 with s474 | s474
              ·rcases s326 with s326 | s326
               ·rcases s711 with s711 | s711
                ·linarith only [hc,s9,s12,s13,s41,s42,s50,s53,s55,s58,s67,s81,s326,s474,s711]
                ·linarith only [hc,s0,s3,s9,s13,s21,s41,s42,s44,s50,s53,s55,s58,s61,s352,s474,s711]
               ·rcases s577 with s577 | s577
                ·rcases s1985 with s1985 | s1985
                 ·linarith only [hc,s0,s4,s9,s41,s42,s50,s53,s55,s58,s61,s81,s83,s326,s474,s577,s1985]
                 ·linarith only [hc,s0,s9,s11,s21,s23,s42,s50,s51,s53,s55,s58,s61,s83,s326,s474,s577,s1985]
                ·rcases s307 with s307 | s307
                 ·rcases s588 with s588 | s588
                  ·linarith only [hc,s0,s9,s17,s41,s42,s44,s50,s53,s58,s83,s326,s474,s588]
                  ·rcases s865 with s865 | s865
                   ·rcases s162 with s162 | s162
                    ·linarith only [hc,s4,s9,s13,s23,s32,s41,s42,s50,s51,s58,s61,s81,s162,s307,s474,s588,s865]
                    ·linarith only [hc,s4,s9,s11,s17,s50,s53,s58,s67,s81,s83,s162,s326,s588,s865]
                   ·rcases s162 with s162 | s162
                    ·rcases s241 with s241 | s241
                     ·linarith only [hc,s3,s5,s9,s13,s18,s34,s41,s42,s44,s50,s58,s162,s241,s474,s588,s865]
                     ·rcases s63 with s63 | s63
                      ·linarith only [hc,s0,s3,s6,s11,s13,s35,s41,s42,s44,s50,s53,s55,s58,s63,s241,s474,s865]
                      ·rcases s65 with s65 | s65
                       ·linarith only [s20,s65,s81]
                       ·linarith only [hc,s0,s9,s11,s13,s41,s42,s44,s50,s53,s55,s58,s63,s65,s474,s865]
                    ·linarith only [hc,s3,s9,s11,s17,s23,s44,s51,s58,s61,s67,s83,s162,s326,s474,s588]
                 ·linarith only [hc,s0,s3,s9,s11,s15,s18,s21,s33,s50,s58,s61,s81,s83,s307,s474,s577]
              ·rcases s388 with s388 | s388
               ·rcases s146 with s146 | s146
                ·rcases s93 with s93 | s93
                 ·linarith only [hc,s5,s20,s34,s41,s50,s83,s93,s146]
                 ·rcases s1222 with s1222 | s1222
                  ·rcases s126 with s126 | s126
                   ·linarith only [hc,s0,s4,s20,s21,s35,s50,s53,s58,s61,s81,s83,s93,s126,s146,s388,s474]
                   ·linarith only [hc,s0,s4,s20,s21,s34,s41,s50,s53,s58,s61,s83,s126,s146,s388,s474,s1222]
                  ·linarith only [hc,s0,s4,s6,s20,s21,s35,s50,s53,s58,s61,s81,s83,s146,s388,s474,s1222]
                ·rcases s321 with s321 | s321
                 ·rcases s162 with s162 | s162
                  ·rcases s3317 with s3317 | s3317
                   ·linarith only [hc,s4,s9,s12,s18,s42,s50,s55,s58,s81,s146,s162,s321,s388,s3317]
                   ·linarith only [hc,s0,s9,s14,s18,s20,s43,s50,s53,s55,s58,s83,s3317]
                  ·linarith only [hc,s4,s9,s14,s17,s20,s23,s51,s58,s61,s67,s81,s83,s162,s388,s474]
                 ·linarith only [hc,s0,s4,s14,s15,s20,s41,s50,s53,s58,s81,s321,s388,s474]
               ·rcases s130 with s130 | s130
                ·rcases s696 with s696 | s696
                 ·rcases s321 with s321 | s321
                  ·rcases s147 with s147 | s147
                   ·linarith only [hc,s4,s9,s13,s23,s42,s50,s51,s55,s58,s61,s67,s81,s130,s147,s321,s474,s696]
                   ·rcases s3063 with s3063 | s3063
                    ·linarith only [hc,s4,s9,s13,s23,s42,s50,s51,s55,s58,s61,s67,s81,s147,s321,s474,s696,s3063]
                    ·rcases s68 with s68 | s68
                     ·linarith only [s68,s388]
                     ·rcases s1222 with s1222 | s1222
                      ·rcases s326 with s326 | s326
                       ·rcases s621 with s621 | s621
                        ·rcases s63 with s63 | s63
                         ·linarith only [hc,s0,s8,s17,s21,s41,s44,s50,s53,s55,s58,s63,s68,s321,s326,s388,s621]
                         ·linarith only [hc,s5,s13,s21,s34,s44,s50,s53,s55,s58,s61,s63,s67,s68,s321,s326,s388,s1222]
                        ·linarith only [hc,s0,s12,s25,s44,s55,s58,s61,s67,s68,s321,s326,s388,s474,s621,s3063]
                       ·linarith only [hc,s0,s4,s9,s12,s18,s50,s53,s58,s68,s81,s83,s326,s474,s696]
                      ·rcases s126 with s126 | s126
                       ·rcases s146 with s146 | s146
                        ·linarith only [hc,s0,s4,s9,s20,s35,s50,s53,s55,s58,s81,s83,s126,s146,s696,s1222,s3063]
                        ·linarith only [hc,s0,s4,s9,s20,s23,s35,s42,s50,s51,s55,s58,s61,s81,s126,s130,s146,s321,s696,s1222]
                       ·rcases s711 with s711 | s711
                        ·rcases s241 with s241 | s241
                         ·rcases s56 with s56 | s56 | s56
                          ·linarith only [hc,s0,s6,s13,s20,s35,s42,s50,s55,s56,s58,s81,s321,s474,s696,s711,s1222]
                          ·linarith only [s20,s56,s81]
                          ·rcases s63 with s63 | s63
                           ·linarith only [s4,s55,s56,s63,s321,s474,s696,s711]
                           ·linarith only [hc,s6,s18,s34,s42,s44,s50,s53,s55,s56,s58,s63,s126,s241,s321,s474,s696,s711]
                         ·linarith only [hc,s0,s4,s6,s9,s13,s35,s42,s50,s55,s58,s81,s241,s321,s696,s711]
                        ·rcases s115 with s115 | s115
                         ·linarith only [hc,s4,s6,s9,s21,s42,s50,s53,s55,s58,s61,s81,s115,s126,s130,s147,s321,s696]
                         ·rcases s146 with s146 | s146
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s3,s6,s20,s21,s35,s44,s50,s53,s55,s58,s61,s63,s146,s321,s388,s711,s1222]
                           ·linarith only [hc,s0,s9,s20,s21,s50,s53,s55,s58,s61,s63,s81,s83,s146,s696,s711]
                          ·rcases s63 with s63 | s63
                           ·linarith only [hc,s0,s6,s9,s18,s35,s42,s50,s53,s55,s58,s63,s68,s146,s388,s711,s1222]
                           ·linarith only [hc,s0,s18,s44,s50,s53,s55,s58,s63,s68,s115,s146,s321,s388]
                  ·linarith only [hc,s0,s4,s9,s15,s20,s41,s42,s43,s50,s53,s58,s81,s321,s696]
                 ·rcases s65 with s65 | s65
                  ·linarith only [s20,s65,s81]
                  ·rcases s919 with s919 | s919
                   ·rcases s115 with s115 | s115
                    ·rcases s326 with s326 | s326
                     ·rcases s577 with s577 | s577
                      ·rcases s63 with s63 | s63
                       ·linarith only [hc,s0,s9,s11,s42,s50,s55,s58,s63,s67,s115,s130,s326,s919]
                       ·linarith only [hc,s0,s9,s11,s42,s50,s55,s58,s63,s67,s81,s115,s130,s326,s577,s919]
                      ·rcases s2162 with s2162 | s2162
                       ·linarith only [hc,s0,s3,s9,s11,s18,s42,s44,s50,s58,s115,s326,s577,s919,s2162]
                       ·rcases s865 with s865 | s865
                        ·rcases s63 with s63 | s63
                         ·rcases s56 with s56 | s56 | s56
                          ·linarith only [hc,s0,s9,s18,s20,s42,s50,s55,s56,s58,s81,s115,s130,s865,s919,s2162]
                          ·linarith only [s20,s56,s81]
                          ·linarith only [hc,s0,s18,s42,s50,s55,s56,s58,s63,s115,s130,s326,s919,s2162]
                         ·rcases s56 with s56 | s56 | s56
                          ·linarith only [hc,s0,s9,s18,s20,s42,s50,s55,s56,s58,s81,s115,s130,s865,s919,s2162]
                          ·linarith only [s20,s56,s81]
                          ·linarith only [hc,s0,s18,s42,s50,s55,s56,s58,s63,s81,s115,s130,s326,s865,s919,s2162]
                        ·rcases s63 with s63 | s63
                         ·linarith only [hc,s0,s3,s11,s18,s42,s44,s50,s58,s63,s115,s130,s326,s865,s919]
                         ·rcases s2942 with s2942 | s2942
                          ·linarith only [hc,s0,s3,s11,s21,s23,s42,s44,s50,s51,s55,s58,s63,s115,s326,s865,s919,s2942]
                          ·rcases s146 with s146 | s146
                           ·linarith only [hc,s0,s3,s8,s18,s44,s55,s58,s61,s63,s115,s130,s146,s326,s919,s2942]
                           ·linarith only [hc,s0,s3,s18,s42,s44,s50,s55,s58,s63,s115,s130,s146,s326,s919]
                     ·rcases s865 with s865 | s865
                      ·rcases s241 with s241 | s241
                       ·linarith only [hc,s5,s9,s18,s34,s42,s44,s50,s53,s58,s83,s115,s241,s326,s474,s919]
                       ·rcases s641 with s641 | s641
                        ·rcases s56 with s56 | s56 | s56
                         ·linarith only [s56,s326,s641]
                         ·linarith only [s20,s56,s81]
                         ·rcases s577 with s577 | s577
                          ·linarith only [hc,s0,s4,s6,s15,s18,s35,s50,s53,s58,s81,s83,s241,s326,s474,s577]
                          ·rcases s1042 with s1042 | s1042
                           ·linarith only [hc,s0,s4,s9,s11,s15,s21,s33,s50,s53,s58,s61,s81,s83,s326,s865,s1042]
                           ·linarith only [hc,s0,s4,s18,s32,s42,s50,s56,s58,s115,s474,s577,s641,s919,s1042]
                        ·linarith only [hc,s0,s9,s21,s42,s50,s53,s58,s61,s81,s83,s115,s326,s474,s641,s865]
                      ·rcases s621 with s621 | s621
                       ·rcases s1070 with s1070 | s1070
                        ·rcases s68 with s68 | s68
                         ·linarith only [s68,s696]
                         ·rcases s678 with s678 | s678
                          ·rcases s56 with s56 | s56 | s56
                           ·linarith only [hc,s0,s43,s50,s53,s56,s58,s68,s81,s83,s326,s678,s1070]
                           ·linarith only [s20,s56,s81]
                           ·rcases s164 with s164 | s164
                            ·linarith only [hc,s0,s43,s50,s53,s58,s68,s81,s83,s164,s326,s678,s1070]
                            ·rcases s63 with s63 | s63
                             ·linarith only [hc,s0,s43,s44,s50,s53,s55,s56,s58,s63,s68,s865,s919,s1070]
                             ·linarith only [hc,s0,s11,s15,s43,s44,s50,s53,s55,s58,s63,s164,s865,s919]
                          ·rcases s357 with s357 | s357
                           ·linarith only [hc,s0,s8,s18,s42,s44,s50,s55,s58,s61,s67,s68,s115,s357,s678,s919,s1070]
                           ·rcases s63 with s63 | s63
                            ·linarith only [hc,s0,s11,s21,s42,s43,s50,s53,s55,s58,s63,s83,s115,s326,s357]
                            ·linarith only [hc,s0,s3,s9,s11,s15,s21,s43,s44,s50,s53,s55,s58,s63,s83,s326,s357]
                        ·rcases s1394 with s1394 | s1394
                         ·rcases s63 with s63 | s63
                          ·linarith only [s0,s3,s23,s51,s55,s63,s81,s621,s1070]
                          ·linarith only [s0,s3,s9,s11,s23,s51,s55,s63,s81,s621,s1070,s1394]
                         ·rcases s63 with s63 | s63
                          ·linarith only [s0,s3,s23,s51,s55,s63,s81,s621,s1070]
                          ·linarith only [hc,s0,s3,s11,s15,s23,s43,s50,s51,s53,s55,s58,s63,s81,s83,s621,s1070,s1394]
                       ·linarith only [hc,s0,s11,s18,s42,s43,s44,s50,s55,s58,s61,s115,s474,s621,s919]
                    ·rcases s63 with s63 | s63
                     ·rcases s326 with s326 | s326
                      ·linarith only [s0,s3,s8,s44,s55,s63,s326,s696,s919]
                      ·linarith only [hc,s0,s21,s41,s42,s44,s50,s53,s55,s58,s61,s63,s326,s474,s919]
                     ·rcases s326 with s326 | s326
                      ·rcases s706 with s706 | s706
                       ·linarith only [hc,s0,s3,s18,s44,s50,s53,s55,s58,s63,s115,s326,s696,s706,s919]
                       ·linarith only [hc,s0,s3,s13,s18,s20,s44,s50,s53,s55,s58,s63,s115,s706]
                      ·linarith only [hc,s0,s3,s13,s18,s44,s50,s53,s55,s58,s63,s115,s326,s474,s919]
                   ·rcases s63 with s63 | s63
                    ·rcases s1222 with s1222 | s1222
                     ·rcases s162 with s162 | s162
                      ·rcases s68 with s68 | s68
                       ·linarith only [s68,s696]
                       ·rcases s146 with s146 | s146
                        ·rcases s1870 with s1870 | s1870
                         ·linarith only [hc,s5,s20,s34,s41,s50,s146,s1870]
                         ·rcases s126 with s126 | s126
                          ·rcases s326 with s326 | s326
                           ·rcases s166 with s166 | s166
                            ·linarith only [hc,s9,s13,s35,s42,s50,s58,s126,s166,s326,s1870]
                            ·rcases s158 with s158 | s158
                             ·rcases s1737 with s1737 | s1737
                              ·linarith only [hc,s13,s35,s42,s50,s58,s126,s158,s326,s1737,s1870]
                              ·linarith only [hc,s0,s8,s20,s21,s35,s44,s50,s53,s55,s58,s61,s63,s126,s146,s1737,s1870]
                             ·linarith only [hc,s0,s20,s21,s35,s44,s50,s53,s55,s58,s61,s63,s126,s146,s158,s166,s1870]
                           ·linarith only [hc,s5,s34,s41,s44,s50,s146,s326,s1222]
                          ·linarith only [hc,s20,s34,s41,s44,s50,s126,s146,s1222]
                        ·rcases s1177 with s1177 | s1177
                         ·rcases s164 with s164 | s164
                          ·linarith only [hc,s0,s9,s12,s20,s42,s44,s50,s53,s55,s58,s63,s68,s146,s164]
                          ·rcases s56 with s56 | s56 | s56
                           ·linarith only [s56,s164]
                           ·linarith only [s20,s56,s81]
                           ·rcases s2290 with s2290 | s2290
                            ·rcases s731 with s731 | s731
                             ·linarith only [hc,s9,s12,s14,s20,s42,s50,s58,s162,s731,s1177,s2290]
                             ·linarith only [hc,s0,s18,s20,s41,s44,s50,s53,s55,s56,s58,s63,s146,s731]
                            ·linarith only [hc,s0,s14,s41,s42,s44,s50,s53,s55,s56,s58,s63,s1177,s2290]
                         ·linarith only [hc,s0,s9,s18,s23,s42,s43,s50,s51,s58,s61,s68,s146,s1177]
                      ·linarith only [hc,s9,s14,s17,s20,s42,s44,s50,s53,s55,s58,s63,s67,s162]
                     ·rcases s126 with s126 | s126
                      ·linarith only [hc,s0,s11,s13,s31,s35,s42,s50,s53,s55,s58,s63,s67,s126,s1222]
                      ·rcases s241 with s241 | s241
                       ·rcases s1542 with s1542 | s1542
                        ·rcases s345 with s345 | s345
                         ·linarith only [s6,s9,s12,s13,s35,s55,s67,s126,s241,s345,s1542]
                         ·rcases s146 with s146 | s146
                          ·rcases s326 with s326 | s326
                           ·rcases s166 with s166 | s166
                            ·linarith only [hc,s9,s12,s17,s34,s42,s50,s53,s58,s126,s146,s166,s345,s1222]
                            ·rcases s158 with s158 | s158
                             ·rcases s1763 with s1763 | s1763
                              ·rcases s3893 with s3893 | s3893
                               ·linarith only [hc,s0,s6,s20,s34,s43,s50,s53,s55,s58,s63,s146,s158,s1222,s1763,s3893]
                               ·linarith only [hc,s0,s6,s12,s13,s35,s42,s50,s58,s158,s326,s345,s3893]
                              ·linarith only [hc,s0,s8,s20,s35,s44,s50,s53,s55,s58,s63,s67,s126,s146,s1222,s1763]
                             ·linarith only [hc,s0,s6,s20,s35,s44,s50,s53,s55,s58,s63,s146,s158,s166,s345,s1222]
                           ·linarith only [hc,s0,s17,s43,s44,s50,s53,s55,s58,s63,s146,s326,s345,s1222]
                          ·linarith only [hc,s0,s6,s9,s18,s35,s41,s42,s50,s53,s55,s58,s63,s146,s1222]
                        ·linarith only [hc,s0,s9,s18,s20,s34,s42,s44,s50,s53,s55,s58,s67,s126,s241,s1542]
                       ·linarith only [hc,s0,s6,s11,s13,s21,s35,s41,s42,s50,s53,s55,s58,s61,s63,s241]
                    ·rcases s162 with s162 | s162
                     ·rcases s1156 with s1156 | s1156
                      ·linarith only [hc,s4,s9,s15,s20,s41,s42,s43,s50,s53,s55,s58,s63,s162,s919,s1156]
                      ·rcases s68 with s68 | s68
                       ·linarith only [s68,s1156]
                       ·rcases s146 with s146 | s146
                        ·rcases s2653 with s2653 | s2653
                         ·rcases s115 with s115 | s115
                          ·linarith only [hc,s41,s42,s43,s50,s55,s58,s63,s65,s115,s146,s2653]
                          ·rcases s1870 with s1870 | s1870
                           ·linarith only [hc,s5,s20,s34,s41,s50,s146,s1870]
                           ·rcases s326 with s326 | s326
                            ·rcases s511 with s511 | s511
                             ·linarith only [hc,s9,s13,s35,s42,s50,s58,s326,s511,s1870]
                             ·rcases s166 with s166 | s166
                              ·rcases s1542 with s1542 | s1542
                               ·rcases s534 with s534 | s534
                                ·linarith only [s6,s12,s18,s34,s55,s63,s68,s146,s162,s534,s1542]
                                ·linarith only [s9,s12,s13,s162,s166,s511,s534]
                               ·linarith only [hc,s0,s6,s9,s13,s18,s35,s42,s50,s53,s55,s58,s115,s166,s1542]
                              ·rcases s354 with s354 | s354
                               ·linarith only [hc,s13,s20,s21,s44,s58,s61,s115,s162,s166,s354]
                               ·rcases s706 with s706 | s706
                                ·linarith only [hc,s0,s3,s20,s21,s44,s50,s53,s55,s58,s61,s63,s146,s354,s706]
                                ·linarith only [hc,s0,s3,s13,s20,s21,s44,s50,s53,s55,s58,s61,s63,s115,s706]
                            ·linarith only [hc,s0,s3,s21,s41,s44,s50,s53,s55,s58,s61,s63,s115,s146,s326]
                         ·rcases s158 with s158 | s158
                          ·rcases s241 with s241 | s241
                           ·linarith only [hc,s5,s13,s20,s21,s34,s42,s44,s50,s53,s55,s58,s61,s158,s241,s2653]
                           ·rcases s126 with s126 | s126
                            ·rcases s1921 with s1921 | s1921
                             ·linarith only [hc,s0,s20,s21,s43,s50,s53,s55,s58,s61,s146,s158,s1921]
                             ·rcases s326 with s326 | s326
                              ·rcases s2063 with s2063 | s2063
                               ·linarith only [s3,s5,s8,s11,s18,s34,s44,s55,s63,s162,s326,s1921,s2063]
                               ·linarith only [hc,s13,s35,s42,s50,s58,s126,s158,s326,s2063]
                              ·linarith only [hc,s0,s11,s35,s40,s44,s50,s53,s55,s58,s126,s146,s158,s241,s326,s2653]
                            ·rcases s1921 with s1921 | s1921
                             ·linarith only [hc,s0,s18,s20,s43,s50,s53,s55,s58,s146,s158,s1921]
                             ·rcases s326 with s326 | s326
                              ·rcases s1298 with s1298 | s1298
                               ·linarith only [hc,s0,s6,s11,s13,s35,s42,s50,s58,s158,s326,s1298,s1921]
                               ·linarith only [s3,s8,s18,s34,s44,s55,s63,s126,s162,s326,s1298,s1921,s2653]
                              ·linarith only [hc,s0,s11,s21,s43,s44,s50,s53,s55,s58,s61,s146,s158,s326,s2653]
                          ·rcases s1222 with s1222 | s1222
                           ·linarith only [hc,s5,s9,s13,s20,s21,s34,s42,s44,s50,s53,s55,s58,s61,s1222,s2653]
                           ·rcases s511 with s511 | s511
                            ·linarith only [hc,s0,s9,s11,s13,s35,s41,s42,s50,s53,s55,s58,s511,s1222,s2653]
                            ·rcases s354 with s354 | s354
                             ·rcases s126 with s126 | s126
                              ·rcases s5223 with s5223 | s5223
                               ·linarith only [hc,s0,s9,s11,s13,s18,s20,s50,s53,s55,s58,s126,s354,s511,s5223]
                               ·linarith only [hc,s11,s13,s18,s44,s50,s53,s55,s58,s126,s158,s162,s354,s511,s5223]
                              ·rcases s241 with s241 | s241
                               ·linarith only [hc,s9,s13,s20,s21,s34,s42,s44,s50,s53,s55,s58,s61,s126,s241,s2653]
                               ·rcases s166 with s166 | s166
                                ·linarith only [hc,s0,s6,s9,s11,s13,s35,s42,s50,s53,s55,s58,s166,s241,s2653]
                                ·rcases s5223 with s5223 | s5223
                                 ·linarith only [hc,s0,s9,s11,s13,s18,s20,s50,s53,s55,s58,s166,s354,s5223]
                                 ·linarith only [hc,s11,s13,s18,s44,s50,s53,s55,s58,s158,s162,s166,s354,s5223]
                             ·rcases s115 with s115 | s115
                              ·rcases s3928 with s3928 | s3928
                               ·rcases s2464 with s2464 | s2464
                                ·rcases s1032 with s1032 | s1032
                                 ·linarith only [hc,s0,s9,s11,s33,s43,s50,s58,s146,s1032,s2464]
                                 ·linarith only [s20,s21,s24,s32,s53,s55,s61,s115,s146,s158,s162,s1032]
                                ·linarith only [s3,s44,s55,s63,s115,s146,s158,s162,s2464,s3928]
                               ·linarith only [hc,s0,s9,s11,s42,s50,s53,s55,s58,s146,s354,s2653,s3928]
                              ·linarith only [hc,s0,s9,s13,s20,s21,s43,s44,s50,s53,s55,s58,s61,s115,s2653]
                        ·rcases s5223 with s5223 | s5223
                         ·linarith only [hc,s0,s9,s15,s20,s21,s50,s53,s55,s58,s61,s63,s68,s146,s5223]
                         ·rcases s115 with s115 | s115
                          ·rcases s326 with s326 | s326
                           ·linarith only [hc,s9,s42,s44,s50,s53,s55,s58,s63,s68,s115,s146,s162,s326,s5223]
                           ·linarith only [hc,s0,s9,s15,s21,s42,s44,s50,s53,s55,s58,s61,s63,s68,s146,s326]
                          ·linarith only [hc,s0,s9,s20,s21,s42,s44,s50,s53,s55,s58,s61,s63,s68,s115,s146]
                     ·linarith only [hc,s3,s9,s14,s15,s20,s42,s44,s50,s53,s55,s58,s63,s67,s162]
                ·rcases s577 with s577 | s577
                 ·rcases s275 with s275 | s275
                  ·linarith only [hc,s0,s9,s11,s15,s20,s21,s50,s53,s55,s58,s61,s81,s83,s130,s275]
                  ·linarith only [hc,s0,s9,s15,s18,s20,s21,s23,s51,s55,s58,s61,s81,s83,s130,s275,s577]
                 ·rcases s321 with s321 | s321
                  ·rcases s275 with s275 | s275
                   ·linarith only [hc,s0,s3,s9,s11,s15,s18,s21,s44,s50,s53,s55,s58,s130,s275,s321,s577]
                   ·rcases s865 with s865 | s865
                    ·linarith only [hc,s0,s4,s9,s15,s18,s20,s50,s53,s55,s58,s61,s81,s83,s130,s275,s865]
                    ·rcases s5023 with s5023 | s5023
                     ·rcases s126 with s126 | s126
                      ·rcases s3211 with s3211 | s3211
                       ·linarith only [hc,s0,s9,s11,s15,s20,s32,s35,s50,s53,s55,s58,s83,s126,s130,s3211,s5023]
                       ·linarith only [hc,s0,s5,s9,s15,s20,s33,s34,s43,s50,s58,s83,s3211]
                      ·rcases s5433 with s5433 | s5433
                       ·rcases s678 with s678 | s678
                        ·linarith only [hc,s0,s4,s9,s15,s20,s23,s43,s50,s51,s53,s55,s58,s81,s83,s130,s678,s5433]
                        ·rcases s922 with s922 | s922
                         ·linarith only [hc,s0,s3,s6,s9,s11,s15,s23,s35,s44,s50,s51,s53,s55,s58,s130,s321,s678,s922,s5433]
                         ·linarith only [hc,s0,s9,s15,s20,s34,s43,s44,s50,s53,s55,s58,s83,s126,s130,s922]
                       ·linarith only [hc,s0,s3,s6,s11,s15,s18,s35,s44,s50,s53,s58,s61,s275,s321,s865,s5023,s5433]
                     ·linarith only [hc,s0,s3,s5,s9,s11,s15,s18,s34,s44,s50,s53,s55,s58,s321,s865,s5023]
                  ·linarith only [hc,s0,s9,s11,s15,s18,s20,s43,s50,s53,s55,s58,s130,s321]
           ·linarith only [s3,s11,s58,s60]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s2,s9,s13,s17,s20,s42,s44,s50,s53,s55,s58,s63,s67]
            ·rcases s162 with s162 | s162
             ·rcases s3928 with s3928 | s3928
              ·linarith only [hc,s2,s3,s13,s15,s20,s42,s44,s50,s53,s55,s58,s63,s3928]
              ·linarith only [hc,s2,s3,s9,s13,s15,s42,s50,s53,s55,s58,s63,s162,s3928]
             ·linarith only [hc,s2,s3,s9,s15,s20,s42,s44,s50,s53,s55,s58,s63,s67,s162]
    ·linarith only [hc,s2,s9,s10,s15,s17,s18,s20,s23,s41,s42,s50,s51,s61,s83]
