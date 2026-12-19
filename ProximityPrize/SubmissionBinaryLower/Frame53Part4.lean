import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 63100500 in
theorem companionFrame53_4 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (s0:0 ≤ i)
  (s1:0≤b)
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
  (s22:0≤1+4*R-e+C)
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
  (s40:0≤9*k-l-2*s+3*a+3*d-2*o-Z+33*i-5*b+t+8*v)
  (s42:0≤3*k-4*s+2*a+2*d-4*Z+12*i)
  (s43:0≤6*k-3*s+2*a+d+22*i-4*b+5*v)
  (s44:0≤2-R-T+2*v)
  (s50:0 ≤ -s∨0≤l-2*s+o)
  (s51:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (s52:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (s53:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (s54:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (s55:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (s56:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (s60:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (s61:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (s62:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (s63:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s65:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (s68:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (s72:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (s73:0≤l+o+2*t+2*R∨0≤2*t+2*R-2*T-2*g)
  (s74:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (s75:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (s77:0 ≤ -g∨0 ≤ -t)
  (s81:0 ≤ -2+t-g∨0 ≤ -t+g)
  (s82:0 ≤ -J∨0 ≤ -2+J)
  (s84:0≤T-v∨0 ≤ -2-T+v)
  (s86:0 ≤ -t∨0 ≤ -1+t)
  (s89:0 ≤ -v∨0 ≤ -1+v)
  (s90:0≤t-g∨0 ≤ -2-t+g)
  (s91:0 ≤ -2-J∨0≤J)
  (s92:0 ≤ -W∨0 ≤ -2+W)
  (s93:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (s94:0 ≤ -k∨0 ≤ -2+k)
  (s95:0 ≤ -l+o∨0 ≤ -2+l-o)
  (s98:0 ≤ -1-d∨0≤d)
  (s99:0 ≤ -1-o∨0≤o)
  (s100:0 ≤ -g∨0 ≤ -1+g)
  (s102:0 ≤ -l∨0 ≤ -1+l)
  (s104:0 ≤ -R∨0 ≤ -1+R)
  (s110:0 ≤ -R+T∨0 ≤ -2+R-T)
  (s111:0 ≤ -2+T-v∨0 ≤ -T+v)
  (s123:0 ≤ -2*m-J∨0 ≤ -2+2*m+J)
  (s131:0 ≤ -1-v∨0≤v)
  (s136:0≤2*R-J∨0 ≤ -2-2*R+J)
  (s142:0 ≤ -2+R+T∨0 ≤ -R-T)
  (s143:0 ≤ -2-R+T∨0≤R-T)
  (s144:0 ≤ -2-W∨0≤W)
  (s145:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (s146:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (s147:0 ≤ -2-k∨0≤k)
  (s149:0 ≤ -i∨0 ≤ -1+i)
  (s150:0 ≤ -e∨0 ≤ -1+e)
  (s151:0 ≤ -s∨0 ≤ -1+s)
  (s156:0 ≤ -1-R∨0≤R)
  (s157:0 ≤ -T∨0 ≤ -1+T)
  (s171:0 ≤ -2*v+W∨0 ≤ -2+2*v-W)
  (s181:0 ≤ -1-T∨0≤T)
  (s183:0 ≤ -2-2*t-J∨0≤2*t+J)
  (s184:0 ≤ -2+2*d-J∨0 ≤ -2*d+J)
  (s186:0 ≤ -2+2*o-J∨0 ≤ -2*o+J)
  (s197:0 ≤ -2-2*o-R+T∨0≤2*o+R-T)
  (s236:0 ≤ -2-d-v∨0≤1+d+v)
  (s239:0 ≤ -2*d+R-T∨0 ≤ -2+2*d-R+T)
  (s247:0 ≤ -H∨0 ≤ -1+H)
  (s249:0 ≤ -d∨0 ≤ -1+d)
  (s257:0 ≤ -2-2*o-W∨0≤2*o+W)
  (s259:0 ≤ -2-2*d+t-g∨0≤2*d-t+g)
  (s263:0 ≤ -m∨0 ≤ -1+m)
  (s280:0 ≤ -1-s-v∨0 ≤ s+v)
  (s305:0≤k-2*s∨0 ≤ -2-k+2*s)
  (s312:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (s337:0 ≤ -Z∨0 ≤ -1+Z)
  (s340:0 ≤ -4-k+2*Z∨0≤k-2*Z)
  (s362:0 ≤ -k+2*Z∨0 ≤ -4+k-2*Z)
  (s368:0 ≤ -2-R+T∨0 ≤ -2+R-T∨0 ≤ -R-T+2*v)
  (s395:0 ≤ -o∨0 ≤ -1+o)
  (s422:0 ≤ -1-l∨0≤l)
  (s448:0 ≤ -4+k-4*d+2*Z∨0 ≤ -k+4*d-2*Z)
  (s450:0 ≤ -2+k-2*d∨0 ≤ -k+2*d)
  (s451:0 ≤ -k-2*d∨0 ≤ -2+k+2*d)
  (s459:0≤k-2*d∨0 ≤ -2-k+2*d)
  (s464:0 ≤ -2-2*l-J∨0≤2*l+J)
  (s474:0 ≤ -1-l-v∨0≤l+v)
  (s479:0 ≤ -2-t-2*v+g∨0≤t+2*v-g)
  (s499:0 ≤ -1-v-m∨0≤v+m)
  (s505:0≤2-k∨0 ≤ -4+k)
  (s528:0 ≤ -2+2*d-W∨0 ≤ -2*d+W)
  (s535:0 ≤ -2*d∨0 ≤ -2+2*d)
  (s565:0 ≤ -2-k-W∨0≤k+W)
  (s568:0≤k-2*a+4*Z∨0 ≤ -4-k+2*a-4*Z)
  (s579:0 ≤ -1+k-d∨0 ≤ -k+d)
  (s604:0≤2-3*k-J∨0 ≤ -4+3*k+J)
  (s613:0 ≤ -k+a-Z∨0 ≤ -2+k-a+Z)
  (s614:0 ≤ -k-2*R∨0 ≤ -2+k+2*R)
  (s622:0 ≤ -k-t+g∨0 ≤ -2+k+t-g)
  (s632:0 ≤ -d-R∨0 ≤ -1+d+R)
  (s634:0 ≤ -2-k-2*R∨0≤k+2*R)
  (s669:0 ≤ -2-2*g-W∨0≤2*g+W)
  (s706:0 ≤ -2-2*d+2*m+J∨0≤2*d-2*m-J)
  (s716:0 ≤ -2+2*d-2*m∨0 ≤ -2*d+2*m)
  (s725:0≤t-g-2*m-J∨0 ≤ -2-t+g+2*m+J)
  (s1005:0 ≤ -a∨0 ≤ -1+a)
  (s1088:0 ≤ -o+g∨0 ≤ -1+o-g)
  (s1116:0 ≤ -2-2*Z+W∨0≤2*Z-W)
  (s1118:0 ≤ -2*H+W∨0 ≤ -2+2*H-W)
  (s1138:0 ≤ -2*e-W∨0 ≤ -2+2*e+W)
  (s1243:0≤a-3*Z∨0 ≤ -2-a+3*Z)
  (s1284:0 ≤ -2*i-W∨0 ≤ -2+2*i+W)
  (s1313:0 ≤ -2*d+2*e∨0 ≤ -2+2*d-2*e)
  (s1359:0 ≤ -2+k-W∨0 ≤ -k+W)
  (s1361:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (s1466:0≤d-Z∨0 ≤ -1-d+Z)
  (s1515:0 ≤ -2-2*R+W∨0≤2*R-W)
  (s1550:0 ≤ -1-d+W∨0≤d-W)
  (s1627:0 ≤ -2-2*d∨0≤2*d)
  (s1628:0 ≤ -2+k∨0 ≤ -k)
  (s1850:0 ≤ -2*i+W∨0 ≤ -2+2*i-W)
  (s1862:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (s1947:0 ≤ -1+s-d∨0 ≤ -s+d)
  (s1955:0 ≤ -1+s-m∨0 ≤ -s+m)
  (s1970:0 ≤ -2+t-g-2*m∨0 ≤ -t+g+2*m)
  (s1973:0 ≤ -2*d-2*m+J∨0 ≤ -2+2*d+2*m-J)
  (s2133:0≤t-g-J∨0 ≤ -2-t+g+J)
  (s2136:0 ≤ -2-2*o-J∨0≤2*o+J)
  (s2146:0 ≤ -2*t-W∨0 ≤ -2+2*t+W)
  (s2157:0 ≤ -2-2*d+J∨0≤2*d-J)
  (s2181:0 ≤ -2-2*d+2*v+J∨0≤2*d-2*v-J)
  (s2205:0 ≤ -2*d+t+2*v-g∨0 ≤ -2+2*d-t-2*v+g)
  (s2410:0 ≤ -2*d-2*v+W∨0 ≤ -2+2*d+2*v-W)
  (s2542:0 ≤ -2-2*v-W∨0≤2*v+W)
  (s2553:0 ≤ -2*g-J∨0 ≤ -2+2*g+J)
  (s2573:0 ≤ -2+2*s-W∨0 ≤ -2*s+W)
  (s2574:0 ≤ -2*s-W∨0 ≤ -2+2*s+W)
  (s2642:0 ≤ -s-v∨0 ≤ -1+s+v)
  (s2788:0≤t+g-J∨0 ≤ -2-t-g+J)
  (s3036:0 ≤ -2*k∨0 ≤ -4+2*k)
  (s3164:0 ≤ -k+2*l∨0 ≤ -2+k-2*l)
  (s3391:0≤5*k-4*d+2*Z∨0 ≤ -4-5*k+4*d-2*Z)
  (s3418:0 ≤ -2+2*a-J∨0 ≤ -2*a+J)
  (s3443:0≤2*k+t-g-J∨0 ≤ -2-2*k-t+g+J)
  (s3698:0≤4*d+t-g-2*J∨0 ≤ -2-4*d-t+g+2*J)
  (s3714:0 ≤ -2-2*l-2*d-2*m∨0≤2*l+2*d+2*m)
  (s3743:0 ≤ -t+g-2*m+J∨0 ≤ -2+t-g+2*m-J)
  (s3799:0 ≤ -2+t+g-4*m∨0 ≤ -t-g+4*m)
  (s3818:0≤3*k+2*d-J∨0 ≤ -2-3*k-2*d+J)
  (s3828:0 ≤ -2+2*d-4*m∨0 ≤ -2*d+4*m)
  (s3831:0 ≤ -t+g-4*m+J∨0 ≤ -2+t-g+4*m-J)
  (s3843:0≤t+2*v-g-4*m∨0 ≤ -2-t-2*v+g+4*m)
  (s3856:0 ≤ -2-2*d+2*g-4*m+J∨0≤2*d-2*g+4*m-J)
  (s3862:0≤2*d+2*v-4*m∨0 ≤ -2-2*d-2*v+4*m)
  (s3877:0≤4*k+t-g-J∨0 ≤ -2-4*k-t+g+J)
  (s4098:0 ≤ -2*s-J∨0 ≤ -2+2*s+J)
  (s4329:0 ≤ -2+W∨0 ≤ -W)
  (s5094:0 ≤ -a-v∨0 ≤ -1+a+v)
  (s5613:0 ≤ -2*R+J∨0 ≤ -2+2*R-J)
  (s6576:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*v) :
    0≤27*k-l-6*s+9*a+6*d-3*o-5*Z+86*i+28*v:=by
 by_contra! hneg
 have hc:27*k-l-6*s+9*a+6*d-3*o-5*Z+86*i+28*v ≤ -1:=by clear * - hneg; omega
 rcases s74 with s74 | s74
 ·rcases s91 with s91 | s91
  ·rcases s110 with s110 | s110
   ·rcases s131 with s131 | s131
    ·rcases s53 with s53 | s53
     ·rcases s73 with s73 | s73
      ·rcases s99 with s99 | s99
       ·linarith only [s3,s4,s12,s20,s27,s32,s53,s91,s99]
       ·rcases s98 with s98 | s98
        ·linarith only [s9,s98,s99]
        ·rcases s197 with s197 | s197
         ·linarith only [hc,s1,s3,s4,s12,s16,s18,s25,s31,s42,s44,s53,s98,s99,s197]
         ·rcases s151 with s151 | s151
          ·linarith only [hc,s0,s6,s9,s12,s14,s21,s24,s32,s44,s73,s74,s91,s110,s151]
          ·rcases s50 with s50 | s50
           ·linarith only [s50,s151]
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [s62,s151]
            ·rcases s149 with s149 | s149
             ·rcases s52 with s52 | s52
              ·rcases s94 with s94 | s94
               ·rcases s111 with s111 | s111
                ·rcases s93 with s93 | s93
                 ·linarith only [hc,s1,s6,s18,s24,s26,s40,s44,s52,s62,s73,s74,s93,s111,s149,s151]
                 ·linarith only [s14,s93,s94]
                ·linarith only [s21,s94,s111,s131,s149]
               ·rcases s368 with s368 | s368 | s368
                ·linarith only [hc,s0,s3,s9,s14,s18,s20,s22,s32,s44,s50,s52,s53,s62,s91,s94,s368]
                ·linarith only [s110,s368]
                ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s22,s32,s50,s52,s53,s62,s91,s94,s368]
              ·rcases s368 with s368 | s368 | s368
               ·linarith only [hc,s3,s9,s14,s18,s20,s22,s32,s44,s52,s53,s62,s73,s91,s149,s151,s368]
               ·linarith only [s110,s368]
               ·linarith only [hc,s3,s9,s14,s18,s20,s21,s22,s32,s52,s53,s62,s73,s91,s149,s151,s368]
             ·rcases s368 with s368 | s368 | s368
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s3,s6,s14,s20,s22,s24,s32,s44,s51,s62,s74,s91,s98,s149,s197,s368]
               ·linarith only [hc,s3,s9,s14,s18,s20,s22,s24,s25,s32,s44,s51,s62,s91,s98,s149,s368]
               ·linarith only [hc,s3,s6,s8,s12,s14,s18,s22,s44,s50,s51,s53,s74,s149,s197,s368]
              ·linarith only [s110,s368]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s3,s14,s16,s18,s20,s21,s22,s24,s32,s42,s51,s62,s91,s98,s149,s368]
               ·linarith only [hc,s3,s9,s14,s18,s20,s22,s24,s25,s32,s51,s62,s91,s98,s110,s149,s368]
               ·linarith only [hc,s3,s12,s16,s18,s20,s21,s22,s24,s25,s42,s51,s62,s98,s149,s368]
            ·rcases s368 with s368 | s368 | s368
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s0,s3,s6,s8,s12,s14,s22,s24,s44,s51,s62,s74,s151,s368]
              ·linarith only [hc,s0,s3,s12,s14,s18,s22,s24,s25,s44,s51,s53,s62,s151,s368]
              ·linarith only [hc,s0,s3,s8,s12,s14,s18,s21,s22,s24,s44,s51,s62,s151,s368]
             ·linarith only [s110,s368]
             ·linarith only [hc,s14,s16,s18,s20,s21,s24,s25,s32,s42,s62,s91,s98,s151,s368]
      ·rcases s98 with s98 | s98
       ·linarith only [s3,s4,s9,s12,s16,s17,s32,s53,s73,s91,s98,s110]
       ·rcases s368 with s368 | s368 | s368
        ·rcases s52 with s52 | s52
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s0,s3,s6,s9,s10,s12,s14,s18,s22,s24,s32,s44,s52,s61,s73,s74,s91,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s12,s14,s18,s22,s24,s32,s44,s52,s61,s73,s74,s91,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s12,s14,s18,s22,s24,s32,s44,s52,s61,s73,s74,s91,s368]
         ·linarith only [hc,s0,s1,s3,s9,s10,s12,s14,s18,s22,s25,s31,s32,s44,s52,s53,s73,s91,s368]
        ·linarith only [s110,s368]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s1,s3,s6,s10,s16,s18,s20,s21,s22,s31,s32,s42,s51,s53,s73,s74,s91,s98,s368]
         ·linarith only [hc,s1,s3,s9,s14,s18,s20,s21,s22,s25,s31,s32,s42,s51,s53,s91,s110,s368]
         ·linarith only [hc,s1,s3,s12,s18,s21,s22,s25,s26,s31,s42,s51,s53,s98,s131,s368]
     ·rcases s73 with s73 | s73
      ·rcases s368 with s368 | s368 | s368
       ·rcases s98 with s98 | s98
        ·linarith only [hc,s1,s3,s4,s9,s12,s18,s24,s25,s31,s42,s44,s98,s131,s368]
        ·rcases s395 with s395 | s395
         ·linarith only [hc,s1,s5,s6,s12,s16,s17,s18,s25,s31,s42,s44,s53,s98,s368,s395]
         ·rcases s151 with s151 | s151
          ·linarith only [hc,s0,s6,s9,s12,s14,s21,s24,s32,s44,s73,s74,s91,s151,s368]
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [s62,s151]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s3,s6,s10,s14,s18,s22,s32,s44,s51,s53,s62,s73,s74,s91,s98,s151,s368,s395]
            ·linarith only [hc,s1,s3,s9,s10,s18,s24,s25,s32,s40,s42,s44,s51,s53,s62,s73,s91,s98,s368]
            ·linarith only [hc,s10,s12,s14,s18,s24,s44,s51,s53,s62,s73,s98,s151,s368,s395]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s3,s6,s10,s12,s14,s18,s21,s22,s32,s44,s51,s53,s62,s73,s74,s91,s151,s368]
            ·linarith only [hc,s0,s3,s9,s12,s14,s18,s22,s24,s25,s32,s44,s51,s62,s73,s91,s368]
            ·linarith only [hc,s0,s3,s8,s12,s14,s18,s21,s22,s24,s44,s51,s62,s151,s368]
       ·linarith only [s110,s368]
       ·rcases s51 with s51 | s51 | s51
        ·rcases s56 with s56 | s56 | s56
         ·linarith only [hc,s1,s3,s9,s10,s18,s21,s22,s24,s31,s32,s42,s51,s53,s56,s73,s91,s131,s368]
         ·linarith only [hc,s1,s3,s10,s12,s18,s20,s21,s22,s26,s29,s31,s32,s42,s51,s53,s56,s91,s368]
         ·linarith only [hc,s1,s3,s6,s9,s12,s18,s21,s22,s31,s32,s42,s51,s53,s56,s73,s74,s91,s110,s368]
        ·linarith only [hc,s1,s3,s9,s10,s18,s21,s22,s24,s25,s31,s32,s42,s51,s53,s73,s91,s110,s368]
        ·linarith only [hc,s1,s3,s9,s12,s17,s18,s21,s22,s25,s26,s31,s32,s42,s51,s53,s73,s91,s368]
      ·rcases s368 with s368 | s368 | s368
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s0,s1,s3,s6,s9,s10,s12,s14,s18,s22,s31,s32,s44,s51,s53,s73,s74,s91,s368]
        ·rcases s54 with s54 | s54
         ·linarith only [hc,s0,s1,s3,s9,s10,s12,s14,s18,s22,s31,s32,s44,s51,s53,s54,s73,s91,s368]
         ·linarith only [hc,s1,s3,s9,s10,s12,s14,s18,s22,s25,s31,s32,s44,s51,s53,s54,s73,s91,s368]
        ·rcases s50 with s50 | s50
         ·linarith only [hc,s0,s3,s6,s9,s10,s12,s14,s18,s22,s32,s44,s50,s51,s53,s73,s74,s91,s368]
         ·linarith only [hc,s0,s3,s9,s10,s12,s14,s18,s22,s32,s44,s50,s51,s53,s73,s91,s368]
       ·linarith only [s110,s368]
       ·rcases s51 with s51 | s51 | s51
        ·rcases s56 with s56 | s56 | s56
         ·linarith only [hc,s1,s3,s9,s10,s18,s20,s21,s22,s23,s31,s32,s42,s51,s53,s56,s91,s131,s368]
         ·linarith only [hc,s1,s3,s10,s12,s18,s20,s21,s22,s26,s29,s31,s32,s42,s51,s53,s56,s91,s368]
         ·linarith only [hc,s1,s3,s4,s9,s12,s14,s18,s21,s22,s31,s32,s51,s53,s56,s73,s91,s110,s368]
        ·linarith only [hc,s1,s3,s9,s10,s18,s20,s21,s22,s24,s25,s31,s32,s42,s51,s53,s91,s110,s368]
        ·linarith only [hc,s1,s3,s9,s12,s17,s18,s21,s22,s25,s26,s31,s32,s42,s51,s53,s73,s91,s368]
    ·linarith only [hc,s1,s12,s16,s18,s20,s24,s27,s31,s32,s40,s42,s91,s131]
   ·rcases s144 with s144 | s144
    ·rcases s146 with s146 | s146
     ·linarith only [s3,s4,s5,s14,s21,s34,s74,s110,s144,s146]
     ·rcases s474 with s474 | s474
      ·rcases s98 with s98 | s98
       ·linarith only [s3,s4,s9,s12,s13,s98,s146]
       ·rcases s50 with s50 | s50
        ·linarith only [hc,s5,s14,s20,s21,s24,s32,s34,s44,s50,s74,s91,s98,s110,s144,s146]
        ·rcases s94 with s94 | s94
         ·linarith only [hc,s3,s4,s6,s9,s20,s21,s32,s44,s50,s74,s91,s94,s110,s146,s474]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [hc,s5,s9,s21,s24,s34,s44,s62,s74,s94,s98,s110,s144,s146]
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s6,s9,s12,s14,s20,s21,s23,s24,s34,s44,s51,s62,s74,s110,s144]
           ·rcases s149 with s149 | s149
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s3,s5,s9,s14,s18,s20,s21,s34,s44,s51,s54,s62,s110,s144,s149,s474]
             ·linarith only [hc,s3,s5,s9,s10,s14,s18,s20,s21,s34,s44,s50,s51,s54,s62,s110,s144,s149,s474]
            ·rcases s535 with s535 | s535
             ·linarith only [hc,s9,s18,s21,s25,s44,s50,s94,s110,s146,s149,s474,s535]
             ·rcases s54 with s54 | s54
              ·linarith only [hc,s3,s9,s14,s18,s20,s21,s32,s44,s50,s51,s54,s62,s91,s94,s149,s474]
              ·linarith only [hc,s10,s14,s17,s18,s21,s44,s50,s54,s94,s146,s149,s474,s535]
           ·linarith only [hc,s12,s18,s21,s23,s30,s34,s44,s50,s51,s74,s94,s98,s110,s144,s474]
          ·rcases s149 with s149 | s149
           ·rcases s362 with s362 | s362
            ·linarith only [hc,s5,s9,s14,s21,s34,s44,s62,s110,s144,s149,s362,s474]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s0,s5,s9,s21,s25,s34,s44,s54,s62,s110,s144,s362,s474]
             ·linarith only [hc,s0,s5,s9,s10,s17,s18,s21,s34,s44,s50,s54,s110,s144,s362,s474]
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [s3,s56,s149]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s14,s20,s21,s25,s32,s44,s50,s54,s56,s62,s91,s94,s149,s474]
             ·linarith only [hc,s10,s14,s18,s21,s25,s44,s50,s54,s56,s110,s146,s149,s474]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s9,s14,s20,s21,s25,s32,s44,s50,s54,s62,s91,s94,s149,s474]
             ·linarith only [hc,s14,s18,s21,s44,s50,s54,s56,s94,s98,s146,s149,s474]
      ·rcases s184 with s184 | s184
       ·rcases s98 with s98 | s98
        ·linarith only [s3,s4,s5,s9,s12,s21,s34,s74,s98,s110,s144]
        ·rcases s123 with s123 | s123
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s1,s6,s9,s14,s23,s24,s31,s34,s44,s51,s74,s110,s144,s146,s474]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s8,s12,s13,s21,s24,s34,s61,s74,s98,s110,s144,s146,s474]
           ·linarith only [hc,s3,s4,s12,s14,s20,s21,s23,s24,s32,s44,s51,s61,s98,s110,s123,s474]
           ·rcases s55 with s55 | s55
            ·linarith only [hc,s3,s6,s12,s14,s20,s21,s23,s24,s32,s51,s55,s61,s74,s98,s110,s123,s146,s474]
            ·linarith only [hc,s3,s4,s6,s12,s14,s20,s21,s23,s24,s32,s44,s51,s55,s61,s74,s98,s110,s123]
          ·linarith only [hc,s1,s6,s9,s12,s14,s18,s21,s23,s24,s31,s34,s44,s51,s74,s110,s144]
         ·rcases s183 with s183 | s183
          ·rcases s149 with s149 | s149
           ·rcases s362 with s362 | s362
            ·linarith only [s14,s21,s34,s74,s110,s144,s149,s362]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s5,s12,s21,s24,s34,s61,s74,s98,s110,s144,s149,s362,s474]
             ·linarith only [hc,s0,s5,s9,s12,s18,s20,s21,s24,s25,s34,s44,s61,s110,s144,s362]
             ·rcases s634 with s634 | s634
              ·rcases s54 with s54 | s54
               ·linarith only [hc,s9,s10,s21,s24,s33,s44,s54,s61,s110,s123,s149,s183,s362,s474,s634]
               ·rcases s63 with s63 | s63
                ·rcases s72 with s72 | s72
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s1,s5,s13,s24,s31,s34,s53,s98,s144,s149,s362,s474]
                  ·rcases s60 with s60 | s60
                   ·rcases s100 with s100 | s100
                    ·rcases s55 with s55 | s55
                     ·linarith only [hc,s13,s21,s24,s53,s54,s55,s61,s63,s100,s149,s362,s474,s634]
                     ·rcases s613 with s613 | s613
                      ·linarith only [hc,s8,s21,s44,s53,s55,s61,s63,s72,s100,s110,s149,s613]
                      ·linarith only [hc,s0,s8,s14,s44,s53,s55,s61,s63,s72,s100,s110,s613]
                    ·linarith only [hc,s4,s9,s12,s14,s18,s21,s24,s44,s54,s60,s61,s100,s149,s634]
                   ·rcases s68 with s68 | s68
                    ·linarith only [s60,s68]
                    ·linarith only [hc,s3,s5,s9,s17,s18,s21,s25,s34,s44,s53,s60,s61,s63,s68,s144,s149]
                 ·linarith only [hc,s9,s12,s18,s20,s21,s24,s44,s54,s61,s72,s110,s149,s362,s634]
                ·linarith only [hc,s3,s9,s12,s18,s21,s24,s44,s54,s61,s63,s110,s149,s362,s634]
              ·linarith only [hc,s0,s1,s5,s9,s10,s21,s24,s31,s34,s44,s61,s110,s144,s362,s634]
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s5,s12,s18,s20,s24,s34,s50,s98,s123,s144,s146,s149,s183,s474]
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [s3,s56,s149]
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s1,s6,s20,s23,s24,s31,s32,s34,s44,s51,s56,s74,s91,s110,s144,s146,s149]
              ·rcases s72 with s72 | s72
               ·rcases s55 with s55 | s55
                ·rcases s239 with s239 | s239
                 ·linarith only [s3,s4,s23,s34,s51,s55,s56,s74,s110,s144,s239]
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s3,s4,s6,s8,s20,s21,s32,s50,s53,s74,s91,s110,s146,s239,s474]
                  ·linarith only [hc,s3,s4,s6,s10,s18,s20,s21,s32,s50,s53,s55,s74,s91,s110,s146,s239,s474]
                ·rcases s236 with s236 | s236
                 ·rcases s61 with s61 | s61 | s61
                  ·linarith only [hc,s6,s11,s24,s44,s56,s61,s72,s74,s98,s110,s146,s149]
                  ·linarith only [s20,s24,s56,s61,s72,s110]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s3,s8,s14,s21,s23,s24,s44,s51,s55,s56,s61,s63,s110,s149]
                   ·linarith only [hc,s3,s4,s8,s14,s21,s23,s24,s44,s51,s55,s56,s61,s63,s110,s236]
                 ·linarith only [hc,s1,s6,s8,s10,s18,s21,s24,s31,s34,s55,s74,s110,s144,s146,s149,s236]
               ·linarith only [s20,s56,s72,s110]
              ·linarith only [hc,s1,s8,s12,s14,s17,s18,s23,s31,s33,s44,s50,s51,s56,s110,s123,s149,s183]
             ·rcases s60 with s60 | s60
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s6,s11,s12,s21,s24,s61,s74,s98,s110,s146,s149,s474]
               ·linarith only [hc,s4,s9,s14,s20,s21,s24,s25,s33,s44,s60,s61,s110,s123,s149,s474]
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s4,s9,s18,s23,s24,s33,s34,s44,s51,s56,s60,s61,s74,s110,s123,s144,s146,s183,s474]
                ·rcases s94 with s94 | s94
                 ·linarith only [hc,s4,s5,s6,s9,s18,s21,s24,s33,s56,s60,s61,s94,s123,s146,s183,s474]
                 ·rcases s669 with s669 | s669
                  ·rcases s54 with s54 | s54
                   ·linarith only [hc,s9,s14,s18,s21,s23,s24,s33,s44,s51,s54,s56,s60,s61,s94,s123,s149,s183]
                   ·linarith only [hc,s5,s6,s9,s12,s14,s18,s21,s24,s34,s44,s54,s56,s61,s110,s669]
                  ·linarith only [hc,s4,s6,s9,s14,s18,s23,s24,s35,s44,s51,s60,s61,s94,s98,s110,s149,s669]
                ·linarith only [hc,s12,s14,s18,s23,s33,s44,s50,s51,s56,s61,s98,s110,s123,s149,s183]
              ·rcases s54 with s54 | s54
               ·linarith only [hc,s1,s3,s4,s5,s9,s18,s20,s21,s24,s31,s32,s34,s44,s54,s60,s91,s144,s146]
               ·rcases s84 with s84 | s84
                ·linarith only [hc,s1,s3,s5,s14,s17,s18,s24,s31,s34,s44,s54,s56,s60,s84,s98,s144]
                ·linarith only [hc,s1,s3,s4,s5,s9,s14,s17,s18,s21,s24,s31,s34,s44,s54,s56,s84,s144]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s5,s12,s18,s21,s24,s34,s61,s74,s91,s98,s110,s123,s144,s146,s474]
           ·linarith only [hc,s3,s4,s12,s13,s18,s21,s24,s25,s33,s61,s98,s110,s146,s183,s474]
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s12,s13,s18,s21,s24,s34,s50,s74,s91,s98,s110,s123,s144,s146,s474]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s9,s10,s14,s18,s21,s23,s24,s34,s44,s51,s61,s74,s91,s110,s123,s144,s184]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s3,s4,s6,s9,s18,s21,s32,s50,s53,s74,s91,s110,s123,s146,s183,s474]
              ·rcases s55 with s55 | s55
               ·linarith only [hc,s3,s4,s6,s9,s18,s21,s32,s44,s50,s53,s55,s74,s91,s110,s146,s183,s474]
               ·rcases s77 with s77 | s77
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [hc,s0,s13,s17,s21,s24,s55,s62,s77,s91,s98,s110,s123,s146,s474]
                 ·linarith only [hc,s3,s4,s5,s9,s14,s17,s18,s21,s24,s33,s34,s44,s51,s55,s62,s77,s144,s183,s474]
                 ·rcases s63 with s63 | s63
                  ·rcases s72 with s72 | s72
                   ·rcases s362 with s362 | s362
                    ·linarith only [hc,s8,s14,s21,s44,s50,s53,s55,s63,s72,s77,s110,s362,s474]
                    ·rcases s448 with s448 | s448
                     ·linarith only [hc,s0,s14,s17,s18,s44,s53,s55,s62,s63,s72,s77,s110,s448]
                     ·rcases s568 with s568 | s568
                      ·linarith only [hc,s0,s8,s14,s44,s50,s53,s55,s63,s72,s77,s362,s448,s568]
                      ·linarith only [hc,s8,s21,s44,s53,s55,s62,s63,s72,s77,s110,s448,s568]
                   ·linarith only [hc,s5,s8,s18,s33,s34,s50,s55,s63,s72,s74,s77,s110,s123,s144,s146,s183,s474]
                  ·linarith only [hc,s3,s4,s8,s21,s24,s32,s53,s55,s61,s63,s77,s91,s110,s146,s183,s474]
                ·linarith only [s77,s91,s183]
             ·linarith only [hc,s6,s9,s10,s12,s14,s18,s21,s23,s24,s34,s44,s51,s61,s74,s110,s144]
       ·linarith only [s3,s4,s9,s12,s13,s91,s146,s184]
    ·rcases s60 with s60 | s60
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s1,s6,s12,s20,s23,s24,s27,s31,s32,s40,s42,s44,s51,s74,s91,s110]
      ·rcases s257 with s257 | s257
       ·linarith only [hc,s1,s4,s6,s12,s23,s24,s27,s31,s34,s42,s44,s51,s60,s74,s110,s144,s257]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s6,s12,s14,s18,s20,s21,s23,s24,s27,s32,s35,s44,s51,s60,s61,s91,s110,s257]
        ·linarith only [hc,s0,s4,s9,s14,s20,s21,s23,s24,s30,s44,s51,s60,s61,s110]
        ·rcases s84 with s84 | s84
         ·rcases s104 with s104 | s104
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s6,s12,s14,s18,s20,s21,s23,s24,s27,s32,s35,s44,s50,s51,s60,s91,s110,s257]
           ·rcases s98 with s98 | s98
            ·linarith only [hc,s4,s6,s9,s17,s23,s24,s27,s30,s35,s44,s51,s60,s61,s98,s104,s110,s257]
            ·rcases s395 with s395 | s395
             ·linarith only [hc,s4,s6,s12,s17,s23,s24,s30,s35,s44,s51,s60,s61,s98,s104,s110,s144,s395]
             ·rcases s93 with s93 | s93
              ·linarith only [s1,s4,s6,s8,s13,s20,s23,s24,s31,s32,s35,s51,s60,s91,s93,s104,s110,s144,s395]
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s6,s9,s14,s18,s20,s21,s23,s32,s35,s44,s50,s51,s53,s60,s91,s93,s110,s144]
               ·rcases s72 with s72 | s72
                ·rcases s337 with s337 | s337
                 ·rcases s247 with s247 | s247
                  ·linarith only [hc,s0,s4,s9,s10,s17,s23,s24,s35,s44,s51,s60,s61,s93,s110,s144,s247,s337]
                  ·rcases s92 with s92 | s92
                   ·rcases s634 with s634 | s634
                    ·rcases s535 with s535 | s535
                     ·linarith only [s6,s9,s12,s34,s92,s93,s247,s337,s535]
                     ·rcases s56 with s56 | s56 | s56
                      ·linarith only [s0,s6,s23,s35,s51,s56,s60,s110,s144,s634]
                      ·rcases s54 with s54 | s54
                       ·linarith only [s3,s6,s21,s23,s35,s51,s54,s93,s110,s144,s337,s634]
                       ·linarith only [s0,s1,s4,s6,s8,s24,s25,s35,s43,s54,s56,s60,s72,s84,s110,s144,s634]
                      ·rcases s54 with s54 | s54
                       ·linarith only [s0,s3,s6,s23,s35,s51,s54,s93,s110,s144,s337,s634]
                       ·linarith only [hc,s6,s12,s18,s24,s35,s44,s54,s56,s61,s84,s144,s337,s535,s634]
                    ·linarith only [hc,s0,s1,s9,s10,s18,s21,s31,s34,s44,s50,s53,s92,s93,s247,s337,s634]
                   ·linarith only [hc,s0,s4,s6,s9,s10,s17,s23,s24,s35,s44,s51,s60,s61,s92,s93,s110,s337]
                 ·rcases s149 with s149 | s149
                  ·rcases s146 with s146 | s146
                   ·linarith only [hc,s4,s14,s20,s23,s24,s30,s32,s42,s44,s51,s60,s91,s98,s110,s146,s149]
                   ·rcases s362 with s362 | s362
                    ·linarith only [hc,s1,s9,s10,s14,s18,s21,s31,s44,s50,s53,s110,s146,s149,s362]
                    ·rcases s535 with s535 | s535
                     ·linarith only [hc,s0,s4,s9,s12,s17,s23,s44,s51,s53,s60,s61,s110,s337,s362,s535]
                     ·rcases s150 with s150 | s150
                      ·linarith only [hc,s0,s6,s9,s10,s23,s24,s35,s44,s51,s60,s61,s110,s144,s150,s337,s362,s535]
                      ·rcases s56 with s56 | s56 | s56
                       ·linarith only [s56,s150]
                       ·rcases s63 with s63 | s63
                        ·linarith only [hc,s0,s6,s8,s17,s35,s44,s50,s53,s56,s61,s63,s84,s144,s337,s362]
                        ·linarith only [hc,s0,s6,s8,s12,s35,s44,s50,s53,s56,s61,s63,s84,s144,s150,s337,s362]
                       ·rcases s54 with s54 | s54
                        ·linarith only [hc,s0,s6,s9,s23,s24,s35,s44,s51,s54,s56,s61,s84,s144,s150,s337,s362,s535]
                        ·linarith only [hc,s0,s6,s18,s24,s35,s44,s54,s56,s61,s84,s144,s337,s362,s535]
                  ·linarith only [hc,s4,s6,s9,s10,s14,s23,s24,s35,s42,s44,s51,s60,s61,s93,s110,s144,s149]
                ·linarith only [hc,s0,s4,s9,s14,s18,s20,s23,s44,s50,s51,s53,s60,s72,s98,s110]
          ·linarith only [hc,s1,s6,s12,s17,s20,s23,s24,s27,s32,s40,s42,s44,s51,s60,s61,s74,s84,s91,s104]
         ·linarith only [hc,s0,s1,s4,s6,s9,s14,s21,s23,s24,s31,s32,s35,s40,s51,s60,s84,s91,s144]
      ·linarith only [hc,s0,s1,s6,s9,s12,s18,s23,s24,s31,s32,s40,s42,s44,s51,s74,s91,s110]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s3,s6,s12,s14,s18,s20,s21,s24,s25,s27,s32,s35,s44,s60,s61,s91,s144]
      ·rcases s68 with s68 | s68
       ·linarith only [s60,s68]
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s3,s6,s13,s20,s21,s24,s27,s28,s32,s35,s44,s54,s60,s61,s68,s91,s144]
        ·rcases s72 with s72 | s72
         ·linarith only [hc,s12,s18,s20,s21,s24,s27,s28,s32,s44,s54,s60,s61,s68,s72,s91,s110]
         ·linarith only [hc,s12,s18,s20,s21,s24,s27,s28,s32,s44,s54,s60,s61,s68,s72,s91,s110]
      ·rcases s55 with s55 | s55
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s1,s3,s4,s9,s11,s15,s20,s21,s24,s31,s32,s44,s54,s55,s60,s61,s91]
        ·linarith only [hc,s1,s3,s4,s9,s11,s15,s20,s21,s24,s31,s32,s44,s54,s55,s60,s61,s91]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s3,s6,s11,s15,s19,s20,s23,s24,s27,s32,s35,s44,s51,s55,s60,s61,s91,s110,s144]
        ·rcases s53 with s53 | s53
         ·rcases s72 with s72 | s72
          ·linarith only [hc,s3,s6,s15,s18,s20,s27,s28,s32,s35,s44,s53,s55,s60,s61,s72,s91,s144]
          ·linarith only [hc,s3,s12,s15,s18,s20,s27,s28,s32,s44,s53,s55,s60,s61,s72,s91,s110]
         ·rcases s150 with s150 | s150
          ·rcases s98 with s98 | s98
           ·linarith only [s3,s27,s98,s150]
           ·rcases s72 with s72 | s72
            ·rcases s84 with s84 | s84
             ·rcases s305 with s305 | s305
              ·linarith only [hc,s0,s3,s12,s18,s20,s24,s30,s32,s44,s55,s60,s72,s91,s98,s305]
              ·rcases s100 with s100 | s100
               ·rcases s63 with s63 | s63
                ·linarith only [s0,s3,s8,s55,s60,s63,s100]
                ·linarith only [s0,s3,s8,s20,s24,s32,s44,s53,s55,s60,s61,s63,s84,s91,s100]
               ·linarith only [hc,s3,s12,s18,s24,s30,s44,s55,s60,s61,s84,s98,s100,s150,s305]
             ·linarith only [hc,s1,s3,s18,s21,s24,s25,s31,s42,s43,s44,s55,s72,s84,s98,s150]
            ·linarith only [hc,s0,s3,s12,s18,s20,s24,s30,s32,s44,s55,s60,s61,s72,s91,s98,s110]
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [s56,s150]
           ·rcases s63 with s63 | s63
            ·linarith only [s8,s55,s56,s60,s63,s150]
            ·linarith only [hc,s6,s8,s14,s20,s21,s23,s32,s35,s44,s51,s53,s55,s56,s60,s61,s63,s91,s144,s150]
           ·rcases s450 with s450 | s450
            ·rcases s72 with s72 | s72
             ·rcases s1116 with s1116 | s1116
              ·rcases s184 with s184 | s184
               ·rcases s149 with s149 | s149
                ·rcases s84 with s84 | s84
                 ·rcases s98 with s98 | s98
                  ·linarith only [s27,s98,s149]
                  ·linarith only [hc,s0,s6,s18,s20,s24,s32,s35,s44,s55,s56,s60,s61,s84,s98,s150,s184,s1116]
                 ·linarith only [hc,s1,s13,s18,s21,s24,s27,s31,s42,s44,s55,s56,s72,s84,s149]
                ·rcases s280 with s280 | s280
                 ·linarith only [hc,s6,s9,s11,s12,s13,s18,s24,s35,s44,s55,s72,s149,s280,s1116]
                 ·rcases s65 with s65 | s65
                  ·linarith only [s56,s65]
                  ·linarith only [hc,s4,s6,s11,s13,s21,s24,s35,s44,s53,s55,s56,s61,s65,s149,s280,s1116]
               ·rcases s77 with s77 | s77
                ·linarith only [s56,s77]
                ·linarith only [hc,s6,s9,s11,s13,s18,s27,s33,s35,s44,s55,s61,s72,s77,s91,s184,s1116]
              ·rcases s77 with s77 | s77
               ·linarith only [s56,s77]
               ·rcases s1005 with s1005 | s1005
                ·rcases s184 with s184 | s184
                 ·linarith only [s1,s3,s4,s5,s12,s15,s20,s24,s31,s32,s34,s184,s450,s1005,s1116]
                 ·linarith only [hc,s9,s11,s15,s18,s27,s33,s44,s55,s60,s61,s72,s77,s150,s184,s450]
                ·rcases s305 with s305 | s305
                 ·linarith only [hc,s0,s18,s24,s27,s30,s44,s55,s60,s72,s150,s305,s1005]
                 ·rcases s249 with s249 | s249
                  ·rcases s149 with s149 | s149
                   ·rcases s280 with s280 | s280
                    ·linarith only [hc,s9,s12,s18,s24,s30,s44,s55,s60,s72,s149,s150,s280,s305]
                    ·linarith only [hc,s1,s9,s31,s40,s42,s61,s72,s77,s149,s249,s280]
                   ·rcases s84 with s84 | s84
                    ·linarith only [hc,s6,s9,s14,s17,s18,s24,s35,s44,s55,s56,s61,s84,s144,s149,s1005]
                    ·rcases s63 with s63 | s63
                     ·linarith only [hc,s3,s4,s5,s9,s17,s18,s21,s24,s34,s42,s44,s53,s55,s63,s84,s1116]
                     ·linarith only [hc,s3,s4,s5,s9,s12,s18,s21,s24,s34,s42,s44,s55,s63,s72,s84,s1116]
                  ·linarith only [hc,s1,s14,s18,s23,s24,s31,s40,s42,s44,s51,s55,s56,s77,s150,s249]
             ·linarith only [hc,s6,s12,s15,s18,s20,s24,s27,s35,s44,s55,s60,s61,s72,s110,s144,s150,s450]
            ·linarith only [hc,s3,s6,s15,s18,s20,s23,s32,s35,s44,s51,s53,s55,s56,s61,s91,s144,s150,s450]
        ·linarith only [hc,s3,s12,s15,s18,s20,s23,s24,s27,s32,s44,s51,s55,s60,s61,s91,s110]
  ·rcases s52 with s52 | s52
   ·rcases s144 with s144 | s144
    ·rcases s98 with s98 | s98
     ·linarith only [s3,s4,s5,s9,s12,s18,s22,s34,s52,s74,s98,s144]
     ·rcases s94 with s94 | s94
      ·rcases s368 with s368 | s368 | s368
       ·rcases s263 with s263 | s263
        ·rcases s93 with s93 | s93
         ·rcases s247 with s247 | s247
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s3,s9,s18,s22,s24,s34,s44,s52,s61,s74,s93,s98,s144,s247,s263,s368]
           ·rcases s535 with s535 | s535
            ·linarith only [hc,s3,s9,s18,s20,s22,s33,s34,s44,s52,s61,s74,s91,s93,s144,s247,s263,s368,s535]
            ·linarith only [hc,s3,s9,s18,s20,s22,s24,s34,s44,s52,s61,s74,s93,s144,s247,s263,s368,s535]
           ·linarith only [hc,s3,s4,s9,s10,s14,s19,s22,s24,s44,s52,s61,s74,s98,s247,s263,s368]
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s0,s3,s9,s12,s16,s18,s22,s24,s34,s44,s52,s62,s93,s144,s247,s368]
           ·rcases s73 with s73 | s73
            ·linarith only [hc,s6,s9,s16,s18,s20,s24,s33,s34,s44,s52,s62,s73,s91,s93,s144,s247,s368]
            ·linarith only [hc,s3,s6,s9,s10,s19,s22,s24,s33,s44,s52,s62,s73,s74,s91,s93,s94,s263,s368]
           ·linarith only [hc,s0,s3,s6,s12,s16,s18,s19,s22,s24,s44,s52,s62,s74,s93,s368]
         ·linarith only [s14,s93,s94]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s3,s5,s9,s14,s18,s22,s24,s34,s44,s52,s61,s94,s98,s144,s263,s368]
         ·linarith only [hc,s3,s9,s14,s18,s20,s22,s24,s44,s52,s61,s94,s98,s263,s368]
         ·linarith only [hc,s3,s9,s10,s14,s18,s22,s24,s44,s52,s61,s94,s98,s263,s368]
       ·linarith only [s3,s4,s6,s18,s23,s34,s52,s74,s94,s144,s368]
       ·rcases s62 with s62 | s62 | s62
        ·linarith only [hc,s3,s5,s9,s14,s18,s21,s22,s24,s34,s52,s62,s74,s94,s98,s144,s368]
        ·rcases s535 with s535 | s535
         ·linarith only [hc,s3,s5,s9,s14,s16,s18,s21,s22,s29,s33,s34,s42,s52,s62,s91,s144,s368,s535]
         ·linarith only [hc,s3,s5,s9,s14,s18,s20,s21,s22,s24,s34,s52,s62,s74,s144,s368,s535]
        ·linarith only [hc,s3,s5,s14,s18,s21,s22,s24,s25,s29,s34,s52,s62,s98,s144,s368]
      ·rcases s93 with s93 | s93
       ·linarith only [s13,s93,s94]
       ·rcases s73 with s73 | s73
        ·rcases s72 with s72 | s72
         ·rcases s77 with s77 | s77
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s34,s44,s52,s62,s72,s77,s94,s98,s144]
           ·rcases s368 with s368 | s368 | s368
            ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s22,s24,s33,s34,s44,s52,s62,s91,s94,s144,s368]
            ·linarith only [hc,s0,s5,s9,s14,s18,s20,s23,s24,s33,s34,s44,s52,s62,s91,s94,s144,s368]
            ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s21,s22,s24,s33,s34,s52,s62,s91,s94,s144,s368]
           ·rcases s368 with s368 | s368 | s368
            ·linarith only [hc,s0,s3,s14,s18,s22,s24,s44,s52,s62,s94,s98,s368]
            ·linarith only [hc,s9,s12,s14,s18,s21,s23,s24,s34,s44,s52,s62,s74,s94,s144,s368]
            ·linarith only [hc,s3,s5,s14,s17,s18,s21,s22,s24,s34,s52,s62,s72,s77,s94,s144,s368]
          ·rcases s368 with s368 | s368 | s368
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s0,s1,s5,s14,s24,s34,s40,s44,s50,s73,s77,s94,s144,s368]
            ·linarith only [hc,s0,s1,s3,s14,s18,s22,s40,s44,s50,s52,s77,s94,s368]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s9,s14,s18,s21,s23,s24,s33,s34,s44,s52,s61,s74,s77,s91,s94,s144,s368]
            ·linarith only [hc,s9,s14,s18,s20,s21,s23,s24,s33,s34,s44,s52,s61,s74,s91,s94,s144,s368]
            ·linarith only [hc,s9,s10,s14,s18,s21,s23,s24,s33,s34,s44,s52,s61,s74,s77,s91,s94,s144,s368]
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s0,s5,s9,s14,s21,s24,s33,s34,s50,s73,s77,s91,s94,s144,s368]
            ·linarith only [hc,s0,s1,s3,s14,s18,s22,s23,s40,s50,s52,s77,s94,s368]
         ·rcases s54 with s54 | s54
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s5,s9,s14,s21,s23,s24,s34,s44,s52,s54,s61,s94,s98,s144]
           ·rcases s368 with s368 | s368 | s368
            ·linarith only [hc,s0,s3,s9,s14,s18,s20,s22,s24,s33,s44,s52,s54,s61,s91,s94,s368]
            ·linarith only [hc,s9,s14,s18,s20,s21,s23,s24,s33,s34,s44,s52,s61,s74,s91,s94,s144,s368]
            ·linarith only [hc,s0,s3,s5,s9,s14,s20,s21,s22,s24,s33,s34,s52,s54,s61,s91,s94,s144,s368]
           ·rcases s368 with s368 | s368 | s368
            ·linarith only [hc,s0,s3,s9,s10,s14,s18,s22,s24,s33,s44,s52,s54,s61,s72,s91,s94,s368]
            ·linarith only [hc,s9,s14,s18,s20,s21,s23,s24,s33,s34,s44,s52,s61,s72,s74,s91,s94,s144,s368]
            ·linarith only [hc,s0,s3,s5,s9,s10,s14,s21,s22,s24,s33,s34,s52,s54,s61,s72,s91,s93,s144,s368]
          ·linarith only [hc,s0,s1,s5,s10,s18,s30,s31,s33,s34,s42,s44,s54,s72,s73,s91,s94,s98,s144]
        ·rcases s368 with s368 | s368 | s368
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s34,s44,s52,s61,s94,s98,s144,s368]
          ·linarith only [hc,s0,s3,s9,s10,s14,s18,s22,s24,s44,s52,s61,s73,s94,s98,s368]
          ·linarith only [hc,s0,s3,s9,s10,s14,s18,s22,s24,s44,s52,s61,s94,s98,s368]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s9,s14,s18,s21,s23,s24,s34,s44,s52,s61,s74,s94,s98,s144,s368]
          ·linarith only [hc,s9,s14,s18,s20,s21,s23,s24,s34,s44,s52,s61,s74,s94,s98,s144,s368]
          ·linarith only [hc,s9,s10,s14,s18,s21,s23,s24,s34,s44,s52,s61,s74,s94,s98,s144,s368]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s21,s22,s24,s30,s34,s52,s61,s94,s144,s368]
          ·linarith only [hc,s0,s3,s5,s9,s10,s14,s18,s21,s22,s24,s33,s34,s52,s61,s73,s91,s94,s144,s368]
          ·linarith only [hc,s0,s1,s3,s5,s9,s10,s14,s18,s21,s22,s24,s31,s34,s52,s61,s94,s144,s368]
    ·rcases s60 with s60 | s60
     ·rcases s73 with s73 | s73
      ·rcases s77 with s77 | s77
       ·rcases s368 with s368 | s368 | s368
        ·rcases s147 with s147 | s147
         ·linarith only [s6,s11,s26,s35,s144,s147]
         ·rcases s98 with s98 | s98
          ·linarith only [s9,s16,s17,s77,s98]
          ·rcases s395 with s395 | s395
           ·linarith only [hc,s1,s12,s17,s19,s24,s25,s30,s43,s44,s77,s98,s147,s368,s395]
           ·rcases s56 with s56 | s56 | s56
            ·rcases s451 with s451 | s451
             ·rcases s156 with s156 | s156
              ·linarith only [s3,s6,s18,s22,s35,s52,s56,s98,s144,s156,s451]
              ·rcases s75 with s75 | s75
               ·rcases s86 with s86 | s86
                ·linarith only [hc,s1,s3,s19,s40,s42,s44,s56,s73,s86,s147,s156,s368,s395,s451]
                ·linarith only [hc,s1,s3,s9,s19,s42,s43,s44,s56,s75,s86,s147,s156,s368,s451]
               ·linarith only [hc,s1,s3,s9,s10,s19,s42,s43,s44,s56,s75,s147,s156,s368,s451]
             ·rcases s62 with s62 | s62 | s62
              ·rcases s131 with s131 | s131
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s0,s3,s6,s9,s14,s22,s24,s35,s44,s51,s62,s131,s144,s368,s451]
                ·linarith only [hc,s0,s3,s9,s14,s18,s22,s24,s25,s44,s51,s62,s131,s368,s451]
                ·linarith only [hc,s0,s3,s6,s18,s22,s24,s30,s35,s44,s51,s52,s62,s131,s144,s368,s451]
               ·linarith only [hc,s0,s9,s11,s15,s16,s18,s24,s62,s131,s451]
              ·rcases s131 with s131 | s131
               ·linarith only [hc,s0,s6,s9,s14,s18,s20,s24,s33,s35,s44,s52,s62,s73,s91,s131,s144,s368]
               ·linarith only [hc,s0,s1,s9,s15,s16,s18,s19,s40,s44,s52,s62,s73,s131,s368,s451]
              ·linarith only [hc,s0,s3,s6,s8,s14,s18,s19,s22,s24,s30,s35,s44,s52,s62,s144,s368]
            ·rcases s62 with s62 | s62 | s62
             ·rcases s131 with s131 | s131
              ·linarith only [hc,s0,s3,s6,s14,s18,s22,s24,s30,s35,s44,s52,s56,s62,s131,s144,s368]
              ·linarith only [hc,s0,s11,s15,s24,s56,s62,s131,s147,s395]
             ·rcases s131 with s131 | s131
              ·linarith only [hc,s0,s6,s14,s18,s20,s24,s33,s35,s44,s52,s56,s62,s73,s91,s131,s144,s368]
              ·linarith only [hc,s0,s11,s15,s18,s20,s24,s52,s56,s62,s131,s147,s395]
             ·linarith only [hc,s0,s3,s6,s8,s14,s18,s19,s22,s24,s30,s35,s44,s52,s62,s144,s368]
            ·linarith only [s56,s77]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s6,s9,s11,s15,s18,s23,s24,s42,s44,s52,s62,s74,s368]
         ·linarith only [hc,s0,s1,s6,s9,s15,s18,s20,s23,s24,s40,s42,s44,s52,s62,s74,s368]
         ·linarith only [hc,s0,s6,s9,s15,s17,s18,s23,s24,s42,s44,s52,s62,s74,s77,s368]
        ·rcases s56 with s56 | s56 | s56
         ·rcases s81 with s81 | s81
          ·rcases s98 with s98 | s98
           ·linarith only [s9,s16,s17,s77,s98]
           ·rcases s75 with s75 | s75
            ·rcases s50 with s50 | s50
             ·linarith only [hc,s0,s3,s9,s10,s15,s16,s18,s21,s22,s25,s42,s50,s52,s75,s81,s368]
             ·linarith only [hc,s0,s3,s9,s10,s14,s18,s19,s21,s22,s25,s50,s52,s75,s81,s98,s368]
            ·rcases s395 with s395 | s395
             ·linarith only [hc,s1,s3,s12,s15,s19,s21,s24,s29,s43,s56,s60,s98,s368,s395]
             ·rcases s72 with s72 | s72
              ·rcases s143 with s143 | s143
               ·linarith only [hc,s0,s1,s3,s9,s10,s14,s16,s18,s22,s43,s52,s75,s143,s368]
               ·rcases s362 with s362 | s362
                ·rcases s604 with s604 | s604
                 ·linarith only [hc,s1,s3,s10,s16,s18,s21,s31,s32,s42,s56,s75,s81,s98,s143,s368,s395,s604]
                 ·rcases s725 with s725 | s725
                  ·linarith only [hc,s3,s9,s10,s16,s21,s25,s32,s42,s56,s75,s98,s143,s362,s368,s725]
                  ·rcases s535 with s535 | s535
                   ·linarith only [hc,s0,s9,s18,s25,s33,s42,s56,s60,s72,s77,s143,s362,s368,s535,s725]
                   ·rcases s62 with s62 | s62 | s62
                    ·linarith only [hc,s0,s9,s10,s15,s16,s18,s21,s25,s62,s75,s143,s368,s535]
                    ·linarith only [hc,s0,s9,s10,s14,s18,s19,s21,s24,s33,s52,s62,s72,s81,s143,s368,s604]
                    ·linarith only [hc,s0,s15,s18,s21,s24,s25,s33,s42,s62,s72,s77,s143,s368,s725]
                ·linarith only [hc,s0,s1,s6,s9,s10,s13,s18,s23,s25,s35,s43,s52,s75,s144,s362,s368]
              ·linarith only [hc,s0,s1,s3,s9,s10,s14,s16,s18,s22,s43,s52,s72,s75,s81,s368]
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s1,s3,s15,s16,s18,s21,s24,s40,s56,s62,s73,s77,s81,s368]
           ·rcases s131 with s131 | s131
            ·linarith only [hc,s3,s9,s14,s18,s20,s21,s24,s25,s42,s52,s56,s62,s73,s131,s368]
            ·linarith only [hc,s0,s1,s9,s15,s16,s18,s21,s40,s42,s52,s62,s73,s77,s81,s131,s368]
           ·linarith only [hc,s1,s3,s15,s18,s21,s24,s25,s40,s42,s56,s62,s73,s77,s81,s368]
         ·rcases s62 with s62 | s62 | s62
          ·rcases s131 with s131 | s131
           ·linarith only [hc,s0,s3,s15,s18,s21,s22,s24,s25,s30,s52,s56,s62,s131,s368]
           ·linarith only [hc,s0,s1,s15,s24,s26,s43,s56,s62,s131]
          ·linarith only [hc,s15,s18,s20,s21,s24,s25,s26,s42,s52,s56,s62,s73,s368]
          ·rcases s131 with s131 | s131
           ·linarith only [hc,s14,s16,s18,s21,s24,s25,s30,s42,s56,s62,s131,s368]
           ·linarith only [hc,s0,s1,s15,s16,s18,s21,s24,s43,s56,s62,s131]
         ·linarith only [s56,s77]
       ·rcases s368 with s368 | s368 | s368
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s1,s15,s24,s26,s40,s44,s62,s73,s77,s368]
         ·rcases s131 with s131 | s131
          ·linarith only [hc,s0,s6,s9,s14,s18,s20,s24,s33,s35,s44,s52,s62,s73,s91,s131,s144,s368]
          ·linarith only [hc,s0,s1,s9,s15,s16,s18,s40,s42,s44,s52,s62,s73,s77,s131,s368]
         ·linarith only [s8,s24,s62,s73,s77,s368]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s6,s9,s11,s15,s18,s23,s24,s33,s44,s52,s62,s74,s77,s91,s368]
         ·linarith only [hc,s0,s1,s6,s9,s15,s18,s20,s23,s24,s40,s42,s44,s52,s62,s74,s368]
         ·linarith only [hc,s0,s1,s6,s9,s15,s18,s23,s24,s40,s42,s44,s52,s62,s74,s77,s368]
        ·rcases s151 with s151 | s151
         ·linarith only [hc,s1,s9,s11,s15,s21,s24,s26,s33,s40,s73,s77,s91,s151,s368]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [s62,s151]
          ·linarith only [hc,s6,s9,s14,s18,s20,s21,s24,s25,s33,s35,s52,s62,s73,s91,s144,s151,s368]
          ·linarith only [hc,s6,s14,s18,s21,s23,s24,s25,s33,s35,s42,s52,s62,s77,s91,s144,s151,s368]
      ·rcases s368 with s368 | s368 | s368
       ·rcases s75 with s75 | s75
        ·rcases s131 with s131 | s131
         ·rcases s61 with s61 | s61 | s61
          ·rcases s94 with s94 | s94
           ·linarith only [hc,s3,s6,s9,s10,s14,s18,s22,s30,s35,s44,s52,s61,s73,s75,s94,s131,s144,s368]
           ·linarith only [hc,s0,s3,s9,s14,s18,s22,s25,s33,s44,s52,s61,s75,s91,s94,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s14,s18,s19,s22,s30,s35,s44,s52,s61,s73,s75,s144,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s14,s18,s19,s22,s24,s30,s35,s44,s52,s61,s144,s368]
         ·linarith only [hc,s0,s1,s3,s9,s10,s14,s15,s16,s18,s22,s43,s52,s73,s75,s131,s368]
        ·rcases s131 with s131 | s131
         ·rcases s61 with s61 | s61 | s61
          ·rcases s94 with s94 | s94
           ·linarith only [hc,s3,s6,s9,s10,s14,s18,s22,s30,s35,s44,s52,s61,s75,s94,s131,s144,s368]
           ·linarith only [hc,s0,s3,s9,s10,s14,s18,s22,s25,s30,s44,s52,s61,s75,s94,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s14,s18,s19,s22,s30,s35,s44,s52,s61,s73,s75,s144,s368]
          ·linarith only [hc,s0,s3,s6,s9,s10,s14,s18,s19,s22,s30,s35,s44,s52,s61,s75,s144,s368]
         ·linarith only [hc,s0,s1,s3,s9,s10,s14,s15,s16,s18,s22,s43,s52,s75,s131,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s6,s9,s11,s15,s18,s23,s24,s27,s44,s52,s61,s74,s368]
        ·linarith only [hc,s6,s9,s14,s18,s19,s20,s21,s23,s24,s33,s35,s44,s52,s61,s91,s144,s368]
        ·rcases s56 with s56 | s56 | s56
         ·linarith only [hc,s0,s6,s9,s10,s14,s18,s23,s24,s42,s44,s52,s56,s60,s61,s74,s368]
         ·linarith only [hc,s0,s6,s10,s15,s17,s18,s23,s24,s42,s44,s52,s56,s61,s74,s368]
         ·linarith only [hc,s0,s6,s9,s15,s18,s23,s24,s30,s44,s52,s56,s61,s74,s368]
       ·rcases s136 with s136 | s136
        ·linarith only [hc,s1,s9,s11,s13,s19,s21,s24,s26,s32,s40,s42,s91,s136,s368]
        ·rcases s151 with s151 | s151
         ·rcases s86 with s86 | s86
          ·linarith only [hc,s1,s9,s10,s11,s15,s18,s21,s25,s33,s40,s73,s86,s136,s151,s368]
          ·rcases s77 with s77 | s77
           ·rcases s89 with s89 | s89
            ·rcases s81 with s81 | s81
             ·rcases s474 with s474 | s474
              ·rcases s56 with s56 | s56 | s56
               ·rcases s249 with s249 | s249
                ·rcases s72 with s72 | s72
                 ·rcases s94 with s94 | s94
                  ·rcases s156 with s156 | s156
                   ·linarith only [hc,s3,s9,s14,s18,s21,s22,s24,s30,s52,s56,s94,s151,s156,s368]
                   ·rcases s1005 with s1005 | s1005
                    ·rcases s2133 with s2133 | s2133
                     ·linarith only [s32,s72,s89,s156,s368,s474,s1005,s2133]
                     ·linarith only [s9,s11,s33,s72,s77,s89,s156,s249,s368,s2133]
                    ·linarith only [hc,s0,s9,s21,s24,s26,s42,s151,s156,s249,s368,s1005]
                  ·linarith only [hc,s0,s9,s18,s23,s24,s25,s30,s52,s72,s77,s94,s151,s249,s368]
                 ·linarith only [hc,s0,s3,s9,s16,s18,s22,s29,s33,s42,s52,s72,s77,s81,s136,s151,s249,s368]
                ·rcases s156 with s156 | s156
                 ·linarith only [hc,s0,s3,s9,s14,s18,s21,s22,s24,s25,s52,s151,s156,s249,s368]
                 ·linarith only [hc,s0,s9,s11,s15,s16,s18,s21,s24,s151,s156,s249,s368]
               ·rcases s156 with s156 | s156
                ·linarith only [hc,s0,s3,s14,s15,s18,s21,s22,s24,s30,s52,s56,s151,s156,s368]
                ·linarith only [hc,s0,s11,s15,s21,s26,s56,s151,s156,s368,s474]
               ·linarith only [s56,s77]
              ·linarith only [hc,s1,s15,s17,s21,s24,s25,s26,s29,s31,s42,s77,s151,s368,s474]
             ·linarith only [s77,s81,s86]
            ·linarith only [hc,s0,s9,s11,s15,s24,s26,s42,s89,s151]
           ·linarith only [s77,s86]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [s62,s151]
          ·linarith only [hc,s6,s9,s10,s14,s18,s20,s21,s24,s25,s33,s35,s52,s62,s73,s91,s144,s151,s368]
          ·linarith only [hc,s6,s9,s14,s18,s21,s23,s24,s25,s35,s42,s52,s62,s144,s151,s368]
     ·rcases s65 with s65 | s65
      ·rcases s63 with s63 | s63
       ·linarith only [hc,s0,s1,s3,s8,s11,s17,s18,s23,s24,s42,s43,s44,s52,s60,s63,s65]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s8,s11,s15,s17,s18,s23,s24,s44,s52,s60,s61,s63,s65]
        ·linarith only [hc,s0,s3,s8,s11,s15,s17,s18,s20,s23,s24,s44,s52,s60,s61,s63,s65]
        ·linarith only [hc,s0,s3,s8,s11,s15,s17,s18,s23,s24,s44,s52,s60,s61,s63,s65]
      ·rcases s54 with s54 | s54
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s9,s11,s15,s18,s23,s24,s27,s44,s52,s54,s60,s61]
        ·linarith only [hc,s3,s9,s11,s15,s18,s19,s20,s23,s24,s33,s44,s52,s54,s60,s61,s91]
        ·linarith only [hc,s0,s3,s9,s10,s11,s15,s18,s23,s24,s44,s52,s54,s60,s61,s65]
       ·rcases s368 with s368 | s368 | s368
        ·linarith only [hc,s1,s3,s10,s11,s12,s18,s24,s30,s31,s43,s44,s54,s60,s65,s368]
        ·linarith only [hc,s1,s3,s9,s10,s11,s13,s18,s23,s24,s31,s42,s44,s52,s54,s60,s368]
        ·linarith only [hc,s0,s1,s3,s11,s12,s15,s18,s23,s24,s30,s31,s52,s54,s60,s65,s368]
   ·rcases s144 with s144 | s144
    ·rcases s73 with s73 | s73
     ·rcases s55 with s55 | s55
      ·rcases s77 with s77 | s77
       ·rcases s72 with s72 | s72
        ·rcases s368 with s368 | s368 | s368
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s34,s44,s52,s55,s62,s74,s77,s144,s368]
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s24,s25,s33,s34,s44,s52,s62,s73,s91,s144,s368]
          ·linarith only [hc,s0,s3,s5,s14,s18,s19,s22,s24,s25,s34,s44,s52,s55,s62,s77,s144,s368]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [s24,s34,s62,s72,s74,s77,s144,s368]
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s24,s33,s34,s44,s52,s54,s62,s72,s77,s91,s144,s368]
           ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s24,s33,s34,s44,s52,s54,s62,s72,s74,s91,s144,s368]
          ·rcases s634 with s634 | s634
           ·rcases s1313 with s1313 | s1313
            ·linarith only [s4,s5,s6,s23,s24,s34,s52,s55,s62,s72,s74,s77,s144,s368,s1313]
            ·rcases s54 with s54 | s54
             ·rcases s93 with s93 | s93
              ·linarith only [hc,s3,s4,s5,s21,s23,s24,s34,s44,s52,s54,s62,s93,s144,s368,s1313]
              ·linarith only [hc,s3,s14,s21,s23,s24,s44,s52,s54,s55,s62,s72,s77,s93,s368,s634]
             ·rcases s93 with s93 | s93
              ·linarith only [hc,s3,s4,s5,s21,s23,s24,s34,s44,s52,s54,s55,s62,s93,s144,s368,s1313]
              ·linarith only [hc,s3,s14,s21,s23,s24,s44,s52,s54,s55,s62,s72,s77,s93,s368,s634]
           ·linarith only [hc,s3,s5,s14,s21,s23,s24,s34,s44,s52,s55,s62,s72,s74,s77,s144,s368,s634]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s3,s5,s9,s14,s18,s21,s22,s24,s30,s34,s52,s61,s72,s74,s77,s144,s368]
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s21,s22,s24,s25,s33,s34,s52,s61,s91,s144,s368]
          ·linarith only [hc,s3,s5,s9,s10,s14,s18,s21,s22,s23,s24,s25,s34,s42,s52,s61,s144,s368]
        ·rcases s368 with s368 | s368 | s368
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s34,s44,s52,s55,s62,s74,s77,s144,s368]
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s24,s25,s33,s34,s44,s52,s62,s73,s91,s144,s368]
          ·linarith only [hc,s0,s3,s5,s14,s18,s19,s22,s24,s25,s34,s44,s52,s55,s62,s77,s144,s368]
         ·linarith only [s20,s72,s77,s368]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s3,s5,s9,s14,s18,s21,s22,s24,s33,s34,s52,s61,s72,s73,s74,s77,s91,s144,s368]
          ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s21,s22,s24,s25,s33,s34,s52,s61,s91,s144,s368]
          ·linarith only [hc,s3,s5,s9,s10,s14,s18,s20,s21,s22,s24,s25,s33,s34,s52,s61,s72,s91,s144,s368]
       ·rcases s62 with s62 | s62 | s62
        ·linarith only [s24,s34,s62,s73,s74,s77,s144]
        ·rcases s368 with s368 | s368 | s368
         ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s24,s25,s33,s34,s44,s52,s62,s73,s91,s144,s368]
         ·rcases s1955 with s1955 | s1955
          ·linarith only [s3,s4,s20,s52,s62,s1955]
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s3,s5,s9,s14,s18,s21,s23,s24,s33,s34,s44,s52,s54,s77,s91,s144,s368,s1955]
           ·linarith only [hc,s3,s5,s9,s10,s14,s18,s21,s23,s33,s34,s44,s52,s54,s55,s77,s91,s144,s368,s1955]
         ·linarith only [hc,s3,s5,s9,s14,s18,s20,s21,s22,s23,s24,s25,s33,s34,s52,s62,s91,s144,s368]
        ·rcases s368 with s368 | s368 | s368
         ·linarith only [s8,s24,s62,s73,s77,s368]
         ·rcases s93 with s93 | s93
          ·linarith only [hc,s3,s4,s5,s9,s13,s18,s23,s24,s33,s34,s44,s52,s62,s77,s91,s93,s144,s368]
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s3,s5,s9,s14,s21,s23,s24,s33,s34,s44,s52,s54,s62,s77,s91,s93,s144,s368]
           ·linarith only [hc,s5,s9,s10,s14,s21,s33,s34,s44,s54,s55,s62,s73,s77,s91,s93,s144,s368]
         ·linarith only [hc,s3,s5,s9,s14,s18,s21,s22,s23,s24,s25,s33,s34,s52,s62,s77,s91,s144,s368]
      ·rcases s368 with s368 | s368 | s368
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s5,s9,s10,s18,s22,s24,s30,s34,s44,s52,s55,s61,s74,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s18,s22,s30,s33,s34,s44,s52,s55,s61,s73,s74,s91,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s12,s18,s22,s24,s30,s34,s44,s52,s55,s61,s144,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s3,s4,s5,s9,s12,s14,s21,s24,s34,s44,s61,s74,s144,s368]
        ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s21,s33,s34,s44,s55,s61,s73,s74,s91,s144,s368]
        ·rcases s614 with s614 | s614
         ·rcases s72 with s72 | s72
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s6,s9,s12,s14,s18,s21,s24,s34,s44,s55,s62,s72,s74,s144,s368]
           ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s24,s33,s34,s44,s52,s55,s62,s72,s74,s91,s144,s368]
           ·rcases s77 with s77 | s77
            ·rcases s340 with s340 | s340
             ·linarith only [s3,s4,s14,s21,s34,s74,s144,s340,s368]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s6,s9,s18,s21,s34,s44,s53,s55,s62,s72,s74,s144,s340,s368]
              ·rcases s149 with s149 | s149
               ·rcases s613 with s613 | s613
                ·linarith only [hc,s13,s21,s24,s44,s53,s55,s62,s72,s77,s149,s368,s613]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s3,s8,s14,s23,s44,s52,s53,s55,s61,s63,s77,s368,s613]
                 ·linarith only [hc,s0,s3,s5,s8,s14,s23,s34,s44,s52,s53,s55,s61,s63,s77,s144,s613,s614]
               ·rcases s239 with s239 | s239
                ·linarith only [s1,s3,s4,s5,s13,s17,s23,s24,s31,s34,s52,s55,s62,s72,s77,s144,s239,s368]
                ·linarith only [hc,s8,s10,s14,s18,s21,s44,s53,s55,s62,s149,s239,s368]
            ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s33,s34,s44,s55,s62,s72,s74,s77,s91,s144,s368]
          ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s33,s34,s44,s55,s61,s72,s73,s74,s91,s144,s368]
         ·linarith only [hc,s0,s3,s5,s9,s10,s14,s21,s23,s24,s34,s44,s52,s55,s61,s74,s144,s614]
       ·linarith only [hc,s1,s3,s4,s5,s9,s10,s17,s18,s21,s22,s24,s31,s34,s42,s52,s55,s144,s368]
     ·rcases s55 with s55 | s55
      ·rcases s368 with s368 | s368 | s368
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s30,s34,s44,s52,s61,s74,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s14,s18,s22,s24,s25,s34,s44,s52,s55,s61,s73,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s14,s18,s22,s24,s25,s34,s44,s52,s55,s61,s144,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s3,s4,s5,s9,s12,s14,s21,s24,s34,s44,s61,s74,s144,s368]
        ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s21,s24,s25,s33,s34,s44,s61,s91,s144,s368]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s3,s4,s5,s9,s12,s14,s21,s24,s34,s44,s62,s74,s144,s368]
         ·rcases s50 with s50 | s50
          ·linarith only [hc,s5,s6,s9,s12,s14,s21,s24,s34,s44,s50,s74,s144,s368]
          ·rcases s340 with s340 | s340
           ·linarith only [s3,s4,s14,s21,s34,s74,s144,s340,s368]
           ·rcases s54 with s54 | s54
            ·linarith only [hc,s3,s5,s9,s18,s20,s21,s23,s24,s33,s34,s44,s52,s54,s62,s91,s144,s340,s368]
            ·linarith only [hc,s3,s5,s9,s10,s18,s21,s23,s33,s34,s44,s50,s52,s54,s62,s74,s91,s144,s340,s368]
         ·rcases s149 with s149 | s149
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s3,s5,s9,s14,s21,s23,s24,s34,s44,s52,s54,s55,s61,s62,s144,s149,s368]
           ·linarith only [hc,s3,s5,s9,s14,s21,s23,s24,s34,s44,s52,s54,s55,s61,s62,s144,s149,s368]
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s3,s4,s5,s9,s12,s14,s21,s24,s34,s44,s50,s74,s144,s368]
           ·rcases s340 with s340 | s340
            ·linarith only [s3,s4,s14,s21,s34,s74,s144,s340,s368]
            ·rcases s249 with s249 | s249
             ·linarith only [hc,s3,s4,s5,s9,s21,s23,s24,s25,s34,s44,s52,s55,s61,s144,s249,s340,s368]
             ·rcases s95 with s95 | s95
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [s3,s56,s149]
               ·rcases s1313 with s1313 | s1313
                ·linarith only [hc,s4,s5,s13,s23,s34,s44,s50,s52,s55,s56,s74,s95,s144,s340,s368,s1313]
                ·rcases s54 with s54 | s54
                 ·linarith only [hc,s3,s5,s10,s13,s18,s23,s24,s34,s44,s52,s54,s56,s61,s144,s149,s340,s1313]
                 ·linarith only [hc,s3,s5,s8,s10,s18,s21,s24,s34,s44,s54,s55,s61,s144,s149,s340,s1313]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s3,s5,s9,s18,s21,s23,s24,s34,s44,s52,s54,s56,s61,s144,s249,s340,s368]
                ·linarith only [hc,s3,s5,s18,s23,s34,s44,s50,s52,s54,s56,s61,s95,s144,s149,s249,s340]
              ·linarith only [hc,s3,s4,s5,s14,s21,s23,s24,s25,s34,s44,s52,s55,s61,s95,s144,s249,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s3,s5,s9,s14,s15,s18,s21,s22,s24,s30,s34,s52,s61,s74,s144,s368]
        ·linarith only [hc,s3,s5,s9,s10,s14,s18,s20,s21,s22,s24,s25,s33,s34,s52,s61,s73,s91,s144,s368]
        ·linarith only [hc,s3,s5,s9,s10,s14,s18,s21,s22,s23,s24,s25,s34,s42,s52,s61,s144,s368]
      ·rcases s368 with s368 | s368 | s368
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s5,s9,s14,s18,s22,s24,s30,s34,s44,s52,s61,s74,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s18,s19,s22,s30,s33,s34,s44,s52,s55,s61,s73,s91,s144,s368]
        ·linarith only [hc,s0,s3,s5,s9,s10,s12,s18,s22,s24,s30,s34,s44,s52,s55,s61,s144,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s3,s4,s5,s9,s12,s14,s21,s24,s34,s44,s61,s74,s144,s368]
        ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s20,s21,s25,s33,s34,s44,s55,s61,s91,s144,s368]
        ·rcases s614 with s614 | s614
         ·rcases s72 with s72 | s72
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s6,s9,s12,s14,s18,s21,s24,s34,s44,s55,s62,s72,s74,s144,s368]
           ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s24,s33,s34,s44,s52,s55,s62,s72,s74,s91,s144,s368]
           ·rcases s77 with s77 | s77
            ·rcases s340 with s340 | s340
             ·linarith only [s3,s4,s14,s21,s34,s74,s144,s340,s368]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s6,s9,s18,s21,s34,s44,s53,s55,s62,s72,s74,s144,s340,s368]
              ·rcases s149 with s149 | s149
               ·rcases s613 with s613 | s613
                ·linarith only [hc,s13,s21,s24,s44,s53,s55,s62,s72,s77,s149,s368,s613]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s3,s8,s14,s23,s44,s52,s53,s55,s61,s63,s77,s368,s613]
                 ·linarith only [hc,s0,s3,s5,s8,s14,s23,s34,s44,s52,s53,s55,s61,s63,s77,s144,s613,s614]
               ·rcases s239 with s239 | s239
                ·linarith only [s1,s3,s4,s5,s13,s17,s23,s24,s31,s34,s52,s55,s62,s72,s77,s144,s239,s368]
                ·linarith only [hc,s8,s10,s14,s18,s21,s44,s53,s55,s61,s149,s239,s368]
            ·linarith only [hc,s3,s4,s5,s9,s10,s14,s18,s33,s34,s44,s55,s62,s72,s74,s77,s91,s144,s368]
          ·linarith only [hc,s3,s4,s9,s12,s14,s18,s20,s21,s33,s34,s44,s55,s61,s72,s74,s91,s144,s368]
         ·linarith only [hc,s0,s3,s5,s9,s10,s14,s21,s23,s24,s34,s44,s52,s55,s61,s74,s144,s614]
       ·linarith only [hc,s1,s3,s5,s9,s10,s18,s21,s22,s23,s24,s25,s31,s34,s42,s52,s55,s144,s368]
    ·rcases s60 with s60 | s60
     ·rcases s73 with s73 | s73
      ·rcases s77 with s77 | s77
       ·rcases s368 with s368 | s368 | s368
        ·rcases s156 with s156 | s156
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [hc,s0,s3,s9,s14,s18,s22,s24,s25,s30,s44,s52,s62,s156,s368]
          ·linarith only [hc,s0,s3,s9,s14,s18,s20,s24,s25,s42,s44,s52,s62,s73,s156,s368]
          ·linarith only [hc,s0,s3,s9,s14,s18,s19,s22,s24,s25,s30,s44,s52,s62,s368]
         ·rcases s61 with s61 | s61 | s61
          ·rcases s75 with s75 | s75
           ·rcases s86 with s86 | s86
            ·linarith only [hc,s0,s1,s15,s16,s18,s40,s44,s61,s73,s86,s156,s368]
            ·linarith only [hc,s0,s1,s9,s15,s16,s18,s43,s44,s75,s86,s156,s368]
           ·linarith only [hc,s0,s1,s9,s10,s15,s16,s18,s43,s44,s75,s156,s368]
          ·linarith only [hc,s0,s1,s15,s16,s18,s19,s40,s44,s61,s73,s156,s368]
          ·linarith only [s10,s19,s61,s156,s368]
        ·rcases s72 with s72 | s72
         ·rcases s1466 with s1466 | s1466
          ·rcases s56 with s56 | s56 | s56
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s6,s9,s11,s15,s24,s44,s61,s72,s74,s77,s368,s1466]
            ·linarith only [s20,s24,s61,s72,s77,s368]
            ·rcases s247 with s247 | s247
             ·linarith only [hc,s0,s9,s10,s14,s23,s24,s35,s44,s52,s56,s60,s61,s74,s144,s247,s368,s1466]
             ·rcases s55 with s55 | s55
              ·rcases s94 with s94 | s94
               ·linarith only [s3,s6,s13,s15,s21,s56,s74,s94,s368]
               ·rcases s104 with s104 | s104
                ·rcases s1550 with s1550 | s1550
                 ·linarith only [hc,s0,s6,s9,s23,s24,s35,s44,s52,s55,s56,s60,s61,s77,s104,s368,s1466,s1550]
                 ·rcases s92 with s92 | s92
                  ·rcases s54 with s54 | s54
                   ·linarith only [hc,s3,s9,s10,s14,s21,s23,s24,s34,s44,s52,s54,s55,s56,s61,s92,s247,s368]
                   ·linarith only [hc,s3,s9,s10,s14,s21,s23,s24,s34,s44,s52,s54,s55,s56,s61,s92,s247,s368]
                  ·linarith only [hc,s0,s6,s9,s10,s14,s23,s24,s35,s44,s52,s56,s60,s61,s92,s104,s368,s1550]
                ·linarith only [hc,s0,s6,s9,s10,s14,s23,s24,s42,s44,s52,s56,s60,s61,s74,s94,s104]
              ·rcases s94 with s94 | s94
               ·linarith only [s3,s6,s13,s15,s21,s56,s74,s94,s368]
               ·rcases s104 with s104 | s104
                ·rcases s62 with s62 | s62 | s62
                 ·linarith only [s24,s62,s72,s77,s104,s368]
                 ·rcases s92 with s92 | s92
                  ·linarith only [hc,s0,s3,s9,s10,s14,s18,s21,s33,s34,s44,s52,s55,s62,s72,s91,s92,s94,s247,s368]
                  ·linarith only [hc,s0,s6,s9,s10,s14,s23,s33,s35,s44,s52,s55,s56,s60,s62,s72,s91,s92,s104,s368]
                 ·rcases s337 with s337 | s337
                  ·linarith only [hc,s0,s21,s23,s24,s44,s52,s55,s56,s60,s62,s72,s77,s337,s368]
                  ·rcases s92 with s92 | s92
                   ·rcases s53 with s53 | s53
                    ·linarith only [hc,s3,s9,s14,s18,s21,s34,s44,s53,s55,s56,s62,s72,s92,s247,s368]
                    ·rcases s362 with s362 | s362
                     ·linarith only [hc,s3,s9,s14,s21,s24,s34,s44,s53,s55,s56,s62,s77,s92,s247,s362,s368]
                     ·linarith only [hc,s0,s6,s9,s23,s35,s44,s52,s53,s55,s56,s60,s62,s144,s337,s362,s368]
                   ·linarith only [hc,s0,s6,s14,s23,s24,s35,s44,s52,s55,s56,s60,s62,s72,s77,s92,s104,s368]
                ·linarith only [hc,s0,s6,s9,s10,s14,s23,s24,s44,s52,s55,s56,s60,s61,s74,s94,s104]
           ·rcases s1850 with s1850 | s1850
            ·rcases s94 with s94 | s94
             ·linarith only [s4,s6,s21,s23,s35,s52,s60,s74,s94,s368,s1850]
             ·rcases s104 with s104 | s104
              ·rcases s2146 with s2146 | s2146
               ·rcases s499 with s499 | s499
                ·linarith only [s3,s20,s23,s44,s52,s368,s499,s1850,s2146]
                ·rcases s84 with s84 | s84
                 ·rcases s459 with s459 | s459
                  ·linarith only [hc,s0,s1,s5,s20,s33,s34,s42,s43,s44,s56,s72,s91,s104,s368,s459,s2146]
                  ·rcases s579 with s579 | s579
                   ·rcases s50 with s50 | s50
                    ·linarith only [hc,s0,s4,s14,s24,s44,s50,s56,s60,s72,s368,s459,s499,s579]
                    ·linarith only [hc,s0,s4,s14,s33,s44,s50,s56,s60,s72,s91,s104,s144,s368,s499,s579,s2146]
                   ·rcases s82 with s82 | s82
                    ·rcases s247 with s247 | s247
                     ·linarith only [hc,s1,s8,s20,s24,s32,s35,s40,s42,s82,s247,s459,s579,s1850,s2146]
                     ·rcases s61 with s61 | s61 | s61
                      ·linarith only [s24,s56,s61,s72,s104,s368]
                      ·linarith only [s20,s24,s56,s61,s72,s368]
                      ·linarith only [hc,s8,s10,s14,s18,s20,s21,s24,s32,s34,s61,s82,s247,s499,s579,s1850,s2146]
                    ·rcases s93 with s93 | s93
                     ·linarith only [s13,s93,s94]
                     ·rcases s146 with s146 | s146
                      ·rcases s706 with s706 | s706
                       ·linarith only [s0,s4,s14,s33,s56,s60,s72,s104,s144,s146,s368,s706,s2146]
                       ·rcases s61 with s61 | s61 | s61
                        ·linarith only [s24,s56,s61,s72,s104,s368]
                        ·linarith only [s20,s24,s56,s61,s72,s368]
                        ·linarith only [s8,s10,s14,s20,s24,s32,s61,s84,s104,s146,s368,s499,s706]
                      ·rcases s54 with s54 | s54
                       ·rcases s61 with s61 | s61 | s61
                        ·linarith only [hc,s0,s24,s33,s44,s54,s56,s61,s72,s82,s94,s144,s146,s368,s499,s2146]
                        ·linarith only [hc,s0,s18,s20,s24,s33,s54,s56,s61,s82,s93,s146,s499]
                        ·linarith only [hc,s0,s10,s18,s21,s24,s33,s44,s54,s56,s61,s82,s93,s144,s146,s499,s2146]
                       ·linarith only [hc,s0,s1,s10,s18,s31,s33,s44,s54,s56,s72,s82,s93,s94,s104,s144,s146,s2146]
                 ·rcases s50 with s50 | s50
                  ·linarith only [hc,s0,s1,s11,s15,s18,s21,s23,s33,s40,s50,s52,s56,s60,s84,s91,s144,s2146]
                  ·linarith only [hc,s1,s14,s18,s20,s23,s40,s50,s52,s60,s84,s1850,s2146]
               ·rcases s93 with s93 | s93
                ·linarith only [s13,s93,s94]
                ·rcases s450 with s450 | s450
                 ·rcases s61 with s61 | s61 | s61
                  ·linarith only [s24,s56,s61,s72,s104,s368]
                  ·linarith only [hc,s0,s4,s23,s24,s30,s33,s44,s52,s56,s60,s61,s72,s91,s93,s368,s450]
                  ·rcases s55 with s55 | s55
                   ·linarith only [hc,s0,s23,s24,s30,s44,s52,s55,s56,s60,s61,s93,s368,s450]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s3,s6,s8,s14,s23,s24,s35,s44,s52,s55,s56,s61,s63,s368,s450,s1850]
                    ·linarith only [hc,s0,s3,s14,s23,s24,s44,s52,s55,s56,s60,s61,s63,s368,s450]
                 ·rcases s84 with s84 | s84
                  ·rcases s499 with s499 | s499
                   ·rcases s61 with s61 | s61 | s61
                    ·linarith only [s24,s56,s61,s72,s104,s368]
                    ·linarith only [hc,s0,s6,s15,s23,s24,s35,s44,s52,s56,s60,s61,s72,s104,s368,s450,s499,s2146]
                    ·linarith only [hc,s3,s6,s10,s14,s23,s24,s35,s44,s52,s56,s60,s61,s94,s368,s499,s1466,s1850]
                   ·rcases s146 with s146 | s146
                    ·rcases s3164 with s3164 | s3164
                     ·linarith only [hc,s4,s8,s14,s24,s42,s56,s60,s72,s84,s104,s146,s368,s499,s3164]
                     ·rcases s102 with s102 | s102
                      ·rcases s3418 with s3418 | s3418
                       ·linarith only [s14,s20,s32,s56,s72,s102,s104,s146,s368,s3418]
                       ·rcases s362 with s362 | s362
                        ·rcases s81 with s81 | s81
                         ·rcases s184 with s184 | s184
                          ·rcases s61 with s61 | s61 | s61
                           ·linarith only [s24,s56,s61,s72,s104,s368]
                           ·linarith only [s24,s61,s72,s81,s368]
                           ·linarith only [s4,s8,s10,s14,s23,s24,s32,s52,s60,s61,s81,s146,s184]
                          ·rcases s479 with s479 | s479
                           ·linarith only [s4,s14,s15,s18,s33,s44,s56,s60,s72,s184,s362,s368,s479,s499]
                           ·rcases s2157 with s2157 | s2157
                            ·rcases s1970 with s1970 | s1970
                             ·rcases s1973 with s1973 | s1973
                              ·rcases s3714 with s3714 | s3714
                               ·rcases s61 with s61 | s61 | s61
                                ·linarith only [s24,s56,s61,s72,s104,s368]
                                ·linarith only [hc,s0,s10,s11,s12,s15,s19,s23,s33,s52,s56,s60,s61,s94,s368,s479,s1970,s2157]
                                ·linarith only [hc,s0,s4,s10,s15,s18,s21,s56,s60,s61,s72,s93,s499,s3714]
                               ·rcases s2133 with s2133 | s2133
                                ·linarith only [s14,s32,s72,s102,s104,s146,s368,s2133]
                                ·rcases s716 with s716 | s716
                                 ·rcases s3698 with s3698 | s3698
                                  ·rcases s61 with s61 | s61 | s61
                                   ·linarith only [s24,s56,s61,s72,s104,s368]
                                   ·linarith only [hc,s0,s10,s15,s19,s23,s33,s52,s56,s60,s61,s94,s368,s479,s1970,s2133,s2157]
                                   ·linarith only [s8,s10,s14,s24,s32,s61,s84,s104,s146,s368,s499,s1973,s3698]
                                  ·rcases s2181 with s2181 | s2181
                                   ·rcases s3743 with s3743 | s3743
                                    ·rcases s186 with s186 | s186
                                     ·rcases s3443 with s3443 | s3443
                                      ·linarith only [s1,s4,s10,s14,s24,s32,s43,s56,s60,s84,s104,s146,s186,s362,s368,s499,s2181,s3443]
                                      ·rcases s3799 with s3799 | s3799
                                       ·rcases s61 with s61 | s61 | s61
                                        ·linarith only [s24,s56,s61,s72,s104,s368]
                                        ·linarith only [hc,s0,s15,s19,s23,s33,s52,s56,s60,s61,s93,s94,s368,s2181,s3443,s3714,s3799]
                                        ·rcases s3818 with s3818 | s3818
                                         ·linarith only [s8,s14,s24,s32,s61,s84,s104,s146,s362,s368,s499,s3799,s3818]
                                         ·rcases s3843 with s3843 | s3843
                                          ·rcases s3856 with s3856 | s3856
                                           ·rcases s259 with s259 | s259
                                            ·linarith only [s4,s10,s14,s23,s24,s32,s52,s56,s60,s61,s146,s186,s259]
                                            ·linarith only [hc,s4,s8,s10,s14,s23,s24,s33,s52,s60,s61,s94,s146,s259,s499,s3714,s3856]
                                           ·linarith only [s8,s10,s14,s24,s32,s61,s84,s104,s146,s368,s3843,s3856]
                                          ·linarith only [s4,s14,s18,s33,s44,s56,s60,s72,s94,s146,s368,s499,s3818,s3843]
                                       ·linarith only [s0,s4,s14,s33,s56,s60,s72,s84,s104,s146,s368,s2181,s3799]
                                     ·rcases s3391 with s3391 | s3391
                                      ·linarith only [s14,s15,s33,s56,s72,s84,s104,s362,s368,s499,s3391,s3743]
                                      ·rcases s3443 with s3443 | s3443
                                       ·linarith only [s1,s4,s8,s10,s14,s24,s32,s43,s60,s84,s104,s146,s362,s368,s499,s3391,s3443]
                                       ·rcases s3828 with s3828 | s3828
                                        ·rcases s2205 with s2205 | s2205
                                         ·rcases s61 with s61 | s61 | s61
                                          ·linarith only [s24,s56,s61,s72,s104,s368]
                                          ·linarith only [hc,s0,s10,s15,s19,s21,s56,s61,s93,s94,s102,s368,s2205,s3391]
                                          ·rcases s3831 with s3831 | s3831
                                           ·rcases s3862 with s3862 | s3862
                                            ·rcases s3877 with s3877 | s3877
                                             ·linarith only [hc,s0,s8,s10,s15,s21,s24,s32,s61,s93,s499,s3714,s3862,s3877]
                                             ·linarith only [hc,s4,s8,s10,s14,s21,s24,s33,s60,s61,s94,s146,s499,s3714,s3877]
                                            ·linarith only [s4,s14,s15,s18,s33,s44,s56,s60,s72,s362,s368,s499,s3831,s3862]
                                           ·linarith only [s4,s8,s10,s14,s23,s24,s32,s52,s60,s61,s146,s3828,s3831]
                                         ·linarith only [s4,s8,s14,s15,s18,s33,s44,s56,s60,s72,s186,s362,s368,s499,s2205]
                                        ·linarith only [s4,s14,s18,s33,s56,s60,s72,s94,s104,s146,s368,s3443,s3828]
                                    ·linarith only [hc,s4,s8,s10,s14,s24,s32,s42,s60,s146,s362,s499,s716,s3743]
                                   ·linarith only [s4,s14,s15,s18,s33,s44,s56,s60,s72,s362,s368,s499,s2181,s3698]
                                 ·linarith only [hc,s0,s4,s14,s18,s33,s42,s44,s56,s60,s72,s146,s368,s716,s2133]
                              ·rcases s61 with s61 | s61 | s61
                               ·linarith only [s24,s56,s61,s72,s104,s368]
                               ·linarith only [hc,s0,s3,s10,s15,s19,s23,s52,s56,s61,s93,s94,s102,s368,s479,s1970]
                               ·linarith only [s4,s8,s10,s14,s23,s24,s32,s52,s60,s61,s146,s1970,s1973]
                             ·linarith only [s0,s4,s14,s33,s56,s60,s72,s104,s146,s368,s1970,s2157]
                            ·rcases s61 with s61 | s61 | s61
                             ·linarith only [s24,s56,s61,s72,s104,s368]
                             ·linarith only [hc,s0,s15,s24,s33,s56,s61,s72,s93,s94,s102,s184,s368,s479]
                             ·linarith only [hc,s0,s8,s10,s14,s24,s32,s42,s61,s84,s94,s146,s479,s2157]
                         ·rcases s706 with s706 | s706
                          ·linarith only [s4,s14,s18,s33,s56,s60,s72,s81,s104,s146,s362,s368,s706]
                          ·rcases s61 with s61 | s61 | s61
                           ·linarith only [hc,s0,s6,s8,s15,s24,s32,s35,s56,s61,s81,s94,s499,s706,s2146,s3418]
                           ·linarith only [s20,s24,s56,s61,s72,s368]
                           ·linarith only [hc,s0,s8,s10,s14,s20,s23,s24,s32,s52,s60,s61,s94,s146,s499,s706,s3418]
                        ·rcases s61 with s61 | s61 | s61
                         ·linarith only [s24,s56,s61,s72,s104,s368]
                         ·linarith only [s20,s24,s56,s61,s72,s368]
                         ·linarith only [hc,s0,s4,s10,s11,s23,s52,s56,s60,s61,s102,s146,s362,s499]
                      ·linarith only [hc,s0,s4,s14,s24,s42,s60,s102,s146,s499,s3164]
                    ·rcases s61 with s61 | s61 | s61
                     ·linarith only [s24,s56,s61,s72,s104,s368]
                     ·linarith only [hc,s0,s4,s6,s23,s24,s33,s35,s52,s56,s60,s61,s72,s91,s93,s146,s368,s499,s2146]
                     ·rcases s247 with s247 | s247
                      ·linarith only [hc,s0,s4,s10,s23,s24,s35,s52,s56,s60,s61,s93,s146,s247,s450,s499,s1850]
                      ·rcases s92 with s92 | s92
                       ·rcases s54 with s54 | s54
                        ·linarith only [hc,s0,s10,s14,s18,s24,s34,s44,s54,s56,s61,s84,s92,s247,s450,s499]
                        ·rcases s613 with s613 | s613
                         ·linarith only [hc,s0,s10,s13,s18,s21,s24,s34,s56,s61,s92,s247,s450,s499,s613]
                         ·linarith only [hc,s0,s8,s10,s14,s18,s24,s34,s44,s54,s61,s84,s92,s247,s450,s613]
                       ·linarith only [hc,s0,s4,s6,s10,s13,s23,s24,s35,s52,s56,s60,s61,s92,s146,s450,s499]
                  ·rcases s61 with s61 | s61 | s61
                   ·linarith only [hc,s0,s15,s18,s21,s23,s24,s30,s52,s56,s60,s61,s84,s94]
                   ·linarith only [hc,s1,s3,s6,s14,s15,s18,s23,s25,s33,s35,s40,s42,s52,s56,s60,s61,s84,s91,s2146]
                   ·linarith only [hc,s0,s1,s10,s14,s18,s23,s24,s31,s42,s52,s56,s60,s61,s84]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s0,s11,s15,s24,s42,s44,s56,s61,s72,s94,s104]
               ·linarith only [hc,s0,s11,s15,s17,s20,s23,s24,s44,s52,s56,s60,s61,s72,s94,s104]
               ·linarith only [hc,s0,s4,s10,s15,s21,s23,s24,s42,s44,s52,s56,s60,s61,s94,s104]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [hc,s3,s6,s11,s15,s17,s23,s24,s44,s52,s56,s61,s72,s74,s144,s368,s1850]
             ·linarith only [s20,s24,s56,s61,s72,s368]
             ·linarith only [hc,s4,s6,s10,s15,s23,s24,s35,s44,s52,s56,s60,s61,s74,s144,s368,s1466,s1850]
           ·linarith only [s56,s77]
          ·linarith only [hc,s1,s3,s6,s9,s14,s17,s23,s24,s31,s35,s42,s44,s52,s72,s77,s144,s368,s1466]
         ·linarith only [s20,s72,s77,s368]
        ·rcases s56 with s56 | s56 | s56
         ·rcases s81 with s81 | s81
          ·rcases s98 with s98 | s98
           ·linarith only [s9,s16,s17,s77,s98]
           ·rcases s75 with s75 | s75
            ·rcases s50 with s50 | s50
             ·linarith only [hc,s0,s3,s9,s10,s14,s16,s18,s21,s22,s25,s42,s50,s52,s75,s81,s368]
             ·linarith only [hc,s0,s3,s9,s10,s14,s16,s18,s21,s22,s25,s50,s52,s75,s81,s98,s368]
            ·rcases s395 with s395 | s395
             ·linarith only [hc,s1,s3,s12,s15,s19,s21,s24,s29,s43,s56,s60,s98,s368,s395]
             ·rcases s72 with s72 | s72
              ·rcases s89 with s89 | s89
               ·rcases s157 with s157 | s157
                ·rcases s143 with s143 | s143
                 ·linarith only [hc,s0,s1,s3,s9,s10,s14,s18,s22,s25,s43,s52,s75,s143,s157,s368]
                 ·rcases s2133 with s2133 | s2133
                  ·rcases s54 with s54 | s54
                   ·linarith only [hc,s1,s3,s10,s21,s22,s31,s32,s42,s52,s54,s56,s75,s98,s143,s368,s395,s2133]
                   ·linarith only [hc,s1,s3,s10,s18,s21,s24,s30,s31,s42,s54,s56,s98,s368,s395]
                  ·rcases s535 with s535 | s535
                   ·linarith only [s9,s11,s33,s72,s77,s157,s535,s2133]
                   ·rcases s62 with s62 | s62 | s62
                    ·linarith only [hc,s0,s9,s10,s15,s16,s18,s21,s25,s62,s75,s143,s368,s535]
                    ·linarith only [hc,s0,s3,s9,s10,s14,s15,s18,s24,s33,s52,s60,s62,s72,s81,s143,s368,s2133]
                    ·linarith only [hc,s0,s14,s15,s18,s21,s24,s25,s33,s62,s72,s77,s143,s368,s2133]
                ·linarith only [hc,s0,s1,s3,s9,s10,s15,s18,s22,s43,s52,s75,s89,s157,s368]
               ·linarith only [hc,s0,s1,s3,s9,s10,s15,s16,s18,s23,s43,s52,s75,s89]
              ·linarith only [hc,s0,s1,s3,s9,s10,s14,s15,s18,s22,s25,s43,s52,s72,s75,s81,s368]
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [hc,s1,s3,s15,s16,s18,s21,s24,s40,s56,s62,s73,s77,s81,s368]
           ·rcases s54 with s54 | s54
            ·linarith only [hc,s1,s3,s9,s15,s18,s21,s24,s40,s42,s52,s54,s56,s62,s73,s77,s81,s368]
            ·linarith only [hc,s1,s3,s15,s18,s21,s30,s33,s40,s42,s43,s54,s56,s73,s77,s81,s91,s368]
           ·linarith only [hc,s1,s3,s15,s18,s21,s24,s25,s40,s42,s56,s62,s73,s77,s81,s368]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [hc,s0,s3,s15,s18,s21,s22,s24,s25,s26,s30,s52,s56,s62,s368]
          ·linarith only [hc,s0,s3,s15,s18,s20,s21,s24,s25,s26,s42,s52,s56,s62,s73,s368]
          ·linarith only [hc,s0,s3,s15,s18,s21,s22,s24,s25,s30,s52,s56,s62,s368]
         ·linarith only [s56,s77]
       ·rcases s368 with s368 | s368 | s368
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s1,s15,s24,s26,s40,s44,s62,s73,s77,s368]
         ·rcases s131 with s131 | s131
          ·linarith only [hc,s0,s3,s9,s14,s18,s20,s24,s25,s42,s44,s52,s62,s73,s131,s368]
          ·linarith only [hc,s0,s1,s3,s15,s16,s18,s40,s44,s52,s62,s73,s77,s131,s368]
         ·linarith only [s8,s24,s62,s73,s77,s368]
        ·rcases s151 with s151 | s151
         ·rcases s247 with s247 | s247
          ·linarith only [hc,s0,s4,s9,s15,s21,s23,s24,s33,s44,s52,s60,s74,s77,s91,s151,s247,s368]
          ·rcases s94 with s94 | s94
           ·linarith only [s6,s11,s21,s74,s94,s247,s368]
           ·linarith only [hc,s0,s4,s9,s15,s21,s23,s24,s33,s44,s52,s60,s77,s91,s94,s151,s368]
         ·rcases s50 with s50 | s50
          ·linarith only [s50,s151]
          ·rcases s450 with s450 | s450
           ·linarith only [hc,s0,s1,s4,s9,s15,s23,s33,s40,s44,s50,s52,s60,s77,s91,s151,s368,s450]
           ·rcases s102 with s102 | s102
            ·rcases s362 with s362 | s362
             ·rcases s84 with s84 | s84
              ·rcases s72 with s72 | s72
               ·rcases s622 with s622 | s622
                ·rcases s247 with s247 | s247
                 ·rcases s61 with s61 | s61 | s61
                  ·linarith only [s61,s151]
                  ·linarith only [hc,s4,s9,s14,s20,s21,s23,s24,s44,s52,s60,s61,s151,s362,s368,s450]
                  ·linarith only [s4,s20,s23,s35,s52,s60,s61,s74,s144,s151,s247,s368,s622]
                 ·rcases s61 with s61 | s61 | s61
                  ·linarith only [s61,s151]
                  ·linarith only [hc,s4,s9,s14,s20,s21,s23,s24,s44,s52,s60,s61,s151,s362,s368,s450]
                  ·linarith only [s6,s20,s21,s61,s151,s247,s622]
                ·rcases s149 with s149 | s149
                 ·rcases s146 with s146 | s146
                  ·rcases s56 with s56 | s56 | s56
                   ·linarith only [hc,s0,s1,s10,s14,s23,s40,s44,s50,s52,s56,s60,s77,s146,s368,s622]
                   ·rcases s104 with s104 | s104
                    ·rcases s706 with s706 | s706
                     ·linarith only [s14,s15,s18,s33,s56,s72,s77,s104,s149,s362,s368,s706]
                     ·rcases s61 with s61 | s61 | s61
                      ·linarith only [s61,s151]
                      ·linarith only [s20,s24,s56,s61,s72,s368]
                      ·linarith only [s8,s10,s14,s20,s23,s24,s32,s52,s60,s61,s104,s146,s149,s368,s706]
                    ·linarith only [hc,s0,s1,s10,s15,s40,s44,s50,s77,s84,s104,s622]
                   ·linarith only [s14,s56,s77,s362,s622]
                  ·linarith only [hc,s1,s14,s21,s40,s44,s50,s77,s146,s149,s362,s368]
                 ·linarith only [hc,s1,s4,s6,s10,s14,s23,s35,s40,s44,s50,s52,s60,s77,s144,s149,s368,s622]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [s61,s151]
                ·linarith only [hc,s4,s9,s14,s20,s21,s23,s24,s44,s52,s60,s61,s151,s362,s368,s450]
                ·linarith only [hc,s4,s9,s14,s20,s21,s23,s24,s44,s52,s60,s61,s72,s151,s362,s368,s450]
              ·linarith only [hc,s1,s4,s6,s14,s15,s21,s23,s35,s40,s50,s52,s60,s77,s84,s144]
             ·rcases s54 with s54 | s54
              ·linarith only [hc,s0,s1,s3,s13,s18,s23,s40,s44,s50,s52,s54,s77,s362]
              ·linarith only [hc,s0,s4,s10,s13,s18,s21,s33,s44,s50,s54,s60,s77,s91,s102,s362,s450]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s151]
             ·linarith only [s4,s24,s33,s52,s60,s62,s91,s102]
             ·rcases s1850 with s1850 | s1850
              ·rcases s149 with s149 | s149
               ·rcases s104 with s104 | s104
                ·rcases s1515 with s1515 | s1515
                 ·rcases s247 with s247 | s247
                  ·linarith only [hc,s0,s4,s14,s23,s24,s35,s44,s52,s60,s62,s144,s247,s368,s450,s1515]
                  ·rcases s84 with s84 | s84
                   ·rcases s1359 with s1359 | s1359
                    ·rcases s54 with s54 | s54
                     ·linarith only [hc,s0,s3,s8,s14,s23,s24,s33,s34,s44,s52,s54,s62,s77,s84,s91,s102,s247,s1359]
                     ·linarith only [hc,s0,s4,s10,s14,s18,s24,s33,s34,s44,s54,s60,s62,s77,s84,s91,s102,s247,s1359]
                    ·linarith only [s0,s1,s4,s6,s8,s13,s23,s24,s33,s35,s40,s52,s60,s77,s84,s91,s102,s104,s368,s1359]
                   ·linarith only [hc,s1,s14,s18,s23,s40,s50,s52,s60,s77,s84,s149]
                 ·rcases s84 with s84 | s84
                  ·linarith only [s1,s5,s8,s13,s24,s33,s34,s40,s44,s62,s77,s84,s91,s102,s104,s149,s1515]
                  ·linarith only [hc,s1,s4,s14,s21,s23,s40,s50,s52,s60,s77,s84,s149]
                ·linarith only [hc,s1,s4,s8,s15,s23,s24,s33,s40,s42,s44,s52,s60,s77,s91,s102,s104,s149]
               ·linarith only [hc,s4,s6,s9,s11,s15,s23,s24,s33,s35,s44,s52,s60,s62,s77,s91,s149,s368,s1850]
              ·linarith only [hc,s4,s6,s9,s15,s23,s24,s33,s35,s44,s52,s60,s62,s74,s77,s91,s144,s368,s1850]
        ·rcases s151 with s151 | s151
         ·linarith only [hc,s1,s9,s11,s15,s21,s24,s26,s33,s40,s73,s77,s91,s151,s368]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [s62,s151]
          ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s24,s25,s42,s52,s62,s151,s368]
          ·linarith only [hc,s0,s6,s9,s15,s18,s21,s24,s25,s35,s42,s62,s144,s151,s368]
      ·rcases s368 with s368 | s368 | s368
       ·rcases s75 with s75 | s75
        ·rcases s337 with s337 | s337
         ·linarith only [hc,s0,s1,s3,s9,s10,s18,s22,s25,s26,s43,s44,s52,s73,s75,s337,s368]
         ·rcases s94 with s94 | s94
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s3,s9,s10,s15,s18,s22,s25,s42,s44,s50,s52,s73,s75,s94,s337,s368]
           ·linarith only [s6,s10,s18,s19,s25,s35,s50,s73,s75,s94,s144,s368]
          ·linarith only [hc,s0,s1,s6,s9,s10,s14,s18,s25,s35,s43,s44,s73,s75,s94,s144,s368]
        ·rcases s337 with s337 | s337
         ·linarith only [hc,s0,s1,s3,s9,s10,s18,s22,s25,s26,s43,s44,s52,s75,s337,s368]
         ·rcases s94 with s94 | s94
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s3,s9,s10,s15,s18,s22,s25,s42,s44,s50,s52,s75,s94,s337,s368]
           ·linarith only [s6,s10,s18,s19,s25,s35,s50,s75,s94,s144,s368]
          ·linarith only [hc,s0,s1,s6,s9,s10,s14,s18,s25,s35,s43,s44,s75,s94,s144,s368]
       ·rcases s98 with s98 | s98
        ·linarith only [hc,s1,s4,s6,s9,s12,s23,s24,s27,s31,s42,s44,s52,s60,s74,s98,s368]
        ·rcases s2574 with s2574 | s2574
         ·linarith only [hc,s0,s9,s15,s18,s21,s23,s24,s34,s44,s52,s60,s74,s98,s144,s368,s2574]
         ·rcases s61 with s61 | s61 | s61
          ·rcases s94 with s94 | s94
           ·linarith only [s6,s11,s21,s35,s61,s74,s94,s368,s2574]
           ·linarith only [hc,s0,s4,s9,s14,s18,s23,s24,s44,s52,s60,s61,s94,s98,s368]
          ·linarith only [hc,s0,s4,s9,s14,s15,s20,s21,s23,s24,s33,s44,s52,s60,s61,s91,s368]
          ·rcases s72 with s72 | s72
           ·rcases s84 with s84 | s84
            ·rcases s90 with s90 | s90
             ·rcases s55 with s55 | s55
              ·rcases s3036 with s3036 | s3036
               ·linarith only [s4,s6,s21,s23,s35,s52,s60,s74,s144,s368,s3036]
               ·rcases s104 with s104 | s104
                ·rcases s149 with s149 | s149
                 ·rcases s499 with s499 | s499
                  ·linarith only [s3,s23,s44,s52,s149,s368,s499]
                  ·rcases s77 with s77 | s77
                   ·rcases s56 with s56 | s56 | s56
                    ·rcases s247 with s247 | s247
                     ·linarith only [hc,s0,s9,s10,s15,s23,s24,s35,s42,s52,s56,s60,s61,s104,s144,s247,s368,s499]
                     ·rcases s92 with s92 | s92
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s0,s9,s10,s14,s18,s21,s24,s34,s44,s54,s55,s61,s92,s247,s499]
                       ·linarith only [hc,s0,s9,s10,s14,s18,s21,s24,s34,s44,s54,s55,s61,s92,s247,s499]
                      ·linarith only [hc,s0,s6,s9,s10,s14,s24,s35,s42,s56,s60,s61,s84,s92,s104,s368,s499]
                    ·rcases s3164 with s3164 | s3164
                     ·rcases s1118 with s1118 | s1118
                      ·linarith only [s1,s8,s24,s35,s43,s55,s56,s61,s84,s104,s149,s368,s499,s1118,s3164]
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s0,s10,s14,s18,s21,s24,s34,s44,s54,s55,s56,s61,s499,s1118]
                       ·linarith only [hc,s0,s10,s14,s18,s21,s24,s34,s44,s54,s55,s56,s61,s499,s1118]
                     ·rcases s505 with s505 | s505
                      ·rcases s93 with s93 | s93
                       ·linarith only [s13,s93,s3036]
                       ·rcases s247 with s247 | s247
                        ·rcases s3714 with s3714 | s3714
                         ·linarith only [hc,s0,s10,s15,s18,s21,s56,s61,s72,s93,s499,s505,s3714]
                         ·rcases s2133 with s2133 | s2133
                          ·linarith only [s32,s35,s72,s104,s144,s247,s368,s505,s2133,s3164]
                          ·rcases s716 with s716 | s716
                           ·rcases s3743 with s3743 | s3743
                            ·rcases s3391 with s3391 | s3391
                             ·linarith only [s14,s15,s23,s33,s52,s56,s60,s72,s104,s149,s368,s505,s3391,s3743]
                             ·rcases s3443 with s3443 | s3443
                              ·linarith only [s8,s10,s21,s24,s32,s35,s61,s93,s144,s149,s247,s505,s3391,s3443]
                              ·rcases s3828 with s3828 | s3828
                               ·rcases s3831 with s3831 | s3831
                                ·rcases s3862 with s3862 | s3862
                                 ·rcases s3877 with s3877 | s3877
                                  ·linarith only [hc,s0,s8,s10,s14,s15,s23,s24,s32,s52,s60,s61,s499,s3036,s3862,s3877]
                                  ·linarith only [s8,s10,s15,s18,s23,s24,s33,s52,s60,s61,s93,s149,s505,s3714,s3877]
                                 ·linarith only [s15,s18,s33,s44,s56,s72,s93,s149,s368,s499,s505,s3831,s3862]
                                ·linarith only [s8,s10,s18,s23,s24,s32,s35,s52,s60,s61,s144,s149,s247,s505,s3828,s3831]
                               ·linarith only [s15,s18,s33,s56,s72,s93,s104,s149,s368,s505,s3443,s3828]
                            ·linarith only [s4,s8,s10,s23,s24,s32,s35,s52,s60,s61,s144,s247,s505,s716,s3743]
                           ·linarith only [s4,s18,s33,s56,s60,s72,s104,s149,s368,s505,s716,s2133]
                        ·rcases s92 with s92 | s92
                         ·linarith only [hc,s10,s14,s21,s34,s44,s56,s61,s92,s149,s247,s368,s505,s3164]
                         ·rcases s3714 with s3714 | s3714
                          ·linarith only [hc,s0,s10,s15,s18,s23,s52,s56,s60,s61,s72,s93,s499,s505,s3714]
                          ·rcases s2133 with s2133 | s2133
                           ·linarith only [s0,s6,s32,s35,s72,s92,s104,s368,s505,s2133,s3164]
                           ·rcases s716 with s716 | s716
                            ·rcases s3743 with s3743 | s3743
                             ·rcases s2410 with s2410 | s2410
                              ·linarith only [s0,s6,s15,s33,s35,s56,s72,s93,s104,s368,s499,s505,s2410,s3743]
                              ·rcases s3443 with s3443 | s3443
                               ·linarith only [hc,s0,s6,s8,s10,s14,s24,s32,s35,s61,s84,s92,s505,s2410,s3443]
                               ·rcases s3828 with s3828 | s3828
                                ·rcases s3831 with s3831 | s3831
                                 ·rcases s3862 with s3862 | s3862
                                  ·rcases s3877 with s3877 | s3877
                                   ·linarith only [hc,s0,s6,s8,s10,s14,s23,s24,s32,s35,s52,s60,s61,s92,s104,s368,s505,s3862,s3877]
                                   ·linarith only [s8,s10,s15,s18,s23,s24,s33,s52,s60,s61,s93,s149,s505,s3714,s3877]
                                  ·linarith only [s0,s4,s33,s44,s56,s60,s72,s368,s499,s3831,s3862]
                                 ·linarith only [s6,s8,s10,s21,s24,s32,s35,s61,s92,s149,s505,s3828,s3831]
                                ·linarith only [s0,s4,s6,s33,s35,s56,s60,s72,s92,s104,s368,s3036,s3443,s3828]
                             ·linarith only [s6,s8,s10,s21,s24,s32,s35,s61,s92,s149,s505,s716,s3743]
                            ·linarith only [s15,s18,s33,s56,s72,s93,s104,s149,s368,s505,s716,s2133]
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s0,s10,s14,s21,s44,s54,s56,s61,s84,s499,s505,s3164]
                       ·linarith only [hc,s0,s4,s10,s14,s18,s44,s54,s56,s60,s61,s72,s84,s505,s3164]
                    ·linarith only [s56,s77]
                   ·rcases s56 with s56 | s56 | s56
                    ·rcases s247 with s247 | s247
                     ·linarith only [hc,s0,s9,s10,s15,s23,s24,s35,s42,s52,s56,s60,s61,s144,s247,s499,s3036]
                     ·rcases s92 with s92 | s92
                      ·linarith only [hc,s0,s9,s10,s14,s18,s21,s24,s33,s34,s56,s60,s61,s77,s91,s92,s247,s499]
                      ·linarith only [hc,s0,s6,s9,s10,s14,s24,s35,s42,s56,s60,s61,s84,s92,s104,s368,s499]
                    ·rcases s1947 with s1947 | s1947
                     ·linarith only [s4,s10,s23,s33,s52,s56,s60,s61,s72,s77,s91,s1947]
                     ·rcases s579 with s579 | s579
                      ·linarith only [hc,s0,s4,s14,s15,s24,s44,s56,s60,s72,s368,s499,s579,s1947]
                      ·rcases s1118 with s1118 | s1118
                       ·rcases s716 with s716 | s716
                        ·rcases s706 with s706 | s706
                         ·linarith only [hc,s0,s4,s14,s15,s18,s33,s44,s56,s60,s61,s72,s77,s368,s706,s716]
                         ·linarith only [hc,s0,s8,s10,s14,s20,s24,s32,s35,s61,s84,s104,s368,s499,s706,s716,s1118]
                        ·linarith only [s1,s4,s8,s13,s24,s35,s40,s56,s60,s72,s77,s84,s104,s149,s368,s579,s716,s1118]
                       ·rcases s54 with s54 | s54
                        ·linarith only [hc,s0,s10,s14,s18,s21,s24,s33,s34,s44,s54,s56,s61,s77,s91,s499,s1118]
                        ·linarith only [hc,s0,s10,s14,s18,s21,s33,s34,s44,s54,s56,s61,s72,s77,s91,s499,s1118]
                    ·linarith only [s56,s77,s90]
                 ·linarith only [hc,s4,s6,s9,s10,s15,s23,s24,s35,s44,s52,s55,s60,s61,s144,s149,s368,s3036]
                ·linarith only [hc,s0,s4,s9,s10,s15,s23,s24,s44,s52,s55,s60,s61,s84,s104,s3036]
              ·rcases s94 with s94 | s94
               ·linarith only [s4,s6,s18,s23,s35,s52,s60,s74,s94,s144,s368]
               ·rcases s104 with s104 | s104
                ·rcases s499 with s499 | s499
                 ·linarith only [hc,s3,s6,s9,s10,s14,s23,s24,s35,s44,s52,s55,s60,s61,s94,s144,s368,s499]
                 ·rcases s93 with s93 | s93
                  ·linarith only [s13,s93,s94]
                  ·rcases s62 with s62 | s62 | s62
                   ·linarith only [hc,s0,s6,s12,s18,s24,s30,s35,s44,s55,s62,s72,s98,s104,s368,s2574]
                   ·rcases s1118 with s1118 | s1118
                    ·linarith only [hc,s0,s4,s9,s10,s14,s24,s35,s44,s52,s55,s60,s62,s72,s90,s104,s368,s1118]
                    ·linarith only [hc,s0,s3,s9,s10,s14,s18,s21,s33,s34,s44,s52,s55,s61,s62,s72,s91,s499,s1118]
                   ·rcases s146 with s146 | s146
                    ·rcases s77 with s77 | s77
                     ·rcases s362 with s362 | s362
                      ·linarith only [s4,s8,s14,s24,s42,s55,s60,s72,s77,s84,s104,s146,s362,s368,s499]
                      ·linarith only [hc,s0,s4,s23,s24,s52,s55,s60,s62,s72,s77,s93,s146,s362,s368,s499]
                     ·rcases s362 with s362 | s362
                      ·linarith only [s4,s8,s14,s24,s42,s55,s60,s72,s77,s84,s90,s104,s146,s362,s368,s499]
                      ·linarith only [hc,s0,s4,s9,s23,s24,s33,s52,s60,s62,s77,s91,s93,s146,s362,s499]
                    ·rcases s77 with s77 | s77
                     ·rcases s613 with s613 | s613
                      ·linarith only [hc,s0,s9,s13,s18,s21,s24,s55,s62,s77,s368,s499,s613]
                      ·rcases s63 with s63 | s63
                       ·linarith only [hc,s0,s8,s14,s23,s24,s44,s52,s55,s60,s61,s63,s77,s368,s613]
                       ·linarith only [hc,s0,s8,s14,s23,s24,s44,s52,s55,s60,s61,s63,s77,s84,s146,s613]
                     ·linarith only [hc,s0,s9,s10,s18,s21,s33,s44,s55,s62,s72,s77,s91,s93,s146,s499]
                ·linarith only [hc,s0,s4,s9,s10,s15,s23,s24,s44,s52,s55,s60,s61,s84,s94,s104]
             ·linarith only [hc,s0,s4,s9,s14,s15,s20,s21,s23,s24,s33,s44,s52,s60,s61,s90,s91,s368]
            ·linarith only [hc,s0,s1,s4,s9,s10,s14,s21,s23,s24,s31,s42,s52,s60,s61,s84]
           ·linarith only [hc,s0,s4,s9,s14,s15,s20,s21,s23,s24,s33,s44,s52,s60,s61,s72,s91,s368]
       ·rcases s136 with s136 | s136
        ·linarith only [hc,s1,s9,s11,s13,s16,s18,s19,s21,s24,s32,s40,s42,s91,s136,s368]
        ·rcases s151 with s151 | s151
         ·rcases s86 with s86 | s86
          ·linarith only [hc,s1,s9,s10,s11,s15,s18,s21,s25,s33,s40,s73,s86,s136,s151,s368]
          ·rcases s77 with s77 | s77
           ·rcases s56 with s56 | s56 | s56
            ·rcases s94 with s94 | s94
             ·rcases s156 with s156 | s156
              ·linarith only [s3,s18,s22,s52,s56,s94,s156]
              ·rcases s249 with s249 | s249
               ·rcases s395 with s395 | s395
                ·linarith only [hc,s3,s13,s19,s21,s24,s42,s56,s94,s156,s249,s368,s395]
                ·rcases s1005 with s1005 | s1005
                 ·rcases s464 with s464 | s464
                  ·linarith only [hc,s1,s3,s9,s15,s19,s32,s43,s56,s86,s94,s249,s464,s1005]
                  ·rcases s2133 with s2133 | s2133
                   ·linarith only [s10,s24,s32,s151,s395,s1005,s2133]
                   ·rcases s72 with s72 | s72
                    ·linarith only [hc,s0,s9,s11,s15,s26,s33,s72,s77,s151,s156,s249,s368,s2133]
                    ·linarith only [hc,s0,s9,s11,s15,s26,s33,s72,s77,s136,s151,s156,s249,s368,s464]
                 ·linarith only [hc,s0,s9,s21,s24,s26,s42,s151,s156,s249,s368,s1005]
               ·linarith only [hc,s0,s9,s13,s15,s21,s24,s26,s151,s156,s249,s368]
             ·linarith only [hc,s0,s9,s14,s15,s18,s21,s24,s25,s30,s94,s151,s368]
            ·linarith only [hc,s0,s3,s15,s18,s21,s22,s24,s25,s26,s42,s52,s56,s151,s368]
            ·linarith only [s56,s77]
           ·linarith only [s77,s86]
         ·rcases s62 with s62 | s62 | s62
          ·linarith only [s62,s151]
          ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s24,s25,s42,s52,s62,s151,s368]
          ·linarith only [hc,s0,s6,s9,s15,s18,s21,s24,s25,s35,s42,s62,s144,s151,s368]
     ·rcases s65 with s65 | s65
      ·rcases s72 with s72 | s72
       ·rcases s63 with s63 | s63
        ·rcases s55 with s55 | s55
         ·linarith only [hc,s0,s1,s3,s8,s11,s15,s18,s21,s24,s31,s44,s55,s60,s63,s65]
         ·linarith only [s0,s3,s8,s55,s60,s63,s65]
        ·rcases s55 with s55 | s55
         ·rcases s54 with s54 | s54
          ·rcases s2642 with s2642 | s2642
           ·linarith only [hc,s0,s3,s11,s15,s18,s24,s44,s54,s55,s60,s63,s65,s72,s2642]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s3,s9,s11,s15,s18,s24,s55,s60,s61,s65,s2642]
            ·linarith only [hc,s0,s3,s11,s15,s18,s20,s24,s54,s55,s60,s61,s63,s65,s2642]
            ·linarith only [hc,s1,s3,s9,s10,s15,s21,s23,s24,s43,s44,s52,s54,s55,s61,s63,s2642]
          ·rcases s2642 with s2642 | s2642
           ·linarith only [hc,s0,s3,s11,s15,s18,s24,s44,s54,s55,s60,s63,s65,s72,s2642]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s3,s9,s11,s15,s18,s24,s55,s60,s61,s65,s2642]
            ·linarith only [hc,s0,s1,s3,s11,s15,s18,s20,s40,s54,s55,s60,s61,s63,s65,s2642]
            ·linarith only [hc,s1,s3,s9,s10,s15,s21,s23,s24,s43,s44,s52,s54,s55,s61,s63,s2642]
         ·rcases s368 with s368 | s368 | s368
          ·linarith only [hc,s0,s1,s3,s11,s12,s18,s24,s30,s31,s44,s55,s60,s63,s65,s368]
          ·rcases s149 with s149 | s149
           ·rcases s4329 with s4329 | s4329
            ·rcases s247 with s247 | s247
             ·linarith only [hc,s1,s3,s8,s11,s15,s21,s24,s35,s43,s44,s55,s63,s65,s72,s149,s247,s4329]
             ·rcases s2573 with s2573 | s2573
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [s61,s144,s2573]
               ·linarith only [hc,s3,s10,s14,s18,s20,s33,s34,s44,s55,s60,s61,s63,s72,s91,s149,s247,s368,s2573]
               ·rcases s104 with s104 | s104
                ·rcases s1005 with s1005 | s1005
                 ·linarith only [hc,s1,s3,s8,s15,s23,s24,s34,s43,s52,s55,s61,s63,s65,s104,s149,s247,s1005,s2573]
                 ·rcases s84 with s84 | s84
                  ·linarith only [hc,s0,s3,s8,s15,s18,s24,s44,s55,s60,s61,s63,s65,s84,s1005]
                  ·linarith only [hc,s0,s3,s8,s21,s23,s24,s42,s44,s52,s55,s61,s63,s65,s84,s1005]
                ·linarith only [hc,s3,s9,s10,s11,s15,s21,s23,s24,s34,s44,s52,s55,s61,s104,s149,s247,s2573]
              ·linarith only [hc,s0,s3,s6,s11,s15,s18,s24,s35,s44,s55,s60,s63,s65,s72,s368,s2573]
            ·linarith only [hc,s1,s3,s5,s8,s18,s21,s24,s31,s34,s42,s44,s55,s60,s63,s65,s149,s4329]
           ·rcases s4329 with s4329 | s4329
            ·linarith only [hc,s1,s3,s6,s8,s11,s15,s21,s23,s24,s31,s35,s44,s52,s55,s63,s65,s149,s4329]
            ·rcases s84 with s84 | s84
             ·linarith only [hc,s1,s3,s6,s8,s11,s15,s24,s31,s35,s44,s55,s60,s63,s65,s84,s144,s149]
             ·linarith only [hc,s1,s3,s4,s5,s8,s15,s21,s24,s31,s34,s42,s44,s55,s63,s65,s84,s4329]
          ·linarith only [hc,s0,s1,s3,s15,s18,s21,s24,s25,s31,s55,s60,s63,s65,s72,s368]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s0,s3,s9,s11,s15,s17,s18,s20,s24,s25,s44,s60,s61,s65,s72]
        ·linarith only [hc,s0,s3,s9,s11,s15,s17,s18,s20,s24,s25,s44,s60,s61,s65,s72]
        ·linarith only [hc,s0,s3,s9,s11,s15,s17,s18,s20,s24,s25,s44,s60,s61,s65,s72]
      ·rcases s54 with s54 | s54
       ·rcases s151 with s151 | s151
        ·linarith only [hc,s0,s3,s9,s11,s15,s18,s21,s24,s27,s44,s54,s60,s151]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [s61,s151]
         ·linarith only [hc,s3,s9,s11,s15,s18,s20,s21,s24,s33,s44,s54,s60,s61,s91,s151]
         ·rcases s84 with s84 | s84
          ·linarith only [hc,s0,s3,s9,s10,s11,s15,s18,s24,s44,s54,s60,s61,s65,s84]
          ·linarith only [hc,s1,s3,s9,s10,s11,s15,s18,s21,s23,s24,s31,s44,s52,s54,s61,s84]
       ·rcases s368 with s368 | s368 | s368
        ·linarith only [hc,s1,s3,s10,s11,s12,s18,s24,s30,s31,s43,s44,s54,s60,s65,s368]
        ·rcases s72 with s72 | s72
         ·rcases s4329 with s4329 | s4329
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s3,s11,s12,s15,s18,s24,s27,s44,s54,s60,s61,s72]
           ·linarith only [hc,s0,s9,s11,s15,s18,s19,s20,s24,s33,s44,s54,s61,s72,s91,s368]
           ·rcases s247 with s247 | s247
            ·rcases s77 with s77 | s77
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s0,s1,s8,s11,s24,s35,s42,s43,s44,s60,s63,s65,s72,s77,s247,s4329]
              ·linarith only [hc,s0,s1,s3,s8,s11,s15,s21,s23,s24,s35,s43,s44,s52,s54,s63,s77,s247,s4329]
             ·linarith only [hc,s1,s8,s10,s11,s15,s18,s21,s33,s35,s40,s44,s54,s61,s72,s77,s91,s247,s4329]
            ·rcases s77 with s77 | s77
             ·rcases s2573 with s2573 | s2573
              ·rcases s84 with s84 | s84
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s3,s8,s18,s24,s30,s44,s60,s61,s63,s65,s77,s84]
                ·linarith only [hc,s0,s3,s8,s15,s18,s24,s34,s44,s60,s61,s63,s65,s77,s84,s247,s2573]
               ·linarith only [hc,s1,s6,s8,s18,s21,s23,s24,s31,s42,s44,s52,s54,s65,s72,s77,s84,s247]
              ·linarith only [hc,s0,s3,s6,s11,s15,s18,s24,s35,s44,s54,s60,s65,s72,s77,s368,s2573]
             ·rcases s2542 with s2542 | s2542
              ·rcases s337 with s337 | s337
               ·linarith only [hc,s1,s3,s6,s8,s18,s33,s34,s40,s44,s54,s60,s61,s72,s77,s91,s247,s337,s2542]
               ·linarith only [hc,s3,s6,s8,s15,s18,s24,s33,s42,s44,s54,s60,s72,s77,s91,s247,s337]
              ·linarith only [hc,s0,s1,s3,s6,s11,s15,s18,s35,s40,s60,s61,s72,s77,s2542]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s3,s5,s11,s12,s15,s18,s24,s27,s34,s44,s54,s60,s61,s72,s4329]
           ·linarith only [hc,s5,s9,s11,s15,s18,s19,s20,s24,s33,s34,s44,s54,s61,s72,s91,s368,s4329]
           ·rcases s614 with s614 | s614
            ·rcases s149 with s149 | s149
             ·rcases s63 with s63 | s63
              ·rcases s77 with s77 | s77
               ·linarith only [hc,s1,s3,s8,s14,s17,s18,s24,s31,s44,s60,s63,s72,s77,s149,s614]
               ·linarith only [s10,s18,s21,s33,s54,s72,s77,s91,s149,s368,s614]
              ·rcases s77 with s77 | s77
               ·linarith only [hc,s1,s3,s8,s18,s24,s31,s44,s54,s60,s63,s72,s77,s149,s368,s614]
               ·linarith only [hc,s1,s3,s8,s10,s18,s24,s31,s33,s44,s54,s60,s72,s77,s91,s149,s368,s614]
             ·rcases s77 with s77 | s77
              ·rcases s63 with s63 | s63
               ·linarith only [s6,s8,s35,s60,s63,s65,s77,s144,s149,s614]
               ·rcases s84 with s84 | s84
                ·linarith only [hc,s3,s8,s11,s15,s18,s24,s44,s60,s61,s63,s65,s77,s84,s149]
                ·linarith only [hc,s1,s3,s5,s6,s8,s21,s23,s24,s31,s34,s42,s52,s54,s63,s77,s84,s614,s4329]
              ·rcases s84 with s84 | s84
               ·linarith only [hc,s3,s10,s11,s15,s18,s33,s44,s54,s60,s61,s65,s72,s77,s84,s91,s149]
               ·linarith only [hc,s1,s4,s5,s6,s10,s18,s21,s31,s33,s34,s42,s54,s65,s72,s77,s84,s91,s614,s4329]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [hc,s3,s5,s12,s15,s18,s21,s24,s27,s34,s44,s54,s60,s62,s72,s614,s4329]
             ·linarith only [hc,s3,s5,s9,s18,s20,s24,s33,s34,s42,s44,s52,s54,s60,s62,s72,s74,s91,s614,s4329]
             ·rcases s68 with s68 | s68
              ·linarith only [s60,s68]
              ·rcases s55 with s55 | s55
               ·linarith only [hc,s0,s3,s5,s9,s13,s21,s24,s34,s44,s55,s60,s61,s62,s68,s614,s4329]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s3,s5,s9,s21,s24,s34,s44,s55,s60,s61,s63,s68,s614,s4329]
                ·linarith only [hc,s0,s3,s5,s9,s13,s21,s24,s34,s44,s55,s60,s61,s63,s68,s614,s4329]
         ·linarith only [hc,s1,s3,s11,s12,s15,s18,s20,s27,s31,s33,s43,s44,s54,s60,s72,s91,s368]
        ·linarith only [hc,s1,s3,s11,s12,s17,s18,s21,s24,s31,s42,s43,s54,s60,s65,s368]
 ·rcases s92 with s92 | s92
  ·rcases s72 with s72 | s72
   ·rcases s368 with s368 | s368 | s368
    ·rcases s149 with s149 | s149
     ·rcases s94 with s94 | s94
      ·rcases s249 with s249 | s249
       ·rcases s131 with s131 | s131
        ·rcases s247 with s247 | s247
         ·linarith only [s1,s9,s10,s12,s13,s24,s31,s43,s74,s94,s131,s149,s247]
         ·rcases s528 with s528 | s528
          ·linarith only [s9,s12,s26,s34,s149,s247,s249,s528]
          ·linarith only [s1,s6,s9,s12,s19,s35,s43,s94,s131,s149,s528]
        ·linarith only [hc,s0,s1,s10,s15,s19,s24,s26,s31,s34,s42,s74,s92,s131]
       ·rcases s131 with s131 | s131
        ·rcases s52 with s52 | s52
         ·rcases s93 with s93 | s93
          ·rcases s151 with s151 | s151
           ·linarith only [hc,s0,s3,s6,s10,s18,s22,s24,s26,s44,s52,s74,s93,s131,s151,s249,s368]
           ·rcases s73 with s73 | s73
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s151]
             ·linarith only [hc,s1,s9,s18,s24,s26,s40,s44,s52,s62,s73,s93,s149,s249,s368]
             ·linarith only [s8,s21,s62,s94,s149,s151]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s151]
             ·linarith only [hc,s1,s6,s10,s18,s21,s40,s44,s52,s62,s73,s74,s93,s94,s149,s151,s249,s368]
             ·linarith only [s8,s21,s62,s94,s149,s151]
          ·linarith only [s14,s93,s94]
         ·linarith only [s3,s18,s22,s44,s52,s94,s131,s149,s368]
        ·linarith only [hc,s0,s1,s10,s24,s26,s30,s31,s34,s42,s74,s92,s131,s249]
      ·rcases s54 with s54 | s54
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s22,s24,s31,s42,s44,s51,s74,s94,s368]
        ·linarith only [hc,s0,s1,s3,s6,s9,s10,s18,s22,s24,s31,s42,s44,s51,s54,s74,s94,s368]
        ·linarith only [hc,s0,s1,s3,s9,s12,s14,s18,s22,s24,s31,s44,s51,s54,s94,s368]
       ·linarith only [hc,s0,s1,s9,s10,s12,s14,s18,s24,s31,s42,s44,s54,s94,s368]
     ·rcases s99 with s99 | s99
      ·linarith only [hc,s1,s6,s9,s12,s15,s17,s18,s24,s25,s31,s44,s74,s99,s149,s368]
      ·rcases s98 with s98 | s98
       ·linarith only [s9,s98,s99]
       ·rcases s53 with s53 | s53
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s1,s3,s6,s10,s12,s22,s26,s31,s42,s44,s51,s53,s74,s98,s149,s368]
         ·linarith only [hc,s1,s3,s6,s10,s18,s22,s24,s25,s31,s42,s44,s51,s53,s74,s98,s149,s368]
         ·linarith only [hc,s1,s3,s6,s10,s12,s18,s22,s26,s31,s42,s44,s51,s53,s74,s98,s149,s368]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s1,s3,s6,s10,s12,s18,s22,s26,s31,s42,s44,s51,s53,s74,s98,s149,s368]
         ·linarith only [hc,s1,s3,s6,s10,s14,s18,s22,s25,s31,s42,s44,s51,s53,s74,s98,s149,s368]
         ·linarith only [hc,s1,s3,s6,s10,s12,s18,s22,s26,s31,s42,s44,s51,s53,s74,s98,s149,s368]
    ·rcases s149 with s149 | s149
     ·rcases s94 with s94 | s94
      ·linarith only [hc,s1,s10,s19,s21,s24,s31,s34,s42,s43,s44,s74,s92,s94,s149,s368]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s0,s1,s6,s9,s10,s14,s23,s24,s31,s42,s44,s51,s74,s94,s368]
       ·rcases s62 with s62 | s62 | s62
        ·linarith only [hc,s0,s9,s12,s21,s24,s30,s34,s44,s62,s72,s74,s92,s94,s368]
        ·rcases s50 with s50 | s50
         ·linarith only [hc,s0,s12,s21,s24,s27,s30,s34,s44,s50,s72,s74,s92,s94,s368]
         ·rcases s53 with s53 | s53
          ·rcases s247 with s247 | s247
           ·linarith only [hc,s0,s9,s10,s15,s34,s44,s50,s53,s72,s74,s92,s94,s247,s368]
           ·linarith only [hc,s3,s9,s10,s14,s18,s20,s21,s34,s44,s50,s51,s53,s62,s74,s92,s149,s247,s368]
          ·rcases s60 with s60 | s60
           ·rcases s104 with s104 | s104
            ·rcases s55 with s55 | s55
             ·rcases s91 with s91 | s91
              ·rcases s54 with s54 | s54
               ·linarith only [hc,s9,s14,s18,s20,s21,s30,s32,s44,s50,s53,s54,s55,s91,s149,s368]
               ·linarith only [hc,s9,s14,s18,s20,s21,s30,s32,s44,s50,s53,s54,s55,s91,s149,s368]
              ·rcases s247 with s247 | s247
               ·linarith only [hc,s0,s9,s20,s24,s33,s34,s42,s44,s51,s55,s60,s62,s72,s74,s91,s92,s104,s247,s368]
               ·linarith only [hc,s9,s14,s18,s20,s21,s24,s33,s34,s44,s51,s60,s62,s72,s74,s91,s92,s149,s247,s368]
             ·rcases s151 with s151 | s151
              ·linarith only [hc,s0,s9,s12,s21,s24,s30,s34,s44,s72,s74,s92,s94,s151,s368]
              ·rcases s91 with s91 | s91
               ·rcases s1118 with s1118 | s1118
                ·linarith only [hc,s0,s4,s9,s20,s23,s30,s32,s35,s44,s50,s51,s53,s55,s60,s91,s151,s368,s1118]
                ·rcases s5094 with s5094 | s5094
                 ·rcases s90 with s90 | s90
                  ·rcases s337 with s337 | s337
                   ·linarith only [hc,s1,s4,s9,s18,s24,s40,s44,s51,s55,s60,s62,s72,s90,s149,s337,s368]
                   ·rcases s362 with s362 | s362
                    ·linarith only [s14,s21,s32,s53,s55,s90,s91,s149,s362,s368]
                    ·rcases s63 with s63 | s63
                     ·rcases s86 with s86 | s86
                      ·rcases s613 with s613 | s613
                       ·linarith only [s1,s8,s18,s24,s40,s44,s55,s72,s86,s90,s149,s337,s368,s613,s5094]
                       ·linarith only [hc,s0,s8,s14,s23,s24,s44,s51,s55,s60,s62,s63,s86,s90,s368,s613]
                      ·linarith only [hc,s0,s9,s12,s18,s24,s34,s44,s51,s55,s60,s62,s72,s86,s337,s362,s1118]
                     ·linarith only [hc,s0,s3,s9,s12,s18,s21,s24,s44,s51,s55,s60,s62,s63,s90,s337,s362]
                  ·linarith only [hc,s9,s12,s14,s18,s20,s21,s34,s44,s50,s53,s55,s90,s149,s1118,s5094]
                 ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s44,s51,s53,s55,s62,s368,s5094]
               ·rcases s247 with s247 | s247
                ·linarith only [hc,s0,s4,s9,s14,s20,s24,s33,s34,s44,s51,s55,s60,s62,s72,s74,s91,s92,s247,s368]
                ·linarith only [hc,s3,s9,s10,s14,s18,s21,s33,s34,s44,s50,s51,s55,s62,s91,s92,s94,s247,s368]
            ·linarith only [hc,s0,s5,s9,s18,s20,s21,s24,s34,s42,s44,s51,s60,s62,s72,s74,s92,s94,s104]
           ·rcases s81 with s81 | s81
            ·linarith only [hc,s0,s3,s5,s9,s10,s14,s17,s18,s24,s25,s34,s44,s51,s62,s72,s81,s92,s368]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s3,s5,s9,s14,s18,s20,s21,s24,s34,s42,s44,s51,s54,s60,s62,s92,s149]
             ·rcases s55 with s55 | s55
              ·linarith only [hc,s3,s5,s9,s14,s18,s20,s21,s34,s44,s51,s53,s54,s55,s60,s62,s92,s149]
              ·rcases s136 with s136 | s136
               ·rcases s84 with s84 | s84
                ·rcases s395 with s395 | s395
                 ·linarith only [s3,s5,s9,s12,s18,s34,s60,s92,s149,s395]
                 ·rcases s100 with s100 | s100
                  ·rcases s61 with s61 | s61 | s61
                   ·linarith only [s0,s3,s5,s20,s24,s32,s34,s55,s60,s61,s92,s94,s100,s136]
                   ·linarith only [s0,s3,s5,s17,s20,s24,s32,s34,s55,s60,s61,s92,s94,s100,s136]
                   ·linarith only [s1,s3,s5,s8,s13,s17,s20,s24,s32,s34,s40,s44,s55,s60,s61,s84,s92,s100,s136,s149]
                  ·rcases s61 with s61 | s61 | s61
                   ·linarith only [hc,s0,s3,s9,s18,s24,s30,s34,s44,s54,s60,s61,s72,s74,s92,s100,s395]
                   ·linarith only [hc,s0,s3,s9,s18,s20,s24,s30,s44,s54,s60,s61,s72,s100,s395]
                   ·linarith only [hc,s0,s3,s9,s18,s24,s30,s44,s54,s60,s61,s84,s100,s395]
                ·linarith only [hc,s1,s5,s9,s14,s18,s21,s24,s25,s31,s34,s44,s54,s72,s84,s92,s149]
               ·linarith only [hc,s5,s9,s10,s14,s18,s25,s33,s34,s44,s50,s54,s72,s81,s92,s136,s149,s368]
        ·rcases s60 with s60 | s60
         ·rcases s151 with s151 | s151
          ·linarith only [hc,s0,s9,s12,s21,s24,s30,s34,s44,s72,s74,s92,s94,s151,s368]
          ·rcases s53 with s53 | s53
           ·rcases s247 with s247 | s247
            ·linarith only [hc,s10,s34,s42,s44,s53,s62,s72,s74,s92,s94,s149,s151,s247,s368]
            ·linarith only [hc,s9,s14,s21,s34,s44,s53,s62,s72,s74,s92,s149,s247,s368]
           ·rcases s104 with s104 | s104
            ·rcases s93 with s93 | s93
             ·linarith only [s13,s93,s94]
             ·rcases s55 with s55 | s55
              ·rcases s84 with s84 | s84
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [s61,s151]
                ·linarith only [hc,s0,s4,s9,s14,s20,s21,s24,s30,s44,s53,s60,s61,s72,s368]
                ·rcases s91 with s91 | s91
                 ·rcases s54 with s54 | s54
                  ·linarith only [hc,s9,s14,s20,s21,s30,s32,s44,s53,s54,s55,s61,s72,s91,s149,s368]
                  ·linarith only [hc,s9,s14,s20,s21,s30,s32,s44,s53,s54,s55,s61,s72,s91,s149,s368]
                 ·rcases s362 with s362 | s362
                  ·rcases s77 with s77 | s77
                   ·rcases s247 with s247 | s247
                    ·rcases s144 with s144 | s144
                     ·linarith only [hc,s3,s5,s14,s21,s23,s24,s34,s44,s51,s55,s62,s72,s77,s144,s149,s362,s368]
                     ·linarith only [s8,s14,s24,s35,s42,s72,s74,s77,s104,s144,s149,s247,s362,s368]
                    ·linarith only [hc,s3,s14,s21,s23,s24,s34,s44,s51,s55,s62,s72,s77,s92,s149,s247,s362,s368]
                   ·rcases s247 with s247 | s247
                    ·linarith only [s1,s8,s14,s24,s33,s40,s72,s74,s77,s84,s91,s104,s149,s247,s362,s368]
                    ·linarith only [hc,s14,s21,s24,s33,s34,s44,s62,s72,s74,s77,s91,s92,s149,s247,s362,s368]
                  ·rcases s54 with s54 | s54
                   ·linarith only [hc,s0,s9,s21,s44,s53,s54,s55,s62,s72,s84,s93,s362]
                   ·linarith only [hc,s0,s9,s21,s44,s53,s54,s55,s62,s72,s84,s93,s362]
               ·linarith only [hc,s0,s9,s14,s18,s21,s23,s24,s42,s51,s53,s55,s60,s62,s84]
              ·rcases s84 with s84 | s84
               ·rcases s77 with s77 | s77
                ·rcases s146 with s146 | s146
                 ·linarith only [s5,s8,s14,s24,s34,s42,s72,s74,s77,s92,s104,s146,s149,s368]
                 ·rcases s450 with s450 | s450
                  ·rcases s63 with s63 | s63
                   ·rcases s613 with s613 | s613
                    ·linarith only [hc,s13,s21,s44,s53,s55,s62,s63,s72,s77,s149,s368,s613]
                    ·linarith only [hc,s0,s8,s14,s44,s53,s55,s62,s63,s72,s77,s368,s613]
                   ·linarith only [hc,s0,s3,s23,s24,s44,s51,s55,s62,s63,s72,s77,s93,s146,s368,s450]
                  ·rcases s337 with s337 | s337
                   ·linarith only [hc,s0,s8,s10,s18,s21,s24,s44,s55,s62,s84,s93,s337,s450]
                   ·rcases s362 with s362 | s362
                    ·linarith only [hc,s3,s9,s14,s21,s23,s24,s44,s51,s55,s62,s77,s146,s149,s362,s368]
                    ·linarith only [hc,s0,s8,s10,s18,s21,s44,s53,s55,s62,s84,s337,s362,s450]
                ·rcases s91 with s91 | s91
                 ·rcases s1118 with s1118 | s1118
                  ·linarith only [hc,s0,s4,s9,s20,s30,s32,s35,s42,s44,s53,s55,s60,s72,s91,s93,s368,s1118]
                  ·rcases s5613 with s5613 | s5613
                   ·rcases s613 with s613 | s613
                    ·linarith only [hc,s13,s18,s21,s24,s33,s44,s55,s62,s72,s77,s149,s368,s613,s5613]
                    ·rcases s2136 with s2136 | s2136
                     ·rcases s56 with s56 | s56 | s56
                      ·linarith only [hc,s0,s9,s14,s44,s53,s55,s56,s60,s62,s72,s368,s613]
                      ·rcases s63 with s63 | s63
                       ·linarith only [hc,s0,s8,s14,s23,s33,s44,s51,s55,s56,s60,s62,s63,s77,s368,s613,s5613]
                       ·linarith only [s3,s8,s21,s23,s34,s51,s55,s56,s63,s149,s368,s1118,s2136,s5613]
                      ·linarith only [hc,s0,s4,s9,s14,s18,s33,s44,s55,s56,s60,s62,s72,s77,s368,s5613]
                     ·linarith only [hc,s0,s10,s14,s18,s24,s33,s34,s44,s55,s62,s72,s77,s84,s613,s1118,s2136]
                   ·linarith only [hc,s9,s12,s18,s20,s21,s30,s32,s34,s44,s53,s55,s62,s149,s368,s1118,s5613]
                 ·rcases s146 with s146 | s146
                  ·linarith only [s5,s8,s14,s24,s33,s34,s42,s72,s74,s77,s91,s92,s104,s146,s149,s368]
                  ·linarith only [hc,s0,s9,s10,s18,s21,s33,s44,s55,s62,s72,s77,s91,s93,s94,s146]
               ·linarith only [hc,s0,s1,s9,s14,s18,s23,s24,s31,s42,s51,s60,s62,s84]
            ·linarith only [hc,s0,s5,s9,s21,s24,s34,s42,s44,s62,s72,s74,s92,s94,s104]
         ·rcases s54 with s54 | s54
          ·linarith only [hc,s3,s5,s9,s14,s18,s21,s24,s34,s42,s44,s54,s60,s62,s92,s149]
          ·rcases s55 with s55 | s55
           ·linarith only [hc,s3,s5,s9,s14,s18,s21,s24,s34,s42,s44,s54,s55,s60,s62,s92,s149]
           ·rcases s395 with s395 | s395
            ·linarith only [s3,s5,s12,s18,s27,s34,s60,s92,s149,s395]
            ·rcases s249 with s249 | s249
             ·rcases s1088 with s1088 | s1088
              ·rcases s84 with s84 | s84
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s3,s9,s18,s24,s30,s34,s44,s55,s60,s61,s72,s74,s92,s368,s395]
                ·linarith only [hc,s0,s3,s9,s18,s20,s24,s30,s44,s54,s60,s61,s72,s368,s395]
                ·linarith only [hc,s0,s3,s9,s18,s24,s30,s44,s54,s60,s61,s84,s395,s1088]
               ·linarith only [hc,s1,s5,s9,s14,s18,s21,s24,s25,s31,s34,s44,s54,s72,s84,s92,s149]
              ·linarith only [s1,s3,s5,s9,s13,s17,s24,s31,s34,s55,s60,s72,s92,s149,s249,s368,s1088]
             ·rcases s77 with s77 | s77
              ·rcases s63 with s63 | s63
               ·linarith only [s0,s3,s8,s55,s60,s63,s77]
               ·linarith only [hc,s3,s5,s8,s14,s18,s21,s24,s34,s44,s55,s60,s62,s63,s77,s92,s149]
              ·rcases s90 with s90 | s90
               ·rcases s63 with s63 | s63
                ·linarith only [s0,s3,s8,s55,s60,s63,s77,s90]
                ·linarith only [hc,s3,s5,s8,s14,s18,s21,s24,s34,s44,s55,s60,s62,s63,s77,s90,s92,s149]
               ·linarith only [hc,s1,s3,s5,s18,s20,s21,s24,s30,s31,s34,s42,s44,s54,s60,s90,s92,s149,s249]
       ·linarith only [hc,s0,s1,s9,s12,s18,s21,s23,s24,s31,s42,s44,s51,s94,s368]
     ·rcases s52 with s52 | s52
      ·rcases s61 with s61 | s61 | s61
       ·linarith only [hc,s6,s9,s11,s12,s15,s17,s23,s24,s44,s52,s61,s72,s74,s149,s368]
       ·linarith only [hc,s6,s9,s12,s14,s15,s18,s20,s23,s24,s44,s52,s61,s72,s74,s149,s368]
       ·rcases s56 with s56 | s56 | s56
        ·linarith only [s3,s56,s149]
        ·rcases s312 with s312 | s312
         ·rcases s1138 with s1138 | s1138
          ·linarith only [hc,s3,s5,s10,s21,s24,s34,s42,s44,s56,s61,s74,s312,s368,s1138]
          ·linarith only [s4,s6,s11,s35,s149,s312,s1138]
         ·linarith only [hc,s10,s14,s17,s18,s23,s24,s44,s52,s56,s61,s149,s312,s368]
        ·linarith only [hc,s6,s9,s12,s14,s15,s18,s23,s24,s44,s52,s56,s61,s74,s149,s368]
      ·rcases s63 with s63 | s63
       ·rcases s54 with s54 | s54
        ·rcases s60 with s60 | s60
         ·rcases s151 with s151 | s151
          ·linarith only [hc,s6,s9,s11,s15,s16,s18,s24,s28,s44,s72,s74,s149,s151,s368]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [s61,s151]
           ·linarith only [hc,s3,s6,s9,s12,s14,s20,s23,s24,s44,s52,s54,s61,s72,s74,s149,s151,s368]
           ·rcases s98 with s98 | s98
            ·linarith only [s4,s5,s6,s9,s12,s17,s23,s52,s60,s61,s98,s151]
            ·rcases s614 with s614 | s614
             ·rcases s84 with s84 | s84
              ·rcases s145 with s145 | s145
               ·linarith only [s5,s6,s13,s16,s18,s145]
               ·rcases s147 with s147 | s147
                ·linarith only [hc,s5,s6,s10,s15,s21,s24,s44,s61,s74,s98,s145,s147,s368]
                ·rcases s156 with s156 | s156
                 ·rcases s1284 with s1284 | s1284
                  ·rcases s90 with s90 | s90
                   ·rcases s56 with s56 | s56 | s56
                    ·linarith only [s3,s56,s149]
                    ·rcases s1243 with s1243 | s1243
                     ·rcases s55 with s55 | s55
                      ·linarith only [hc,s3,s8,s21,s23,s24,s44,s52,s55,s56,s61,s63,s147,s149,s368,s1243]
                      ·linarith only [hc,s3,s8,s14,s21,s23,s24,s44,s52,s55,s56,s61,s63,s149,s368]
                     ·rcases s55 with s55 | s55
                      ·linarith only [hc,s3,s8,s14,s21,s23,s24,s44,s52,s55,s56,s61,s63,s147,s149,s1243]
                      ·linarith only [hc,s3,s8,s14,s23,s24,s44,s52,s55,s56,s61,s63,s147,s149,s368,s1243]
                    ·rcases s77 with s77 | s77
                     ·linarith only [s56,s77]
                     ·linarith only [s56,s77,s90]
                   ·linarith only [hc,s3,s6,s12,s14,s18,s20,s23,s24,s34,s44,s52,s54,s61,s74,s90,s98,s149,s1284]
                  ·linarith only [hc,s4,s6,s10,s15,s23,s24,s35,s44,s52,s60,s61,s63,s92,s98,s156,s368,s1284]
                 ·linarith only [hc,s4,s9,s10,s14,s23,s24,s42,s44,s52,s60,s61,s84,s147,s149,s156]
              ·linarith only [hc,s1,s9,s14,s18,s21,s23,s24,s31,s52,s54,s60,s61,s63,s84,s98,s614]
             ·linarith only [hc,s1,s4,s6,s10,s15,s21,s23,s24,s31,s42,s44,s52,s60,s74,s98,s149,s614]
         ·rcases s84 with s84 | s84
          ·linarith only [hc,s1,s3,s6,s9,s11,s15,s18,s24,s31,s44,s54,s60,s63,s74,s84,s149]
          ·linarith only [hc,s1,s3,s4,s5,s9,s21,s23,s24,s31,s34,s42,s44,s52,s54,s63,s74,s84,s92]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s6,s11,s12,s15,s16,s17,s24,s27,s44,s61,s72,s74,s149,s368]
         ·linarith only [hc,s6,s9,s12,s14,s15,s18,s20,s24,s44,s54,s61,s72,s74,s149,s368]
         ·rcases s614 with s614 | s614
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [s3,s56,s149]
           ·rcases s60 with s60 | s60
            ·rcases s84 with s84 | s84
             ·rcases s145 with s145 | s145
              ·linarith only [s5,s6,s13,s26,s145]
              ·rcases s249 with s249 | s249
               ·linarith only [hc,s3,s15,s17,s21,s23,s24,s44,s52,s56,s61,s145,s149,s249,s368]
               ·rcases s156 with s156 | s156
                ·rcases s1243 with s1243 | s1243
                 ·rcases s55 with s55 | s55
                  ·linarith only [hc,s3,s8,s18,s23,s24,s44,s52,s55,s56,s61,s63,s149,s156,s368,s1243]
                  ·linarith only [hc,s3,s8,s14,s21,s23,s24,s44,s52,s55,s56,s61,s63,s149,s368]
                 ·rcases s55 with s55 | s55
                  ·linarith only [s3,s5,s6,s8,s14,s23,s52,s55,s56,s63,s156,s368,s1243]
                  ·linarith only [s3,s8,s14,s23,s52,s55,s56,s63,s149,s156,s368,s1243]
                ·linarith only [hc,s4,s6,s8,s10,s14,s23,s24,s44,s52,s60,s61,s74,s84,s149,s156,s249]
             ·linarith only [hc,s1,s4,s14,s21,s23,s24,s31,s52,s56,s60,s61,s63,s84,s149,s614]
            ·linarith only [hc,s1,s3,s8,s15,s17,s18,s24,s31,s42,s44,s56,s60,s63,s72,s149]
           ·rcases s60 with s60 | s60
            ·rcases s147 with s147 | s147
             ·linarith only [s4,s6,s9,s12,s21,s23,s24,s52,s56,s60,s61,s74,s147]
             ·rcases s98 with s98 | s98
              ·linarith only [hc,s4,s9,s12,s23,s24,s30,s44,s52,s56,s60,s61,s98,s147,s149,s368]
              ·rcases s93 with s93 | s93
               ·linarith only [hc,s4,s18,s21,s24,s44,s54,s56,s60,s61,s93,s98,s147,s149]
               ·rcases s257 with s257 | s257
                ·linarith only [hc,s5,s6,s12,s14,s21,s24,s34,s44,s56,s61,s93,s98,s257,s368]
                ·linarith only [hc,s4,s6,s9,s14,s18,s21,s24,s35,s44,s54,s56,s60,s61,s93,s149,s257]
            ·rcases s84 with s84 | s84
             ·rcases s77 with s77 | s77
              ·linarith only [s56,s77]
              ·rcases s4098 with s4098 | s4098
               ·linarith only [hc,s3,s11,s12,s15,s18,s20,s24,s27,s32,s44,s54,s60,s72,s149,s4098]
               ·linarith only [hc,s14,s18,s33,s44,s54,s56,s61,s63,s72,s77,s84,s149,s4098]
             ·linarith only [hc,s1,s3,s4,s5,s9,s12,s14,s18,s21,s24,s31,s34,s44,s54,s72,s84,s92]
          ·linarith only [hc,s1,s6,s9,s11,s21,s24,s31,s42,s44,s61,s63,s74,s149,s614]
       ·rcases s50 with s50 | s50
        ·linarith only [hc,s3,s6,s9,s11,s15,s17,s23,s24,s28,s44,s50,s52,s72,s74,s149,s368]
        ·rcases s56 with s56 | s56 | s56
         ·linarith only [s3,s56,s149]
         ·rcases s142 with s142 | s142
          ·linarith only [hc,s1,s6,s10,s11,s16,s18,s24,s31,s42,s44,s56,s74,s142,s149]
          ·rcases s60 with s60 | s60
           ·rcases s614 with s614 | s614
            ·rcases s84 with s84 | s84
             ·rcases s145 with s145 | s145
              ·linarith only [s1,s3,s4,s6,s10,s12,s13,s16,s17,s24,s31,s74,s145]
              ·rcases s249 with s249 | s249
               ·linarith only [hc,s3,s15,s17,s21,s23,s24,s42,s44,s52,s56,s145,s149,s249,s368]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [s24,s56,s61,s72,s142,s368]
                ·linarith only [s20,s24,s56,s61,s72,s368]
                ·rcases s156 with s156 | s156
                 ·rcases s94 with s94 | s94
                  ·rcases s55 with s55 | s55
                   ·rcases s632 with s632 | s632
                    ·linarith only [s3,s5,s6,s21,s23,s52,s55,s56,s94,s368,s632]
                    ·linarith only [s5,s6,s8,s10,s21,s24,s61,s74,s94,s156,s632]
                   ·rcases s632 with s632 | s632
                    ·linarith only [s3,s5,s6,s21,s23,s52,s55,s56,s63,s94,s368,s632]
                    ·linarith only [s5,s6,s8,s10,s21,s24,s61,s74,s94,s156,s632]
                  ·linarith only [hc,s3,s8,s14,s21,s23,s24,s44,s52,s56,s61,s63,s84,s94,s149,s249]
                 ·linarith only [hc,s4,s6,s8,s10,s14,s23,s24,s44,s52,s60,s61,s74,s84,s149,s156,s249]
             ·linarith only [hc,s1,s6,s8,s14,s18,s21,s23,s24,s31,s44,s52,s56,s60,s63,s74,s84,s614]
            ·linarith only [hc,s1,s4,s10,s15,s21,s23,s24,s31,s34,s44,s52,s56,s60,s74,s92,s142,s149,s614]
           ·rcases s84 with s84 | s84
            ·linarith only [hc,s1,s3,s6,s8,s11,s18,s24,s31,s42,s44,s56,s60,s63,s74,s84,s149]
            ·linarith only [hc,s1,s3,s6,s8,s11,s21,s23,s24,s31,s42,s44,s52,s56,s63,s74,s84,s149]
         ·rcases s60 with s60 | s60
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s6,s11,s15,s24,s27,s44,s56,s61,s72,s74,s149,s368]
           ·linarith only [hc,s4,s6,s9,s12,s14,s20,s21,s23,s24,s44,s52,s60,s61,s72,s74,s149,s368]
           ·rcases s147 with s147 | s147
            ·linarith only [s4,s6,s9,s12,s21,s23,s24,s52,s56,s60,s61,s74,s147]
            ·rcases s98 with s98 | s98
             ·linarith only [hc,s4,s9,s12,s15,s23,s24,s44,s52,s56,s60,s61,s98,s147,s149,s368]
             ·rcases s1628 with s1628 | s1628
              ·rcases s565 with s565 | s565
               ·linarith only [hc,s5,s6,s9,s12,s14,s21,s24,s34,s44,s56,s61,s368,s565,s1628]
               ·linarith only [hc,s4,s6,s9,s12,s14,s21,s23,s24,s35,s44,s52,s60,s61,s63,s149,s368,s565]
              ·rcases s93 with s93 | s93
               ·linarith only [hc,s4,s9,s21,s23,s24,s44,s52,s56,s60,s61,s93,s98,s147,s149,s368]
               ·linarith only [s14,s93,s1628]
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s3,s6,s9,s11,s15,s18,s44,s50,s53,s56,s60,s72,s74,s149,s368]
           ·rcases s77 with s77 | s77
            ·linarith only [s56,s77]
            ·rcases s55 with s55 | s55
             ·rcases s91 with s91 | s91
              ·rcases s54 with s54 | s54
               ·linarith only [hc,s3,s4,s9,s11,s15,s18,s20,s21,s32,s44,s50,s53,s54,s55,s60,s91]
               ·linarith only [hc,s3,s4,s9,s11,s15,s18,s20,s21,s32,s44,s50,s53,s54,s55,s60,s91]
              ·linarith only [s33,s34,s56,s74,s77,s91,s92]
             ·rcases s184 with s184 | s184
              ·rcases s1005 with s1005 | s1005
               ·linarith only [s3,s4,s5,s18,s20,s32,s34,s53,s56,s92,s184,s1005]
               ·rcases s99 with s99 | s99
                ·linarith only [s5,s6,s9,s12,s99,s1005]
                ·rcases s98 with s98 | s98
                 ·linarith only [s9,s98,s99]
                 ·rcases s1361 with s1361 | s1361
                  ·rcases s144 with s144 | s144
                   ·linarith only [hc,s3,s5,s6,s9,s12,s14,s18,s21,s34,s44,s50,s53,s55,s60,s63,s144]
                   ·linarith only [hc,s4,s6,s15,s23,s35,s44,s50,s52,s53,s55,s56,s98,s144,s149,s1005,s1361]
                  ·linarith only [hc,s3,s4,s5,s14,s18,s34,s44,s50,s53,s55,s56,s63,s72,s92,s98,s1361]
              ·linarith only [hc,s3,s9,s11,s15,s18,s28,s33,s44,s50,s55,s60,s72,s77,s149,s184]
    ·rcases s131 with s131 | s131
     ·rcases s98 with s98 | s98
      ·linarith only [hc,s1,s5,s6,s9,s12,s15,s18,s21,s24,s25,s31,s98,s131,s368]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s1,s3,s6,s10,s18,s21,s22,s23,s24,s25,s31,s42,s51,s74,s98,s131,s368]
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s1,s3,s6,s9,s10,s18,s21,s22,s24,s31,s42,s51,s54,s74,s98,s131,s368]
        ·linarith only [hc,s1,s3,s10,s15,s17,s18,s21,s22,s24,s31,s42,s51,s54,s98,s131,s368]
       ·linarith only [hc,s1,s3,s12,s18,s21,s22,s24,s25,s26,s31,s42,s51,s98,s131,s368]
     ·linarith only [hc,s0,s1,s10,s15,s16,s18,s19,s24,s31,s34,s42,s74,s92,s131]
   ·rcases s75 with s75 | s75
    ·rcases s65 with s65 | s65
     ·rcases s368 with s368 | s368 | s368
      ·rcases s56 with s56 | s56 | s56
       ·rcases s94 with s94 | s94
        ·rcases s131 with s131 | s131
         ·rcases s52 with s52 | s52
          ·rcases s73 with s73 | s73
           ·rcases s81 with s81 | s81
            ·rcases s82 with s82 | s82
             ·linarith only [s3,s6,s9,s10,s12,s18,s22,s32,s52,s56,s74,s75,s81,s82,s94]
             ·linarith only [s3,s6,s18,s22,s33,s44,s52,s56,s72,s74,s82,s94,s131,s368]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s24,s44,s62,s65,s73,s81,s131,s368]
             ·rcases s337 with s337 | s337
              ·linarith only [hc,s1,s3,s18,s24,s26,s40,s44,s52,s56,s62,s65,s73,s81,s337,s368]
              ·rcases s93 with s93 | s93
               ·linarith only [s3,s26,s56,s93,s337]
               ·linarith only [s14,s93,s94]
             ·linarith only [s8,s24,s62,s65,s73,s81,s368]
           ·rcases s82 with s82 | s82
            ·linarith only [s3,s6,s9,s10,s12,s18,s22,s32,s52,s56,s73,s74,s75,s82,s94,s368]
            ·linarith only [s3,s6,s18,s22,s33,s44,s52,s56,s72,s74,s82,s94,s131,s368]
          ·linarith only [s3,s18,s22,s44,s52,s56,s94,s131,s368]
         ·linarith only [hc,s0,s1,s10,s11,s18,s19,s25,s26,s31,s34,s40,s42,s74,s75,s92,s131]
        ·rcases s54 with s54 | s54
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s20,s22,s31,s42,s44,s51,s74,s75,s94,s368]
          ·linarith only [hc,s0,s1,s3,s6,s9,s10,s18,s20,s22,s31,s42,s44,s51,s54,s74,s75,s94,s368]
          ·linarith only [hc,s0,s1,s3,s9,s12,s14,s18,s20,s22,s31,s44,s51,s54,s75,s94,s368]
         ·linarith only [hc,s0,s1,s9,s10,s12,s14,s18,s31,s40,s42,s44,s54,s75,s94,s368]
       ·rcases s249 with s249 | s249
        ·linarith only [hc,s1,s3,s4,s12,s18,s20,s25,s26,s31,s42,s44,s56,s75,s249,s368]
        ·rcases s94 with s94 | s94
         ·rcases s131 with s131 | s131
          ·rcases s73 with s73 | s73
           ·rcases s149 with s149 | s149
            ·rcases s52 with s52 | s52
             ·rcases s81 with s81 | s81
              ·linarith only [s0,s3,s6,s8,s10,s12,s18,s22,s52,s74,s75,s81,s94,s249]
              ·rcases s93 with s93 | s93
               ·rcases s62 with s62 | s62 | s62
                ·linarith only [s24,s44,s56,s62,s73,s81,s131,s368]
                ·linarith only [hc,s18,s20,s24,s26,s44,s52,s56,s62,s73,s93,s249,s368]
                ·linarith only [s8,s24,s56,s62,s73,s81,s368]
               ·linarith only [s14,s93,s94]
             ·linarith only [s3,s18,s22,s44,s52,s94,s131,s149,s368]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s1,s3,s6,s8,s10,s12,s14,s20,s22,s31,s44,s51,s74,s75,s149,s249,s368]
             ·linarith only [hc,s1,s3,s6,s8,s10,s14,s18,s20,s22,s25,s31,s44,s51,s74,s75,s149,s249,s368]
             ·linarith only [hc,s1,s3,s6,s8,s10,s12,s14,s18,s22,s24,s31,s44,s51,s74,s149,s249,s368]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [s0,s3,s6,s8,s10,s12,s22,s51,s73,s74,s75,s94,s249,s368]
            ·linarith only [s0,s3,s6,s10,s12,s18,s22,s25,s51,s73,s74,s75,s94,s249,s368]
            ·linarith only [s0,s3,s6,s8,s10,s12,s18,s22,s51,s73,s74,s75,s94,s249,s368]
          ·linarith only [hc,s0,s1,s8,s10,s15,s16,s18,s25,s34,s40,s42,s74,s75,s92,s131,s249]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s0,s1,s3,s6,s10,s14,s20,s22,s31,s42,s44,s51,s56,s74,s75,s94,s368]
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s0,s3,s14,s18,s20,s22,s25,s30,s44,s50,s51,s56,s75,s94,s368]
           ·linarith only [hc,s0,s3,s14,s18,s20,s22,s25,s30,s44,s50,s51,s56,s75,s94,s368]
          ·linarith only [hc,s0,s1,s3,s12,s14,s18,s20,s22,s30,s31,s44,s51,s56,s75,s94,s368]
       ·linarith only [s56,s65]
      ·linarith only [s20,s65,s72,s368]
      ·rcases s131 with s131 | s131
       ·rcases s62 with s62 | s62 | s62
        ·linarith only [hc,s0,s9,s12,s14,s18,s21,s24,s25,s29,s62,s131,s368]
        ·rcases s51 with s51 | s51 | s51
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [hc,s3,s9,s14,s20,s21,s22,s24,s42,s51,s56,s62,s131,s368]
          ·linarith only [hc,s3,s14,s18,s20,s21,s22,s24,s25,s26,s42,s51,s56,s62,s131,s368]
          ·linarith only [s56,s65]
         ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s22,s24,s25,s42,s51,s62,s131,s368]
         ·linarith only [hc,s1,s3,s12,s17,s18,s21,s22,s24,s25,s31,s40,s42,s51,s62,s65,s131,s368]
        ·linarith only [hc,s6,s9,s14,s17,s18,s21,s24,s25,s42,s62,s65,s74,s131,s368]
       ·linarith only [hc,s0,s1,s15,s16,s18,s19,s25,s31,s34,s40,s42,s65,s72,s74,s92,s131,s368]
     ·rcases s73 with s73 | s73
      ·rcases s368 with s368 | s368 | s368
       ·rcases s149 with s149 | s149
        ·rcases s94 with s94 | s94
         ·rcases s395 with s395 | s395
          ·rcases s131 with s131 | s131
           ·linarith only [s1,s12,s19,s27,s43,s94,s131,s149,s395]
           ·linarith only [hc,s0,s1,s5,s18,s19,s25,s26,s31,s34,s40,s42,s75,s92,s131,s395]
          ·rcases s77 with s77 | s77
           ·rcases s171 with s171 | s171
            ·rcases s156 with s156 | s156
             ·rcases s52 with s52 | s52
              ·rcases s62 with s62 | s62 | s62
               ·rcases s81 with s81 | s81
                ·rcases s82 with s82 | s82
                 ·linarith only [s3,s6,s9,s10,s12,s18,s22,s32,s52,s74,s75,s81,s82,s94,s149]
                 ·linarith only [s3,s6,s10,s18,s22,s33,s52,s74,s75,s82,s94,s149,s156,s395]
                ·linarith only [s24,s62,s73,s77,s81,s156]
               ·rcases s249 with s249 | s249
                ·linarith only [s9,s12,s18,s24,s52,s62,s73,s94,s149,s156,s249]
                ·rcases s337 with s337 | s337
                 ·linarith only [hc,s1,s6,s10,s18,s24,s26,s35,s40,s44,s52,s62,s73,s74,s149,s171,s249,s337,s368]
                 ·rcases s93 with s93 | s93
                  ·linarith only [s26,s93,s149,s337]
                  ·linarith only [s14,s93,s94]
               ·linarith only [s3,s6,s10,s12,s18,s19,s22,s24,s52,s62,s74,s94,s149,s368]
              ·linarith only [s3,s18,s22,s52,s94,s149,s156]
             ·linarith only [hc,s0,s1,s10,s19,s20,s26,s34,s40,s42,s44,s74,s75,s92,s156,s368,s395]
            ·rcases s422 with s422 | s422
             ·linarith only [hc,s0,s1,s6,s9,s10,s12,s14,s26,s31,s34,s74,s171,s422]
             ·rcases s280 with s280 | s280
              ·linarith only [s0,s6,s9,s10,s12,s24,s34,s74,s94,s171,s280]
              ·rcases s53 with s53 | s53
               ·rcases s93 with s93 | s93
                ·rcases s61 with s61 | s61 | s61
                 ·linarith only [s24,s61,s395,s422]
                 ·linarith only [hc,s0,s6,s9,s10,s26,s34,s53,s61,s73,s74,s93,s171,s280]
                 ·linarith only [s10,s21,s24,s61,s94,s149,s395,s422]
                ·linarith only [s14,s93,s94]
               ·linarith only [s10,s18,s53,s94,s149,s395,s422]
           ·rcases s62 with s62 | s62 | s62
            ·linarith only [hc,s0,s1,s10,s24,s26,s34,s40,s42,s44,s62,s73,s74,s77,s92,s368,s395]
            ·rcases s131 with s131 | s131
             ·rcases s52 with s52 | s52
              ·rcases s337 with s337 | s337
               ·linarith only [hc,s1,s18,s24,s26,s40,s44,s52,s62,s73,s77,s149,s337,s368]
               ·rcases s93 with s93 | s93
                ·linarith only [s26,s93,s149,s337]
                ·linarith only [s14,s93,s94]
              ·linarith only [s3,s18,s22,s44,s52,s94,s131,s149,s368]
             ·linarith only [hc,s0,s1,s10,s24,s26,s31,s34,s40,s42,s74,s77,s92,s131,s395]
            ·linarith only [s8,s24,s62,s73,s77,s368]
         ·rcases s181 with s181 | s181
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s20,s22,s31,s44,s51,s74,s75,s94,s181,s368]
           ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s18,s20,s22,s25,s31,s44,s51,s74,s75,s181,s368]
           ·linarith only [hc,s0,s1,s3,s9,s12,s14,s18,s20,s22,s31,s44,s51,s75,s94,s181,s368]
          ·linarith only [hc,s0,s1,s6,s9,s10,s14,s18,s20,s25,s31,s40,s44,s74,s75,s94,s181]
        ·rcases s99 with s99 | s99
         ·linarith only [hc,s1,s6,s9,s12,s15,s16,s17,s18,s20,s25,s31,s44,s74,s75,s99,s368]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s3,s56,s149]
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s1,s3,s6,s10,s12,s20,s22,s26,s31,s42,s44,s51,s56,s74,s75,s149,s368]
           ·linarith only [hc,s1,s3,s6,s10,s15,s18,s20,s22,s25,s31,s42,s44,s51,s56,s74,s75,s149,s368]
           ·linarith only [hc,s1,s3,s6,s10,s12,s18,s20,s22,s26,s31,s42,s44,s51,s56,s74,s75,s149,s368]
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s1,s3,s6,s9,s12,s14,s22,s24,s31,s44,s51,s56,s74,s99,s149,s368]
           ·linarith only [hc,s1,s3,s6,s9,s18,s22,s24,s25,s31,s42,s44,s51,s56,s74,s99,s149,s368]
           ·linarith only [hc,s1,s3,s6,s9,s12,s14,s18,s22,s24,s31,s42,s44,s51,s56,s74,s149,s368]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s1,s6,s9,s12,s20,s21,s23,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
        ·rcases s54 with s54 | s54
         ·rcases s50 with s50 | s50
          ·linarith only [hc,s6,s12,s20,s21,s24,s27,s30,s34,s44,s50,s72,s73,s74,s92,s368]
          ·linarith only [hc,s3,s6,s9,s12,s20,s21,s23,s30,s34,s44,s50,s51,s54,s72,s74,s75,s92,s368]
         ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s31,s34,s42,s44,s54,s72,s74,s75,s92,s368]
        ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s23,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
       ·rcases s91 with s91 | s91
        ·rcases s99 with s99 | s99
         ·linarith only [hc,s1,s3,s4,s12,s15,s18,s21,s24,s25,s27,s31,s32,s73,s91,s99,s368]
         ·rcases s51 with s51 | s51 | s51
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [hc,s1,s3,s9,s12,s16,s18,s21,s22,s24,s31,s32,s42,s51,s56,s73,s91,s368]
           ·linarith only [hc,s1,s3,s12,s20,s21,s22,s26,s31,s32,s42,s51,s56,s72,s75,s91,s368]
           ·linarith only [hc,s1,s3,s6,s9,s12,s21,s22,s24,s31,s32,s42,s51,s56,s73,s74,s91,s99,s368]
          ·linarith only [hc,s1,s3,s9,s18,s20,s21,s22,s24,s25,s31,s32,s40,s42,s51,s75,s91,s368]
          ·linarith only [hc,s1,s3,s9,s12,s18,s21,s22,s24,s25,s31,s32,s42,s51,s73,s91,s99,s368]
        ·rcases s131 with s131 | s131
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s1,s3,s6,s9,s10,s21,s22,s31,s33,s34,s42,s51,s72,s74,s75,s91,s92,s131,s368]
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s1,s3,s6,s9,s10,s18,s21,s22,s31,s33,s34,s42,s51,s54,s74,s75,s91,s92,s131,s368]
           ·linarith only [hc,s1,s3,s9,s10,s18,s22,s25,s31,s33,s42,s51,s54,s65,s72,s73,s91,s131,s368]
          ·linarith only [hc,s1,s3,s6,s9,s12,s18,s21,s22,s25,s31,s33,s42,s51,s72,s74,s75,s91,s131,s368]
         ·linarith only [hc,s1,s10,s16,s18,s19,s29,s30,s31,s34,s40,s42,s43,s74,s75,s92,s131]
      ·rcases s63 with s63 | s63
       ·rcases s368 with s368 | s368 | s368
        ·rcases s52 with s52 | s52
         ·rcases s94 with s94 | s94
          ·rcases s56 with s56 | s56 | s56
           ·rcases s395 with s395 | s395
            ·linarith only [s3,s9,s10,s12,s18,s22,s34,s52,s56,s73,s74,s75,s92,s94,s368,s395]
            ·rcases s82 with s82 | s82
             ·linarith only [s3,s6,s9,s10,s12,s18,s22,s32,s52,s56,s73,s74,s75,s82,s94,s368]
             ·linarith only [s0,s3,s6,s10,s18,s22,s33,s52,s73,s74,s75,s82,s94,s368,s395]
           ·linarith only [hc,s1,s3,s6,s10,s12,s18,s22,s30,s31,s34,s44,s52,s56,s73,s74,s75,s92,s94,s368]
           ·linarith only [s3,s6,s12,s18,s22,s25,s27,s52,s56,s73,s74,s75,s94,s368]
          ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s18,s22,s31,s44,s52,s63,s73,s74,s75,s94,s368]
         ·linarith only [hc,s0,s1,s3,s9,s17,s18,s22,s25,s31,s34,s42,s44,s52,s63,s73,s74,s75,s92,s368]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s1,s6,s12,s20,s21,s23,s27,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
         ·rcases s54 with s54 | s54
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s3,s6,s12,s14,s20,s21,s23,s24,s27,s34,s44,s50,s51,s54,s72,s74,s92,s368]
           ·linarith only [hc,s3,s6,s9,s12,s14,s20,s21,s23,s34,s44,s50,s51,s54,s72,s74,s75,s92,s368]
          ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s31,s34,s42,s44,s54,s72,s74,s75,s92,s368]
         ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s23,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
        ·rcases s77 with s77 | s77
         ·rcases s56 with s56 | s56 | s56
          ·rcases s91 with s91 | s91
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s3,s9,s10,s12,s18,s21,s24,s25,s27,s30,s32,s50,s56,s73,s91,s368]
            ·linarith only [hc,s3,s9,s10,s12,s18,s21,s25,s30,s32,s42,s50,s56,s73,s75,s91,s368]
           ·rcases s131 with s131 | s131
            ·rcases s50 with s50 | s50
             ·linarith only [hc,s0,s9,s14,s18,s21,s29,s33,s50,s63,s72,s75,s77,s91,s131,s368]
             ·linarith only [hc,s0,s9,s10,s14,s18,s21,s25,s33,s50,s63,s73,s75,s91,s131,s368]
            ·linarith only [hc,s0,s1,s10,s12,s16,s18,s19,s25,s31,s34,s40,s42,s74,s75,s92,s131]
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s0,s1,s16,s18,s21,s24,s25,s30,s40,s50,s56,s63,s72,s368]
           ·linarith only [hc,s10,s16,s18,s21,s25,s30,s42,s50,s56,s63,s73,s75,s368]
          ·linarith only [s56,s77]
         ·linarith only [hc,s1,s3,s4,s10,s16,s17,s18,s21,s25,s31,s42,s63,s73,s75,s77,s368]
       ·rcases s368 with s368 | s368 | s368
        ·rcases s395 with s395 | s395
         ·linarith only [hc,s1,s3,s6,s9,s12,s16,s25,s31,s34,s42,s44,s63,s73,s74,s75,s92,s368,s395]
         ·rcases s52 with s52 | s52
          ·rcases s94 with s94 | s94
           ·rcases s82 with s82 | s82
            ·linarith only [s3,s6,s9,s10,s12,s18,s22,s32,s52,s63,s73,s74,s75,s82,s94,s368]
            ·linarith only [s0,s3,s6,s10,s18,s22,s33,s52,s73,s74,s75,s82,s94,s368,s395]
           ·linarith only [hc,s0,s1,s3,s6,s9,s14,s18,s22,s31,s42,s44,s52,s63,s73,s74,s75,s94,s368]
          ·linarith only [hc,s0,s1,s3,s9,s18,s22,s25,s31,s34,s42,s44,s52,s63,s73,s74,s75,s92,s368,s395]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s1,s6,s12,s20,s21,s23,s27,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
         ·rcases s54 with s54 | s54
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s3,s6,s12,s14,s20,s21,s23,s24,s27,s34,s44,s50,s51,s54,s72,s74,s92,s368]
           ·linarith only [hc,s3,s6,s9,s12,s14,s20,s21,s23,s34,s44,s50,s51,s54,s72,s74,s75,s92,s368]
          ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s31,s34,s42,s44,s54,s72,s74,s75,s92,s368]
         ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s23,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
        ·rcases s56 with s56 | s56 | s56
         ·rcases s131 with s131 | s131
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s0,s3,s9,s12,s14,s18,s21,s25,s29,s50,s63,s73,s75,s131,s368]
           ·linarith only [hc,s3,s9,s14,s18,s21,s25,s30,s42,s50,s56,s63,s73,s75,s131,s368]
          ·linarith only [hc,s1,s3,s8,s10,s16,s18,s19,s25,s34,s40,s42,s43,s56,s74,s75,s92,s131]
         ·rcases s50 with s50 | s50
          ·linarith only [hc,s0,s1,s10,s16,s18,s21,s24,s25,s30,s34,s40,s50,s56,s72,s74,s92,s368]
          ·linarith only [hc,s10,s14,s18,s21,s25,s26,s30,s34,s42,s50,s56,s73,s74,s75,s92,s368]
         ·linarith only [hc,s0,s1,s6,s9,s12,s18,s21,s25,s31,s34,s42,s56,s73,s74,s75,s92,s368]
    ·rcases s368 with s368 | s368 | s368
     ·rcases s52 with s52 | s52
      ·rcases s94 with s94 | s94
       ·rcases s56 with s56 | s56 | s56
        ·rcases s395 with s395 | s395
         ·linarith only [s3,s9,s12,s17,s22,s34,s52,s56,s74,s75,s92,s368,s395]
         ·rcases s528 with s528 | s528
          ·linarith only [s3,s6,s9,s10,s12,s18,s22,s34,s52,s56,s74,s75,s94,s368,s528]
          ·linarith only [s0,s3,s6,s9,s10,s18,s22,s35,s52,s74,s75,s94,s368,s395,s528]
        ·linarith only [hc,s1,s3,s6,s10,s12,s18,s22,s30,s31,s34,s44,s52,s56,s74,s75,s92,s94,s368]
        ·linarith only [s3,s6,s12,s18,s22,s25,s27,s52,s56,s74,s75,s94,s368]
       ·linarith only [hc,s0,s1,s3,s6,s9,s10,s14,s18,s22,s31,s42,s44,s52,s74,s75,s94,s368]
      ·linarith only [hc,s0,s1,s3,s9,s10,s17,s18,s22,s25,s31,s34,s42,s44,s52,s74,s75,s92,s368]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s1,s6,s12,s20,s21,s23,s27,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
      ·rcases s54 with s54 | s54
       ·rcases s50 with s50 | s50
        ·linarith only [hc,s3,s6,s12,s14,s20,s21,s23,s24,s27,s34,s44,s50,s51,s54,s72,s74,s92,s368]
        ·linarith only [hc,s3,s6,s9,s12,s14,s20,s21,s23,s34,s44,s50,s51,s54,s72,s74,s75,s92,s368]
       ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s31,s34,s42,s44,s54,s72,s74,s75,s92,s368]
      ·linarith only [hc,s1,s6,s9,s12,s18,s20,s21,s23,s31,s34,s42,s44,s51,s72,s74,s75,s92,s368]
     ·rcases s56 with s56 | s56 | s56
      ·rcases s131 with s131 | s131
       ·rcases s51 with s51 | s51 | s51
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s3,s9,s14,s18,s21,s22,s24,s25,s42,s51,s56,s62,s131,s368]
         ·linarith only [hc,s3,s9,s14,s20,s21,s22,s24,s42,s51,s56,s62,s131,s368]
         ·linarith only [hc,s3,s9,s14,s18,s21,s22,s24,s25,s42,s51,s56,s62,s131,s368]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s9,s14,s18,s21,s24,s29,s30,s62,s131,s368]
         ·linarith only [hc,s0,s3,s9,s14,s18,s20,s21,s22,s24,s25,s42,s51,s62,s131,s368]
         ·linarith only [hc,s3,s9,s14,s18,s21,s22,s24,s25,s42,s51,s56,s62,s131,s368]
        ·rcases s62 with s62 | s62 | s62
         ·linarith only [hc,s0,s3,s9,s12,s14,s18,s21,s22,s24,s25,s51,s62,s131,s368]
         ·linarith only [hc,s3,s9,s12,s18,s20,s21,s22,s24,s25,s42,s51,s56,s62,s131,s368]
         ·linarith only [hc,s3,s9,s18,s21,s22,s24,s25,s30,s42,s51,s56,s62,s131,s368]
       ·linarith only [hc,s1,s16,s18,s19,s24,s25,s34,s40,s42,s43,s72,s74,s92,s131,s368]
      ·rcases s50 with s50 | s50
       ·linarith only [hc,s0,s1,s10,s18,s21,s24,s25,s26,s30,s34,s40,s50,s56,s72,s74,s92,s368]
       ·linarith only [hc,s10,s14,s18,s21,s25,s29,s30,s34,s42,s50,s56,s74,s75,s92,s368]
      ·linarith only [hc,s0,s1,s6,s9,s12,s18,s21,s25,s31,s34,s42,s56,s74,s75,s92,s368]
  ·rcases s247 with s247 | s247
   ·rcases s54 with s54 | s54
    ·rcases s51 with s51 | s51 | s51
     ·linarith only [hc,s0,s1,s3,s9,s10,s11,s22,s23,s24,s35,s42,s43,s44,s51,s74,s92,s247]
     ·linarith only [hc,s0,s1,s3,s9,s10,s11,s21,s23,s24,s35,s42,s43,s44,s51,s54,s74,s92,s247]
     ·linarith only [hc,s0,s1,s11,s12,s18,s23,s24,s27,s31,s35,s42,s44,s51,s54,s92,s247]
    ·rcases s72 with s72 | s72
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s0,s1,s3,s9,s10,s11,s18,s22,s23,s24,s31,s35,s42,s44,s51,s54,s92,s247]
      ·rcases s1361 with s1361 | s1361
       ·linarith only [hc,s0,s4,s9,s10,s11,s13,s23,s24,s25,s35,s42,s44,s51,s54,s92,s247,s1361]
       ·rcases s63 with s63 | s63
        ·rcases s6576 with s6576 | s6576 | s6576
         ·linarith only [hc,s0,s3,s11,s13,s18,s24,s25,s27,s42,s44,s54,s63,s1361,s6576]
         ·rcases s1862 with s1862 | s1862
          ·linarith only [hc,s1,s4,s9,s21,s23,s24,s25,s31,s35,s42,s44,s51,s54,s72,s92,s247,s1862,s6576]
          ·linarith only [hc,s1,s3,s11,s12,s18,s21,s24,s25,s27,s31,s42,s44,s54,s72,s1862]
         ·linarith only [hc,s0,s1,s11,s18,s21,s24,s25,s27,s31,s35,s42,s54,s63,s92,s247,s6576]
        ·rcases s65 with s65 | s65
         ·linarith only [hc,s0,s1,s3,s8,s11,s15,s21,s24,s35,s43,s44,s54,s63,s65,s92,s247,s1361]
         ·rcases s6576 with s6576 | s6576 | s6576
          ·linarith only [hc,s1,s3,s12,s15,s18,s24,s30,s35,s43,s44,s54,s65,s92,s247,s1361,s6576]
          ·rcases s1862 with s1862 | s1862
           ·linarith only [hc,s1,s9,s12,s18,s21,s23,s24,s31,s35,s42,s44,s51,s54,s63,s92,s247,s1862,s6576]
           ·linarith only [hc,s1,s3,s11,s12,s15,s18,s21,s24,s31,s42,s44,s54,s65,s72,s1862]
          ·linarith only [hc,s1,s3,s11,s12,s18,s21,s24,s25,s31,s42,s43,s54,s65,s1361,s6576]
      ·linarith only [hc,s0,s11,s12,s13,s18,s23,s24,s25,s28,s35,s42,s44,s51,s92,s247]
     ·linarith only [hc,s0,s1,s11,s12,s17,s18,s20,s27,s35,s40,s42,s44,s54,s72,s92,s247]
   ·rcases s249 with s249 | s249
    ·rcases s89 with s89 | s89
     ·rcases s75 with s75 | s75
      ·rcases s72 with s72 | s72
       ·rcases s368 with s368 | s368 | s368
        ·rcases s73 with s73 | s73
         ·rcases s86 with s86 | s86
          ·linarith only [hc,s0,s1,s6,s15,s18,s19,s25,s35,s40,s43,s44,s73,s86,s92,s249,s368]
          ·linarith only [hc,s0,s1,s6,s9,s15,s18,s19,s25,s35,s43,s44,s75,s86,s92,s249,s368]
         ·linarith only [hc,s0,s1,s6,s9,s10,s15,s18,s19,s25,s35,s43,s44,s73,s75,s92,s249,s368]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s0,s1,s6,s12,s20,s23,s27,s28,s30,s31,s44,s51,s72,s74,s75,s368]
         ·rcases s60 with s60 | s60
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [hc,s0,s1,s6,s12,s20,s23,s27,s30,s31,s35,s44,s51,s56,s60,s72,s74,s75,s92,s368]
           ·linarith only [s20,s56,s72,s75,s368]
           ·rcases s1005 with s1005 | s1005
            ·linarith only [hc,s0,s1,s4,s6,s15,s20,s23,s27,s43,s44,s51,s56,s60,s72,s74,s75,s368,s1005]
            ·rcases s50 with s50 | s50
             ·linarith only [hc,s0,s9,s15,s18,s20,s21,s23,s30,s44,s50,s51,s60,s75,s368,s1005]
             ·linarith only [hc,s0,s4,s9,s14,s20,s21,s23,s30,s44,s50,s51,s60,s75,s368]
          ·rcases s93 with s93 | s93
           ·linarith only [s3,s6,s11,s13,s18,s60,s93,s247]
           ·rcases s54 with s54 | s54
            ·linarith only [hc,s0,s3,s6,s15,s18,s20,s21,s27,s42,s44,s54,s60,s72,s74,s75,s93]
            ·linarith only [hc,s0,s3,s12,s15,s18,s20,s27,s42,s44,s54,s60,s72,s75,s93,s368]
         ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s27,s35,s42,s43,s44,s51,s72,s74,s75,s92,s368]
        ·rcases s100 with s100 | s100
         ·linarith only [hc,s0,s1,s6,s15,s18,s19,s25,s26,s35,s40,s43,s72,s75,s92,s100,s249,s368]
         ·rcases s77 with s77 | s77
          ·linarith only [s77,s100]
          ·linarith only [hc,s1,s6,s13,s18,s19,s21,s25,s35,s40,s42,s43,s74,s77,s92,s100,s247,s368]
       ·rcases s186 with s186 | s186
        ·rcases s368 with s368 | s368 | s368
         ·linarith only [hc,s0,s1,s6,s9,s18,s20,s24,s25,s32,s35,s40,s42,s44,s92,s186,s249,s368]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s0,s1,s6,s9,s20,s23,s31,s32,s35,s42,s44,s51,s72,s74,s75,s92,s186,s368]
          ·rcases s60 with s60 | s60
           ·rcases s50 with s50 | s50
            ·linarith only [hc,s0,s4,s6,s9,s20,s21,s23,s30,s32,s44,s50,s51,s60,s72,s74,s75,s186,s368]
            ·linarith only [hc,s0,s4,s9,s14,s20,s21,s23,s30,s44,s50,s51,s60,s75,s368]
           ·rcases s54 with s54 | s54
            ·linarith only [hc,s0,s1,s3,s6,s9,s18,s20,s21,s31,s32,s42,s44,s54,s60,s72,s74,s75,s186]
            ·linarith only [hc,s0,s1,s3,s9,s12,s18,s20,s31,s32,s42,s44,s54,s60,s72,s75,s186,s368]
          ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s30,s31,s32,s35,s42,s44,s51,s75,s92,s186,s368]
         ·linarith only [hc,s0,s1,s6,s9,s18,s21,s24,s25,s32,s35,s40,s42,s75,s92,s186,s249,s368]
        ·rcases s73 with s73 | s73
         ·rcases s77 with s77 | s77
          ·rcases s368 with s368 | s368 | s368
           ·rcases s86 with s86 | s86
            ·linarith only [hc,s1,s6,s18,s19,s29,s30,s33,s40,s42,s44,s73,s86,s186,s247,s249,s368]
            ·linarith only [hc,s0,s1,s6,s9,s15,s18,s19,s25,s35,s43,s44,s75,s86,s92,s249,s368]
           ·linarith only [s20,s72,s77,s368]
           ·linarith only [hc,s0,s1,s6,s15,s18,s19,s25,s26,s35,s40,s43,s72,s73,s77,s92,s249,s368]
          ·rcases s368 with s368 | s368 | s368
           ·linarith only [hc,s1,s6,s12,s15,s33,s35,s40,s43,s44,s73,s77,s92,s186,s247,s249,s368]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s0,s1,s6,s11,s12,s20,s23,s27,s31,s42,s44,s51,s72,s74,s75,s368]
            ·rcases s60 with s60 | s60
             ·rcases s1005 with s1005 | s1005
              ·linarith only [hc,s0,s1,s4,s6,s12,s15,s20,s23,s27,s43,s44,s51,s60,s72,s74,s75,s368,s1005]
              ·linarith only [hc,s0,s1,s6,s12,s27,s31,s33,s35,s42,s44,s72,s73,s74,s77,s92,s186,s1005]
             ·rcases s93 with s93 | s93
              ·linarith only [s3,s6,s11,s13,s18,s60,s93,s247]
              ·linarith only [hc,s0,s1,s12,s13,s15,s21,s27,s33,s43,s44,s73,s77,s93,s186]
            ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s27,s35,s42,s43,s44,s51,s72,s74,s75,s92,s368]
           ·linarith only [hc,s1,s6,s15,s18,s21,s25,s30,s33,s40,s43,s73,s77,s186,s247,s249,s368]
         ·rcases s368 with s368 | s368 | s368
          ·linarith only [hc,s0,s1,s6,s9,s10,s18,s19,s25,s35,s42,s43,s44,s73,s74,s75,s92,s368]
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s0,s1,s6,s11,s12,s20,s23,s27,s42,s43,s44,s51,s72,s74,s75,s368]
           ·rcases s60 with s60 | s60
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [hc,s0,s1,s6,s12,s20,s23,s27,s35,s42,s43,s44,s51,s56,s60,s72,s74,s75,s92,s368]
             ·linarith only [s20,s56,s72,s368]
             ·rcases s61 with s61 | s61 | s61
              ·rcases s337 with s337 | s337
               ·linarith only [hc,s0,s4,s6,s20,s21,s23,s27,s44,s51,s56,s60,s61,s72,s74,s75,s337,s368]
               ·linarith only [hc,s4,s6,s9,s15,s23,s30,s33,s44,s51,s60,s61,s72,s74,s75,s186,s247,s337,s368]
              ·linarith only [hc,s4,s6,s9,s19,s20,s21,s23,s27,s30,s33,s44,s51,s60,s61,s186,s247,s368]
              ·linarith only [hc,s4,s6,s9,s19,s20,s21,s23,s27,s30,s33,s44,s51,s60,s61,s72,s186,s247,s368]
            ·rcases s362 with s362 | s362
             ·linarith only [s3,s6,s9,s15,s18,s30,s33,s60,s72,s74,s186,s247,s362,s368]
             ·rcases s50 with s50 | s50
              ·linarith only [hc,s0,s9,s11,s12,s13,s18,s21,s24,s25,s44,s50,s362]
              ·linarith only [hc,s0,s11,s12,s13,s18,s21,s25,s27,s33,s44,s50,s75,s186,s362]
           ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s27,s35,s42,s43,s44,s51,s72,s74,s75,s92,s368]
          ·rcases s77 with s77 | s77
           ·linarith only [hc,s0,s1,s6,s13,s18,s19,s20,s25,s33,s35,s42,s43,s72,s77,s92,s186,s368]
           ·linarith only [hc,s1,s6,s9,s13,s18,s19,s21,s25,s33,s35,s40,s42,s77,s92,s186,s247,s368]
      ·rcases s422 with s422 | s422
       ·rcases s186 with s186 | s186
        ·rcases s368 with s368 | s368 | s368
         ·linarith only [hc,s0,s1,s6,s9,s10,s18,s20,s25,s32,s35,s42,s43,s44,s75,s92,s186,s249,s368]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s0,s1,s6,s9,s20,s23,s32,s35,s40,s42,s44,s51,s92,s186,s249,s368,s422]
          ·rcases s50 with s50 | s50
           ·rcases s72 with s72 | s72
            ·linarith only [hc,s0,s6,s9,s15,s20,s21,s32,s44,s50,s72,s74,s186,s249,s368,s422]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s0,s3,s9,s15,s20,s21,s23,s24,s32,s44,s50,s51,s54,s186,s249,s368]
             ·linarith only [hc,s0,s6,s9,s15,s18,s20,s32,s35,s44,s50,s54,s72,s75,s92,s186,s368,s422]
           ·rcases s72 with s72 | s72
            ·linarith only [hc,s0,s6,s9,s15,s20,s21,s32,s44,s50,s72,s74,s186,s249,s368,s422]
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s0,s3,s9,s15,s20,s21,s23,s32,s44,s50,s51,s54,s186,s249,s368,s422]
             ·linarith only [hc,s0,s6,s9,s15,s18,s20,s32,s35,s44,s50,s54,s72,s75,s92,s186,s368,s422]
          ·linarith only [hc,s0,s1,s6,s18,s20,s23,s30,s31,s32,s35,s42,s44,s51,s92,s186,s249,s368,s422]
         ·linarith only [hc,s0,s1,s6,s9,s18,s20,s21,s25,s31,s32,s35,s42,s92,s186,s249,s368,s422]
        ·rcases s72 with s72 | s72
         ·rcases s368 with s368 | s368 | s368
          ·linarith only [hc,s0,s1,s6,s9,s10,s18,s19,s25,s35,s42,s43,s44,s74,s75,s92,s368]
          ·rcases s82 with s82 | s82
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s0,s1,s6,s12,s20,s23,s27,s31,s32,s35,s42,s44,s51,s82,s92,s368,s422]
            ·rcases s50 with s50 | s50
             ·rcases s60 with s60 | s60
              ·rcases s94 with s94 | s94
               ·linarith only [hc,s1,s6,s15,s19,s31,s32,s35,s40,s43,s82,s92,s94,s247,s249]
               ·linarith only [hc,s0,s4,s9,s21,s23,s30,s44,s50,s51,s60,s82,s94,s186,s368,s422]
              ·linarith only [hc,s0,s3,s6,s12,s18,s20,s27,s30,s32,s44,s50,s60,s72,s74,s82,s368,s422]
             ·linarith only [s19,s50,s82,s186,s422]
            ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s27,s32,s35,s42,s43,s44,s51,s82,s92,s368,s422]
           ·rcases s77 with s77 | s77
            ·rcases s2133 with s2133 | s2133
             ·linarith only [hc,s0,s1,s6,s10,s13,s19,s31,s32,s35,s42,s44,s72,s92,s368,s422,s2133]
             ·linarith only [s9,s11,s33,s44,s72,s77,s89,s249,s368,s2133]
            ·linarith only [hc,s0,s6,s11,s13,s19,s33,s42,s44,s72,s74,s77,s82,s89,s186,s368]
          ·rcases s2788 with s2788 | s2788
           ·linarith only [hc,s0,s6,s9,s13,s18,s19,s21,s25,s32,s35,s42,s75,s92,s368,s422,s2788]
           ·linarith only [hc,s6,s9,s10,s11,s13,s18,s25,s33,s42,s72,s89,s247,s249,s368,s2788]
         ·rcases s368 with s368 | s368 | s368
          ·linarith only [hc,s0,s1,s6,s9,s10,s15,s18,s19,s25,s35,s43,s44,s74,s75,s92,s368]
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s0,s1,s6,s12,s15,s20,s23,s27,s42,s43,s44,s51,s72,s74,s75,s368]
           ·rcases s60 with s60 | s60
            ·rcases s56 with s56 | s56 | s56
             ·linarith only [hc,s0,s1,s6,s12,s20,s23,s27,s35,s42,s43,s44,s51,s56,s60,s72,s74,s75,s92,s368]
             ·linarith only [s20,s56,s72,s368]
             ·rcases s61 with s61 | s61 | s61
              ·rcases s337 with s337 | s337
               ·linarith only [hc,s0,s4,s6,s20,s21,s23,s27,s44,s51,s56,s60,s61,s72,s74,s75,s337,s368]
               ·linarith only [hc,s4,s6,s9,s15,s23,s30,s33,s44,s51,s60,s61,s72,s74,s75,s186,s247,s337,s368]
              ·linarith only [hc,s4,s6,s9,s19,s20,s21,s23,s27,s30,s33,s44,s51,s60,s61,s186,s247,s368]
              ·linarith only [hc,s4,s6,s9,s19,s20,s21,s23,s27,s30,s33,s44,s51,s60,s61,s72,s186,s247,s368]
            ·rcases s82 with s82 | s82
             ·rcases s54 with s54 | s54
              ·linarith only [hc,s1,s3,s6,s12,s18,s20,s21,s27,s32,s42,s43,s44,s54,s60,s82,s247,s422]
              ·linarith only [hc,s1,s3,s6,s11,s12,s18,s20,s27,s42,s43,s44,s54,s60,s72,s247,s368,s422]
             ·linarith only [hc,s0,s1,s6,s9,s11,s15,s18,s25,s33,s43,s44,s72,s74,s75,s82,s186,s368]
           ·linarith only [hc,s0,s1,s6,s12,s18,s20,s23,s27,s35,s42,s43,s44,s51,s72,s74,s75,s92,s368]
          ·rcases s77 with s77 | s77
           ·linarith only [hc,s0,s1,s6,s13,s18,s19,s20,s25,s33,s35,s42,s43,s72,s77,s92,s186,s368]
           ·linarith only [hc,s1,s6,s9,s13,s18,s19,s21,s25,s33,s35,s40,s42,s77,s92,s186,s247,s368]
       ·rcases s368 with s368 | s368 | s368
        ·linarith only [hc,s0,s1,s6,s9,s10,s17,s18,s25,s31,s35,s42,s44,s75,s92,s368,s422]
        ·rcases s94 with s94 | s94
         ·linarith only [hc,s1,s6,s15,s19,s24,s35,s43,s89,s92,s94,s247,s422]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s0,s1,s6,s9,s10,s23,s31,s35,s42,s44,s51,s75,s92,s94,s368,s422]
          ·rcases s60 with s60 | s60
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [hc,s0,s1,s6,s9,s10,s23,s31,s35,s42,s44,s51,s56,s60,s75,s92,s94,s249,s368]
            ·linarith only [hc,s0,s1,s6,s17,s23,s31,s35,s42,s44,s51,s56,s60,s75,s92,s94,s249,s368]
            ·rcases s151 with s151 | s151
             ·linarith only [hc,s0,s4,s9,s21,s23,s24,s30,s44,s51,s60,s94,s151,s368,s422]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s151]
              ·linarith only [hc,s0,s4,s6,s9,s14,s20,s23,s24,s30,s35,s44,s51,s60,s61,s92,s151,s368]
              ·rcases s77 with s77 | s77
               ·linarith only [s56,s77]
               ·rcases s90 with s90 | s90
                ·linarith only [s56,s77,s90]
                ·linarith only [hc,s0,s4,s6,s9,s14,s20,s23,s24,s30,s35,s44,s51,s60,s61,s90,s92,s151,s368]
           ·rcases s6576 with s6576 | s6576 | s6576
            ·rcases s84 with s84 | s84
             ·rcases s632 with s632 | s632
              ·rcases s1627 with s1627 | s1627
               ·linarith only [s6,s27,s247,s1627]
               ·rcases s305 with s305 | s305
                ·rcases s72 with s72 | s72
                 ·rcases s2553 with s2553 | s2553
                  ·linarith only [hc,s0,s3,s6,s12,s18,s20,s24,s30,s32,s35,s44,s60,s72,s92,s305,s368,s1627,s2553]
                  ·rcases s77 with s77 | s77
                   ·linarith only [hc,s0,s9,s11,s15,s24,s44,s72,s77,s305,s368,s632,s1627]
                   ·rcases s54 with s54 | s54
                    ·linarith only [hc,s3,s6,s9,s18,s33,s42,s44,s54,s60,s75,s77,s247,s305,s632,s1627,s2553,s6576]
                    ·linarith only [hc,s0,s8,s11,s18,s30,s33,s44,s54,s72,s77,s305,s368,s632,s1627,s2553]
                 ·rcases s54 with s54 | s54
                  ·linarith only [hc,s3,s6,s18,s20,s30,s44,s54,s60,s72,s75,s247,s305,s422,s632,s1627,s6576]
                  ·linarith only [hc,s0,s3,s12,s18,s20,s30,s44,s54,s60,s72,s75,s305,s368,s632,s1627]
                ·rcases s61 with s61 | s61 | s61
                 ·linarith only [s0,s6,s11,s35,s61,s92,s305]
                 ·linarith only [s6,s18,s20,s25,s35,s61,s92,s305]
                 ·rcases s100 with s100 | s100
                  ·linarith only [s1,s3,s6,s9,s13,s17,s23,s31,s51,s60,s61,s100,s247,s249,s305]
                  ·rcases s54 with s54 | s54
                   ·linarith only [s1,s3,s6,s18,s43,s44,s54,s60,s61,s84,s100,s247,s249,s305]
                   ·linarith only [hc,s6,s12,s18,s30,s35,s44,s54,s61,s75,s92,s100,s247,s305,s1627,s6576]
              ·linarith only [hc,s0,s9,s10,s11,s13,s42,s44,s75,s94,s249,s632,s6576]
             ·linarith only [hc,s6,s9,s11,s13,s18,s21,s24,s25,s42,s84,s247,s249,s6576]
            ·rcases s77 with s77 | s77
             ·linarith only [hc,s3,s6,s9,s11,s13,s17,s21,s23,s24,s42,s44,s51,s77,s247,s249,s6576]
             ·rcases s50 with s50 | s50
              ·linarith only [hc,s0,s9,s11,s15,s18,s21,s24,s25,s27,s44,s50,s6576]
              ·linarith only [hc,s1,s6,s9,s15,s18,s21,s25,s40,s42,s44,s50,s77,s247,s249,s6576]
            ·linarith only [hc,s6,s9,s11,s13,s18,s21,s24,s25,s42,s247,s249,s368,s6576]
          ·linarith only [hc,s0,s1,s6,s12,s17,s18,s23,s27,s31,s35,s42,s44,s51,s75,s92,s94,s368]
        ·linarith only [hc,s0,s6,s9,s10,s13,s18,s21,s24,s25,s35,s42,s75,s92,s368,s422]
     ·linarith only [hc,s0,s1,s6,s10,s11,s19,s24,s31,s42,s74,s89,s249]
    ·rcases s368 with s368 | s368 | s368
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s0,s6,s10,s15,s16,s18,s24,s25,s35,s44,s61,s74,s92,s249,s368]
      ·linarith only [hc,s0,s6,s10,s15,s18,s19,s20,s24,s25,s35,s44,s61,s74,s92,s249,s368]
      ·linarith only [hc,s0,s6,s10,s15,s18,s19,s24,s25,s35,s44,s61,s74,s92,s249,s368]
     ·rcases s151 with s151 | s151
      ·rcases s72 with s72 | s72
       ·linarith only [hc,s0,s6,s11,s15,s21,s24,s44,s72,s74,s151,s249,s368]
       ·linarith only [hc,s0,s6,s8,s15,s18,s20,s21,s24,s25,s44,s72,s74,s151,s249,s368]
      ·rcases s94 with s94 | s94
       ·linarith only [hc,s1,s6,s10,s15,s24,s35,s43,s74,s92,s94,s151,s247,s249]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s0,s1,s6,s9,s10,s23,s24,s31,s35,s42,s44,s51,s74,s92,s94,s368]
        ·rcases s60 with s60 | s60
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [s61,s151]
          ·linarith only [hc,s0,s4,s6,s9,s14,s20,s23,s24,s35,s44,s51,s60,s61,s92,s151,s249,s368]
          ·rcases s104 with s104 | s104
           ·rcases s72 with s72 | s72
            ·rcases s1359 with s1359 | s1359
             ·linarith only [hc,s0,s4,s6,s9,s10,s14,s23,s24,s35,s44,s51,s60,s61,s92,s249,s368,s1359]
             ·rcases s90 with s90 | s90
              ·rcases s146 with s146 | s146
               ·rcases s84 with s84 | s84
                ·rcases s77 with s77 | s77
                 ·rcases s56 with s56 | s56 | s56
                  ·linarith only [s0,s6,s23,s35,s51,s56,s60,s94,s104,s368,s1359]
                  ·rcases s716 with s716 | s716
                   ·linarith only [hc,s0,s6,s8,s10,s15,s23,s24,s35,s44,s51,s60,s61,s74,s104,s368,s716,s1359]
                   ·rcases s2133 with s2133 | s2133
                    ·linarith only [s4,s6,s8,s23,s24,s32,s35,s42,s51,s56,s60,s72,s104,s146,s368,s1359,s2133]
                    ·linarith only [s0,s4,s6,s18,s33,s35,s56,s60,s72,s104,s368,s716,s1359,s2133]
                  ·linarith only [s56,s77]
                 ·linarith only [s0,s1,s4,s6,s8,s23,s24,s35,s40,s51,s60,s72,s74,s77,s84,s90,s104,s146,s368,s1359]
                ·linarith only [hc,s0,s6,s9,s10,s15,s18,s21,s23,s24,s35,s42,s51,s60,s61,s84,s1359]
               ·linarith only [s0,s6,s13,s35,s92,s146,s1359]
              ·linarith only [s0,s4,s6,s20,s21,s23,s35,s51,s60,s61,s90,s151,s1359]
            ·linarith only [hc,s0,s4,s6,s14,s20,s23,s24,s35,s44,s51,s60,s61,s72,s74,s92,s151,s249,s368]
           ·linarith only [hc,s0,s4,s9,s10,s15,s21,s23,s24,s42,s44,s51,s60,s61,s94,s104]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [s61,s151]
          ·rcases s54 with s54 | s54
           ·linarith only [hc,s3,s6,s9,s14,s18,s20,s21,s24,s44,s54,s60,s61,s151,s247,s249]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s0,s3,s8,s14,s18,s20,s21,s24,s44,s54,s60,s61,s63,s249]
            ·linarith only [hc,s0,s3,s8,s18,s20,s21,s24,s30,s44,s54,s60,s61,s63,s151,s249]
          ·rcases s362 with s362 | s362
           ·linarith only [s3,s6,s14,s15,s18,s60,s247,s362]
           ·rcases s54 with s54 | s54
            ·linarith only [hc,s0,s1,s3,s9,s10,s11,s13,s21,s23,s24,s43,s44,s51,s54,s61,s362]
            ·rcases s72 with s72 | s72
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s0,s9,s10,s11,s13,s18,s21,s44,s53,s54,s61,s72,s362]
              ·rcases s63 with s63 | s63
               ·rcases s6576 with s6576 | s6576 | s6576
                ·linarith only [hc,s0,s3,s6,s8,s18,s24,s35,s44,s54,s60,s61,s63,s92,s249,s362,s6576]
                ·linarith only [hc,s8,s18,s21,s30,s44,s53,s54,s61,s63,s249,s6576]
                ·linarith only [hc,s0,s1,s13,s17,s18,s21,s24,s31,s54,s72,s249,s362,s368,s6576]
               ·rcases s77 with s77 | s77
                ·linarith only [hc,s0,s1,s3,s8,s13,s21,s23,s24,s43,s44,s51,s54,s63,s77,s362]
                ·rcases s1361 with s1361 | s1361
                 ·rcases s6576 with s6576 | s6576 | s6576
                  ·linarith only [hc,s0,s3,s8,s13,s18,s24,s44,s54,s60,s61,s63,s249,s362,s6576]
                  ·linarith only [hc,s0,s1,s18,s21,s23,s40,s44,s51,s53,s61,s63,s77,s249,s362,s1361,s6576]
                  ·linarith only [hc,s0,s1,s3,s8,s13,s18,s21,s24,s31,s54,s63,s249,s362,s1361,s6576]
                 ·rcases s6576 with s6576 | s6576 | s6576
                  ·linarith only [hc,s0,s3,s8,s11,s18,s24,s44,s54,s61,s63,s249,s362,s1361,s6576]
                  ·linarith only [hc,s1,s3,s6,s8,s18,s21,s24,s40,s42,s44,s54,s63,s72,s77,s247,s249,s6576]
                  ·linarith only [hc,s0,s1,s3,s8,s11,s13,s18,s21,s24,s31,s54,s63,s249,s362,s6576]
             ·linarith only [hc,s0,s3,s8,s12,s18,s20,s24,s44,s54,s60,s61,s72,s249,s362,s368]
        ·linarith only [hc,s0,s1,s6,s8,s18,s23,s24,s31,s35,s42,s44,s51,s92,s94,s249,s368]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s0,s6,s10,s15,s16,s18,s21,s24,s25,s35,s61,s74,s92,s249,s368]
      ·linarith only [hc,s0,s1,s6,s10,s15,s16,s18,s20,s21,s25,s35,s40,s61,s74,s92,s249,s368]
      ·linarith only [hc,s0,s6,s9,s10,s15,s18,s21,s24,s25,s35,s61,s92,s249,s368]
