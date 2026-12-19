import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 39850500 in
theorem companionFrame53_0 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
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
  (s22:0≤1+4*R-e+C)
  (s23:0≤1+4*T+C)
  (s24:0 ≤ -l+2*s-o)
  (s25:0≤2*a+2*i+4*R+m)
  (s26:0≤k+2*i)
  (s27:0≤1+2*d+i)
  (s29:0≤a+i+2*R+m)
  (s30:0 ≤ -d+o-Z+i)
  (s31:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s32:0≤l+2*a-o-2*t+2*J)
  (s33:0 ≤ -l-2*a+o+2*t-2*J)
  (s34:0 ≤ -k+2*a-4*H+2*W)
  (s35:0≤k-2*a+4*H-2*W)
  (s40:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (s41:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (s42:0≤9*k-12*s+2*a+4*d-2*Z+30*i+2*H)
  (s43:0≤10*k-2*l-7*s+3*a+5*d-3*o-2*Z+33*i-4*b+2*t+R+2*H+v)
  (s44:0≤4-R-T+v)
  (s50:0 ≤ -s∨0≤l-2*s+o)
  (s51:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (s52:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (s53:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (s54:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (s55:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (s56:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (s57:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (s58:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (s59:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (s60:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (s61:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (s62:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (s63:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s65:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (s67:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (s68:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (s71:0 ≤ -R-T+v∨0 ≤ -4-R+T∨0 ≤ -4+R-T)
  (s81:0 ≤ -R+T∨0 ≤ -4+R-T)
  (s82:0≤t-g∨0 ≤ -4-t+g)
  (s83:0 ≤ -4+2*R-W∨0 ≤ -2*R+W)
  (s84:0 ≤ -8+2*T-v∨0 ≤ -2*T+v)
  (s85:0 ≤ -2-W∨0≤W)
  (s86:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (s88:0 ≤ -g∨0 ≤ -1+g)
  (s89:0 ≤ -1-J∨0≤J)
  (s91:0 ≤ -1-d∨0≤d)
  (s92:0 ≤ -o∨0 ≤ -1+o)
  (s94:0 ≤ -4-2*R-W∨0≤2*R+W)
  (s98:0 ≤ -2+2*d-W∨0 ≤ -2*d+W)
  (s102:0 ≤ -2+2*J-W∨0 ≤ -2*J+W)
  (s105:0 ≤ -2*R+W∨0 ≤ -4+2*R-W)
  (s120:0≤1-s∨0 ≤ -2+s)
  (s139:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (s140:0 ≤ -2-k∨0≤k)
  (s142:0 ≤ -i∨0 ≤ -1+i)
  (s143:0 ≤ -b∨0 ≤ -1+b)
  (s144:0 ≤ -e∨0 ≤ -1+e)
  (s161:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (s164:0 ≤ -Z∨0 ≤ -1+Z)
  (s192:0≤k-2*d∨0 ≤ -2-k+2*d)
  (s203:0 ≤ -k-2*a∨0 ≤ -4+k+2*a)
  (s204:0≤k-2*Z∨0 ≤ -4-k+2*Z)
  (s216:0 ≤ -4-2*k+4*d-4*Z∨0≤2*k-4*d+4*Z)
  (s238:0 ≤ -2*k-2*R+3*W∨0 ≤ -4+2*k+2*R-3*W)
  (s262:0 ≤ -d∨0 ≤ -1+d)
  (s277:0 ≤ -8+8*d∨0 ≤ -8*d)
  (s285:0 ≤ -1+d-2*J∨0 ≤ -d+2*J)
  (s292:0 ≤ -1-3*d+o∨0≤3*d-o)
  (s382:0≤1-T∨0 ≤ -2+T)
  (s386:0≤8*J-4*W∨0 ≤ -8-8*J+4*W)
  (s411:0 ≤ -1-l-T∨0≤l+T)
  (s437:0 ≤ -T∨0 ≤ -1+T)
  (s441:0 ≤ -k-2*T∨0 ≤ -2+k+2*T)
  (s530:0 ≤ -4-2*R+J∨0≤2*R-J)
  (s545:0 ≤ -2-k-2*b∨0≤k+2*b)
  (s625:0 ≤ -1+s-2*T∨0 ≤ -s+2*T)
  (s675:0 ≤ -4-2*R-4*e+J∨0≤2*R+4*e-J)
  (s726:0 ≤ -4*s-2*R+J∨0 ≤ -4+4*s+2*R-J)
  (s727:0 ≤ -4-4*s+J-W∨0≤4*s-J+W)
  (s731:0 ≤ -4+2*k+4*d-3*J+W∨0 ≤ -2*k-4*d+3*J-W)
  (s920:0 ≤ -12-12*s+4*d-8*R-2*J∨0≤8+12*s-4*d+8*R+2*J)
  (s937:0 ≤ -s∨0 ≤ -1+s)
  (s971:0≤k-4*s+2*Z∨0 ≤ -4-k+4*s-2*Z)
  (s976:0 ≤ -2-2*s+2*J-W∨0≤2*s-2*J+W)
  (s984:0 ≤ -s-o∨0 ≤ -1+s+o)
  (s1033:0 ≤ -s+2*d-o∨0 ≤ -1+s-2*d+o)
  (s1059:0 ≤ -s+o-J∨0 ≤ -1+s-o+J)
  (s1085:0 ≤ -4+t-g∨0 ≤ -t+g)
  (s1093:0 ≤ -1-l-s∨0≤l+s)
  (s1124:0 ≤ -H∨0 ≤ -1+H)
  (s1125:0 ≤ -m∨0 ≤ -1+m)
  (s1138:0 ≤ -2+d-Z∨0≤1-d+Z)
  (s1162:0 ≤ -4+2*k-4*d-8*R+2*J∨0 ≤ -2*k+4*d+8*R-2*J)
  (s1165:0≤2*R-W∨0 ≤ -4-2*R+W)
  (s1175:0 ≤ -s+g∨0 ≤ -1+s-g)
  (s1182:0 ≤ -b+g∨0 ≤ -1+b-g)
  (s1248:0 ≤ -k∨0 ≤ -2+k)
  (s1260:0 ≤ -l-2*d+o∨0 ≤ -2+l+2*d-o)
  (s1288:0≤4*R-2*W∨0 ≤ -8-4*R+2*W)
  (s1291:0≤2-k∨0 ≤ -4+k)
  (s1331:0 ≤ -J∨0 ≤ -1+J)
  (s1436:0 ≤ -4*s+R-T∨0 ≤ -4+4*s-R+T)
  (s1442:0≤2*T-v∨0 ≤ -8-2*T+v)
  (s1477:0 ≤ -1-m-J∨0 ≤ m+J)
  (s1503:0 ≤ -8-2*T+v∨0≤2*T-v)
  (s1526:0 ≤ -8*d-2*T-7*v∨0 ≤ -8+8*d+2*T+7*v)
  (s1606:0 ≤ -8+4*R+2*W∨0 ≤ -4*R-2*W)
  (s1698:0≤4-4*d∨0 ≤ -8+4*d)
  (s1730:0 ≤ -4*R+6*W∨0 ≤ -8+4*R-6*W)
  (s1785:0 ≤ -8+8*l+8*d∨0 ≤ -8*l-8*d)
  (s1789:0 ≤ -t∨0 ≤ -1+t)
  (s1819:0 ≤ -4-5*t+g∨0≤5*t-g)
  (s1820:0 ≤ -3*t-g∨0 ≤ -4+3*t+g)
  (s1844:0 ≤ -4+J-W∨0 ≤ -J+W)
  (s2136:0 ≤ -3*J-W∨0 ≤ -4+3*J+W)
  (s2200:0 ≤ -2-l-o-2*T∨0≤l+o+2*T)
  (s2205:0 ≤ -4-2*k-2*R+J∨0≤2*k+2*R-J)
  (s2231:0 ≤ -R∨0 ≤ -1+R)
  (s2272:0 ≤ -1-R∨0≤R)
  (s2285:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (s2344:0≤4*d-2*o-W∨0 ≤ -2-4*d+2*o+W)
  (s2355:0 ≤ -3*d+o∨0 ≤ -1+3*d-o)
  (s2378:0 ≤ -5*d+2*o∨0 ≤ -1+5*d-2*o)
  (s2453:0≤4*d-4*o-4*R+2*J∨0 ≤ -4-4*d+4*o+4*R-2*J)
  (s2491:0 ≤ -8+J+W∨0≤4-J-W)
  (s2515:0 ≤ -4-4*d-4*R+2*J∨0≤4*d+4*R-2*J)
  (s2532:0≤2*R+v+2*W∨0 ≤ -8-2*R-v-2*W)
  (s2540:0 ≤ -a∨0 ≤ -1+a)
  (s2589:0 ≤ -W∨0 ≤ -2+W)
  (s2599:0 ≤ -4*R∨0 ≤ -4+4*R)
  (s2603:0 ≤ -1-o∨0≤o)
  (s2611:0 ≤ -2+2*o-W∨0 ≤ -2*o+W)
  (s2676:0 ≤ -4+J+W∨0 ≤ -J-W)
  (s2697:0 ≤ -8+4*s-4*d-8*R+2*J∨0≤4-4*s+4*d+8*R-2*J)
  (s2733:0 ≤ -k+2*d∨0 ≤ -2+k-2*d)
  (s2740:0 ≤ -1-d-i∨0≤d+i)
  (s2749:0≤J+W∨0 ≤ -4-J-W)
  (s2883:0≤1-R∨0 ≤ -2+R)
  (s2889:0 ≤ -8+4*W∨0 ≤ -4*W)
  (s2925:0 ≤ -2*k+2*W∨0 ≤ -4+2*k-2*W)
  (s2950:0 ≤ -8*s+4*W∨0 ≤ -8+8*s-4*W)
  (s3074:0 ≤ -1-H+g∨0≤H-g)
  (s3092:0≤10+a-i+e-m∨0 ≤ -12-a+i-e+m)
  (s3116:0 ≤ -t-e∨0 ≤ -1+t+e)
  (s3155:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (s3211:0 ≤ -2-2*s+2*d∨0≤2*s-2*d)
  (s3255:0 ≤ -8-8*s-6*T-v∨0≤8*s+6*T+v)
  (s3263:0 ≤ -1-Z+g∨0≤Z-g)
  (s3269:0 ≤ -1-Z+i∨0≤Z-i)
  (s3691:0≤4-4*s+4*d-2*J∨0 ≤ -8+4*s-4*d+2*J)
  (s3990:0 ≤ -8-8*g+4*W∨0≤8*g-4*W)
  (s3993:0 ≤ -8-8*o+4*W∨0≤8*o-4*W)
  (s4002:0 ≤ -1-R-g∨0≤R+g)
  (s4025:0 ≤ -1-R-e∨0≤R+e)
  (s4080:0 ≤ -1+Z-e∨0 ≤ -Z+e)
  (s4228:0≤12+a-i+e-m∨0 ≤ -14-a+i-e+m)
  (s4281:0 ≤ -2*R+J∨0 ≤ -4+2*R-J)
  (s4324:0≤4*d-2*W∨0 ≤ -4-4*d+2*W)
  (s4333:0≤4-R+T∨0 ≤ -12+R-T∨0 ≤ -R-T+v)
  (s4511:0≤14+a-i+e-m∨0 ≤ -16-a+i-e+m)
  (s4748:0 ≤ -d+g∨0 ≤ -1+d-g)
  (s4754:0 ≤ -d+Z∨0 ≤ -1+d-Z)
  (s5208:0≤2*R+J∨0 ≤ -4-2*R-J) :
    0≤8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v:=by
 by_contra! hneg
 have hc:8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v ≤ -1:=by clear * - hneg; omega
 rcases s85 with s85 | s85
 ·rcases s91 with s91 | s91
  ·linarith only [s3,s4,s5,s9,s12,s16,s18,s34,s85,s91]
  ·rcases s84 with s84 | s84
   ·rcases s62 with s62 | s62 | s62
    ·rcases s89 with s89 | s89
     ·rcases s161 with s161 | s161
      ·rcases s140 with s140 | s140
       ·rcases s59 with s59 | s59 | s59 | s59 | s59
        ·linarith only [hc,s9,s16,s18,s20,s24,s25,s32,s44,s59,s62,s84,s89,s91,s140,s161]
        ·linarith only [s3,s4,s5,s16,s18,s34,s59,s85]
        ·rcases s51 with s51 | s51 | s51
         ·rcases s83 with s83 | s83
          ·linarith only [hc,s2,s3,s4,s5,s9,s16,s18,s20,s24,s34,s44,s59,s62,s83,s84,s161]
          ·linarith only [s3,s6,s16,s18,s22,s35,s51,s59,s83,s140]
         ·linarith only [hc,s2,s3,s4,s16,s18,s20,s22,s24,s32,s44,s51,s59,s62,s84,s89,s91,s161]
         ·linarith only [hc,s2,s3,s5,s6,s12,s16,s18,s20,s22,s24,s44,s51,s59,s62,s84,s91,s161]
        ·linarith only [s59,s140]
        ·linarith only [hc,s2,s5,s15,s16,s18,s20,s24,s32,s34,s44,s59,s62,s84,s85,s89,s91,s161]
       ·linarith only [hc,s2,s9,s16,s18,s20,s24,s25,s32,s44,s62,s84,s89,s91,s140,s161]
      ·linarith only [hc,s0,s2,s9,s14,s18,s20,s24,s25,s30,s32,s44,s62,s84,s89,s161]
     ·rcases s204 with s204 | s204
      ·linarith only [hc,s2,s5,s9,s16,s18,s20,s24,s25,s34,s44,s62,s84,s85,s204]
      ·rcases s59 with s59 | s59 | s59 | s59 | s59
       ·linarith only [hc,s5,s9,s14,s16,s18,s20,s24,s25,s34,s44,s59,s62,s84,s85,s204]
       ·linarith only [s3,s4,s5,s16,s18,s34,s59,s85]
       ·rcases s51 with s51 | s51 | s51
        ·rcases s83 with s83 | s83
         ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s24,s34,s44,s59,s62,s83,s84]
         ·linarith only [s3,s6,s14,s16,s18,s22,s35,s51,s59,s83,s204]
        ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s20,s22,s24,s44,s51,s59,s62,s84]
        ·linarith only [hc,s2,s3,s14,s16,s18,s22,s30,s33,s44,s51,s59,s62,s84,s89,s91]
       ·linarith only [s14,s59,s204]
       ·linarith only [hc,s2,s5,s9,s15,s16,s18,s20,s24,s34,s44,s59,s62,s84,s85]
    ·rcases s83 with s83 | s83
     ·rcases s51 with s51 | s51 | s51
      ·rcases s61 with s61 | s61 | s61
       ·linarith only [hc,s2,s3,s4,s5,s9,s14,s15,s16,s18,s20,s24,s34,s44,s61,s83,s84]
       ·rcases s382 with s382 | s382
        ·rcases s441 with s441 | s441
         ·rcases s625 with s625 | s625
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s24,s34,s44,s50,s83,s84,s625]
           ·rcases s920 with s920 | s920
            ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s20,s22,s24,s32,s44,s51,s84,s625,s920]
            ·linarith only [s3,s4,s9,s20,s33,s44,s50,s51,s61,s62,s84,s625,s920]
          ·linarith only [hc,s2,s5,s6,s9,s14,s16,s18,s20,s24,s34,s44,s83,s84,s441,s625]
         ·linarith only [hc,s2,s5,s9,s14,s16,s18,s20,s24,s34,s44,s51,s62,s83,s84,s382,s441]
        ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s24,s34,s44,s51,s61,s62,s83,s382]
       ·linarith only [hc,s2,s3,s4,s5,s9,s10,s14,s16,s18,s20,s21,s24,s34,s44,s61,s83,s84]
      ·linarith only [hc,s2,s3,s4,s5,s9,s14,s15,s16,s18,s20,s24,s34,s44,s51,s62,s83,s84]
      ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s22,s34,s43,s44,s51,s62,s83,s84]
     ·rcases s937 with s937 | s937
      ·rcases s89 with s89 | s89
       ·rcases s530 with s530 | s530
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s6,s9,s14,s16,s18,s20,s22,s24,s35,s44,s51,s83,s84,s89,s530,s937]
         ·linarith only [hc,s2,s3,s4,s9,s14,s18,s20,s22,s24,s25,s44,s51,s84,s89,s530,s937]
         ·linarith only [hc,s2,s3,s4,s12,s18,s22,s30,s33,s44,s51,s84,s89,s91,s530,s937]
        ·linarith only [hc,s2,s16,s18,s20,s24,s30,s32,s44,s83,s84,s85,s91,s530,s937]
       ·rcases s204 with s204 | s204
        ·linarith only [hc,s2,s5,s9,s16,s18,s20,s24,s25,s34,s44,s84,s85,s204,s937]
        ·rcases s59 with s59 | s59 | s59 | s59 | s59
         ·linarith only [hc,s5,s9,s14,s16,s18,s20,s24,s29,s34,s44,s59,s84,s85,s204,s937]
         ·linarith only [s3,s4,s15,s16,s18,s59,s204]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [s3,s6,s14,s16,s18,s22,s35,s51,s59,s83,s204]
          ·linarith only [hc,s2,s3,s6,s9,s14,s18,s20,s22,s24,s35,s44,s51,s59,s83,s84,s85,s937]
          ·linarith only [hc,s2,s3,s14,s16,s18,s22,s30,s33,s44,s51,s59,s84,s89,s91,s937]
         ·linarith only [s14,s59,s204]
         ·linarith only [s59,s83,s85]
      ·rcases s50 with s50 | s50
       ·linarith only [s50,s937]
       ·rcases s53 with s53 | s53
        ·rcases s143 with s143 | s143
         ·rcases s530 with s530 | s530
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [s61,s937]
           ·rcases s51 with s51 | s51 | s51
            ·rcases s164 with s164 | s164
             ·linarith only [hc,s3,s5,s9,s16,s18,s20,s22,s24,s34,s44,s51,s62,s84,s85,s143,s164,s937]
             ·rcases s161 with s161 | s161
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [s3,s26,s56,s161,s164]
               ·linarith only [hc,s3,s15,s16,s18,s20,s22,s24,s44,s51,s56,s62,s84,s143,s161,s164]
               ·rcases s1162 with s1162 | s1162
                ·linarith only [hc,s3,s4,s9,s22,s33,s44,s50,s51,s61,s84,s143,s161,s164,s937,s1162]
                ·linarith only [s6,s16,s18,s20,s24,s32,s35,s56,s61,s83,s161,s164,s937,s1162]
              ·linarith only [hc,s0,s3,s5,s9,s14,s20,s22,s24,s34,s44,s51,s62,s84,s85,s143,s161]
            ·linarith only [hc,s0,s3,s5,s9,s14,s18,s20,s22,s24,s25,s34,s44,s51,s62,s84,s85,s143]
            ·linarith only [hc,s3,s8,s12,s18,s22,s25,s30,s33,s44,s50,s51,s53,s62,s84,s143,s530,s937]
           ·linarith only [hc,s9,s10,s14,s18,s20,s21,s24,s25,s44,s61,s84,s143,s937]
          ·linarith only [hc,s0,s6,s9,s12,s14,s20,s24,s32,s43,s44,s53,s84,s143,s530,s937]
         ·rcases s92 with s92 | s92
          ·linarith only [hc,s3,s4,s5,s12,s13,s18,s24,s25,s34,s41,s44,s84,s85,s91,s92,s143,s937]
          ·rcases s59 with s59 | s59 | s59 | s59 | s59
           ·linarith only [s59,s143]
           ·linarith only [s3,s4,s5,s16,s18,s34,s59,s85]
           ·rcases s203 with s203 | s203
            ·linarith only [s3,s4,s16,s18,s59,s203]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s2,s3,s6,s9,s14,s20,s22,s24,s35,s44,s51,s62,s83,s84,s143,s203]
             ·rcases s58 with s58 | s58 | s58
              ·linarith only [s58,s143]
              ·linarith only [s3,s4,s20,s51,s58,s62,s937]
              ·linarith only [hc,s2,s3,s4,s9,s14,s20,s24,s25,s44,s51,s58,s62,s84,s203]
             ·rcases s58 with s58 | s58 | s58
              ·linarith only [s58,s143]
              ·linarith only [hc,s2,s3,s6,s8,s12,s14,s20,s22,s35,s44,s51,s53,s58,s62,s83,s84,s92,s143]
              ·linarith only [hc,s2,s3,s6,s8,s12,s14,s20,s22,s24,s35,s44,s51,s53,s58,s62,s83,s84,s92]
           ·rcases s204 with s204 | s204
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s937]
             ·rcases s54 with s54 | s54
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s2,s3,s5,s9,s13,s20,s22,s24,s34,s44,s51,s62,s84,s85,s143,s204]
               ·linarith only [hc,s2,s3,s9,s13,s18,s20,s24,s44,s51,s54,s61,s62,s84,s143,s204]
               ·linarith only [hc,s2,s3,s13,s18,s20,s22,s44,s50,s51,s53,s54,s62,s84,s91,s143,s204]
              ·linarith only [hc,s2,s10,s13,s18,s20,s44,s50,s53,s54,s61,s84,s91,s143,s204]
             ·linarith only [hc,s2,s3,s4,s9,s10,s13,s18,s20,s21,s24,s25,s44,s61,s84,s204]
            ·linarith only [s14,s59,s204]
           ·linarith only [s59,s83,s85]
        ·rcases s86 with s86 | s86
         ·linarith only [s3,s4,s13,s16,s18,s86]
         ·rcases s63 with s63 | s63
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [hc,s9,s10,s14,s18,s20,s25,s34,s43,s44,s50,s53,s58,s63,s84,s85,s91,s937]
           ·rcases s59 with s59 | s59 | s59 | s59 | s59
            ·linarith only [hc,s10,s14,s18,s20,s25,s44,s50,s53,s58,s59,s63,s84,s91,s937]
            ·linarith only [s5,s15,s34,s59,s85,s86]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s2,s3,s6,s10,s14,s20,s22,s35,s44,s50,s51,s53,s58,s59,s63,s83,s84,s91,s937]
             ·linarith only [hc,s2,s3,s6,s10,s14,s20,s22,s35,s44,s50,s51,s53,s58,s59,s63,s83,s84,s91,s937]
             ·linarith only [hc,s2,s3,s6,s10,s12,s14,s20,s22,s35,s44,s50,s51,s53,s58,s59,s83,s84,s91,s937]
            ·linarith only [hc,s2,s10,s14,s20,s25,s44,s50,s53,s58,s59,s63,s84,s91,s937]
            ·linarith only [s59,s83,s85]
           ·linarith only [hc,s2,s3,s4,s10,s14,s20,s25,s44,s50,s53,s58,s63,s84,s91,s937]
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [hc,s3,s5,s14,s18,s20,s25,s26,s34,s44,s50,s53,s58,s63,s84,s85,s937]
           ·rcases s59 with s59 | s59 | s59 | s59 | s59
            ·linarith only [hc,s3,s5,s14,s16,s18,s20,s25,s34,s44,s50,s53,s59,s63,s84,s85,s937]
            ·linarith only [s5,s15,s34,s59,s85,s86]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s2,s3,s6,s10,s14,s20,s22,s35,s44,s50,s51,s53,s58,s59,s63,s83,s84,s937]
             ·linarith only [hc,s2,s3,s6,s9,s14,s20,s22,s24,s35,s44,s51,s58,s59,s62,s83,s84,s937]
             ·linarith only [hc,s2,s3,s6,s10,s12,s14,s20,s22,s35,s44,s50,s51,s53,s58,s59,s83,s84,s91,s937]
            ·linarith only [hc,s2,s3,s5,s10,s14,s20,s25,s34,s44,s50,s53,s58,s59,s63,s84,s85,s937]
            ·linarith only [s59,s83,s85]
           ·linarith only [hc,s2,s3,s4,s5,s14,s16,s20,s25,s34,s44,s50,s53,s58,s63,s84,s85,s937]
    ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s20,s21,s24,s25,s44,s62,s84]
   ·rcases s142 with s142 | s142
    ·rcases s937 with s937 | s937
     ·linarith only [hc,s2,s5,s9,s14,s16,s18,s20,s21,s24,s25,s34,s84,s85,s142,s937]
     ·rcases s50 with s50 | s50
      ·linarith only [s50,s937]
      ·rcases s62 with s62 | s62 | s62
       ·linarith only [s62,s937]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s2,s3,s9,s14,s16,s18,s20,s21,s22,s24,s51,s62,s84,s142,s937]
        ·rcases s54 with s54 | s54
         ·linarith only [hc,s2,s3,s5,s9,s14,s18,s20,s21,s24,s34,s51,s54,s62,s84,s85,s142]
         ·rcases s63 with s63 | s63
          ·linarith only [hc,s2,s5,s9,s14,s17,s18,s20,s21,s34,s43,s44,s50,s54,s63,s84,s85,s142]
          ·linarith only [hc,s2,s3,s5,s9,s14,s18,s20,s21,s24,s34,s40,s44,s51,s54,s62,s63,s84,s85,s142]
        ·linarith only [hc,s2,s3,s14,s18,s20,s21,s22,s23,s25,s34,s43,s50,s51,s84,s85,s91,s142,s937]
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s2,s5,s9,s14,s16,s20,s21,s24,s34,s44,s54,s62,s84,s85,s142]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s2,s5,s9,s14,s17,s18,s20,s21,s34,s43,s44,s50,s54,s63,s84,s85,s142]
         ·linarith only [hc,s2,s3,s5,s9,s14,s18,s20,s21,s24,s34,s43,s44,s54,s62,s63,s84,s85,s142]
    ·rcases s937 with s937 | s937
     ·rcases s59 with s59 | s59 | s59 | s59 | s59
      ·linarith only [hc,s5,s9,s15,s16,s18,s20,s21,s24,s25,s34,s59,s84,s85,s142,s937]
      ·linarith only [s3,s4,s5,s16,s18,s34,s59,s85]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s20,s21,s22,s24,s51,s59,s84,s937]
       ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s20,s22,s23,s24,s51,s59,s84,s937]
       ·linarith only [hc,s2,s3,s4,s14,s16,s18,s20,s21,s22,s23,s24,s51,s59,s84,s91,s937]
      ·linarith only [hc,s2,s5,s9,s14,s18,s20,s21,s24,s25,s34,s59,s84,s85,s142,s937]
      ·rcases s71 with s71 | s71 | s71
       ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s21,s24,s34,s59,s71,s85,s937]
       ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s24,s34,s59,s71,s84,s85,s937]
       ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s21,s24,s34,s71,s84,s85,s937]
     ·rcases s50 with s50 | s50
      ·linarith only [s50,s937]
      ·rcases s86 with s86 | s86
       ·linarith only [s3,s4,s13,s16,s18,s86]
       ·rcases s92 with s92 | s92
        ·linarith only [hc,s3,s4,s5,s12,s21,s34,s41,s43,s50,s84,s85,s86,s91,s92,s937]
        ·rcases s1125 with s1125 | s1125
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s3,s56,s142]
          ·rcases s277 with s277 | s277
           ·rcases s1165 with s1165 | s1165
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s937]
             ·rcases s143 with s143 | s143
              ·linarith only [hc,s14,s16,s18,s20,s21,s24,s25,s56,s61,s84,s142,s143]
              ·rcases s81 with s81 | s81
               ·rcases s59 with s59 | s59 | s59 | s59 | s59
                ·linarith only [s59,s143]
                ·linarith only [s5,s15,s34,s59,s85,s86]
                ·rcases s51 with s51 | s51 | s51
                 ·rcases s105 with s105 | s105
                  ·linarith only [hc,s2,s3,s6,s14,s20,s22,s24,s35,s51,s56,s59,s61,s81,s84,s105,s142]
                  ·linarith only [hc,s2,s3,s4,s5,s14,s16,s18,s20,s21,s24,s34,s56,s61,s84,s105]
                 ·linarith only [s3,s4,s20,s22,s51,s61,s937,s1125]
                 ·linarith only [hc,s2,s3,s4,s8,s14,s18,s20,s21,s22,s24,s51,s61,s84,s277]
                ·rcases s51 with s51 | s51 | s51
                 ·linarith only [hc,s2,s3,s5,s14,s20,s22,s24,s34,s51,s56,s59,s61,s81,s84,s142,s1165]
                 ·linarith only [hc,s2,s3,s5,s14,s20,s22,s23,s24,s34,s51,s56,s59,s61,s84,s85,s142,s1125]
                 ·linarith only [hc,s2,s3,s8,s14,s20,s21,s22,s24,s51,s59,s61,s84,s142,s277,s1125]
                ·linarith only [s20,s59,s61,s937]
               ·linarith only [hc,s2,s3,s4,s5,s14,s20,s21,s24,s34,s44,s56,s61,s81,s85,s1165]
             ·rcases s1436 with s1436 | s1436
              ·linarith only [hc,s2,s3,s4,s15,s16,s18,s20,s21,s24,s56,s84,s86,s937,s1436]
              ·rcases s143 with s143 | s143
               ·linarith only [hc,s3,s4,s5,s10,s14,s20,s21,s24,s34,s56,s61,s84,s85,s143,s1165]
               ·rcases s139 with s139 | s139
                ·rcases s59 with s59 | s59 | s59 | s59 | s59
                 ·linarith only [s59,s143]
                 ·linarith only [s5,s15,s34,s59,s85,s86]
                 ·linarith only [s14,s59,s139]
                 ·linarith only [s5,s14,s34,s59,s85,s139]
                 ·linarith only [s3,s4,s5,s10,s14,s21,s34,s59,s61,s85,s139,s1436]
                ·rcases s51 with s51 | s51 | s51
                 ·rcases s105 with s105 | s105
                  ·linarith only [hc,s2,s3,s6,s10,s20,s22,s23,s24,s35,s51,s56,s61,s84,s86,s105,s139,s142]
                  ·linarith only [hc,s2,s3,s4,s5,s10,s20,s21,s23,s24,s34,s51,s56,s61,s84,s86,s105,s139]
                 ·linarith only [hc,s2,s3,s4,s10,s20,s21,s22,s23,s24,s51,s56,s61,s84,s86,s139,s1125]
                 ·linarith only [hc,s2,s3,s4,s8,s10,s20,s21,s22,s23,s24,s51,s61,s84,s139,s277,s1125]
            ·rcases s51 with s51 | s51 | s51
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s937]
              ·linarith only [hc,s2,s3,s6,s14,s20,s22,s23,s24,s35,s51,s56,s61,s84,s85,s142,s1165]
              ·linarith only [hc,s2,s6,s10,s14,s20,s23,s24,s25,s35,s51,s56,s61,s84,s85,s142,s1125,s1165]
             ·linarith only [s3,s4,s22,s51,s85,s1125,s1165]
             ·linarith only [hc,s2,s3,s6,s8,s12,s14,s20,s22,s23,s24,s35,s41,s51,s84,s142,s277,s1125,s1165]
           ·linarith only [s56,s92,s277]
          ·rcases s81 with s81 | s81
           ·rcases s411 with s411 | s411
            ·rcases s277 with s277 | s277
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s937]
              ·rcases s51 with s51 | s51 | s51
               ·rcases s1789 with s1789 | s1789
                ·rcases s1165 with s1165 | s1165
                 ·rcases s545 with s545 | s545
                  ·rcases s120 with s120 | s120
                   ·rcases s105 with s105 | s105
                    ·rcases s1162 with s1162 | s1162
                     ·linarith only [s1,s3,s4,s9,s22,s33,s50,s51,s545,s937,s1162,s1789]
                     ·linarith only [s6,s16,s18,s20,s24,s32,s35,s56,s61,s105,s142,s937,s1162]
                    ·linarith only [hc,s3,s4,s5,s9,s14,s16,s18,s20,s24,s34,s61,s81,s84,s105,s120,s545]
                   ·linarith only [hc,s3,s4,s9,s14,s16,s18,s20,s21,s22,s24,s51,s61,s84,s120,s545]
                  ·rcases s140 with s140 | s140
                   ·rcases s59 with s59 | s59 | s59 | s59 | s59
                    ·linarith only [s59,s140,s545]
                    ·linarith only [s15,s59,s86,s140]
                    ·rcases s105 with s105 | s105
                     ·linarith only [s3,s6,s22,s35,s51,s59,s105,s140,s142]
                     ·linarith only [hc,s2,s3,s4,s5,s9,s14,s16,s18,s20,s21,s24,s34,s61,s84,s105]
                    ·linarith only [s59,s140]
                    ·linarith only [s20,s59,s61,s937]
                   ·linarith only [hc,s2,s3,s5,s9,s14,s20,s22,s23,s24,s34,s51,s61,s84,s140,s142,s1165]
                 ·linarith only [hc,s2,s3,s6,s9,s14,s20,s22,s23,s24,s25,s35,s51,s61,s84,s142,s1125,s1165]
                ·linarith only [hc,s2,s3,s4,s9,s14,s16,s18,s21,s22,s24,s51,s61,s84,s937,s1789]
               ·linarith only [s3,s4,s20,s22,s51,s61,s937,s1125]
               ·linarith only [hc,s2,s3,s4,s14,s18,s20,s21,s22,s24,s51,s56,s61,s84,s277]
              ·linarith only [hc,s2,s3,s4,s9,s14,s20,s21,s24,s25,s56,s61,s81,s84,s937,s1125]
             ·linarith only [hc,s2,s3,s4,s9,s14,s20,s21,s25,s50,s81,s84,s277,s411,s937,s1125]
            ·rcases s530 with s530 | s530
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s937]
              ·linarith only [hc,s2,s3,s4,s6,s9,s18,s24,s25,s33,s34,s41,s61,s84,s85,s86,s411,s530,s1125]
              ·linarith only [hc,s2,s3,s4,s14,s21,s24,s25,s33,s56,s61,s81,s84,s91,s92,s411,s530,s1125]
             ·rcases s1844 with s1844 | s1844
              ·linarith only [hc,s2,s3,s4,s5,s9,s16,s18,s24,s33,s34,s41,s81,s84,s85,s86,s411,s530,s1844]
              ·rcases s53 with s53 | s53
               ·rcases s140 with s140 | s140
                ·linarith only [hc,s3,s4,s6,s12,s20,s21,s24,s32,s35,s41,s84,s86,s92,s140,s1844]
                ·linarith only [hc,s2,s6,s9,s14,s20,s32,s35,s50,s53,s81,s84,s85,s140,s142,s530,s1844]
               ·linarith only [s3,s4,s50,s53,s56,s937,s1125]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [s61,s937]
            ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s21,s24,s25,s34,s61,s81,s84,s85,s1125]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s2,s3,s4,s9,s14,s20,s21,s23,s24,s51,s56,s61,s81,s84,s937]
             ·linarith only [s3,s4,s23,s51,s56,s61,s937,s1125]
             ·linarith only [hc,s2,s3,s4,s14,s20,s21,s23,s24,s51,s56,s61,s81,s84,s92,s937,s1125]
         ·rcases s140 with s140 | s140
          ·linarith only [s3,s4,s18,s140,s1125]
          ·rcases s58 with s58 | s58 | s58
           ·rcases s81 with s81 | s81
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s937]
             ·linarith only [hc,s9,s14,s18,s20,s21,s24,s25,s58,s61,s84,s140,s142]
             ·linarith only [hc,s9,s10,s14,s18,s20,s21,s24,s25,s58,s61,s81,s84,s140,s142]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s937]
             ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s21,s24,s25,s34,s44,s58,s61,s81,s85]
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s5,s9,s10,s14,s20,s23,s24,s34,s51,s58,s61,s81,s84,s85,s140,s142]
              ·rcases s60 with s60 | s60
               ·linarith only [hc,s4,s9,s10,s14,s20,s21,s23,s24,s51,s58,s60,s61,s81,s84,s142]
               ·rcases s63 with s63 | s63
                ·rcases s68 with s68 | s68
                 ·linarith only [s60,s68]
                 ·linarith only [hc,s4,s5,s9,s20,s21,s23,s24,s25,s34,s43,s44,s51,s58,s61,s63,s68,s84,s85]
                ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s21,s24,s34,s44,s58,s60,s61,s63,s81,s85]
              ·linarith only [hc,s5,s12,s14,s18,s20,s23,s34,s43,s44,s50,s51,s58,s81,s85,s92,s140,s142]
           ·linarith only [s58,s1125]
           ·rcases s52 with s52 | s52
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s62,s937]
             ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s23,s24,s25,s34,s52,s58,s62,s84,s85,s140]
             ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s23,s24,s25,s34,s52,s58,s62,s84,s85,s140]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s937]
             ·linarith only [hc,s2,s3,s4,s9,s14,s20,s23,s24,s25,s52,s58,s61,s84,s140]
             ·rcases s63 with s63 | s63
              ·rcases s71 with s71 | s71 | s71
               ·linarith only [hc,s2,s3,s4,s10,s14,s20,s23,s24,s52,s58,s61,s63,s71,s92]
               ·linarith only [hc,s2,s3,s4,s9,s10,s14,s20,s22,s24,s25,s52,s58,s61,s71,s84,s937]
               ·rcases s55 with s55 | s55
                ·linarith only [hc,s2,s3,s4,s5,s9,s10,s14,s20,s23,s24,s34,s52,s55,s58,s61,s63,s71,s84,s85]
                ·rcases s2285 with s2285 | s2285
                 ·linarith only [hc,s2,s3,s5,s6,s9,s14,s20,s23,s24,s52,s55,s58,s61,s63,s71,s84,s2285]
                 ·linarith only [hc,s2,s3,s4,s5,s9,s14,s17,s20,s23,s24,s25,s34,s44,s52,s58,s61,s63,s85,s2285]
              ·linarith only [hc,s2,s3,s4,s5,s9,s10,s14,s20,s23,s24,s34,s52,s58,s61,s63,s84,s85]
 ·rcases s84 with s84 | s84
  ·rcases s675 with s675 | s675
   ·rcases s292 with s292 | s292
    ·linarith only [hc,s0,s2,s3,s6,s9,s14,s15,s16,s18,s25,s33,s42,s44,s84,s292,s675]
    ·rcases s262 with s262 | s262
     ·linarith only [hc,s2,s3,s15,s16,s18,s25,s30,s31,s33,s44,s84,s262,s292,s675]
     ·rcases s62 with s62 | s62 | s62
      ·rcases s1059 with s1059 | s1059
       ·rcases s2344 with s2344 | s2344
        ·rcases s1124 with s1124 | s1124
         ·linarith only [hc,s0,s2,s11,s15,s18,s20,s24,s25,s35,s44,s62,s84,s85,s1124,s2344]
         ·linarith only [hc,s2,s6,s14,s16,s18,s20,s24,s25,s34,s44,s62,s84,s1124,s2344]
        ·rcases s2453 with s2453 | s2453
         ·rcases s1165 with s1165 | s1165
          ·linarith only [s19,s85,s1059,s1165,s2344,s2453]
          ·linarith only [hc,s0,s2,s6,s14,s15,s18,s25,s33,s35,s44,s62,s84,s1165,s2453]
         ·linarith only [hc,s0,s2,s9,s14,s15,s16,s18,s20,s24,s32,s44,s62,s84,s2453]
       ·linarith only [hc,s2,s6,s9,s13,s15,s16,s18,s25,s33,s35,s44,s62,s84,s85,s1059]
      ·rcases s51 with s51 | s51 | s51
       ·rcases s1033 with s1033 | s1033
        ·rcases s2272 with s2272 | s2272
         ·linarith only [hc,s2,s3,s6,s8,s14,s16,s18,s20,s22,s24,s35,s44,s51,s84,s85,s1033,s2272]
         ·linarith only [hc,s2,s8,s11,s15,s16,s18,s20,s24,s44,s51,s62,s84,s1033,s2272]
        ·rcases s2515 with s2515 | s2515
         ·rcases s2272 with s2272 | s2272
          ·linarith only [hc,s2,s3,s6,s9,s14,s16,s18,s20,s22,s33,s35,s44,s51,s62,s84,s85,s2272,s2515]
          ·linarith only [hc,s2,s6,s9,s11,s15,s16,s18,s20,s33,s35,s44,s51,s62,s84,s85,s2272,s2515]
         ·rcases s937 with s937 | s937
          ·linarith only [hc,s0,s2,s14,s15,s16,s18,s20,s24,s32,s44,s84,s937,s1033,s2515]
          ·linarith only [hc,s2,s6,s14,s15,s20,s24,s32,s35,s44,s51,s62,s84,s85,s937,s1033,s2515]
       ·rcases s1698 with s1698 | s1698
        ·linarith only [hc,s0,s2,s3,s9,s15,s18,s20,s22,s25,s33,s44,s51,s62,s84,s675,s1698]
        ·rcases s94 with s94 | s94
         ·rcases s54 with s54 | s54
          ·linarith only [hc,s0,s2,s3,s6,s9,s14,s20,s22,s24,s35,s44,s51,s54,s62,s84,s85,s94]
          ·linarith only [hc,s0,s2,s3,s6,s10,s14,s18,s25,s30,s33,s34,s41,s44,s51,s54,s62,s84,s94,s675,s1698]
         ·rcases s2453 with s2453 | s2453
          ·rcases s57 with s57 | s57 | s57
           ·linarith only [hc,s0,s3,s15,s18,s20,s22,s25,s33,s44,s51,s57,s62,s84,s2453]
           ·linarith only [hc,s0,s2,s3,s6,s15,s18,s20,s22,s33,s35,s44,s51,s57,s62,s84,s94,s2453]
           ·linarith only [hc,s2,s3,s6,s11,s15,s20,s22,s25,s33,s35,s44,s51,s57,s62,s84,s94,s2453]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s2,s9,s14,s15,s16,s18,s20,s24,s32,s44,s61,s84,s2453]
           ·linarith only [hc,s2,s3,s6,s9,s14,s16,s18,s20,s24,s32,s35,s44,s51,s61,s62,s84,s94,s2453]
           ·linarith only [hc,s0,s2,s6,s9,s10,s15,s18,s19,s20,s24,s25,s35,s44,s61,s84,s94]
       ·linarith only [hc,s0,s2,s3,s16,s18,s20,s22,s25,s30,s31,s33,s44,s51,s62,s84,s262,s675]
      ·linarith only [hc,s0,s2,s6,s8,s14,s18,s19,s20,s24,s25,s35,s44,s62,s84,s85]
   ·rcases s140 with s140 | s140
    ·linarith only [s6,s13,s15,s16,s18,s35,s85,s140]
    ·rcases s142 with s142 | s142
     ·rcases s530 with s530 | s530
      ·rcases s56 with s56 | s56 | s56
       ·linarith only [s56,s530,s675]
       ·rcases s61 with s61 | s61 | s61
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s11,s15,s16,s18,s20,s22,s24,s44,s51,s56,s61,s84,s142,s530,s675]
         ·linarith only [hc,s2,s11,s15,s16,s18,s20,s22,s24,s44,s51,s56,s61,s84,s142,s530,s675]
         ·linarith only [hc,s2,s15,s16,s18,s22,s25,s30,s33,s44,s51,s56,s61,s84,s142,s530,s675]
        ·rcases s51 with s51 | s51 | s51
         ·rcases s937 with s937 | s937
          ·linarith only [hc,s2,s15,s16,s18,s20,s22,s24,s25,s44,s51,s56,s84,s142,s530,s675,s937]
          ·linarith only [hc,s2,s6,s14,s20,s22,s24,s35,s44,s51,s56,s61,s84,s85,s142,s530,s675,s937]
         ·linarith only [hc,s2,s14,s15,s18,s20,s22,s24,s25,s44,s51,s56,s61,s84,s142,s530,s675]
         ·linarith only [hc,s2,s15,s18,s22,s29,s30,s31,s33,s44,s51,s56,s84,s142,s530,s675]
        ·linarith only [hc,s0,s2,s6,s10,s14,s18,s19,s20,s24,s25,s35,s44,s56,s61,s84,s85]
       ·rcases s2355 with s2355 | s2355
        ·rcases s971 with s971 | s971
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s2,s9,s14,s15,s16,s18,s22,s33,s44,s51,s84,s142,s530,s675,s971,s2355]
          ·linarith only [hc,s2,s9,s15,s18,s22,s25,s33,s44,s51,s84,s142,s530,s675,s971,s2355]
          ·linarith only [hc,s2,s9,s15,s16,s18,s22,s25,s30,s31,s33,s44,s51,s84,s142,s530,s675]
         ·linarith only [hc,s2,s6,s9,s13,s18,s25,s33,s35,s42,s44,s84,s85,s142,s530,s971,s2355]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s0,s2,s4,s14,s15,s16,s18,s20,s24,s32,s44,s56,s61,s84,s675,s2355]
         ·rcases s1165 with s1165 | s1165
          ·linarith only [hc,s0,s2,s4,s15,s20,s24,s32,s44,s56,s61,s84,s85,s140,s675,s1165,s2355]
          ·linarith only [hc,s0,s2,s6,s9,s14,s18,s20,s24,s25,s35,s44,s61,s84,s85,s1165]
         ·linarith only [hc,s0,s2,s6,s9,s14,s18,s19,s20,s24,s25,s35,s44,s56,s61,s84,s85]
      ·rcases s1165 with s1165 | s1165
       ·linarith only [hc,s2,s9,s19,s20,s24,s32,s34,s40,s43,s44,s84,s85,s140,s142,s530,s1165]
       ·linarith only [hc,s2,s6,s9,s18,s20,s24,s25,s30,s32,s35,s43,s44,s84,s142,s530,s1165]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s2,s6,s9,s15,s18,s20,s24,s25,s35,s44,s61,s84,s85,s140,s142]
      ·linarith only [hc,s2,s6,s9,s15,s18,s20,s24,s25,s35,s44,s61,s84,s85,s140,s142]
      ·linarith only [hc,s2,s6,s9,s10,s15,s18,s20,s24,s25,s35,s44,s61,s84,s85,s140,s142]
  ·rcases s530 with s530 | s530
   ·rcases s1175 with s1175 | s1175
    ·rcases s937 with s937 | s937
     ·rcases s2515 with s2515 | s2515
      ·rcases s57 with s57 | s57 | s57
       ·linarith only [hc,s0,s9,s13,s15,s16,s18,s21,s25,s33,s57,s84,s937,s2515]
       ·linarith only [hc,s2,s6,s9,s15,s16,s18,s21,s25,s33,s35,s57,s84,s85,s937,s2515]
       ·linarith only [hc,s2,s6,s9,s13,s15,s16,s21,s25,s33,s35,s57,s84,s85,s937,s2515]
      ·rcases s71 with s71 | s71 | s71
       ·linarith only [hc,s2,s15,s16,s18,s20,s21,s24,s32,s71,s937,s2515]
       ·linarith only [hc,s0,s2,s14,s15,s16,s18,s20,s24,s25,s32,s71,s84,s937,s2515]
       ·linarith only [hc,s2,s6,s9,s13,s15,s16,s18,s20,s21,s24,s35,s71,s84,s85,s937]
     ·rcases s50 with s50 | s50
      ·linarith only [s50,s937]
      ·rcases s54 with s54 | s54
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [s61,s937]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s6,s9,s14,s20,s21,s22,s23,s24,s35,s51,s61,s84,s85,s937]
         ·linarith only [hc,s2,s3,s6,s9,s14,s18,s20,s21,s22,s24,s35,s51,s54,s61,s84,s85,s937]
         ·linarith only [hc,s2,s3,s6,s8,s15,s18,s22,s23,s30,s33,s35,s50,s51,s54,s61,s84,s85,s530,s937]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s6,s9,s11,s15,s20,s23,s24,s25,s35,s51,s54,s61,s84,s85,s937,s1175]
         ·rcases s58 with s58 | s58 | s58
          ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s25,s54,s58,s61,s84,s937,s1175]
          ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s51,s54,s58,s61,s84,s85,s937,s1175]
          ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s51,s54,s58,s61,s84,s85,s937,s1175]
         ·linarith only [hc,s2,s6,s11,s15,s18,s21,s23,s31,s33,s35,s51,s54,s61,s84,s85,s530,s937,s1175]
       ·linarith only [hc,s2,s6,s9,s13,s15,s18,s21,s27,s33,s35,s54,s84,s85,s530,s937,s1175]
    ·rcases s50 with s50 | s50
     ·linarith only [s10,s50,s1175]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [s10,s61,s1175]
      ·rcases s71 with s71 | s71 | s71
       ·rcases s54 with s54 | s54
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s6,s9,s10,s14,s20,s21,s22,s24,s35,s51,s61,s71,s84,s85,s1175]
         ·linarith only [hc,s2,s3,s6,s9,s10,s14,s18,s20,s21,s22,s24,s35,s51,s54,s61,s84,s85,s1175]
         ·linarith only [hc,s2,s3,s6,s8,s10,s14,s15,s18,s22,s23,s33,s35,s50,s51,s54,s61,s71,s85,s530,s1175]
        ·linarith only [hc,s2,s3,s4,s6,s9,s10,s15,s18,s21,s25,s33,s35,s50,s54,s61,s71,s85,s530]
       ·linarith only [hc,s0,s2,s6,s9,s14,s18,s20,s24,s25,s26,s35,s61,s71,s84,s85]
       ·linarith only [hc,s2,s5,s6,s9,s14,s15,s18,s20,s21,s24,s25,s61,s71,s84]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s6,s9,s10,s11,s15,s20,s22,s23,s24,s35,s51,s61,s84,s85,s1175]
       ·rcases s71 with s71 | s71 | s71
        ·rcases s58 with s58 | s58 | s58
         ·rcases s54 with s54 | s54
          ·rcases s62 with s62 | s62 | s62
           ·linarith only [s10,s62,s1175]
           ·rcases s60 with s60 | s60
            ·rcases s2272 with s2272 | s2272
             ·linarith only [hc,s3,s6,s9,s10,s14,s18,s20,s21,s24,s35,s51,s54,s58,s62,s71,s85,s1175,s2272]
             ·linarith only [hc,s0,s9,s10,s15,s18,s20,s21,s24,s51,s58,s60,s62,s71,s1175,s2272]
            ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s51,s54,s58,s60,s62,s71]
           ·linarith only [hc,s3,s6,s9,s10,s11,s15,s20,s21,s23,s24,s35,s51,s54,s58,s62,s71,s85,s1175]
          ·linarith only [hc,s0,s6,s9,s10,s11,s15,s18,s20,s21,s24,s25,s33,s41,s54,s58,s71,s530]
         ·linarith only [hc,s2,s3,s6,s9,s10,s11,s15,s20,s23,s24,s25,s35,s51,s58,s61,s71,s85,s1175]
         ·rcases s63 with s63 | s63
          ·linarith only [hc,s2,s3,s6,s15,s23,s25,s30,s33,s35,s51,s58,s61,s63,s71,s85,s530,s1175]
          ·linarith only [hc,s2,s3,s4,s6,s9,s11,s15,s20,s23,s24,s25,s35,s51,s58,s61,s63,s71,s85]
        ·linarith only [hc,s2,s3,s6,s9,s10,s15,s18,s19,s20,s22,s24,s25,s35,s51,s61,s71,s84,s85]
        ·rcases s58 with s58 | s58 | s58
         ·rcases s68 with s68 | s68
          ·linarith only [hc,s0,s4,s9,s10,s14,s18,s20,s23,s24,s51,s58,s61,s68,s71,s84]
          ·rcases s60 with s60 | s60
           ·linarith only [hc,s0,s4,s9,s10,s18,s20,s23,s24,s51,s58,s60,s61,s68,s71,s84]
           ·rcases s1730 with s1730 | s1730
            ·rcases s83 with s83 | s83
             ·linarith only [hc,s0,s9,s10,s11,s15,s20,s21,s24,s44,s58,s61,s83,s1730]
             ·rcases s2889 with s2889 | s2889
              ·rcases s62 with s62 | s62 | s62
               ·linarith only [s10,s62,s1175]
               ·rcases s2285 with s2285 | s2285
                ·rcases s2950 with s2950 | s2950
                 ·linarith only [hc,s0,s6,s9,s11,s15,s20,s21,s24,s35,s58,s71,s83,s84,s2950]
                 ·rcases s1124 with s1124 | s1124
                  ·linarith only [hc,s0,s4,s9,s11,s15,s20,s23,s24,s35,s51,s58,s62,s71,s84,s1124,s2285,s2889]
                  ·rcases s1820 with s1820 | s1820
                   ·rcases s2883 with s2883 | s2883
                    ·rcases s54 with s54 | s54
                     ·rcases s1288 with s1288 | s1288
                      ·linarith only [hc,s6,s9,s13,s18,s20,s21,s24,s34,s44,s51,s58,s60,s62,s68,s1124,s1288,s2883]
                      ·linarith only [hc,s0,s3,s6,s9,s15,s20,s23,s24,s35,s44,s51,s54,s58,s62,s71,s1288,s2950]
                     ·linarith only [hc,s0,s4,s9,s10,s14,s18,s21,s33,s50,s54,s58,s71,s84,s530,s1820,s2285]
                    ·linarith only [hc,s0,s4,s6,s9,s15,s20,s23,s24,s35,s44,s51,s58,s62,s83,s2285,s2883,s2950]
                   ·linarith only [hc,s0,s4,s9,s14,s21,s24,s51,s58,s61,s62,s71,s84,s1820,s2285]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s11,s15,s18,s23,s25,s33,s44,s51,s58,s61,s63,s68,s84,s530]
                 ·rcases s54 with s54 | s54
                  ·rcases s1442 with s1442 | s1442
                   ·linarith only [hc,s0,s3,s9,s11,s18,s20,s24,s44,s54,s58,s61,s63,s68,s1442,s2285]
                   ·linarith only [hc,s0,s3,s9,s11,s15,s20,s21,s24,s44,s51,s54,s58,s61,s62,s63,s1442]
                  ·linarith only [hc,s0,s3,s11,s18,s23,s33,s44,s50,s51,s54,s58,s62,s63,s68,s530,s2285]
               ·rcases s2950 with s2950 | s2950
                ·linarith only [hc,s0,s6,s9,s11,s15,s20,s21,s24,s35,s58,s60,s68,s71,s84,s2950]
                ·rcases s1124 with s1124 | s1124
                 ·rcases s2285 with s2285 | s2285
                  ·linarith only [hc,s0,s4,s9,s11,s15,s20,s23,s24,s35,s51,s58,s62,s71,s84,s1124,s2285,s2889]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s0,s14,s15,s18,s21,s25,s33,s44,s58,s61,s63,s84,s530]
                   ·rcases s1442 with s1442 | s1442
                    ·rcases s54 with s54 | s54
                     ·linarith only [hc,s0,s3,s9,s11,s13,s20,s24,s44,s54,s58,s62,s68,s1442,s2285]
                     ·linarith only [hc,s0,s11,s13,s18,s21,s33,s42,s44,s54,s58,s63,s68,s530,s1124,s2285]
                    ·rcases s54 with s54 | s54
                     ·linarith only [hc,s9,s11,s15,s18,s20,s21,s23,s24,s44,s51,s54,s58,s62,s68,s1442]
                     ·linarith only [hc,s0,s9,s11,s13,s18,s23,s24,s33,s35,s41,s44,s51,s54,s58,s63,s68,s83,s530,s1124,s1442]
                 ·rcases s2285 with s2285 | s2285
                  ·rcases s1085 with s1085 | s1085
                   ·linarith only [hc,s0,s4,s9,s10,s21,s23,s24,s51,s58,s62,s68,s71,s84,s1085,s2285]
                   ·rcases s1789 with s1789 | s1789
                    ·rcases s2883 with s2883 | s2883
                     ·rcases s1288 with s1288 | s1288
                      ·linarith only [hc,s6,s9,s20,s21,s24,s34,s44,s58,s60,s62,s68,s84,s1124,s1288,s2883]
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s0,s3,s6,s9,s15,s20,s23,s24,s35,s44,s51,s54,s58,s62,s71,s1288,s2950]
                       ·linarith only [hc,s0,s4,s9,s10,s14,s18,s21,s33,s50,s54,s58,s71,s84,s530,s1789,s2285]
                     ·linarith only [hc,s0,s4,s6,s11,s15,s20,s23,s24,s35,s44,s51,s58,s62,s83,s2285,s2883,s2950]
                    ·linarith only [hc,s0,s4,s9,s21,s23,s24,s51,s58,s61,s68,s71,s84,s1085,s1789,s2285]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s0,s11,s15,s18,s23,s25,s33,s44,s51,s58,s61,s63,s68,s84,s530]
                   ·rcases s54 with s54 | s54
                    ·rcases s1442 with s1442 | s1442
                     ·linarith only [hc,s0,s3,s9,s11,s13,s20,s24,s44,s54,s58,s62,s68,s1442,s2285]
                     ·linarith only [hc,s3,s6,s9,s11,s15,s20,s21,s23,s24,s44,s51,s54,s58,s62,s1124,s1442]
                    ·linarith only [hc,s0,s6,s11,s13,s18,s23,s33,s42,s44,s51,s54,s58,s63,s68,s530,s2285]
              ·rcases s976 with s976 | s976
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s4,s5,s21,s23,s33,s34,s51,s58,s60,s61,s63,s68,s71,s84,s530,s976,s1175,s2889]
                ·rcases s164 with s164 | s164
                 ·rcases s2491 with s2491 | s2491
                  ·rcases s82 with s82 | s82
                   ·rcases s1785 with s1785 | s1785
                    ·rcases s2285 with s2285 | s2285
                     ·rcases s142 with s142 | s142
                      ·rcases s2272 with s2272 | s2272
                       ·linarith only [hc,s3,s21,s23,s24,s51,s58,s61,s63,s71,s82,s84,s142,s164,s2272,s2285]
                       ·rcases s62 with s62 | s62 | s62
                        ·linarith only [s10,s62,s1175]
                        ·linarith only [hc,s5,s18,s20,s21,s24,s33,s34,s44,s51,s58,s62,s63,s82,s142,s164,s1785,s2272,s2285,s2491,s2889]
                        ·linarith only [hc,s5,s20,s21,s24,s33,s34,s44,s58,s62,s84,s142,s164,s1785,s2272,s2491,s2889]
                      ·linarith only [hc,s4,s6,s23,s24,s35,s51,s58,s61,s63,s71,s82,s84,s142,s164,s1730,s2285,s2889]
                     ·linarith only [hc,s5,s6,s13,s21,s23,s24,s34,s44,s51,s58,s61,s63,s68,s82,s2285,s2889]
                    ·rcases s2285 with s2285 | s2285
                     ·rcases s88 with s88 | s88
                      ·rcases s2205 with s2205 | s2205
                       ·rcases s142 with s142 | s142
                        ·rcases s1526 with s1526 | s1526
                         ·linarith only [hc,s3,s5,s21,s33,s34,s44,s58,s60,s61,s63,s71,s88,s142,s164,s1526,s2205,s2889]
                         ·rcases s3255 with s3255 | s3255
                          ·linarith only [hc,s3,s5,s9,s20,s21,s23,s24,s34,s51,s58,s63,s84,s88,s142,s164,s2889,s3255]
                          ·rcases s1442 with s1442 | s1442
                           ·rcases s726 with s726 | s726
                            ·rcases s1789 with s1789 | s1789
                             ·rcases s731 with s731 | s731
                              ·rcases s54 with s54 | s54
                               ·linarith only [hc,s0,s3,s5,s10,s20,s21,s24,s32,s34,s44,s54,s58,s60,s61,s84,s164,s726,s731,s2889]
                               ·linarith only [s8,s10,s13,s18,s33,s50,s54,s60,s68,s71,s142,s1442,s1526,s1730,s1789,s2205,s2889,s3255]
                              ·rcases s727 with s727 | s727
                               ·rcases s2697 with s2697 | s2697
                                ·rcases s54 with s54 | s54
                                 ·linarith only [hc,s3,s18,s33,s44,s50,s54,s58,s60,s61,s63,s88,s142,s164,s1442,s1789,s2697]
                                 ·linarith only [s10,s18,s33,s50,s54,s71,s142,s727,s1442,s1730,s1789,s2205,s2889,s3255]
                                ·linarith only [hc,s5,s10,s20,s21,s24,s32,s34,s58,s61,s71,s84,s142,s164,s1730,s2697,s2889]
                               ·linarith only [s5,s9,s10,s21,s33,s34,s50,s61,s71,s142,s727,s731,s1730,s1789,s2889]
                             ·linarith only [hc,s3,s5,s9,s10,s21,s23,s24,s34,s51,s58,s61,s63,s84,s142,s164,s1789,s2889]
                            ·linarith only [hc,s0,s8,s10,s20,s21,s24,s32,s44,s58,s61,s164,s726,s1442,s1526]
                           ·linarith only [hc,s3,s5,s9,s10,s20,s21,s23,s24,s34,s51,s58,s61,s63,s142,s164,s1442,s2889]
                        ·linarith only [hc,s4,s6,s20,s23,s24,s35,s51,s58,s61,s63,s71,s84,s88,s142,s164,s1730,s2285,s2889]
                       ·linarith only [hc,s0,s3,s20,s21,s32,s50,s58,s60,s63,s84,s88,s164,s1730,s1785,s2205,s2889]
                      ·linarith only [hc,s5,s9,s18,s21,s23,s24,s34,s51,s58,s61,s63,s71,s82,s84,s88,s164,s2285,s2889]
                     ·linarith only [hc,s5,s6,s13,s21,s23,s24,s34,s44,s51,s58,s61,s63,s68,s82,s2285,s2889]
                   ·linarith only [hc,s4,s5,s9,s20,s21,s23,s24,s25,s34,s44,s51,s58,s61,s68,s82,s2889]
                  ·linarith only [hc,s5,s6,s9,s20,s21,s24,s34,s58,s71,s84,s164,s976,s1730,s2491,s2889]
                 ·linarith only [hc,s4,s5,s9,s20,s21,s23,s24,s34,s44,s51,s58,s60,s61,s63,s68,s84,s164,s2889]
               ·rcases s54 with s54 | s54
                ·rcases s3211 with s3211 | s3211
                 ·linarith only [hc,s5,s8,s10,s18,s20,s21,s23,s24,s32,s34,s44,s51,s54,s58,s60,s61,s68,s976,s2889,s3211]
                 ·rcases s56 with s56 | s56 | s56
                  ·linarith only [hc,s3,s5,s9,s10,s21,s23,s33,s34,s44,s51,s54,s56,s58,s60,s61,s68,s530,s2889,s3211]
                  ·rcases s2285 with s2285 | s2285
                   ·rcases s142 with s142 | s142
                    ·linarith only [hc,s5,s10,s21,s23,s33,s34,s44,s51,s54,s56,s58,s60,s61,s68,s84,s142,s530,s2889,s3211]
                    ·linarith only [hc,s4,s6,s10,s23,s33,s35,s51,s56,s58,s61,s68,s71,s84,s85,s142,s530,s976,s2285,s3211]
                   ·linarith only [hc,s5,s6,s10,s13,s20,s21,s23,s24,s44,s51,s54,s56,s58,s61,s68,s1730,s2285,s2889]
                  ·linarith only [hc,s5,s6,s9,s18,s20,s21,s23,s24,s44,s51,s54,s56,s58,s61,s68,s530,s976,s2889]
                ·linarith only [hc,s4,s5,s6,s9,s10,s18,s23,s25,s33,s34,s42,s44,s51,s54,s58,s68,s84,s530,s2889]
            ·linarith only [hc,s5,s9,s10,s11,s18,s20,s21,s23,s24,s34,s44,s51,s58,s60,s61,s68,s85,s1730]
         ·linarith only [hc,s2,s3,s6,s9,s10,s11,s15,s20,s23,s24,s35,s51,s58,s61,s71,s84,s85,s1175]
         ·rcases s60 with s60 | s60
          ·linarith only [hc,s2,s4,s6,s9,s10,s14,s15,s20,s23,s24,s35,s51,s58,s60,s61,s71,s84,s85]
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s2,s3,s4,s14,s15,s23,s25,s33,s44,s51,s58,s61,s63,s71,s530]
           ·rcases s161 with s161 | s161
            ·linarith only [s3,s4,s11,s13,s58,s60,s161]
            ·rcases s62 with s62 | s62 | s62
             ·linarith only [s10,s62,s1175]
             ·rcases s54 with s54 | s54
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s2,s3,s9,s11,s15,s20,s23,s24,s44,s51,s54,s56,s58,s62,s84]
               ·rcases s2285 with s2285 | s2285
                ·rcases s2200 with s2200 | s2200
                 ·linarith only [hc,s2,s4,s6,s14,s15,s20,s23,s35,s50,s51,s56,s58,s71,s84,s85,s2200,s2285]
                 ·rcases s2231 with s2231 | s2231
                  ·linarith only [hc,s2,s4,s6,s14,s20,s24,s35,s51,s56,s58,s62,s71,s84,s85,s2200,s2231,s2285]
                  ·linarith only [hc,s2,s3,s6,s15,s20,s23,s24,s35,s44,s51,s56,s58,s62,s85,s161,s2231,s2285]
                ·rcases s2231 with s2231 | s2231
                 ·linarith only [hc,s2,s3,s4,s14,s20,s23,s24,s44,s51,s54,s56,s58,s62,s2231,s2285]
                 ·linarith only [hc,s2,s3,s4,s11,s15,s20,s23,s24,s44,s51,s56,s58,s62,s2231]
               ·linarith only [hc,s2,s3,s4,s9,s15,s20,s23,s24,s44,s51,s54,s56,s58,s61,s84,s161]
              ·linarith only [hc,s2,s3,s4,s6,s15,s23,s33,s35,s44,s50,s51,s54,s58,s62,s63,s85,s161,s530]
             ·rcases s54 with s54 | s54
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s2,s3,s9,s11,s15,s20,s23,s24,s44,s51,s54,s56,s58,s62,s84]
               ·rcases s142 with s142 | s142
                ·linarith only [hc,s2,s3,s10,s11,s15,s20,s23,s24,s44,s51,s54,s56,s58,s61,s84,s142]
                ·rcases s2285 with s2285 | s2285
                 ·rcases s1085 with s1085 | s1085
                  ·linarith only [hc,s2,s6,s10,s15,s23,s24,s35,s44,s51,s54,s56,s58,s61,s84,s85,s161,s1085,s2285]
                  ·rcases s2200 with s2200 | s2200
                   ·linarith only [hc,s2,s6,s15,s20,s23,s35,s50,s51,s54,s56,s58,s63,s84,s85,s161,s2200,s2285]
                   ·rcases s3691 with s3691 | s3691
                    ·linarith only [hc,s2,s3,s8,s14,s20,s24,s32,s58,s60,s71,s84,s142,s2200,s3691]
                    ·linarith only [s4,s23,s33,s50,s51,s56,s61,s1085,s2285,s3691]
                 ·rcases s2231 with s2231 | s2231
                  ·linarith only [hc,s2,s3,s4,s10,s14,s20,s23,s24,s44,s51,s54,s56,s58,s61,s2231,s2285]
                  ·rcases s67 with s67 | s67 | s67
                   ·linarith only [hc,s3,s10,s11,s15,s20,s23,s24,s44,s51,s54,s56,s58,s61,s67,s142,s2285]
                   ·linarith only [s3,s67,s2285]
                   ·linarith only [hc,s2,s3,s10,s15,s20,s23,s24,s44,s51,s56,s58,s61,s67,s2231]
               ·linarith only [hc,s2,s3,s5,s6,s9,s15,s20,s23,s24,s44,s51,s54,s56,s58,s61,s84,s161]
              ·linarith only [hc,s2,s3,s4,s15,s23,s33,s44,s51,s54,s58,s61,s62,s63,s84,s161,s530]
       ·linarith only [hc,s2,s6,s10,s11,s15,s17,s18,s23,s24,s25,s33,s35,s41,s51,s61,s84,s85,s530,s1175]
   ·rcases s71 with s71 | s71 | s71
    ·rcases s140 with s140 | s140
     ·linarith only [s6,s13,s15,s16,s18,s35,s85,s140]
     ·rcases s60 with s60 | s60
      ·rcases s937 with s937 | s937
       ·rcases s164 with s164 | s164
        ·rcases s57 with s57 | s57 | s57
         ·linarith only [hc,s9,s11,s20,s21,s24,s31,s32,s57,s71,s164,s530]
         ·linarith only [hc,s2,s9,s18,s20,s21,s24,s25,s31,s32,s57,s84,s140,s164,s530,s937]
         ·linarith only [hc,s2,s9,s11,s16,s20,s21,s24,s25,s57,s71,s140,s164,s937]
        ·linarith only [hc,s0,s2,s9,s15,s20,s21,s24,s30,s32,s84,s140,s164,s530,s937]
       ·rcases s50 with s50 | s50
        ·linarith only [s50,s937]
        ·rcases s143 with s143 | s143
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s3,s6,s9,s14,s15,s20,s22,s23,s24,s32,s40,s43,s51,s71,s143,s530,s937]
          ·rcases s2889 with s2889 | s2889
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [hc,s0,s6,s9,s15,s20,s23,s24,s31,s32,s35,s42,s51,s56,s60,s71,s143,s530,s937,s2889]
            ·linarith only [hc,s6,s15,s20,s21,s24,s30,s31,s32,s42,s56,s71,s143,s530]
            ·rcases s53 with s53 | s53
             ·linarith only [hc,s6,s9,s15,s20,s21,s24,s32,s42,s53,s71,s143,s530,s937]
             ·linarith only [hc,s4,s6,s9,s18,s20,s23,s25,s30,s32,s35,s50,s51,s53,s56,s60,s71,s143,s530,s937,s2889]
           ·linarith only [hc,s9,s14,s15,s18,s20,s21,s24,s25,s32,s34,s43,s71,s140,s143,s530,s937,s2889]
          ·linarith only [hc,s6,s9,s18,s20,s21,s23,s24,s25,s30,s31,s32,s43,s51,s71,s143,s530,s937]
         ·rcases s53 with s53 | s53
          ·rcases s51 with s51 | s51 | s51
           ·linarith only [hc,s2,s6,s9,s15,s20,s23,s24,s32,s35,s41,s51,s53,s71,s85,s140,s143,s530]
           ·linarith only [hc,s2,s4,s6,s9,s15,s20,s23,s24,s32,s35,s41,s51,s53,s60,s71,s85,s140,s143,s530]
           ·linarith only [hc,s2,s4,s6,s9,s15,s20,s22,s23,s35,s50,s51,s53,s60,s71,s85,s140,s143]
          ·linarith only [hc,s2,s4,s6,s9,s10,s15,s17,s20,s21,s32,s35,s50,s53,s60,s71,s85,s140,s143,s530]
      ·rcases s984 with s984 | s984
       ·linarith only [hc,s2,s3,s12,s13,s15,s18,s20,s21,s24,s25,s27,s60,s71,s140,s984]
       ·rcases s61 with s61 | s61 | s61
        ·linarith only [hc,s2,s3,s9,s13,s15,s18,s20,s21,s24,s32,s60,s61,s71,s530,s984]
        ·linarith only [hc,s2,s3,s6,s9,s15,s18,s20,s21,s24,s25,s32,s35,s60,s61,s71,s85,s530,s984]
        ·rcases s58 with s58 | s58 | s58
         ·rcases s63 with s63 | s63
          ·linarith only [hc,s3,s9,s15,s18,s20,s21,s24,s25,s27,s30,s31,s58,s60,s61,s63,s71]
          ·linarith only [hc,s0,s3,s9,s15,s20,s21,s24,s25,s31,s32,s58,s60,s61,s63,s71,s530]
         ·linarith only [s3,s13,s15,s58,s60]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s2,s3,s9,s10,s11,s15,s20,s23,s24,s25,s51,s58,s60,s61,s84,s140]
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s2,s3,s4,s6,s9,s14,s15,s17,s20,s23,s24,s25,s35,s51,s58,s61,s63,s71,s85]
           ·linarith only [hc,s2,s3,s4,s9,s13,s15,s20,s23,s24,s25,s51,s58,s60,s61,s63,s71]
          ·linarith only [hc,s2,s3,s4,s11,s12,s15,s17,s20,s23,s24,s25,s51,s58,s60,s61,s71,s984]
    ·linarith only [hc,s2,s6,s13,s15,s16,s18,s20,s24,s25,s27,s32,s35,s43,s71,s84,s85,s530]
    ·rcases s60 with s60 | s60
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [hc,s2,s6,s9,s11,s15,s16,s18,s20,s21,s24,s35,s44,s61,s71,s85]
      ·linarith only [hc,s2,s3,s4,s6,s9,s15,s20,s21,s24,s25,s35,s44,s60,s61,s71,s85]
      ·rcases s51 with s51 | s51 | s51
       ·rcases s56 with s56 | s56 | s56
        ·linarith only [hc,s2,s3,s9,s10,s11,s15,s20,s21,s23,s24,s51,s56,s61,s71,s84]
        ·linarith only [hc,s2,s6,s10,s11,s15,s20,s21,s23,s24,s35,s51,s56,s61,s71,s84,s85]
        ·linarith only [hc,s2,s6,s9,s11,s15,s20,s21,s23,s24,s35,s51,s56,s61,s71,s84,s85]
       ·rcases s1124 with s1124 | s1124
        ·linarith only [hc,s2,s4,s9,s10,s15,s20,s21,s23,s24,s35,s44,s51,s60,s61,s71,s85,s1124]
        ·linarith only [hc,s2,s4,s6,s9,s10,s14,s20,s21,s23,s24,s44,s51,s60,s61,s71,s1124]
       ·linarith only [hc,s2,s4,s6,s11,s12,s15,s18,s20,s23,s24,s27,s31,s35,s44,s51,s60,s71,s85]
     ·rcases s62 with s62 | s62 | s62
      ·linarith only [hc,s2,s3,s4,s9,s13,s15,s18,s20,s21,s24,s44,s60,s62,s71]
      ·rcases s2889 with s2889 | s2889
       ·rcases s58 with s58 | s58 | s58
        ·rcases s1124 with s1124 | s1124
         ·rcases s1165 with s1165 | s1165
          ·rcases s1503 with s1503 | s1503
           ·linarith only [hc,s3,s4,s9,s11,s15,s20,s21,s24,s32,s34,s40,s44,s58,s530,s1124,s1165,s1503]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s35,s58,s61,s84,s1124,s1165,s2889]
            ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s35,s58,s61,s84,s1124,s1165,s2889]
            ·linarith only [hc,s0,s9,s10,s11,s15,s20,s24,s35,s44,s58,s61,s1124,s1165,s1503,s2889]
          ·rcases s2272 with s2272 | s2272
           ·rcases s3155 with s3155 | s3155
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s11,s15,s20,s23,s24,s27,s32,s35,s51,s58,s62,s71,s84,s530,s1124,s1165,s2889]
             ·rcases s1606 with s1606 | s1606
              ·linarith only [hc,s0,s4,s9,s11,s15,s20,s23,s24,s35,s51,s58,s62,s84,s1124,s1606,s2272,s3155]
              ·rcases s91 with s91 | s91
               ·linarith only [hc,s4,s9,s11,s15,s20,s23,s27,s31,s35,s43,s51,s58,s71,s84,s91,s1124,s2889,s3155]
               ·rcases s139 with s139 | s139
                ·rcases s2749 with s2749 | s2749
                 ·rcases s144 with s144 | s144
                  ·rcases s164 with s164 | s164
                   ·linarith only [s3,s5,s21,s23,s34,s51,s71,s139,s144,s164,s1606,s3155]
                   ·rcases s1442 with s1442 | s1442
                    ·rcases s50 with s50 | s50
                     ·linarith only [hc,s0,s9,s15,s20,s21,s24,s32,s35,s50,s58,s84,s91,s164,s530,s1124,s2889]
                     ·rcases s98 with s98 | s98
                      ·rcases s63 with s63 | s63
                       ·rcases s53 with s53 | s53
                        ·linarith only [hc,s3,s15,s20,s21,s32,s35,s50,s53,s58,s84,s98,s144,s530,s1124,s1606,s2889]
                        ·linarith only [hc,s0,s8,s15,s20,s35,s44,s50,s53,s58,s63,s98,s144,s164,s1124,s1442,s2889,s3155]
                       ·rcases s53 with s53 | s53
                        ·linarith only [hc,s3,s15,s20,s21,s32,s35,s50,s53,s58,s84,s98,s144,s530,s1124,s1606,s2889]
                        ·linarith only [hc,s0,s8,s15,s20,s32,s35,s44,s50,s53,s58,s63,s98,s144,s164,s530,s1124,s1442,s2889,s3155]
                      ·linarith only [hc,s0,s9,s15,s33,s35,s44,s50,s51,s58,s62,s98,s144,s164,s530,s1124,s1442,s2749,s2889,s3155]
                    ·linarith only [hc,s3,s9,s14,s15,s20,s21,s23,s24,s32,s34,s40,s51,s58,s144,s530,s1124,s1442,s1606,s3155]
                  ·rcases s2285 with s2285 | s2285
                   ·linarith only [hc,s0,s4,s9,s15,s20,s23,s24,s35,s51,s58,s62,s71,s84,s1124,s1165,s2285,s2889]
                   ·rcases s56 with s56 | s56 | s56
                    ·linarith only [s56,s144]
                    ·rcases s55 with s55 | s55
                     ·linarith only [hc,s15,s20,s23,s24,s32,s35,s44,s51,s55,s56,s58,s62,s84,s144,s530,s1124,s1165,s3155]
                     ·linarith only [s20,s24,s32,s51,s55,s56,s62,s144,s530]
                    ·rcases s3993 with s3993 | s3993
                     ·linarith only [hc,s0,s4,s15,s23,s25,s33,s35,s42,s51,s56,s58,s84,s91,s1124,s1606,s2749,s3155,s3993]
                     ·rcases s142 with s142 | s142
                      ·rcases s164 with s164 | s164
                       ·linarith only [s4,s5,s21,s23,s34,s51,s71,s139,s142,s164,s1606,s3155]
                       ·rcases s1442 with s1442 | s1442
                        ·rcases s61 with s61 | s61 | s61
                         ·linarith only [hc,s0,s15,s18,s20,s21,s24,s32,s35,s58,s61,s84,s91,s144,s164,s530,s1124,s1165,s2285]
                         ·linarith only [hc,s5,s14,s18,s20,s21,s24,s32,s34,s58,s61,s84,s91,s139,s142,s144,s530,s2285,s3993]
                         ·linarith only [hc,s0,s9,s15,s18,s20,s24,s35,s44,s56,s58,s61,s144,s164,s530,s1124,s1442,s2285,s2749]
                        ·linarith only [hc,s4,s9,s14,s15,s20,s21,s23,s24,s32,s34,s40,s51,s58,s142,s530,s1124,s1442,s1606,s3155]
                      ·linarith only [hc,s4,s9,s11,s15,s20,s23,s24,s35,s44,s51,s58,s62,s142,s530,s1124,s2749,s2889,s3155]
                 ·linarith only [hc,s4,s14,s20,s23,s24,s30,s32,s35,s43,s51,s58,s71,s84,s91,s139,s1124,s2749,s2889,s3155]
                ·rcases s61 with s61 | s61 | s61
                 ·linarith only [hc,s0,s9,s11,s20,s21,s24,s35,s58,s61,s71,s84,s139,s1124,s2889]
                 ·linarith only [hc,s0,s18,s20,s21,s24,s25,s32,s35,s58,s61,s71,s84,s91,s139,s530,s1124,s2889]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s0,s4,s13,s17,s20,s23,s24,s25,s35,s44,s51,s58,s61,s63,s91,s139,s1124,s2889,s3155]
                  ·linarith only [hc,s0,s4,s9,s13,s20,s23,s24,s25,s35,s44,s51,s58,s61,s63,s139,s1124,s2889,s3155]
             ·linarith only [hc,s11,s12,s18,s20,s23,s24,s27,s30,s35,s51,s58,s62,s71,s84,s1124,s1165,s2889]
            ·rcases s1503 with s1503 | s1503
             ·rcases s2136 with s2136 | s2136
              ·rcases s3092 with s3092 | s3092
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s9,s11,s15,s20,s23,s24,s35,s51,s58,s62,s71,s84,s85,s1124,s1165]
                ·linarith only [hc,s4,s9,s14,s15,s20,s21,s23,s24,s32,s41,s42,s51,s58,s530,s1124,s1503,s2272,s3092]
                ·linarith only [hc,s3,s11,s12,s18,s20,s23,s24,s25,s27,s30,s35,s41,s51,s58,s1124,s1503,s2889,s3155]
               ·rcases s142 with s142 | s142
                ·rcases s55 with s55 | s55
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s3,s5,s9,s15,s18,s20,s21,s32,s34,s42,s44,s53,s58,s142,s530,s1503,s2136,s3092]
                  ·linarith only [hc,s3,s5,s9,s15,s18,s20,s21,s32,s34,s41,s44,s53,s55,s58,s142,s530,s1503,s2136,s3092]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s15,s18,s20,s21,s27,s30,s42,s43,s44,s55,s58,s63,s142,s1124,s1503]
                  ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s42,s43,s44,s55,s58,s63,s1124,s1503]
                ·rcases s82 with s82 | s82
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s3,s4,s9,s11,s15,s17,s18,s21,s24,s25,s41,s44,s58,s63,s82,s1124,s1503]
                  ·linarith only [hc,s3,s11,s15,s21,s24,s32,s34,s42,s44,s58,s63,s82,s142,s530,s1124,s1503,s2136,s3092]
                 ·rcases s54 with s54 | s54
                  ·linarith only [hc,s3,s4,s9,s14,s20,s21,s24,s32,s35,s40,s44,s54,s58,s1124,s1165,s2136,s2272,s3092]
                  ·linarith only [hc,s3,s4,s9,s11,s15,s17,s18,s20,s21,s24,s41,s43,s44,s54,s58,s82,s1124]
              ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s32,s35,s41,s44,s58,s530,s1124,s2136,s2272]
             ·rcases s2740 with s2740 | s2740
              ·linarith only [s0,s27,s2740]
              ·rcases s1820 with s1820 | s1820
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s0,s3,s8,s17,s20,s24,s30,s35,s40,s44,s58,s63,s1124,s1165,s1503,s1820,s2889,s3155]
                ·linarith only [hc,s0,s3,s8,s15,s20,s24,s32,s35,s40,s44,s58,s63,s530,s1124,s1165,s1503,s1820,s2272,s3155]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s3,s11,s15,s18,s20,s21,s24,s27,s32,s35,s58,s61,s84,s530,s1124,s1165,s3155]
                ·linarith only [hc,s3,s12,s15,s18,s20,s21,s24,s27,s32,s58,s61,s84,s530,s3155]
                ·linarith only [hc,s0,s3,s11,s15,s17,s18,s24,s25,s32,s44,s58,s61,s530,s1503,s1820,s2740,s3155]
           ·rcases s4333 with s4333 | s4333 | s4333
            ·linarith only [hc,s0,s9,s11,s15,s20,s24,s32,s35,s40,s58,s84,s530,s1124,s1165,s2272,s4333]
            ·rcases s2599 with s2599 | s2599
             ·rcases s2532 with s2532 | s2532
              ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s32,s35,s43,s58,s530,s1124,s2532,s2599,s4333]
              ·rcases s164 with s164 | s164
               ·linarith only [hc,s3,s4,s5,s9,s20,s21,s24,s32,s34,s42,s44,s58,s164,s530,s2272,s2532,s4333]
               ·linarith only [hc,s9,s15,s20,s21,s24,s32,s35,s40,s44,s58,s164,s530,s1124,s1165,s2272,s4333]
             ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s32,s35,s41,s44,s58,s530,s1124,s1165,s2599]
            ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s32,s35,s43,s58,s530,s1124,s1165,s2272,s4333]
         ·rcases s55 with s55 | s55
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s58,s60,s61,s71,s84]
           ·linarith only [hc,s9,s15,s18,s20,s21,s24,s25,s30,s32,s58,s61,s71,s84,s530]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s3,s6,s9,s11,s15,s18,s20,s21,s24,s44,s51,s58,s60,s62,s71,s1124]
            ·rcases s82 with s82 | s82
             ·rcases s2950 with s2950 | s2950
              ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s24,s35,s58,s60,s71,s84,s2950]
              ·rcases s4333 with s4333 | s4333 | s4333
               ·rcases s1503 with s1503 | s1503
                ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s23,s24,s32,s43,s51,s55,s58,s82,s530,s1503,s4333]
                ·rcases s1331 with s1331 | s1331
                 ·rcases s3116 with s3116 | s3116
                  ·rcases s1288 with s1288 | s1288
                   ·linarith only [s3,s18,s20,s24,s32,s34,s51,s55,s60,s61,s62,s82,s1124,s1288,s1331,s3116,s4333]
                   ·linarith only [hc,s0,s3,s6,s9,s14,s20,s23,s24,s32,s35,s51,s55,s58,s62,s82,s84,s530,s1288,s1331]
                  ·linarith only [hc,s6,s9,s14,s21,s24,s32,s44,s51,s55,s58,s60,s61,s62,s82,s530,s1124,s1331,s1503,s3116]
                 ·rcases s386 with s386 | s386
                  ·rcases s2285 with s2285 | s2285
                   ·rcases s1789 with s1789 | s1789
                    ·rcases s139 with s139 | s139
                     ·rcases s68 with s68 | s68
                      ·linarith only [s60,s68]
                      ·rcases s56 with s56 | s56 | s56
                       ·linarith only [hc,s0,s9,s20,s23,s24,s34,s51,s56,s58,s62,s68,s71,s84,s139,s1124,s2285,s2950]
                       ·rcases s1288 with s1288 | s1288
                        ·linarith only [hc,s6,s18,s20,s24,s34,s51,s56,s58,s60,s62,s68,s84,s139,s1124,s1288,s2950,s4333]
                        ·linarith only [hc,s0,s4,s6,s15,s20,s23,s24,s35,s51,s56,s58,s62,s84,s386,s530,s1288,s2285,s2950]
                       ·linarith only [s56,s82,s1789]
                     ·linarith only [hc,s0,s3,s9,s10,s13,s18,s20,s24,s44,s58,s60,s61,s139,s530,s1331,s1503]
                    ·linarith only [hc,s0,s9,s14,s15,s18,s21,s24,s34,s44,s51,s58,s62,s84,s386,s530,s1124,s1789,s2285]
                   ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s32,s44,s55,s58,s61,s82,s530,s1503,s2285]
                  ·linarith only [hc,s0,s3,s6,s9,s15,s20,s23,s24,s32,s35,s44,s51,s55,s58,s62,s82,s84,s386,s530,s1331]
               ·linarith only [hc,s0,s3,s6,s9,s11,s15,s20,s21,s24,s32,s42,s44,s51,s55,s58,s62,s82,s530,s4333]
               ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s23,s24,s32,s42,s51,s55,s58,s71,s82,s530,s4333]
             ·linarith only [hc,s0,s3,s9,s11,s15,s20,s21,s23,s24,s32,s44,s51,s55,s58,s61,s82,s84,s530]
            ·linarith only [hc,s3,s6,s9,s15,s18,s20,s21,s23,s24,s31,s51,s55,s58,s60,s61,s71,s84,s1124]
          ·rcases s1819 with s1819 | s1819
           ·rcases s4333 with s4333 | s4333 | s4333
            ·linarith only [hc,s6,s9,s15,s18,s20,s21,s24,s27,s30,s31,s44,s55,s58,s1124,s1819,s4333]
            ·rcases s91 with s91 | s91
             ·linarith only [s6,s27,s91,s1124]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s26,s58,s61,s84,s4333]
              ·linarith only [hc,s0,s14,s15,s17,s18,s20,s21,s24,s32,s55,s58,s61,s84,s91,s530,s4333]
              ·rcases s65 with s65 | s65
               ·linarith only [s20,s65,s1819]
               ·rcases s164 with s164 | s164
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s11,s18,s20,s21,s24,s31,s44,s55,s58,s61,s63,s91,s164,s4333]
                 ·linarith only [hc,s0,s11,s20,s21,s24,s44,s55,s58,s61,s63,s65,s91,s164,s1819]
                ·rcases s4002 with s4002 | s4002
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s14,s20,s21,s24,s30,s31,s44,s58,s61,s63,s91,s4002,s4333]
                  ·linarith only [hc,s3,s6,s20,s21,s24,s30,s44,s55,s58,s61,s63,s91,s1124,s1819,s4002]
                 ·linarith only [hc,s0,s9,s15,s20,s21,s24,s44,s58,s61,s164,s1819,s4002]
            ·linarith only [hc,s0,s6,s9,s11,s15,s17,s18,s20,s21,s24,s40,s55,s58,s1819,s4333]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s58,s60,s61,s71,s84]
            ·linarith only [hc,s6,s20,s21,s24,s27,s30,s32,s44,s58,s61,s71,s530,s1124]
            ·rcases s82 with s82 | s82
             ·rcases s1093 with s1093 | s1093
              ·linarith only [hc,s0,s3,s9,s10,s11,s15,s18,s20,s21,s32,s44,s58,s60,s61,s530,s1093]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [s3,s6,s11,s20,s23,s24,s51,s55,s60,s61,s62,s71,s1093,s1124]
               ·rcases s161 with s161 | s161
                ·linarith only [s3,s6,s11,s13,s18,s60,s161,s1124]
                ·rcases s68 with s68 | s68
                 ·linarith only [s60,s68]
                 ·rcases s2285 with s2285 | s2285
                  ·rcases s1165 with s1165 | s1165
                   ·linarith only [hc,s0,s9,s15,s20,s23,s24,s32,s34,s44,s51,s55,s58,s62,s68,s82,s161,s530,s1124,s1165,s2285]
                   ·linarith only [hc,s0,s6,s9,s23,s24,s32,s35,s51,s55,s58,s62,s68,s71,s82,s84,s530,s1165,s1819,s2285,s2889]
                  ·rcases s3074 with s3074 | s3074
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s15,s18,s21,s24,s25,s27,s31,s44,s51,s55,s58,s62,s63,s68,s82,s1124,s3074]
                    ·linarith only [hc,s0,s9,s15,s21,s24,s27,s31,s32,s44,s51,s55,s58,s62,s63,s68,s82,s530,s1124,s3074]
                   ·rcases s4333 with s4333 | s4333 | s4333
                    ·rcases s285 with s285 | s285
                     ·rcases s2272 with s2272 | s2272
                      ·rcases s3155 with s3155 | s3155
                       ·rcases s2540 with s2540 | s2540
                        ·linarith only [s23,s24,s32,s51,s55,s62,s71,s82,s530,s2272,s2540,s3155]
                        ·rcases s1606 with s1606 | s1606
                         ·linarith only [hc,s0,s6,s9,s15,s20,s24,s32,s35,s44,s51,s55,s58,s61,s62,s530,s1606,s2272,s2540,s3155,s4333]
                         ·rcases s63 with s63 | s63
                          ·linarith only [hc,s0,s6,s8,s21,s24,s51,s55,s58,s62,s63,s68,s71,s82,s84,s2285,s3074]
                          ·rcases s262 with s262 | s262
                           ·linarith only [s0,s3,s6,s21,s23,s34,s51,s55,s63,s71,s262,s1606,s2285,s3074]
                           ·rcases s4748 with s4748 | s4748
                            ·linarith only [hc,s0,s8,s18,s24,s32,s51,s55,s58,s62,s68,s82,s84,s262,s530,s3155,s4333,s4748]
                            ·linarith only [s0,s3,s8,s18,s24,s32,s34,s55,s61,s63,s82,s530,s1124,s1606,s2285,s4333,s4748]
                       ·linarith only [s0,s3,s11,s17,s24,s32,s55,s61,s82,s530,s3155,s4333]
                      ·rcases s88 with s88 | s88
                       ·rcases s63 with s63 | s63
                        ·linarith only [s0,s3,s8,s55,s63,s88,s2285]
                        ·linarith only [s0,s3,s8,s11,s20,s24,s32,s55,s61,s63,s88,s530,s2285,s4333]
                       ·linarith only [hc,s0,s3,s15,s21,s24,s32,s44,s51,s55,s58,s61,s62,s82,s88,s285,s2272,s4333]
                     ·linarith only [s0,s3,s6,s9,s11,s24,s32,s55,s61,s82,s285,s530,s2285,s3074,s4333]
                    ·linarith only [hc,s0,s3,s6,s9,s10,s11,s15,s21,s23,s24,s32,s42,s44,s51,s55,s58,s82,s530,s4333]
                    ·linarith only [hc,s0,s3,s6,s9,s11,s15,s20,s21,s23,s24,s32,s42,s51,s55,s58,s71,s82,s530,s4333]
               ·linarith only [hc,s3,s6,s11,s12,s18,s23,s24,s27,s30,s51,s55,s58,s60,s62,s71,s82,s84,s1124]
             ·linarith only [hc,s0,s6,s9,s15,s18,s21,s24,s25,s42,s44,s55,s58,s82,s1819]
        ·linarith only [s3,s11,s58,s60]
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s44,s51,s58,s60,s62,s71,s2889]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s44,s51,s58,s60,s61,s71,s2889]
          ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s25,s35,s51,s58,s61,s71,s84,s2889]
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s44,s50,s51,s58,s60,s71,s2889]
           ·rcases s67 with s67 | s67 | s67
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s0,s3,s9,s11,s15,s20,s23,s24,s32,s44,s51,s55,s58,s61,s62,s67,s84,s530]
             ·rcases s2285 with s2285 | s2285
              ·linarith only [hc,s0,s4,s9,s14,s20,s23,s24,s51,s58,s62,s67,s71,s84,s2285]
              ·rcases s1819 with s1819 | s1819
               ·linarith only [hc,s0,s3,s6,s9,s15,s20,s23,s24,s25,s42,s44,s51,s55,s58,s67,s1819]
               ·rcases s53 with s53 | s53
                ·linarith only [hc,s0,s3,s9,s11,s15,s20,s23,s32,s44,s51,s53,s58,s62,s67,s530,s2285]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s3,s23,s27,s30,s44,s50,s51,s53,s55,s58,s63,s67,s84,s1819]
                 ·linarith only [hc,s0,s3,s9,s11,s15,s23,s44,s50,s51,s53,s58,s63,s67,s84,s1819]
            ·linarith only [s3,s60,s67]
            ·rcases s53 with s53 | s53
             ·rcases s56 with s56 | s56 | s56
              ·linarith only [hc,s2,s3,s9,s11,s15,s20,s23,s24,s32,s44,s51,s53,s56,s58,s62,s84,s530]
              ·linarith only [hc,s2,s3,s6,s11,s15,s20,s23,s24,s32,s35,s44,s51,s53,s56,s58,s62,s84,s530,s2889]
              ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s32,s35,s44,s51,s53,s56,s58,s61,s84,s530,s2889]
             ·rcases s2285 with s2285 | s2285
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s2,s3,s9,s10,s14,s20,s23,s50,s51,s53,s56,s58,s71,s84,s2285]
               ·linarith only [hc,s2,s4,s6,s14,s15,s20,s23,s24,s35,s51,s56,s58,s62,s71,s84,s2285,s2889]
               ·linarith only [hc,s2,s4,s6,s9,s14,s15,s20,s23,s35,s50,s51,s53,s56,s58,s71,s84,s2285,s2889]
              ·rcases s2603 with s2603 | s2603
               ·linarith only [hc,s2,s3,s9,s12,s15,s17,s20,s23,s25,s27,s44,s50,s51,s53,s67,s84,s2603]
               ·rcases s55 with s55 | s55
                ·rcases s56 with s56 | s56 | s56
                 ·linarith only [hc,s2,s3,s9,s10,s11,s15,s20,s23,s32,s44,s50,s51,s53,s55,s56,s58,s530,s2285]
                 ·linarith only [hc,s2,s3,s6,s15,s20,s23,s24,s32,s35,s44,s51,s55,s56,s58,s62,s67,s530,s2285,s2889]
                 ·linarith only [hc,s2,s3,s6,s9,s15,s20,s23,s32,s35,s44,s50,s51,s53,s55,s56,s58,s67,s530,s2285,s2889]
                ·rcases s3155 with s3155 | s3155
                 ·rcases s82 with s82 | s82
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s2,s3,s6,s14,s15,s23,s24,s35,s51,s55,s58,s62,s63,s71,s82,s84,s2889,s3155]
                   ·linarith only [hc,s2,s3,s15,s23,s24,s32,s44,s51,s55,s58,s62,s63,s67,s82,s530,s2285]
                  ·linarith only [hc,s2,s4,s6,s9,s14,s15,s20,s23,s24,s35,s44,s51,s55,s58,s61,s82,s2603,s2889,s3155]
                 ·rcases s65 with s65 | s65
                  ·rcases s63 with s63 | s63
                   ·linarith only [s1,s2,s3,s8,s55,s63,s65,s3155]
                   ·linarith only [hc,s2,s3,s15,s20,s23,s24,s32,s44,s51,s55,s58,s62,s63,s65,s67,s530,s3155]
                  ·rcases s4333 with s4333 | s4333 | s4333
                   ·linarith only [hc,s2,s3,s5,s6,s8,s14,s15,s20,s24,s25,s44,s55,s58,s61,s65,s3155,s4333]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s2,s3,s8,s14,s20,s23,s24,s44,s51,s55,s58,s61,s63,s67,s2603,s4333]
                    ·linarith only [hc,s2,s3,s5,s6,s9,s15,s20,s23,s44,s50,s51,s53,s55,s58,s63,s67,s2603,s4333]
                   ·linarith only [hc,s2,s4,s6,s9,s14,s15,s20,s23,s24,s35,s41,s51,s53,s55,s58,s65,s67,s2889,s4333]
         ·linarith only [hc,s2,s3,s6,s11,s12,s15,s20,s23,s24,s27,s35,s44,s51,s58,s60,s62,s71,s2889]
       ·rcases s984 with s984 | s984
        ·linarith only [hc,s2,s3,s6,s11,s12,s15,s18,s20,s21,s24,s27,s35,s60,s71,s84,s85,s984]
        ·rcases s58 with s58 | s58 | s58
         ·rcases s55 with s55 | s55
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s58,s60,s61,s71,s84]
           ·linarith only [hc,s5,s9,s14,s15,s18,s20,s21,s24,s25,s34,s58,s61,s71,s84,s2889]
           ·rcases s51 with s51 | s51 | s51
            ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s23,s24,s51,s58,s60,s62,s71,s84]
            ·rcases s262 with s262 | s262
             ·linarith only [hc,s3,s5,s9,s11,s15,s18,s20,s23,s24,s34,s44,s51,s55,s58,s60,s61,s71,s262,s2889]
             ·rcases s82 with s82 | s82
              ·rcases s1844 with s1844 | s1844
               ·linarith only [hc,s3,s5,s9,s15,s18,s20,s23,s24,s34,s44,s51,s58,s60,s62,s530,s1844,s2889]
               ·rcases s1248 with s1248 | s1248
                ·linarith only [s3,s6,s18,s24,s32,s35,s51,s55,s60,s62,s82,s1248,s1844,s2889]
                ·rcases s142 with s142 | s142
                 ·rcases s68 with s68 | s68
                  ·linarith only [s60,s68]
                  ·rcases s192 with s192 | s192
                   ·linarith only [hc,s0,s3,s5,s9,s21,s24,s32,s34,s51,s55,s58,s60,s62,s68,s71,s82,s84,s192,s530,s2889]
                   ·linarith only [hc,s5,s10,s20,s21,s24,s32,s34,s44,s58,s60,s61,s68,s142,s192,s530,s2889]
                 ·linarith only [hc,s3,s6,s9,s15,s20,s23,s24,s32,s35,s44,s51,s55,s58,s62,s82,s142,s530,s1248,s1844]
              ·linarith only [hc,s3,s5,s9,s14,s15,s20,s21,s23,s24,s32,s34,s44,s51,s55,s58,s61,s82,s262,s530,s2889]
            ·linarith only [hc,s3,s11,s12,s15,s18,s20,s23,s24,s34,s40,s51,s55,s58,s60,s61,s71,s84,s984,s2889]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s0,s9,s11,s15,s20,s21,s24,s26,s58,s61,s71,s84]
           ·linarith only [hc,s9,s15,s17,s18,s20,s21,s24,s30,s32,s55,s58,s61,s71,s84,s530]
           ·rcases s82 with s82 | s82
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s23,s24,s51,s58,s60,s62,s71,s84]
             ·rcases s1503 with s1503 | s1503
              ·linarith only [hc,s3,s4,s5,s9,s14,s18,s20,s23,s24,s32,s34,s40,s43,s44,s51,s58,s530,s1503,s2889]
              ·rcases s1260 with s1260 | s1260
               ·linarith only [s3,s5,s9,s18,s24,s32,s34,s44,s51,s55,s60,s61,s62,s82,s530,s1260,s1503,s2889]
               ·rcases s68 with s68 | s68
                ·linarith only [s60,s68]
                ·rcases s94 with s94 | s94
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s5,s17,s18,s21,s24,s32,s34,s40,s51,s55,s58,s62,s63,s68,s82,s84,s530,s2889]
                  ·linarith only [hc,s3,s5,s6,s18,s21,s24,s34,s51,s58,s62,s63,s68,s82,s84,s94,s2889]
                 ·linarith only [hc,s3,s5,s18,s20,s21,s24,s32,s34,s44,s51,s55,s58,s62,s68,s82,s84,s94,s530,s1260,s2889]
             ·linarith only [hc,s12,s15,s18,s21,s23,s24,s51,s55,s58,s61,s71,s82,s84]
            ·linarith only [hc,s3,s4,s5,s9,s12,s14,s18,s20,s21,s24,s34,s43,s44,s55,s58,s61,s82,s2889]
         ·linarith only [s3,s11,s58,s60]
         ·rcases s51 with s51 | s51 | s51
          ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s51,s58,s60,s62,s71,s84,s85]
          ·rcases s61 with s61 | s61 | s61
           ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s32,s35,s51,s58,s60,s61,s84,s85,s530,s984]
           ·linarith only [hc,s2,s3,s4,s9,s12,s15,s20,s23,s24,s32,s51,s58,s61,s71,s84,s530]
           ·rcases s82 with s82 | s82
            ·rcases s67 with s67 | s67 | s67
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s3,s5,s14,s15,s17,s23,s24,s34,s43,s44,s51,s58,s62,s63,s67,s82,s84,s2889]
              ·linarith only [hc,s3,s5,s9,s14,s15,s20,s23,s24,s34,s44,s51,s58,s62,s63,s67,s82,s84,s2889]
             ·linarith only [s3,s60,s67]
             ·rcases s55 with s55 | s55
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s2,s3,s5,s9,s14,s20,s23,s24,s32,s34,s51,s55,s56,s58,s61,s62,s84,s530,s2889]
               ·rcases s216 with s216 | s216
                ·linarith only [hc,s2,s3,s14,s15,s20,s23,s24,s32,s44,s51,s58,s62,s67,s216,s530]
                ·linarith only [hc,s2,s3,s5,s14,s20,s23,s24,s32,s34,s51,s55,s56,s58,s60,s62,s84,s216,s530,s2889]
               ·linarith only [hc,s2,s3,s9,s14,s15,s23,s24,s32,s44,s51,s55,s56,s58,s62,s67,s82,s84,s530]
              ·rcases s63 with s63 | s63
               ·linarith only [hc,s2,s3,s5,s14,s17,s23,s24,s32,s34,s51,s55,s58,s62,s63,s82,s84,s530,s2889]
               ·linarith only [hc,s2,s3,s5,s14,s23,s24,s32,s34,s44,s51,s55,s58,s60,s62,s63,s82,s530,s2889]
            ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s23,s24,s25,s34,s44,s51,s58,s61,s82,s2889]
          ·linarith only [hc,s2,s3,s4,s9,s12,s15,s20,s23,s24,s51,s58,s60,s62,s71,s84,s984]
      ·rcases s58 with s58 | s58 | s58
       ·rcases s2285 with s2285 | s2285
        ·rcases s51 with s51 | s51 | s51
         ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s23,s24,s51,s58,s60,s62,s71,s84]
         ·rcases s68 with s68 | s68
          ·linarith only [s60,s68]
          ·rcases s2889 with s2889 | s2889
           ·rcases s1124 with s1124 | s1124
            ·linarith only [hc,s0,s4,s9,s11,s15,s20,s23,s24,s35,s44,s51,s58,s62,s71,s1124,s2285,s2889]
            ·rcases s262 with s262 | s262
             ·rcases s56 with s56 | s56 | s56
              ·linarith only [hc,s0,s9,s15,s20,s21,s23,s24,s31,s51,s56,s58,s68,s71,s84,s262,s2285]
              ·linarith only [s3,s11,s17,s56,s60,s262]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s0,s9,s11,s20,s21,s24,s58,s60,s61,s68,s71,s84]
               ·linarith only [hc,s4,s9,s20,s21,s23,s24,s30,s32,s51,s58,s61,s71,s84,s530,s2285]
               ·rcases s55 with s55 | s55
                ·linarith only [hc,s6,s9,s11,s15,s20,s21,s23,s24,s51,s55,s56,s58,s61,s68,s71,s84,s262,s1124]
                ·linarith only [hc,s0,s4,s9,s20,s21,s23,s24,s51,s55,s58,s61,s68,s71,s84,s262,s2285]
             ·rcases s1291 with s1291 | s1291
              ·linarith only [hc,s6,s9,s11,s20,s21,s24,s58,s60,s62,s68,s71,s84,s1124,s1291]
              ·rcases s2540 with s2540 | s2540
               ·linarith only [hc,s0,s4,s9,s15,s20,s23,s24,s51,s58,s62,s71,s84,s1291,s2285,s2540]
               ·rcases s2925 with s2925 | s2925
                ·linarith only [s0,s6,s35,s1291,s2540,s2925]
                ·rcases s164 with s164 | s164
                 ·rcases s4324 with s4324 | s4324
                  ·rcases s2749 with s2749 | s2749
                   ·rcases s2272 with s2272 | s2272
                    ·rcases s1606 with s1606 | s1606
                     ·linarith only [hc,s0,s4,s6,s20,s23,s24,s32,s35,s51,s58,s62,s84,s164,s530,s1606,s2272,s2285,s2925,s4324]
                     ·rcases s4025 with s4025 | s4025
                      ·linarith only [hc,s0,s6,s9,s20,s23,s24,s35,s44,s51,s58,s62,s71,s164,s530,s2285,s2749,s2889,s4025]
                      ·linarith only [hc,s4,s6,s9,s18,s20,s21,s24,s34,s44,s58,s60,s62,s164,s1124,s1606,s4025]
                    ·rcases s4333 with s4333 | s4333 | s4333
                     ·linarith only [hc,s0,s9,s20,s21,s24,s34,s58,s62,s84,s164,s1124,s2272,s2925,s4333]
                     ·linarith only [hc,s0,s4,s9,s18,s20,s23,s24,s44,s51,s58,s62,s164,s2285,s4333]
                     ·linarith only [hc,s0,s9,s18,s20,s23,s24,s51,s58,s62,s164,s2272,s2285,s2540,s2889,s2925,s4333]
                   ·rcases s1477 with s1477 | s1477
                    ·linarith only [hc,s0,s4,s6,s20,s21,s23,s24,s32,s35,s43,s51,s58,s71,s84,s164,s1477,s2285,s2889,s4324]
                    ·rcases s56 with s56 | s56 | s56
                     ·linarith only [hc,s0,s6,s9,s20,s23,s24,s32,s35,s43,s51,s56,s58,s71,s84,s164,s1477,s2285,s2749,s2889]
                     ·rcases s55 with s55 | s55
                      ·linarith only [hc,s3,s6,s8,s20,s21,s23,s24,s32,s35,s44,s51,s55,s56,s58,s60,s62,s85,s164,s530,s2749]
                      ·linarith only [hc,s0,s4,s6,s8,s20,s23,s24,s32,s35,s51,s55,s56,s58,s62,s71,s84,s164,s2285,s2749,s2889]
                     ·rcases s53 with s53 | s53
                      ·linarith only [hc,s6,s9,s20,s21,s31,s32,s53,s58,s60,s68,s84,s164,s530,s1124,s1291,s2749,s2889]
                      ·linarith only [hc,s0,s4,s6,s20,s23,s32,s35,s42,s44,s51,s53,s56,s58,s71,s164,s262,s2285,s2749,s2889]
                  ·linarith only [hc,s0,s4,s6,s9,s20,s23,s24,s35,s44,s51,s58,s62,s71,s164,s262,s2285,s2925,s4324]
                 ·rcases s56 with s56 | s56 | s56
                  ·linarith only [hc,s0,s9,s20,s23,s24,s44,s51,s56,s58,s62,s68,s71,s164,s2285]
                  ·rcases s4754 with s4754 | s4754
                   ·linarith only [hc,s0,s14,s17,s20,s23,s24,s34,s40,s51,s56,s58,s60,s68,s71,s84,s1124,s2925,s4754]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s6,s8,s18,s20,s23,s24,s34,s42,s44,s51,s56,s58,s60,s63,s68,s164,s2925,s4754]
                    ·rcases s4333 with s4333 | s4333 | s4333
                     ·linarith only [hc,s0,s8,s20,s23,s24,s34,s51,s56,s58,s60,s62,s63,s68,s84,s164,s1124,s2925,s4333]
                     ·linarith only [hc,s0,s4,s14,s18,s20,s23,s24,s44,s51,s56,s58,s62,s2285,s4333]
                     ·linarith only [hc,s0,s20,s21,s23,s24,s32,s34,s40,s51,s56,s58,s60,s63,s68,s164,s530,s1124,s2925,s4333]
                  ·rcases s61 with s61 | s61 | s61
                   ·linarith only [hc,s0,s11,s20,s21,s24,s32,s44,s58,s60,s61,s68,s164,s262,s530]
                   ·linarith only [hc,s0,s18,s20,s23,s24,s32,s51,s56,s58,s60,s61,s68,s84,s164,s262,s530]
                   ·rcases s2272 with s2272 | s2272
                    ·rcases s3990 with s3990 | s3990
                     ·linarith only [hc,s0,s4,s6,s9,s14,s20,s23,s24,s35,s51,s56,s58,s61,s71,s84,s2272,s2285,s3990]
                     ·rcases s94 with s94 | s94
                      ·linarith only [hc,s0,s4,s6,s9,s14,s20,s23,s24,s35,s44,s51,s56,s58,s61,s71,s94,s2285,s2889]
                      ·linarith only [hc,s4,s9,s14,s18,s20,s23,s24,s34,s44,s51,s58,s61,s68,s71,s94,s1124,s2285,s3990]
                    ·linarith only [hc,s0,s9,s14,s18,s20,s23,s24,s34,s44,s51,s56,s58,s61,s68,s1124,s2272,s2285,s2925]
           ·rcases s262 with s262 | s262
            ·linarith only [hc,s4,s5,s9,s11,s20,s21,s23,s34,s42,s43,s44,s51,s58,s68,s71,s262,s2285,s2889]
            ·rcases s1844 with s1844 | s1844
             ·linarith only [hc,s3,s5,s9,s11,s18,s20,s23,s24,s34,s44,s51,s58,s60,s62,s68,s530,s1844,s2889]
             ·rcases s83 with s83 | s83
              ·linarith only [hc,s6,s11,s15,s18,s20,s23,s24,s32,s34,s43,s44,s51,s58,s60,s68,s83,s262,s1844,s2889]
              ·rcases s3269 with s3269 | s3269
               ·linarith only [hc,s4,s6,s9,s13,s20,s23,s24,s35,s51,s58,s62,s71,s83,s84,s85,s2285,s3269]
               ·rcases s142 with s142 | s142
                ·rcases s2272 with s2272 | s2272
                 ·rcases s144 with s144 | s144
                  ·rcases s1124 with s1124 | s1124
                   ·linarith only [hc,s0,s9,s20,s23,s24,s35,s51,s58,s62,s68,s71,s84,s85,s144,s1124,s2272,s2285]
                   ·rcases s164 with s164 | s164
                    ·rcases s2378 with s2378 | s2378
                     ·linarith only [hc,s9,s20,s21,s23,s32,s34,s43,s51,s58,s71,s84,s142,s144,s164,s530,s1124,s2285,s2378,s2889]
                     ·linarith only [hc,s20,s21,s24,s32,s34,s43,s44,s58,s62,s84,s142,s164,s530,s1124,s2378,s2889]
                    ·linarith only [hc,s0,s9,s20,s23,s24,s44,s51,s58,s62,s68,s71,s144,s164,s2285]
                  ·rcases s56 with s56 | s56 | s56
                   ·linarith only [s56,s144]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s5,s8,s17,s18,s20,s21,s34,s40,s43,s44,s56,s58,s60,s63,s68,s142,s144,s2889]
                    ·linarith only [hc,s8,s20,s21,s24,s32,s34,s40,s44,s56,s58,s60,s62,s63,s68,s142,s144,s530,s2272,s2889]
                   ·rcases s61 with s61 | s61 | s61
                    ·linarith only [hc,s5,s9,s12,s18,s20,s21,s24,s32,s34,s58,s60,s61,s68,s84,s142,s144,s530,s2889]
                    ·linarith only [hc,s5,s9,s12,s18,s20,s21,s24,s32,s34,s58,s60,s61,s68,s84,s142,s144,s530,s2889]
                    ·rcases s82 with s82 | s82
                     ·linarith only [hc,s4,s5,s9,s21,s23,s24,s32,s34,s40,s51,s56,s58,s61,s68,s82,s84,s142,s530,s2285,s2889]
                     ·linarith only [hc,s0,s4,s9,s20,s21,s23,s24,s32,s51,s58,s61,s68,s82,s84,s262,s530,s2285]
                 ·linarith only [hc,s5,s9,s20,s21,s24,s34,s44,s58,s60,s62,s68,s84,s142,s2272,s2889]
                ·linarith only [hc,s4,s9,s20,s23,s24,s51,s58,s62,s68,s71,s84,s142,s2285,s3269]
         ·linarith only [hc,s3,s6,s12,s15,s18,s20,s23,s24,s27,s30,s31,s43,s44,s51,s58,s60,s71]
        ·rcases s91 with s91 | s91
         ·rcases s2889 with s2889 | s2889
          ·rcases s94 with s94 | s94
           ·linarith only [s5,s6,s9,s12,s18,s25,s34,s91,s94]
           ·linarith only [hc,s6,s9,s11,s15,s20,s21,s27,s31,s35,s43,s44,s58,s91,s94,s2889]
          ·linarith only [s3,s4,s5,s9,s12,s18,s34,s91,s2285,s2889]
         ·rcases s2676 with s2676 | s2676
          ·rcases s50 with s50 | s50
           ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s25,s50,s58,s84,s2285]
           ·rcases s4333 with s4333 | s4333 | s4333
            ·rcases s1124 with s1124 | s1124
             ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s35,s58,s62,s84,s530,s1124,s2285,s2676,s4333]
             ·rcases s277 with s277 | s277
              ·rcases s1085 with s1085 | s1085
               ·linarith only [hc,s0,s3,s6,s10,s15,s18,s21,s24,s31,s32,s40,s44,s58,s277,s530,s1085,s2285,s4333]
               ·rcases s61 with s61 | s61 | s61
                ·linarith only [hc,s0,s3,s11,s15,s18,s20,s21,s24,s32,s44,s58,s61,s277,s530,s2285]
                ·linarith only [hc,s0,s6,s11,s15,s20,s21,s24,s32,s35,s58,s61,s71,s84,s277,s530,s2676]
                ·rcases s1442 with s1442 | s1442
                 ·rcases s2611 with s2611 | s2611
                  ·rcases s2231 with s2231 | s2231
                   ·rcases s54 with s54 | s54
                    ·linarith only [hc,s3,s6,s9,s14,s18,s20,s24,s35,s44,s54,s58,s62,s530,s1442,s2231,s2285,s2676]
                    ·rcases s55 with s55 | s55
                     ·linarith only [hc,s0,s3,s6,s9,s14,s20,s24,s32,s35,s44,s54,s55,s58,s61,s530,s1442,s2231,s2285,s2676]
                     ·rcases s3263 with s3263 | s3263
                      ·linarith only [hc,s0,s3,s9,s13,s18,s33,s34,s44,s54,s58,s61,s1124,s1442,s2231,s2285,s2611,s2676,s3263]
                      ·rcases s2925 with s2925 | s2925
                       ·linarith only [hc,s0,s3,s6,s8,s11,s15,s20,s24,s32,s35,s43,s55,s530,s2231,s2285,s2925,s3263]
                       ·linarith only [hc,s0,s9,s14,s20,s24,s34,s44,s58,s62,s530,s1124,s1442,s2676,s2925]
                   ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s24,s44,s58,s62,s1442,s2231,s2285]
                  ·linarith only [hc,s0,s6,s11,s15,s21,s33,s35,s50,s58,s61,s84,s277,s530,s1085,s2611,s2676,s4333]
                 ·linarith only [hc,s0,s6,s9,s11,s14,s20,s21,s24,s32,s35,s40,s58,s530,s1442,s2676,s4333]
              ·linarith only [hc,s0,s6,s9,s11,s15,s21,s31,s33,s35,s58,s84,s277,s530,s2676,s4333]
            ·rcases s4228 with s4228 | s4228
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s0,s3,s9,s15,s18,s20,s23,s24,s26,s51,s58,s62,s84,s2285,s4333]
              ·rcases s3092 with s3092 | s3092
               ·rcases s1124 with s1124 | s1124
                ·linarith only [hc,s4,s9,s15,s20,s21,s23,s24,s32,s40,s42,s44,s51,s58,s530,s1124,s3092,s4333]
                ·rcases s68 with s68 | s68
                 ·linarith only [s68,s2285]
                 ·rcases s4281 with s4281 | s4281
                  ·rcases s1789 with s1789 | s1789
                   ·rcases s4080 with s4080 | s4080
                    ·linarith only [hc,s0,s9,s14,s20,s23,s24,s44,s51,s58,s62,s68,s3092,s4080,s4333]
                    ·rcases s164 with s164 | s164
                     ·rcases s139 with s139 | s139
                      ·rcases s102 with s102 | s102
                       ·linarith only [hc,s0,s9,s11,s20,s21,s24,s34,s44,s58,s62,s102,s164,s530,s1124,s4333]
                       ·rcases s238 with s238 | s238
                        ·linarith only [s0,s4,s6,s11,s21,s23,s35,s51,s238,s3092,s4333]
                        ·linarith only [hc,s0,s9,s20,s21,s24,s32,s34,s42,s44,s58,s102,s139,s164,s238,s530,s1124]
                      ·linarith only [hc,s0,s4,s6,s9,s20,s21,s23,s24,s32,s42,s44,s51,s58,s139,s164,s530,s3092,s4333]
                     ·rcases s56 with s56 | s56 | s56
                      ·linarith only [s56,s164,s4080]
                      ·linarith only [hc,s0,s4,s6,s15,s20,s21,s23,s24,s32,s41,s44,s51,s56,s58,s164,s530,s3092,s4333]
                      ·rcases s54 with s54 | s54
                       ·linarith only [hc,s6,s9,s15,s18,s20,s23,s24,s44,s51,s54,s58,s62,s164,s1124,s4080,s4333]
                       ·linarith only [hc,s0,s4,s9,s14,s18,s23,s33,s44,s50,s51,s54,s56,s58,s1789,s3092,s4281,s4333]
                   ·linarith only [hc,s0,s4,s6,s9,s15,s18,s23,s24,s32,s40,s42,s44,s51,s58,s530,s1789,s3092,s4333]
                  ·linarith only [hc,s0,s6,s9,s11,s15,s18,s20,s23,s24,s32,s41,s44,s51,s58,s68,s3092,s4281,s4333]
               ·rcases s2272 with s2272 | s2272
                ·rcases s55 with s55 | s55
                 ·rcases s53 with s53 | s53
                  ·linarith only [hc,s3,s5,s6,s9,s11,s15,s18,s20,s23,s32,s44,s50,s51,s53,s58,s530,s2272,s3092]
                  ·linarith only [hc,s3,s5,s6,s9,s11,s14,s18,s20,s23,s32,s44,s50,s51,s53,s55,s58,s530,s2272,s3092]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s0,s3,s6,s11,s15,s18,s23,s33,s35,s40,s44,s50,s51,s55,s58,s63,s2272,s2676,s3092]
                  ·linarith only [hc,s0,s6,s11,s15,s18,s21,s33,s35,s42,s44,s55,s58,s63,s2272,s2676,s4228,s4333]
                ·rcases s5208 with s5208 | s5208
                 ·rcases s89 with s89 | s89
                  ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s24,s32,s42,s44,s58,s89,s3092,s5208]
                  ·rcases s2532 with s2532 | s2532
                   ·rcases s4281 with s4281 | s4281
                    ·rcases s1124 with s1124 | s1124
                     ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s23,s24,s32,s35,s40,s44,s51,s58,s530,s1124,s2532,s3092]
                     ·rcases s1789 with s1789 | s1789
                      ·rcases s3255 with s3255 | s3255
                       ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s24,s44,s58,s2272,s3092,s3255]
                       ·rcases s2599 with s2599 | s2599
                        ·rcases s238 with s238 | s238
                         ·rcases s2733 with s2733 | s2733
                          ·linarith only [s1,s3,s6,s8,s13,s18,s20,s24,s32,s35,s41,s238,s530,s1124,s2599,s2733,s3092]
                          ·linarith only [hc,s0,s6,s11,s13,s20,s24,s32,s35,s42,s58,s238,s530,s2272,s2733,s3255,s4333]
                         ·linarith only [hc,s0,s4,s9,s15,s20,s23,s24,s32,s34,s40,s44,s51,s58,s238,s530,s1124,s2532,s2599,s4228]
                        ·rcases s192 with s192 | s192
                         ·linarith only [hc,s0,s9,s11,s15,s21,s33,s44,s50,s58,s192,s1789,s2599,s4281]
                         ·linarith only [hc,s3,s6,s11,s15,s18,s20,s21,s24,s32,s42,s44,s58,s192,s530,s3092]
                      ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s21,s24,s32,s35,s42,s44,s58,s530,s1789,s2532,s3092]
                    ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s24,s32,s40,s44,s58,s89,s3092,s4281]
                   ·linarith only [hc,s3,s5,s6,s9,s15,s18,s20,s23,s24,s32,s34,s40,s44,s51,s58,s530,s2272,s2532,s3092]
                 ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s23,s24,s32,s42,s44,s51,s58,s2272,s3092,s5208]
              ·linarith only [hc,s0,s3,s6,s11,s15,s18,s23,s30,s33,s35,s40,s44,s50,s51,s58,s91,s2285,s2676,s4333]
             ·rcases s55 with s55 | s55
              ·rcases s53 with s53 | s53
               ·linarith only [hc,s3,s9,s11,s15,s18,s20,s21,s32,s44,s53,s58,s62,s530,s4228]
               ·linarith only [hc,s3,s9,s11,s15,s18,s20,s21,s32,s44,s53,s55,s58,s62,s530,s4228]
              ·rcases s63 with s63 | s63
               ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s33,s35,s40,s44,s55,s58,s63,s2676,s4228]
               ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s24,s33,s35,s42,s44,s55,s58,s63,s2676,s4228]
            ·linarith only [hc,s0,s3,s6,s9,s11,s15,s18,s20,s21,s24,s32,s35,s42,s58,s530,s2285,s2676,s4333]
          ·rcases s1165 with s1165 | s1165
           ·rcases s4333 with s4333 | s4333 | s4333
            ·linarith only [hc,s3,s5,s9,s11,s15,s18,s20,s24,s32,s34,s43,s58,s62,s84,s1165,s2285,s2676,s4333]
            ·linarith only [hc,s3,s4,s5,s9,s14,s20,s21,s24,s32,s34,s40,s44,s58,s62,s1165,s2676,s4333]
            ·linarith only [hc,s3,s5,s6,s9,s15,s18,s20,s21,s24,s32,s34,s43,s58,s62,s1165,s2285,s2676,s4333]
           ·rcases s3155 with s3155 | s3155
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s3,s11,s15,s18,s20,s23,s24,s30,s32,s44,s51,s58,s62,s71,s91,s1165,s2285,s2676]
             ·rcases s144 with s144 | s144
              ·rcases s2272 with s2272 | s2272
               ·rcases s68 with s68 | s68
                ·linarith only [s68,s2285]
                ·rcases s1124 with s1124 | s1124
                 ·rcases s94 with s94 | s94
                  ·rcases s2589 with s2589 | s2589
                   ·rcases s277 with s277 | s277
                    ·rcases s4333 with s4333 | s4333 | s4333
                     ·rcases s82 with s82 | s82
                      ·rcases s55 with s55 | s55
                       ·linarith only [hc,s3,s5,s13,s24,s32,s34,s40,s55,s58,s82,s84,s85,s94,s144,s530,s2285,s4333]
                       ·linarith only [hc,s3,s5,s17,s21,s24,s32,s34,s43,s55,s58,s68,s82,s84,s144,s530,s2285,s2589,s4333]
                      ·rcases s53 with s53 | s53
                       ·linarith only [hc,s3,s5,s9,s13,s20,s21,s32,s34,s42,s53,s58,s68,s84,s85,s94,s144,s530,s2285]
                       ·linarith only [hc,s0,s5,s9,s20,s21,s32,s34,s42,s53,s58,s68,s82,s84,s144,s277,s530,s2589,s3155]
                     ·linarith only [hc,s0,s9,s20,s23,s24,s35,s44,s51,s58,s62,s68,s85,s144,s1124,s2272,s3155,s4333]
                     ·linarith only [hc,s3,s5,s20,s21,s24,s32,s34,s43,s58,s68,s91,s144,s530,s2285,s2589,s4333]
                    ·linarith only [s3,s5,s9,s12,s13,s34,s68,s144,s277,s2285,s2589]
                   ·linarith only [hc,s0,s9,s14,s20,s23,s24,s35,s51,s58,s62,s71,s84,s94,s144,s1124,s2589,s3155]
                  ·rcases s2540 with s2540 | s2540
                   ·linarith only [s23,s51,s71,s144,s2272,s2540,s3155]
                   ·rcases s4333 with s4333 | s4333 | s4333
                    ·rcases s277 with s277 | s277
                     ·rcases s4281 with s4281 | s4281
                      ·rcases s98 with s98 | s98
                       ·rcases s164 with s164 | s164
                        ·linarith only [hc,s0,s20,s24,s32,s35,s58,s62,s84,s94,s98,s164,s530,s1124,s1165,s2540,s4333]
                        ·rcases s1442 with s1442 | s1442
                         ·rcases s63 with s63 | s63
                          ·rcases s53 with s53 | s53
                           ·linarith only [hc,s3,s20,s30,s32,s35,s41,s44,s53,s58,s94,s98,s144,s164,s530,s1124,s1165,s1442]
                           ·linarith only [hc,s0,s5,s8,s20,s32,s34,s41,s44,s53,s58,s63,s68,s94,s98,s144,s164,s530,s1442,s2285]
                          ·rcases s53 with s53 | s53
                           ·linarith only [hc,s3,s20,s30,s32,s35,s41,s44,s53,s58,s94,s98,s144,s164,s530,s1124,s1165,s1442]
                           ·linarith only [hc,s0,s5,s8,s20,s32,s34,s44,s53,s58,s62,s63,s68,s98,s144,s164,s530,s1442,s2285,s2676]
                         ·linarith only [hc,s0,s9,s15,s20,s24,s32,s35,s43,s58,s68,s94,s164,s530,s1124,s1442,s2285,s4333]
                       ·rcases s3255 with s3255 | s3255
                        ·linarith only [hc,s0,s20,s24,s32,s35,s44,s58,s68,s94,s277,s530,s1124,s1165,s2285,s2540,s3255,s4333]
                        ·linarith only [hc,s0,s15,s20,s33,s35,s40,s42,s58,s62,s94,s98,s1124,s2540,s3255,s4281,s4333]
                      ·linarith only [hc,s3,s12,s20,s24,s30,s32,s35,s43,s58,s84,s144,s277,s1124,s1165,s2540,s4281,s4333]
                     ·linarith only [hc,s0,s9,s20,s24,s35,s40,s58,s68,s84,s94,s277,s1124,s1165,s2285,s2540,s4333]
                    ·linarith only [hc,s0,s9,s20,s23,s24,s32,s35,s43,s44,s51,s58,s68,s94,s144,s530,s1124,s1165,s3155,s4333]
                    ·linarith only [hc,s0,s9,s20,s21,s23,s24,s32,s35,s43,s51,s58,s68,s94,s144,s530,s1124,s1165,s2540,s4333]
                 ·rcases s92 with s92 | s92
                  ·linarith only [hc,s3,s12,s15,s20,s23,s24,s25,s31,s32,s34,s51,s58,s84,s91,s92,s144,s1124,s2676,s3155]
                  ·rcases s1820 with s1820 | s1820
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s3,s6,s8,s17,s18,s20,s21,s42,s43,s44,s58,s63,s68,s1820,s2272,s2285]
                    ·linarith only [hc,s0,s3,s6,s8,s20,s21,s24,s32,s34,s42,s44,s58,s63,s68,s1165,s1820,s2272,s2285,s2676]
                   ·rcases s61 with s61 | s61 | s61
                    ·linarith only [hc,s3,s12,s20,s21,s24,s32,s34,s58,s61,s68,s71,s84,s91,s144,s1124,s2272,s2285,s2676]
                    ·linarith only [hc,s0,s20,s21,s24,s25,s32,s34,s58,s61,s68,s71,s84,s91,s144,s530,s1124,s2285,s2676]
                    ·rcases s55 with s55 | s55
                     ·linarith only [hc,s3,s9,s21,s23,s24,s32,s34,s44,s51,s55,s58,s61,s68,s84,s144,s530,s1124,s1820,s2285,s2676]
                     ·rcases s82 with s82 | s82
                      ·rcases s53 with s53 | s53
                       ·linarith only [hc,s3,s9,s21,s23,s31,s32,s34,s51,s53,s55,s58,s60,s68,s84,s144,s530,s1124,s1165,s1820,s2676]
                       ·rcases s262 with s262 | s262
                        ·rcases s50 with s50 | s50
                         ·linarith only [hc,s20,s21,s24,s32,s34,s50,s58,s60,s68,s71,s84,s91,s92,s1124,s1165,s2676]
                         ·linarith only [hc,s0,s9,s21,s23,s50,s51,s53,s55,s58,s68,s71,s82,s84,s144,s262,s3155]
                        ·linarith only [hc,s0,s21,s32,s44,s53,s55,s58,s61,s68,s144,s262,s530,s1820,s3155]
                      ·linarith only [hc,s0,s20,s21,s23,s24,s44,s51,s55,s58,s61,s68,s82,s91,s144,s3155]
               ·linarith only [hc,s0,s6,s15,s20,s23,s24,s31,s32,s35,s42,s44,s51,s58,s91,s144,s1165,s2272,s2676,s3155]
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [s56,s144]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s6,s8,s14,s17,s18,s20,s21,s24,s32,s34,s42,s44,s56,s58,s63,s144,s1165,s2285,s2676]
                ·linarith only [hc,s6,s8,s14,s17,s20,s21,s23,s24,s32,s35,s40,s44,s51,s56,s58,s63,s144,s1165,s2285,s2676]
               ·rcases s4333 with s4333 | s4333 | s4333
                ·rcases s139 with s139 | s139
                 ·rcases s164 with s164 | s164
                  ·rcases s142 with s142 | s142
                   ·rcases s1606 with s1606 | s1606
                    ·linarith only [hc,s20,s24,s32,s34,s43,s44,s56,s58,s91,s139,s142,s164,s1165,s1606,s2676,s4333]
                    ·linarith only [s4,s5,s21,s23,s34,s51,s71,s139,s142,s164,s1606,s3155]
                   ·linarith only [hc,s4,s6,s9,s20,s23,s24,s35,s44,s51,s58,s62,s71,s139,s142,s164,s1165,s3155]
                  ·rcases s94 with s94 | s94
                   ·linarith only [s3,s4,s5,s14,s18,s23,s34,s51,s71,s94,s139,s3155]
                   ·rcases s1820 with s1820 | s1820
                    ·linarith only [s20,s56,s1820]
                    ·rcases s61 with s61 | s61 | s61
                     ·linarith only [hc,s0,s15,s18,s20,s23,s24,s32,s44,s51,s58,s61,s91,s144,s164,s530,s2285]
                     ·linarith only [hc,s0,s14,s18,s20,s23,s24,s32,s44,s51,s56,s58,s61,s91,s144,s530,s2285]
                     ·rcases s63 with s63 | s63
                      ·linarith only [hc,s18,s24,s30,s32,s44,s56,s58,s61,s63,s91,s144,s530,s1820,s2285,s4333]
                      ·linarith only [hc,s6,s15,s18,s24,s32,s35,s44,s56,s58,s61,s63,s91,s94,s144,s164,s530,s1820,s2285,s4333]
                 ·rcases s4281 with s4281 | s4281
                  ·rcases s54 with s54 | s54
                   ·linarith only [hc,s6,s9,s18,s20,s24,s35,s54,s58,s62,s84,s139,s144,s1165,s2285,s2676,s4281,s4333]
                   ·rcases s63 with s63 | s63
                    ·rcases s61 with s61 | s61 | s61
                     ·linarith only [hc,s0,s11,s18,s20,s23,s24,s32,s51,s58,s60,s61,s84,s91,s139,s144,s530,s1165,s2676]
                     ·linarith only [hc,s12,s18,s20,s23,s24,s32,s51,s58,s61,s84,s91,s139,s144,s530,s2285]
                     ·linarith only [hc,s18,s25,s33,s54,s56,s58,s61,s63,s84,s91,s139,s144,s2285,s4281,s4333]
                    ·linarith only [hc,s6,s13,s18,s33,s42,s54,s56,s58,s63,s84,s91,s139,s144,s2285,s4281,s4333]
                  ·linarith only [hc,s0,s6,s12,s13,s18,s20,s24,s32,s43,s44,s58,s91,s139,s144,s2285,s4281,s4333]
                ·linarith only [hc,s0,s4,s9,s14,s18,s20,s23,s24,s44,s51,s58,s62,s3155,s4333]
                ·linarith only [hc,s6,s9,s15,s18,s20,s23,s24,s25,s32,s34,s41,s42,s51,s58,s144,s530,s2285,s2676,s4333]
             ·linarith only [hc,s3,s12,s15,s18,s20,s23,s24,s30,s31,s51,s58,s62,s71,s84,s91,s2285]
            ·rcases s4333 with s4333 | s4333 | s4333
             ·rcases s1820 with s1820 | s1820
              ·rcases s55 with s55 | s55
               ·linarith only [s3,s8,s11,s20,s24,s32,s55,s62,s530,s1165,s1820,s2676,s3155,s4333]
               ·linarith only [s0,s3,s8,s11,s17,s20,s24,s32,s55,s62,s530,s1820,s3155,s4333]
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [hc,s0,s3,s11,s15,s18,s20,s21,s24,s32,s58,s61,s84,s91,s530,s1165,s2676,s3155]
               ·linarith only [hc,s0,s3,s5,s18,s20,s21,s24,s25,s30,s32,s34,s58,s61,s84,s91,s530,s2676,s3155]
               ·linarith only [hc,s0,s3,s11,s15,s17,s18,s24,s25,s32,s44,s58,s61,s91,s530,s1820,s3155,s4333]
             ·rcases s4511 with s4511 | s4511
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s0,s6,s14,s20,s23,s24,s30,s32,s35,s43,s51,s58,s84,s91,s1165,s2676,s4333]
               ·rcases s142 with s142 | s142
                ·rcases s54 with s54 | s54
                 ·linarith only [hc,s3,s6,s9,s14,s20,s21,s24,s32,s34,s40,s44,s54,s58,s142,s1165,s2676,s3155,s4333]
                 ·rcases s63 with s63 | s63
                  ·rcases s53 with s53 | s53
                   ·linarith only [hc,s3,s9,s14,s18,s20,s21,s32,s34,s42,s53,s58,s84,s142,s530,s1165,s2676,s3155,s4333]
                   ·linarith only [hc,s0,s6,s15,s18,s20,s21,s30,s42,s44,s53,s54,s58,s63,s91,s4333]
                  ·rcases s61 with s61 | s61 | s61
                   ·linarith only [hc,s3,s5,s18,s20,s21,s24,s30,s32,s34,s44,s58,s61,s91,s142,s2676,s3155,s4333]
                   ·linarith only [hc,s20,s21,s24,s30,s32,s44,s58,s61,s91,s530,s4333]
                   ·rcases s1124 with s1124 | s1124
                    ·linarith only [hc,s0,s3,s9,s11,s15,s18,s20,s21,s40,s43,s44,s54,s58,s63,s1124,s4333,s4511]
                    ·rcases s164 with s164 | s164
                     ·linarith only [hc,s9,s11,s20,s21,s23,s24,s32,s34,s42,s44,s51,s58,s61,s63,s142,s164,s1124,s2676,s4333,s4511]
                     ·rcases s68 with s68 | s68
                      ·linarith only [s68,s3155]
                      ·linarith only [hc,s0,s9,s15,s20,s21,s23,s24,s44,s51,s54,s58,s61,s63,s68,s91,s164,s4333]
                ·rcases s56 with s56 | s56 | s56
                 ·linarith only [s3,s56,s142]
                 ·rcases s55 with s55 | s55
                  ·linarith only [hc,s3,s6,s8,s14,s20,s21,s23,s24,s32,s35,s44,s51,s55,s56,s58,s62,s530,s1165,s2676,s4333]
                  ·linarith only [hc,s3,s6,s20,s21,s23,s24,s32,s34,s41,s43,s44,s51,s55,s56,s58,s142,s530,s2676,s4333]
                 ·rcases s65 with s65 | s65
                  ·linarith only [s56,s65]
                  ·rcases s4228 with s4228 | s4228
                   ·rcases s68 with s68 | s68
                    ·linarith only [s68,s3155]
                    ·rcases s4281 with s4281 | s4281
                     ·rcases s54 with s54 | s54
                      ·linarith only [hc,s3,s6,s9,s18,s20,s23,s24,s35,s44,s51,s54,s58,s62,s68,s1165,s2676,s4281,s4333]
                      ·linarith only [hc,s4,s6,s9,s18,s21,s33,s34,s42,s44,s54,s56,s58,s65,s68,s142,s2676,s4281,s4333]
                     ·linarith only [hc,s4,s6,s9,s11,s18,s20,s23,s24,s32,s43,s44,s51,s58,s68,s142,s4228,s4281,s4333]
                   ·rcases s54 with s54 | s54
                    ·linarith only [hc,s3,s5,s6,s9,s11,s14,s18,s20,s23,s24,s32,s34,s43,s44,s51,s54,s58,s2676,s4228]
                    ·rcases s63 with s63 | s63
                     ·linarith only [hc,s3,s6,s14,s15,s18,s20,s21,s42,s43,s44,s54,s56,s58,s63,s91,s142,s4228]
                     ·linarith only [hc,s3,s6,s9,s11,s15,s18,s20,s21,s42,s43,s44,s54,s58,s63,s142,s4333]
               ·linarith only [hc,s6,s11,s12,s18,s20,s23,s30,s31,s32,s34,s43,s51,s58,s84,s91,s1165,s2676,s4333]
              ·rcases s92 with s92 | s92
               ·linarith only [hc,s3,s6,s15,s18,s20,s21,s24,s25,s30,s31,s43,s44,s58,s91,s92,s4511]
               ·rcases s65 with s65 | s65
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s3,s8,s14,s17,s18,s20,s21,s24,s31,s32,s34,s40,s44,s58,s63,s65,s2676,s4333,s4511]
                 ·linarith only [hc,s3,s8,s15,s18,s20,s21,s24,s32,s34,s41,s42,s44,s58,s63,s65,s1165,s2676,s4511]
                ·rcases s54 with s54 | s54
                 ·linarith only [hc,s3,s6,s9,s14,s20,s21,s24,s32,s35,s40,s44,s54,s58,s91,s1165,s2676,s4511]
                 ·rcases s61 with s61 | s61 | s61
                  ·linarith only [hc,s0,s3,s11,s18,s20,s21,s24,s30,s32,s58,s61,s84,s91,s530,s1165,s2676,s4511]
                  ·linarith only [hc,s0,s3,s11,s12,s18,s20,s21,s24,s30,s32,s44,s58,s61,s91,s530,s4511]
                  ·rcases s1606 with s1606 | s1606
                   ·linarith only [hc,s0,s6,s9,s11,s15,s20,s21,s24,s32,s35,s42,s44,s58,s61,s65,s1606,s2676,s4511]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s0,s3,s6,s14,s18,s20,s21,s24,s30,s34,s43,s44,s58,s61,s63,s92,s1606,s4511]
                    ·linarith only [hc,s3,s6,s15,s18,s20,s21,s24,s34,s40,s42,s44,s54,s58,s63,s91,s92,s1606,s4511]
             ·linarith only [hc,s3,s6,s9,s14,s15,s18,s20,s21,s24,s25,s32,s34,s41,s58,s530,s2676,s3155,s4333]
       ·linarith only [s3,s11,s58,s60]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s51,s58,s60,s62,s71,s84,s85]
        ·rcases s61 with s61 | s61 | s61
         ·linarith only [hc,s2,s3,s4,s9,s11,s15,s20,s23,s24,s44,s51,s58,s60,s61,s71]
         ·linarith only [hc,s2,s3,s4,s9,s12,s15,s20,s23,s24,s32,s44,s51,s58,s61,s71,s530]
         ·rcases s67 with s67 | s67 | s67
          ·rcases s2285 with s2285 | s2285
           ·linarith only [hc,s0,s4,s9,s14,s20,s23,s24,s44,s51,s58,s62,s67,s71,s2285]
           ·rcases s91 with s91 | s91
            ·linarith only [hc,s3,s9,s11,s15,s17,s20,s23,s24,s25,s27,s44,s51,s58,s61,s67,s71,s91]
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s0,s3,s9,s11,s15,s20,s23,s24,s32,s44,s51,s55,s58,s61,s62,s67,s530,s2285]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s0,s3,s9,s11,s15,s20,s23,s32,s44,s51,s53,s58,s62,s67,s530,s2285]
              ·rcases s63 with s63 | s63
               ·linarith only [hc,s0,s3,s20,s23,s30,s44,s51,s53,s55,s58,s61,s63,s67,s84,s91]
               ·linarith only [hc,s0,s3,s9,s11,s15,s20,s23,s44,s51,s53,s55,s58,s61,s63,s67,s84,s91]
          ·linarith only [s3,s60,s67]
          ·rcases s91 with s91 | s91
           ·linarith only [hc,s2,s3,s9,s12,s15,s17,s20,s23,s24,s25,s27,s44,s51,s61,s67,s71,s91]
           ·rcases s2889 with s2889 | s2889
            ·rcases s50 with s50 | s50
             ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s35,s44,s50,s51,s58,s60,s71,s2889]
             ·rcases s65 with s65 | s65
              ·rcases s56 with s56 | s56 | s56
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s2,s3,s6,s15,s20,s23,s24,s30,s42,s44,s51,s56,s58,s63,s65,s84]
                ·linarith only [hc,s2,s3,s11,s15,s20,s23,s24,s44,s51,s56,s58,s61,s62,s63,s65,s84]
               ·rcases s2285 with s2285 | s2285
                ·linarith only [hc,s2,s4,s6,s10,s14,s15,s20,s23,s24,s35,s51,s56,s58,s61,s71,s84,s2285,s2889]
                ·rcases s53 with s53 | s53
                 ·linarith only [hc,s2,s3,s6,s10,s15,s20,s23,s32,s35,s44,s51,s53,s56,s58,s61,s67,s530,s2285,s2889]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s2,s3,s6,s8,s15,s17,s20,s23,s24,s35,s41,s44,s51,s56,s58,s63,s67,s2285,s2889]
                  ·rcases s4333 with s4333 | s4333 | s4333
                   ·linarith only [hc,s2,s3,s8,s11,s15,s20,s44,s53,s56,s58,s61,s63,s2285,s4333]
                   ·linarith only [hc,s2,s3,s5,s6,s15,s20,s23,s44,s50,s51,s53,s56,s58,s63,s67,s4333]
                   ·linarith only [hc,s2,s3,s6,s11,s15,s20,s23,s35,s50,s51,s53,s56,s58,s63,s2285,s2889,s4333]
               ·linarith only [s56,s65]
              ·rcases s53 with s53 | s53
               ·rcases s56 with s56 | s56 | s56
                ·linarith only [hc,s2,s3,s9,s11,s15,s20,s23,s24,s32,s44,s51,s53,s56,s58,s62,s84,s530]
                ·linarith only [hc,s2,s3,s6,s10,s15,s20,s23,s24,s32,s35,s44,s51,s53,s56,s58,s61,s67,s84,s530,s2889]
                ·linarith only [hc,s2,s3,s6,s9,s11,s15,s20,s23,s24,s32,s35,s44,s51,s53,s56,s58,s61,s84,s530,s2889]
               ·rcases s55 with s55 | s55
                ·rcases s56 with s56 | s56 | s56
                 ·linarith only [hc,s2,s3,s9,s10,s11,s15,s20,s23,s32,s44,s50,s51,s53,s55,s56,s58,s84,s530]
                 ·rcases s2285 with s2285 | s2285
                  ·linarith only [hc,s2,s4,s6,s10,s15,s20,s23,s32,s35,s50,s51,s53,s55,s56,s58,s71,s84,s530,s2285,s2889]
                  ·rcases s4333 with s4333 | s4333 | s4333
                   ·linarith only [hc,s2,s3,s11,s15,s20,s24,s32,s44,s53,s55,s56,s58,s61,s530,s2285,s4333]
                   ·linarith only [hc,s2,s3,s5,s6,s10,s15,s20,s23,s24,s32,s44,s51,s55,s56,s58,s61,s67,s530,s4333]
                   ·linarith only [hc,s2,s3,s6,s10,s11,s15,s20,s23,s32,s35,s50,s51,s53,s55,s56,s58,s67,s530,s2889,s4333]
                 ·linarith only [hc,s2,s3,s6,s9,s15,s20,s23,s32,s35,s44,s50,s51,s53,s55,s56,s58,s67,s84,s530,s2889]
                ·rcases s3155 with s3155 | s3155
                 ·rcases s143 with s143 | s143
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s0,s14,s20,s23,s30,s44,s50,s51,s53,s58,s63,s65,s84,s91,s143]
                   ·linarith only [hc,s0,s3,s9,s15,s20,s23,s44,s50,s51,s53,s55,s58,s63,s65,s84,s143]
                  ·linarith only [hc,s2,s4,s6,s8,s15,s20,s23,s24,s35,s44,s51,s55,s61,s62,s65,s67,s143,s2889,s3155]
                 ·rcases s4333 with s4333 | s4333 | s4333
                  ·linarith only [hc,s2,s3,s5,s6,s8,s14,s15,s20,s24,s25,s44,s55,s58,s61,s65,s3155,s4333]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s2,s3,s14,s15,s17,s20,s23,s24,s44,s51,s58,s61,s63,s67,s91,s4333]
                   ·linarith only [hc,s2,s3,s9,s14,s15,s20,s23,s24,s44,s51,s55,s58,s61,s63,s67,s91,s4333]
                  ·linarith only [hc,s2,s4,s6,s9,s14,s15,s20,s23,s24,s35,s41,s51,s55,s58,s61,s65,s67,s2889,s4333]
            ·rcases s55 with s55 | s55
             ·rcases s4748 with s4748 | s4748
              ·linarith only [hc,s2,s3,s5,s9,s14,s15,s20,s23,s24,s34,s51,s55,s58,s61,s67,s71,s84,s2889,s4748]
              ·rcases s56 with s56 | s56 | s56
               ·linarith only [hc,s2,s3,s5,s9,s14,s20,s23,s24,s32,s34,s51,s55,s56,s58,s61,s62,s84,s530,s2889]
               ·rcases s216 with s216 | s216
                ·rcases s4333 with s4333 | s4333 | s4333
                 ·linarith only [hc,s2,s3,s5,s8,s10,s15,s20,s24,s32,s34,s58,s60,s61,s67,s84,s216,s530,s2889,s4333]
                 ·linarith only [hc,s2,s3,s5,s10,s14,s20,s23,s24,s32,s34,s44,s51,s55,s56,s58,s61,s67,s530,s2889,s4333]
                 ·linarith only [hc,s2,s3,s10,s14,s15,s20,s23,s24,s32,s51,s58,s61,s67,s216,s530,s4333]
                ·linarith only [hc,s2,s3,s5,s14,s20,s23,s24,s32,s34,s44,s51,s55,s56,s58,s60,s61,s216,s530,s2889]
               ·linarith only [hc,s2,s3,s5,s9,s14,s20,s23,s24,s32,s34,s44,s51,s55,s56,s58,s61,s67,s530,s2889,s4748]
             ·rcases s1819 with s1819 | s1819
              ·linarith only [hc,s2,s3,s4,s5,s9,s14,s20,s23,s24,s25,s34,s44,s51,s58,s61,s1819,s2889]
              ·rcases s82 with s82 | s82
               ·rcases s1182 with s1182 | s1182
                ·rcases s2285 with s2285 | s2285
                 ·linarith only [hc,s2,s4,s9,s14,s23,s24,s51,s58,s61,s62,s71,s82,s84,s1182,s2285]
                 ·rcases s4333 with s4333 | s4333 | s4333
                  ·linarith only [s3,s5,s17,s24,s32,s34,s55,s58,s61,s82,s530,s2285,s2889,s4333]
                  ·linarith only [hc,s2,s3,s5,s9,s14,s23,s24,s32,s34,s41,s44,s51,s55,s58,s67,s82,s530,s1182,s2889,s4333]
                  ·linarith only [hc,s2,s3,s5,s9,s14,s23,s24,s34,s41,s51,s55,s58,s67,s82,s91,s1182,s2285,s2889,s4333]
                ·rcases s1442 with s1442 | s1442
                 ·rcases s1138 with s1138 | s1138
                  ·linarith only [hc,s2,s3,s8,s20,s23,s24,s32,s44,s51,s55,s60,s62,s67,s530,s1138,s1182,s1442]
                  ·rcases s63 with s63 | s63
                   ·linarith only [s2,s3,s4,s14,s23,s51,s55,s63,s71,s1138,s1182]
                   ·linarith only [s2,s3,s4,s14,s15,s20,s23,s24,s32,s51,s55,s62,s63,s71,s530,s1138,s1182]
                 ·linarith only [hc,s2,s3,s5,s6,s9,s14,s20,s23,s24,s32,s34,s41,s44,s51,s55,s58,s82,s530,s1442,s2889]
               ·linarith only [hc,s2,s3,s4,s5,s9,s12,s14,s23,s24,s34,s41,s44,s51,s55,s58,s61,s82,s1819,s2889]
        ·linarith only [hc,s2,s3,s4,s11,s12,s15,s20,s23,s24,s27,s44,s51,s58,s60,s62,s71]
