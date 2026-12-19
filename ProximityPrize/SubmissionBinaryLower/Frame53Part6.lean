import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 9067500 in
theorem companionFrame53_6 {k l s a d o Z i b t R H T v g e m C W:ℤ}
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
  (s16:0 ≤ m)
  (s17:0≤2*o+4*g-m)
  (s18:0≤k+2*i-m)
  (s20:0≤t)
  (s21:0≤k+3*i+T)
  (s22:0≤1+4*R-e+C)
  (s23:0≤1+4*T+C)
  (s24:0 ≤ -l+2*s-o)
  (s25:0≤2*a+2*i+4*R+m)
  (s26:0≤k+2*i)
  (s27:0≤1+2*d+i)
  (s31:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s34:0 ≤ -k+2*a-4*H+2*W)
  (s35:0≤k-2*a+4*H-2*W)
  (s40:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (s41:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (s42:0≤1+t+v-g)
  (s50:0 ≤ -s∨0≤l-2*s+o)
  (s51:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (s52:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (s53:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (s55:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (s56:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (s57:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (s58:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (s59:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (s60:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (s61:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (s62:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (s63:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s72:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (s74:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (s77:0 ≤ -g∨0 ≤ -t)
  (s81:0 ≤ -2-v∨0≤v)
  (s83:0 ≤ -s∨0 ≤ -1+s)
  (s87:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (s91:0 ≤ -1-d∨0≤d)
  (s92:0 ≤ -o∨0 ≤ -1+o)
  (s103:0 ≤ -s+d∨0 ≤ -1+s-d)
  (s111:0 ≤ -R+T∨0 ≤ -4+R-T)
  (s112:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (s113:0 ≤ -2-k∨0≤k)
  (s117:0 ≤ -g∨0 ≤ -1+g)
  (s126:0 ≤ -k∨0 ≤ -2+k)
  (s127:0 ≤ -d∨0 ≤ -1+d)
  (s137:0 ≤ -i∨0 ≤ -1+i)
  (s158:0 ≤ -m∨0 ≤ -1+m)
  (s166:0 ≤ -b∨0 ≤ -1+b)
  (s221:0 ≤ -2+k-2*i∨0 ≤ -k+2*i)
  (s222:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (s326:0 ≤ -2-k-2*T∨0≤k+2*T)
  (s327:0 ≤ -v∨0 ≤ -2+v)
  (s364:0 ≤ -2*d∨0 ≤ -2+2*d)
  (s437:0 ≤ -a+2*o+Z∨0 ≤ -2+a-2*o-Z)
  (s526:0 ≤ -2*s+a-Z∨0 ≤ -2+2*s-a+Z)
  (s594:0 ≤ -W∨0 ≤ -1+W)
  (s598:0 ≤ -1-R∨0≤R)
  (s763:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (s847:0 ≤ -2+2*a-v∨0 ≤ -2*a+v)
  (s1085:0 ≤ -4+R-T-4*g∨0 ≤ -R+T+4*g) :
    0≤41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v:=by
 by_contra! hneg
 have hc:41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v ≤ -1:=by clear * - hneg; omega
 rcases s83 with s83 | s83
 ·rcases s91 with s91 | s91
  ·linarith only [hc,s2,s11,s12,s13,s16,s18,s24,s27,s41,s83,s91]
  ·linarith only [hc,s0,s2,s11,s12,s13,s16,s18,s24,s41,s83,s91]
 ·rcases s61 with s61 | s61 | s61
  ·linarith only [s61,s83]
  ·rcases s62 with s62 | s62 | s62
   ·linarith only [s62,s83]
   ·rcases s52 with s52 | s52
    ·rcases s91 with s91 | s91
     ·linarith only [hc,s2,s3,s4,s9,s12,s13,s18,s20,s24,s25,s41,s61,s83,s91]
     ·rcases s87 with s87 | s87 | s87
      ·linarith only [hc,s2,s3,s9,s10,s12,s13,s18,s22,s24,s26,s42,s52,s61,s62,s87,s91]
      ·rcases s53 with s53 | s53
       ·rcases s50 with s50 | s50
        ·linarith only [s50,s83]
        ·rcases s158 with s158 | s158
         ·rcases s56 with s56 | s56 | s56
          ·rcases s103 with s103 | s103
           ·linarith only [hc,s0,s2,s13,s20,s24,s26,s42,s52,s53,s62,s83,s87,s103,s158]
           ·linarith only [s3,s9,s50,s53,s56,s103]
          ·linarith only [s20,s56,s87]
          ·rcases s137 with s137 | s137
           ·rcases s103 with s103 | s103
            ·linarith only [hc,s0,s2,s13,s20,s24,s26,s42,s52,s56,s62,s83,s103,s158]
            ·linarith only [s9,s50,s53,s103,s137]
           ·rcases s166 with s166 | s166
            ·linarith only [hc,s3,s9,s13,s16,s18,s20,s22,s42,s50,s52,s53,s61,s87,s91,s137,s166]
            ·rcases s59 with s59 | s59 | s59 | s59 | s59
             ·linarith only [s59,s166]
             ·linarith only [s3,s4,s20,s25,s59,s61,s83,s158]
             ·rcases s74 with s74 | s74
              ·linarith only [hc,s2,s3,s6,s13,s20,s22,s24,s42,s52,s56,s59,s62,s74,s91,s137,s158]
              ·linarith only [hc,s2,s3,s6,s12,s13,s20,s22,s41,s52,s53,s56,s61,s74,s91,s137,s158]
             ·linarith only [hc,s2,s3,s9,s13,s20,s22,s42,s50,s52,s53,s59,s61,s87,s91,s137,s158]
             ·linarith only [s20,s59,s61,s83]
         ·linarith only [hc,s2,s3,s9,s13,s18,s20,s22,s42,s50,s52,s53,s61,s62,s87,s91,s158]
       ·linarith only [hc,s2,s3,s4,s12,s13,s18,s20,s31,s40,s42,s52,s53,s62,s87,s91]
      ·rcases s126 with s126 | s126
       ·rcases s137 with s137 | s137
        ·rcases s103 with s103 | s103
         ·linarith only [hc,s0,s2,s8,s10,s13,s18,s20,s24,s26,s52,s62,s83,s87,s103]
         ·linarith only [s9,s12,s18,s20,s52,s62,s103,s126,s137]
        ·rcases s112 with s112 | s112
         ·linarith only [hc,s2,s3,s16,s18,s20,s22,s24,s25,s31,s41,s52,s61,s91,s112,s137]
         ·rcases s92 with s92 | s92
          ·linarith only [s3,s4,s12,s13,s91,s92,s112]
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [s3,s56,s137]
           ·rcases s74 with s74 | s74
            ·linarith only [hc,s2,s3,s6,s10,s12,s13,s18,s20,s22,s24,s52,s56,s61,s74,s87,s92,s137]
            ·linarith only [hc,s2,s3,s6,s10,s12,s13,s18,s20,s22,s24,s52,s56,s61,s74,s87,s92,s137]
           ·rcases s74 with s74 | s74
            ·rcases s58 with s58 | s58 | s58
             ·linarith only [hc,s3,s6,s9,s12,s13,s18,s20,s22,s24,s52,s56,s58,s62,s74,s87,s91,s137]
             ·linarith only [hc,s2,s3,s6,s13,s20,s22,s24,s52,s56,s58,s62,s74,s87,s91,s112,s137]
             ·linarith only [hc,s2,s3,s6,s9,s12,s13,s20,s22,s24,s52,s56,s58,s62,s74,s87,s91,s137]
            ·linarith only [hc,s2,s6,s9,s12,s13,s18,s20,s24,s52,s56,s62,s74,s87,s91,s137]
       ·linarith only [hc,s0,s2,s9,s10,s12,s13,s18,s20,s24,s52,s62,s87,s91,s126]
    ·rcases s81 with s81 | s81
     ·linarith only [hc,s2,s3,s9,s10,s13,s17,s18,s22,s25,s40,s41,s42,s52,s61,s62,s81]
     ·rcases s526 with s526 | s526
      ·rcases s91 with s91 | s91
       ·linarith only [hc,s2,s3,s9,s12,s13,s18,s20,s24,s52,s62,s81,s83,s91,s526]
       ·linarith only [hc,s0,s2,s3,s12,s13,s18,s20,s24,s52,s62,s81,s83,s91,s526]
      ·rcases s91 with s91 | s91
       ·linarith only [hc,s2,s3,s4,s9,s12,s18,s20,s24,s25,s41,s61,s83,s91,s526]
       ·linarith only [hc,s2,s3,s9,s12,s13,s18,s20,s24,s25,s52,s61,s62,s81,s91,s526]
   ·rcases s166 with s166 | s166
    ·linarith only [hc,s3,s4,s9,s12,s13,s18,s20,s21,s24,s25,s41,s61,s62,s83,s166]
    ·rcases s92 with s92 | s92
     ·rcases s112 with s112 | s112
      ·linarith only [hc,s2,s3,s4,s9,s18,s20,s21,s24,s25,s31,s40,s61,s62,s83,s112]
      ·rcases s53 with s53 | s53
       ·linarith only [hc,s2,s3,s4,s12,s13,s21,s40,s53,s62,s83,s92,s112]
       ·rcases s56 with s56 | s56 | s56
        ·linarith only [s2,s3,s56,s166]
        ·linarith only [s3,s4,s12,s13,s56,s92,s112]
        ·linarith only [hc,s2,s3,s4,s9,s12,s13,s18,s20,s21,s25,s42,s53,s56,s61,s62,s112]
     ·linarith only [hc,s2,s3,s4,s9,s12,s13,s17,s18,s20,s21,s24,s25,s42,s61,s62,s92]
  ·rcases s327 with s327 | s327
   ·rcases s62 with s62 | s62 | s62
    ·linarith only [s62,s83]
    ·rcases s52 with s52 | s52
     ·rcases s91 with s91 | s91
      ·linarith only [hc,s2,s3,s4,s9,s12,s13,s17,s18,s23,s24,s41,s52,s61,s83,s91]
      ·rcases s58 with s58 | s58 | s58
       ·linarith only [hc,s0,s10,s12,s13,s18,s20,s21,s24,s40,s52,s58,s61,s62,s83,s91]
       ·rcases s56 with s56 | s56 | s56
        ·linarith only [hc,s2,s3,s10,s12,s13,s20,s21,s24,s40,s52,s56,s58,s61,s62,s83,s91]
        ·rcases s112 with s112 | s112
         ·linarith only [hc,s2,s3,s4,s8,s16,s18,s20,s41,s52,s62,s83,s91,s112,s327]
         ·linarith only [hc,s2,s3,s4,s10,s12,s13,s20,s21,s24,s40,s52,s56,s58,s61,s62,s112]
        ·linarith only [hc,s2,s3,s4,s13,s20,s21,s24,s40,s52,s56,s58,s61,s62,s83,s91]
       ·linarith only [hc,s2,s3,s4,s10,s12,s13,s16,s20,s21,s24,s42,s52,s58,s61,s62,s91]
     ·rcases s50 with s50 | s50
      ·linarith only [s50,s83]
      ·rcases s60 with s60 | s60
       ·rcases s56 with s56 | s56 | s56
        ·rcases s126 with s126 | s126
         ·linarith only [s3,s18,s20,s52,s56,s62,s83,s126]
         ·rcases s87 with s87 | s87 | s87
          ·linarith only [hc,s2,s3,s9,s10,s13,s17,s18,s24,s40,s42,s52,s56,s60,s62,s87]
          ·linarith only [hc,s2,s3,s9,s12,s13,s20,s21,s23,s24,s40,s42,s52,s56,s60,s61,s87]
          ·rcases s91 with s91 | s91
           ·linarith only [hc,s0,s1,s9,s12,s13,s24,s40,s52,s56,s60,s62,s91,s126,s327]
           ·rcases s111 with s111 | s111
            ·rcases s437 with s437 | s437
             ·linarith only [hc,s0,s2,s3,s10,s13,s18,s20,s24,s25,s52,s61,s62,s87,s91,s111,s126,s437]
             ·linarith only [s3,s9,s12,s13,s56,s437]
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s0,s2,s3,s9,s13,s18,s20,s24,s52,s55,s60,s62,s87,s126,s327]
             ·rcases s63 with s63 | s63
              ·linarith only [hc,s0,s2,s3,s9,s13,s17,s18,s20,s21,s24,s52,s55,s62,s63,s87,s111,s327]
              ·linarith only [hc,s2,s3,s9,s13,s18,s20,s21,s24,s52,s55,s56,s60,s62,s63,s87,s111,s327]
        ·rcases s87 with s87 | s87 | s87
         ·linarith only [hc,s2,s3,s5,s6,s10,s13,s17,s18,s24,s41,s42,s52,s56,s60,s62,s87]
         ·linarith only [s20,s56,s87]
         ·linarith only [hc,s2,s3,s5,s6,s13,s17,s18,s20,s24,s52,s56,s60,s62,s83,s87]
        ·linarith only [hc,s2,s4,s5,s6,s9,s12,s13,s20,s21,s23,s24,s40,s42,s52,s56,s60,s61]
       ·rcases s111 with s111 | s111
        ·linarith only [hc,s0,s2,s3,s9,s10,s13,s17,s18,s24,s25,s40,s60,s61,s83,s111]
        ·rcases s326 with s326 | s326
         ·rcases s55 with s55 | s55
          ·rcases s56 with s56 | s56 | s56
           ·linarith only [hc,s1,s3,s9,s10,s13,s18,s21,s24,s40,s52,s55,s56,s61,s62,s326,s327]
           ·linarith only [hc,s2,s3,s4,s11,s13,s18,s20,s24,s40,s52,s55,s56,s60,s62]
           ·linarith only [hc,s2,s3,s4,s9,s11,s13,s21,s23,s24,s40,s52,s55,s56,s60,s61]
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s2,s3,s4,s9,s11,s13,s18,s20,s21,s24,s40,s52,s53,s55,s61,s62,s111]
           ·rcases s63 with s63 | s63
            ·rcases s58 with s58 | s58 | s58
             ·rcases s437 with s437 | s437
              ·linarith only [hc,s0,s12,s13,s20,s21,s24,s42,s53,s55,s58,s61,s63,s111,s327,s437]
              ·linarith only [hc,s9,s12,s13,s20,s21,s24,s42,s53,s55,s58,s61,s63,s111,s327,s437]
             ·linarith only [s3,s11,s58,s60]
             ·linarith only [hc,s2,s3,s9,s13,s17,s20,s23,s42,s50,s52,s53,s55,s58,s61,s63,s111,s327]
            ·rcases s58 with s58 | s58 | s58
             ·rcases s77 with s77 | s77
              ·linarith only [hc,s0,s3,s8,s11,s13,s18,s20,s21,s40,s52,s53,s55,s58,s62,s63,s77,s111]
              ·linarith only [hc,s3,s8,s11,s13,s18,s21,s40,s41,s50,s53,s55,s58,s63,s77,s111,s327]
             ·linarith only [s3,s11,s58,s60]
             ·linarith only [hc,s2,s3,s4,s9,s11,s13,s17,s40,s50,s52,s53,s55,s58,s62,s63,s327]
         ·linarith only [hc,s0,s2,s3,s9,s10,s11,s13,s17,s24,s40,s52,s61,s62,s83,s326,s327]
    ·rcases s52 with s52 | s52
     ·rcases s58 with s58 | s58 | s58
      ·rcases s87 with s87 | s87 | s87
       ·linarith only [hc,s10,s13,s17,s18,s21,s23,s24,s31,s42,s52,s58,s61,s62,s83,s87]
       ·linarith only [hc,s3,s4,s9,s12,s13,s18,s20,s21,s23,s41,s52,s58,s61,s83,s87,s327]
       ·linarith only [hc,s8,s13,s17,s18,s21,s23,s24,s31,s52,s58,s61,s62,s83,s87,s327]
      ·rcases s87 with s87 | s87 | s87
       ·rcases s57 with s57 | s57 | s57
        ·linarith only [hc,s3,s4,s10,s13,s17,s21,s23,s24,s31,s42,s52,s57,s58,s62,s83,s87]
        ·rcases s56 with s56 | s56 | s56
         ·linarith only [hc,s2,s3,s10,s12,s13,s21,s23,s24,s42,s52,s56,s58,s61,s62,s83,s87]
         ·rcases s127 with s127 | s127
          ·rcases s112 with s112 | s112
           ·linarith only [hc,s2,s3,s4,s24,s31,s41,s56,s57,s83,s112,s127]
           ·linarith only [s3,s4,s12,s13,s56,s112,s127]
          ·linarith only [hc,s2,s3,s4,s8,s10,s13,s21,s23,s24,s42,s52,s57,s58,s61,s87,s127]
         ·linarith only [hc,s2,s3,s4,s9,s12,s13,s21,s23,s24,s42,s52,s56,s58,s61,s83,s87]
        ·linarith only [hc,s2,s3,s4,s9,s10,s12,s13,s16,s17,s23,s24,s42,s52,s57,s62,s87]
       ·linarith only [hc,s2,s3,s4,s9,s12,s13,s20,s21,s23,s24,s40,s52,s58,s61,s83,s87]
       ·rcases s57 with s57 | s57 | s57
        ·linarith only [hc,s8,s11,s13,s17,s21,s23,s24,s31,s52,s57,s58,s62,s83,s87,s327]
        ·rcases s137 with s137 | s137
         ·linarith only [hc,s2,s8,s10,s12,s13,s21,s23,s24,s52,s58,s62,s83,s87,s137,s327]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s3,s56,s137]
          ·rcases s112 with s112 | s112
           ·linarith only [hc,s2,s3,s4,s10,s21,s23,s24,s31,s52,s56,s57,s58,s61,s87,s112,s327]
           ·linarith only [hc,s2,s3,s4,s10,s12,s13,s21,s23,s24,s52,s56,s58,s61,s87,s112,s327]
          ·linarith only [hc,s2,s3,s4,s9,s12,s13,s21,s23,s24,s52,s56,s58,s61,s83,s87,s327]
        ·linarith only [hc,s2,s3,s4,s9,s10,s12,s13,s16,s17,s23,s24,s52,s57,s62,s87,s327]
      ·linarith only [hc,s2,s3,s4,s9,s12,s13,s16,s21,s23,s24,s41,s52,s58,s62]
     ·rcases s60 with s60 | s60
      ·rcases s50 with s50 | s50
       ·linarith only [s50,s83]
       ·rcases s127 with s127 | s127
        ·rcases s56 with s56 | s56 | s56
         ·rcases s92 with s92 | s92
          ·linarith only [hc,s2,s3,s9,s12,s13,s24,s31,s40,s56,s83,s92]
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s2,s3,s11,s13,s21,s31,s40,s53,s56,s62,s83,s127]
           ·rcases s87 with s87 | s87 | s87
            ·linarith only [hc,s2,s3,s9,s13,s17,s18,s21,s42,s50,s53,s56,s60,s62,s87,s92]
            ·linarith only [hc,s2,s3,s9,s12,s13,s20,s21,s24,s40,s53,s56,s60,s61,s87,s127]
            ·linarith only [hc,s2,s3,s9,s13,s17,s18,s21,s50,s53,s56,s60,s62,s87,s92,s327]
         ·rcases s222 with s222 | s222
          ·rcases s847 with s847 | s847
           ·rcases s112 with s112 | s112
            ·rcases s57 with s57 | s57 | s57
             ·linarith only [hc,s10,s13,s24,s31,s42,s56,s57,s112,s127,s222,s847]
             ·linarith only [hc,s2,s5,s6,s10,s21,s24,s31,s41,s56,s57,s61,s112,s127]
             ·linarith only [s16,s57,s222]
            ·linarith only [s5,s6,s12,s13,s56,s112,s127]
           ·linarith only [hc,s3,s4,s13,s20,s24,s31,s56,s83,s127,s222,s327,s847]
          ·linarith only [hc,s2,s3,s5,s6,s13,s17,s23,s24,s40,s52,s56,s60,s61,s127,s222]
         ·linarith only [hc,s2,s5,s6,s9,s12,s13,s18,s20,s23,s24,s40,s42,s52,s56,s60,s61]
        ·rcases s55 with s55 | s55
         ·linarith only [hc,s2,s4,s5,s6,s10,s13,s21,s23,s24,s40,s52,s55,s60,s61,s62,s127]
         ·rcases s63 with s63 | s63
          ·rcases s53 with s53 | s53
           ·linarith only [hc,s2,s3,s8,s10,s13,s18,s20,s21,s23,s24,s42,s52,s53,s55,s61,s63,s127]
           ·rcases s87 with s87 | s87 | s87
            ·rcases s58 with s58 | s58 | s58
             ·linarith only [hc,s0,s10,s13,s17,s21,s24,s42,s53,s55,s58,s61,s62,s63,s87,s127]
             ·linarith only [hc,s2,s3,s8,s10,s13,s18,s21,s23,s24,s42,s52,s55,s58,s61,s63,s87,s127]
             ·linarith only [hc,s2,s3,s10,s12,s13,s23,s42,s50,s52,s53,s55,s58,s61,s62,s63,s87,s127]
            ·linarith only [hc,s2,s4,s5,s6,s9,s12,s13,s18,s20,s23,s24,s42,s52,s60,s61,s87,s127]
            ·rcases s58 with s58 | s58 | s58
             ·linarith only [hc,s0,s13,s17,s20,s21,s24,s53,s55,s58,s61,s62,s63,s87,s127,s327]
             ·linarith only [hc,s2,s3,s8,s10,s13,s18,s20,s21,s23,s24,s52,s55,s58,s61,s63,s87,s127]
             ·linarith only [hc,s2,s3,s12,s13,s20,s23,s50,s52,s53,s55,s58,s61,s62,s63,s87,s127,s327]
          ·linarith only [hc,s2,s3,s5,s6,s8,s10,s13,s21,s23,s24,s40,s52,s55,s60,s61,s63,s127]
      ·rcases s72 with s72 | s72
       ·rcases s598 with s598 | s598
        ·rcases s594 with s594 | s594
         ·rcases s58 with s58 | s58 | s58
          ·rcases s63 with s63 | s63
           ·rcases s55 with s55 | s55
            ·linarith only [hc,s3,s9,s13,s18,s21,s23,s24,s25,s40,s52,s55,s58,s60,s61,s63,s598]
            ·rcases s87 with s87 | s87 | s87
             ·linarith only [hc,s0,s3,s9,s13,s17,s21,s23,s24,s31,s42,s52,s55,s58,s60,s61,s63,s87]
             ·rcases s77 with s77 | s77
              ·linarith only [s20,s77,s87]
              ·rcases s127 with s127 | s127
               ·linarith only [hc,s3,s9,s13,s17,s21,s23,s41,s52,s55,s58,s61,s63,s72,s77,s87,s127,s327]
               ·rcases s53 with s53 | s53
                ·linarith only [hc,s3,s11,s13,s18,s20,s21,s42,s53,s58,s60,s61,s63,s72,s127,s598]
                ·rcases s437 with s437 | s437
                 ·linarith only [hc,s0,s13,s17,s20,s21,s41,s42,s53,s55,s58,s61,s63,s72,s87,s437]
                 ·linarith only [hc,s3,s9,s13,s17,s20,s21,s24,s42,s53,s58,s60,s61,s127,s437]
             ·linarith only [hc,s0,s3,s9,s13,s21,s23,s24,s25,s31,s52,s55,s58,s60,s61,s63,s87,s327]
           ·rcases s55 with s55 | s55
            ·linarith only [hc,s3,s9,s13,s18,s20,s21,s23,s24,s25,s42,s52,s55,s58,s60,s61,s63,s598]
            ·linarith only [hc,s3,s5,s8,s13,s21,s23,s24,s31,s34,s41,s52,s55,s58,s60,s61,s63,s594,s598]
          ·linarith only [s3,s11,s58,s60]
          ·rcases s55 with s55 | s55
           ·linarith only [hc,s2,s3,s4,s9,s11,s13,s23,s24,s40,s52,s55,s58,s60,s61,s62]
           ·rcases s63 with s63 | s63
            ·linarith only [hc,s0,s2,s3,s9,s13,s17,s20,s23,s24,s42,s52,s55,s58,s60,s61,s63,s598]
            ·linarith only [hc,s2,s3,s5,s9,s13,s17,s23,s24,s34,s41,s52,s55,s58,s61,s63,s594,s598]
         ·rcases s53 with s53 | s53
          ·linarith only [hc,s2,s6,s9,s11,s13,s18,s21,s25,s35,s40,s53,s61,s62,s72,s594,s598]
          ·rcases s58 with s58 | s58 | s58
           ·rcases s117 with s117 | s117
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s6,s11,s13,s18,s20,s25,s35,s42,s53,s55,s58,s61,s62,s72,s117,s594,s598]
             ·rcases s63 with s63 | s63
              ·linarith only [s0,s3,s8,s55,s60,s63,s117]
              ·linarith only [hc,s0,s3,s8,s13,s18,s21,s40,s53,s55,s58,s60,s61,s63,s117,s598]
            ·rcases s77 with s77 | s77
             ·linarith only [s77,s117]
             ·rcases s364 with s364 | s364
              ·linarith only [hc,s1,s6,s11,s13,s18,s35,s40,s41,s53,s61,s72,s77,s117,s327,s364,s594]
              ·rcases s1085 with s1085 | s1085
               ·rcases s55 with s55 | s55
                ·linarith only [hc,s3,s4,s9,s11,s13,s20,s21,s42,s53,s55,s58,s61,s72,s117,s598,s1085]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s0,s3,s6,s8,s10,s13,s20,s21,s23,s35,s42,s52,s53,s55,s58,s61,s63,s594,s1085]
                 ·linarith only [hc,s3,s8,s13,s21,s40,s42,s53,s55,s58,s61,s63,s72,s77,s327,s598,s1085]
               ·linarith only [hc,s0,s6,s13,s17,s18,s21,s25,s35,s42,s53,s58,s61,s77,s327,s364,s594,s1085]
           ·linarith only [s3,s11,s58,s60]
           ·rcases s763 with s763 | s763
            ·linarith only [hc,s2,s3,s6,s9,s13,s17,s23,s25,s35,s40,s52,s53,s58,s61,s62,s594,s598,s763]
            ·rcases s127 with s127 | s127
             ·linarith only [hc,s2,s3,s5,s6,s9,s11,s13,s17,s23,s40,s52,s53,s58,s61,s127,s763]
             ·rcases s221 with s221 | s221
              ·rcases s55 with s55 | s55
               ·linarith only [hc,s2,s3,s9,s11,s13,s23,s25,s40,s52,s53,s55,s58,s61,s62,s221,s598]
               ·rcases s63 with s63 | s63
                ·linarith only [hc,s1,s2,s3,s9,s13,s17,s20,s23,s40,s42,s52,s53,s55,s58,s61,s63,s763]
                ·linarith only [hc,s2,s3,s8,s11,s13,s23,s31,s40,s52,s53,s55,s58,s61,s63,s127,s598]
              ·linarith only [s3,s5,s6,s11,s58,s221,s763]
        ·rcases s55 with s55 | s55
         ·rcases s57 with s57 | s57 | s57
          ·linarith only [hc,s0,s3,s9,s11,s13,s21,s23,s24,s40,s52,s55,s57,s60,s61,s62]
          ·linarith only [hc,s2,s3,s4,s9,s13,s21,s23,s24,s40,s52,s55,s57,s60,s61,s62]
          ·linarith only [hc,s2,s3,s4,s9,s11,s13,s23,s24,s40,s52,s55,s57,s60,s61,s62]
         ·rcases s111 with s111 | s111
          ·linarith only [s10,s61,s83,s111,s598]
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s2,s3,s9,s11,s13,s21,s23,s24,s31,s40,s52,s55,s61,s63,s111,s598]
           ·rcases s53 with s53 | s53
            ·linarith only [hc,s2,s3,s4,s9,s11,s13,s21,s40,s53,s55,s60,s61,s62,s72,s111]
            ·rcases s57 with s57 | s57 | s57
             ·linarith only [hc,s0,s3,s9,s11,s13,s18,s21,s40,s53,s55,s57,s61,s63,s111,s598]
             ·linarith only [hc,s2,s3,s9,s13,s18,s21,s23,s40,s52,s53,s55,s57,s61,s62,s63,s598]
             ·linarith only [hc,s0,s2,s3,s9,s11,s13,s23,s40,s52,s53,s55,s57,s61,s62,s63,s598]
       ·linarith only [hc,s3,s4,s12,s13,s18,s20,s24,s25,s27,s40,s60,s61,s72,s83,s327]
   ·rcases s62 with s62 | s62 | s62
    ·linarith only [s62,s83]
    ·rcases s127 with s127 | s127
     ·rcases s56 with s56 | s56 | s56
      ·linarith only [hc,s2,s3,s9,s12,s13,s20,s24,s31,s41,s56,s127,s327]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s4,s13,s16,s17,s18,s20,s21,s24,s51,s56,s61,s62,s327]
       ·linarith only [hc,s2,s3,s4,s11,s13,s17,s20,s24,s26,s51,s56,s62,s127,s327]
       ·linarith only [hc,s2,s3,s4,s13,s16,s17,s18,s20,s21,s24,s51,s56,s61,s62,s327]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s3,s4,s9,s12,s13,s20,s21,s23,s24,s51,s56,s61,s83,s327]
       ·rcases s58 with s58 | s58 | s58
        ·linarith only [hc,s3,s4,s9,s13,s17,s20,s21,s23,s24,s31,s41,s51,s58,s61,s127,s327]
        ·linarith only [s3,s4,s23,s51,s56,s58,s61,s83]
        ·linarith only [hc,s2,s3,s4,s9,s11,s13,s17,s23,s24,s41,s51,s56,s58,s61,s127]
       ·linarith only [hc,s2,s3,s4,s12,s13,s18,s20,s21,s23,s24,s27,s51,s56,s61,s327]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s2,s3,s4,s8,s10,s13,s16,s18,s20,s21,s24,s51,s61,s62,s127,s327]
      ·rcases s55 with s55 | s55
       ·linarith only [hc,s2,s3,s4,s9,s11,s13,s18,s20,s21,s24,s51,s55,s61,s62,s127,s327]
       ·rcases s58 with s58 | s58 | s58
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s0,s3,s9,s13,s17,s20,s21,s23,s24,s42,s51,s55,s58,s61,s63,s127,s327]
         ·linarith only [hc,s0,s3,s11,s13,s20,s21,s23,s24,s31,s40,s51,s55,s58,s61,s63,s127,s327]
        ·linarith only [hc,s2,s3,s4,s8,s11,s13,s18,s20,s24,s51,s58,s62,s127,s327]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s0,s2,s3,s9,s11,s13,s17,s20,s23,s24,s42,s51,s55,s58,s61,s63,s327]
         ·linarith only [hc,s0,s2,s3,s9,s11,s13,s17,s20,s23,s24,s41,s51,s55,s58,s61,s63,s327]
      ·linarith only [hc,s2,s3,s4,s8,s10,s12,s13,s18,s20,s21,s24,s51,s61,s62,s127,s327]
    ·rcases s113 with s113 | s113
     ·rcases s57 with s57 | s57 | s57
      ·linarith only [hc,s3,s4,s9,s11,s13,s20,s21,s24,s31,s57,s62,s113,s327]
      ·linarith only [hc,s2,s3,s4,s12,s13,s20,s21,s24,s57,s62,s83,s113,s327]
      ·linarith only [s3,s4,s16,s57,s113]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s2,s8,s12,s13,s20,s21,s23,s24,s51,s62,s83,s113,s327]
      ·rcases s55 with s55 | s55
       ·linarith only [hc,s2,s3,s9,s11,s13,s20,s21,s23,s24,s31,s51,s55,s61,s62,s113,s327]
       ·rcases s72 with s72 | s72
        ·rcases s53 with s53 | s53
         ·linarith only [hc,s2,s9,s11,s13,s20,s21,s31,s53,s62,s83,s113,s327]
         ·rcases s58 with s58 | s58 | s58
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s0,s9,s13,s17,s20,s21,s41,s53,s55,s58,s61,s63,s72,s327]
           ·linarith only [hc,s0,s3,s9,s11,s13,s18,s20,s21,s31,s40,s53,s55,s58,s61,s63,s327]
          ·linarith only [hc,s2,s3,s8,s10,s11,s12,s13,s20,s23,s51,s53,s58,s62,s83,s113,s327]
          ·rcases s63 with s63 | s63
           ·linarith only [hc,s2,s3,s9,s12,s13,s20,s23,s40,s51,s53,s55,s58,s61,s63,s72,s327]
           ·linarith only [hc,s2,s3,s11,s12,s13,s20,s23,s27,s40,s51,s53,s55,s58,s61,s63,s72,s327]
        ·linarith only [hc,s2,s9,s12,s13,s20,s21,s24,s25,s31,s55,s61,s62,s72,s113,s327]
      ·linarith only [hc,s2,s9,s12,s13,s18,s20,s21,s23,s24,s31,s51,s62,s113,s327]
