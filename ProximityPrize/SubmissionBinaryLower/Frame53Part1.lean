import Mathlib.Tactic
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 9393000 in
theorem companionFrame53_1 {k l s a d o Z i b t R H T g e m C W:ℤ}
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
  (s31:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (s34:0 ≤ -k+2*a-4*H+2*W)
  (s35:0≤k-2*a+4*H-2*W)
  (s40:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (s41:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (s42:0≤7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (s43:0≤17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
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
  (s63:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (s67:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (s74:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (s75:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (s77:0 ≤ -g∨0 ≤ -t)
  (s81:0 ≤ -R+T∨0 ≤ -8+R-T)
  (s82:0≤t-g∨0 ≤ -4-t+g)
  (s84:0 ≤ -2-W∨0≤W)
  (s85:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (s86:0 ≤ -2-k∨0≤k)
  (s87:0 ≤ -l+o∨0 ≤ -2+l-o)
  (s88:0 ≤ -i∨0 ≤ -1+i)
  (s89:0 ≤ -b∨0 ≤ -1+b)
  (s92:0 ≤ -1-d∨0≤d)
  (s93:0 ≤ -1-o∨0≤o)
  (s98:0 ≤ -1-R∨0≤R)
  (s110:0≤2*R-W∨0 ≤ -4-2*R+W)
  (s112:0 ≤ -s∨0 ≤ -1+s)
  (s124:0 ≤ -8*s+R-T∨0 ≤ -8+8*s-R+T)
  (s169:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (s252:0 ≤ -8-6*t-2*R+2*T+6*g∨0≤6*t+2*R-2*T-6*g)
  (s264:0 ≤ -2-2*o-W∨0≤2*o+W)
  (s270:0 ≤ -W∨0 ≤ -2+W)
  (s282:0≤d-o∨0 ≤ -1-d+o)
  (s293:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (s298:0 ≤ -a∨0 ≤ -1+a)
  (s303:0 ≤ -4*o+t-g∨0 ≤ -4+4*o-t+g)
  (s312:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (s315:0 ≤ -d∨0 ≤ -1+d)
  (s323:0 ≤ -8-8*i+R-T∨0≤8*i-R+T)
  (s344:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (s402:0 ≤ -2*R-W∨0 ≤ -4+2*R+W)
  (s495:0 ≤ -i+b∨0 ≤ -1+i-b)
  (s507:0 ≤ -2-2*b-W∨0≤2*b+W)
  (s517:0 ≤ -d+b∨0 ≤ -1+d-b)
  (s553:0 ≤ -k-2*b∨0 ≤ -2+k+2*b)
  (s608:0 ≤ -8-R+T∨0≤R-T)
  (s627:0 ≤ -4*s+2*R-4*T-W∨0 ≤ -4+4*s-2*R+4*T+W)
  (s925:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (s985:0≤2*t-2*g∨0 ≤ -8-2*t+2*g)
  (s1036:0 ≤ -9*R+T∨0 ≤ -8+9*R-T)
  (s1298:0 ≤ -4*b-2*R-W∨0 ≤ -4+4*b+2*R+W) :
    0≤22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H:=by
 by_contra! hneg
 have hc:22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H ≤ -1:=by clear * - hneg; omega
 rcases s93 with s93 | s93
 ·rcases s56 with s56 | s56 | s56
  ·linarith only [s3,s11,s12,s27,s56,s93]
  ·linarith only [s16,s17,s56,s93]
  ·rcases s84 with s84 | s84
   ·linarith only [s3,s4,s5,s9,s12,s16,s18,s34,s84,s93]
   ·rcases s112 with s112 | s112
    ·linarith only [hc,s2,s6,s11,s12,s18,s20,s24,s25,s27,s35,s84,s93,s112]
    ·rcases s57 with s57 | s57 | s57
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [s61,s112]
      ·linarith only [hc,s6,s12,s18,s20,s24,s25,s27,s35,s57,s61,s84,s93,s112]
      ·rcases s81 with s81 | s81
       ·linarith only [hc,s6,s9,s12,s18,s20,s24,s25,s35,s56,s57,s61,s81,s84,s93,s112]
       ·rcases s51 with s51 | s51 | s51
        ·linarith only [hc,s6,s11,s20,s23,s24,s27,s35,s51,s56,s57,s61,s81,s84,s93,s112]
        ·rcases s82 with s82 | s82
         ·linarith only [hc,s3,s4,s5,s11,s17,s21,s23,s24,s25,s27,s51,s57,s61,s81,s82,s93]
         ·rcases s252 with s252 | s252
          ·linarith only [hc,s3,s4,s5,s9,s11,s17,s18,s20,s21,s24,s25,s57,s61,s252]
          ·rcases s77 with s77 | s77
           ·linarith only [s20,s77,s82]
           ·linarith only [hc,s3,s5,s9,s11,s17,s18,s21,s23,s24,s51,s57,s61,s77,s93,s252]
        ·linarith only [hc,s6,s11,s13,s17,s18,s21,s23,s24,s27,s35,s40,s43,s51,s57,s61,s81,s84]
     ·linarith only [s5,s6,s9,s12,s57,s93]
     ·rcases s61 with s61 | s61 | s61
      ·linarith only [s61,s112]
      ·linarith only [hc,s2,s6,s9,s12,s20,s24,s25,s35,s57,s61,s84,s93,s112]
      ·rcases s51 with s51 | s51 | s51
       ·linarith only [hc,s2,s6,s9,s11,s17,s20,s23,s24,s29,s35,s51,s56,s61,s84,s112]
       ·rcases s67 with s67 | s67 | s67
        ·linarith only [hc,s3,s5,s6,s11,s17,s20,s23,s24,s25,s27,s51,s57,s61,s67,s93]
        ·linarith only [hc,s2,s3,s6,s20,s23,s24,s25,s27,s35,s51,s56,s61,s67,s84,s93,s112]
        ·linarith only [hc,s2,s3,s5,s9,s12,s15,s17,s20,s23,s24,s25,s27,s51,s61,s67,s93]
       ·linarith only [hc,s2,s5,s6,s20,s23,s24,s25,s27,s35,s51,s56,s57,s61,s84,s112]
 ·rcases s88 with s88 | s88
  ·rcases s98 with s98 | s98
   ·rcases s61 with s61 | s61 | s61
    ·linarith only [hc,s2,s9,s13,s18,s24,s25,s29,s31,s43,s61,s88,s98]
    ·linarith only [hc,s2,s6,s9,s13,s18,s20,s24,s25,s31,s43,s61,s88,s98]
    ·rcases s81 with s81 | s81
     ·linarith only [hc,s2,s9,s10,s13,s18,s21,s24,s25,s31,s43,s61,s81,s88,s98]
     ·rcases s92 with s92 | s92
      ·linarith only [s9,s92,s93]
      ·rcases s53 with s53 | s53
       ·linarith only [hc,s2,s9,s10,s11,s13,s18,s21,s24,s25,s43,s53,s61,s81,s88]
       ·rcases s54 with s54 | s54
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s2,s13,s18,s21,s24,s31,s43,s53,s54,s63,s81,s88,s92,s98]
         ·linarith only [hc,s2,s3,s9,s13,s18,s21,s24,s31,s43,s53,s54,s63,s81,s88,s98]
        ·rcases s63 with s63 | s63
         ·linarith only [hc,s2,s11,s13,s18,s24,s31,s42,s43,s53,s63,s88,s92]
         ·linarith only [hc,s2,s3,s9,s11,s13,s18,s24,s31,s43,s54,s63,s88,s92]
   ·rcases s92 with s92 | s92
    ·linarith only [s9,s92,s93]
    ·rcases s303 with s303 | s303
     ·linarith only [hc,s2,s9,s10,s11,s13,s24,s26,s31,s40,s88,s92,s98,s303]
     ·rcases s75 with s75 | s75
      ·rcases s270 with s270 | s270
       ·linarith only [hc,s2,s5,s9,s13,s19,s20,s26,s34,s43,s75,s88,s98,s270]
       ·linarith only [hc,s2,s9,s11,s13,s20,s26,s35,s43,s75,s88,s92,s98,s270]
      ·rcases s110 with s110 | s110
       ·linarith only [hc,s2,s5,s9,s10,s11,s13,s21,s24,s34,s43,s75,s88,s98,s110,s303]
       ·linarith only [hc,s2,s6,s9,s11,s13,s24,s35,s40,s43,s88,s98,s110]
  ·rcases s92 with s92 | s92
   ·linarith only [s9,s92,s93]
   ·rcases s84 with s84 | s84
    ·rcases s85 with s85 | s85
     ·linarith only [s3,s4,s13,s16,s18,s85]
     ·rcases s56 with s56 | s56 | s56
      ·linarith only [s3,s56,s88]
      ·rcases s89 with s89 | s89
       ·linarith only [hc,s3,s4,s5,s13,s18,s24,s25,s34,s40,s43,s56,s84,s85,s89]
       ·rcases s112 with s112 | s112
        ·linarith only [hc,s2,s3,s4,s5,s18,s20,s24,s25,s26,s34,s56,s84,s93,s112]
        ·rcases s282 with s282 | s282
         ·linarith only [hc,s3,s4,s5,s8,s12,s20,s24,s34,s42,s84,s85,s89,s112,s282]
         ·rcases s61 with s61 | s61 | s61
          ·linarith only [s61,s112]
          ·rcases s59 with s59 | s59 | s59 | s59 | s59
           ·linarith only [s59,s89]
           ·linarith only [s5,s15,s34,s59,s84,s85]
           ·rcases s507 with s507 | s507
            ·rcases s553 with s553 | s553
             ·rcases s52 with s52 | s52
              ·rcases s74 with s74 | s74
               ·linarith only [s3,s4,s6,s18,s22,s34,s52,s74,s89,s507,s553]
               ·linarith only [hc,s3,s4,s10,s12,s18,s20,s22,s24,s34,s42,s52,s56,s74,s85,s89,s507,s553]
              ·linarith only [s3,s4,s18,s20,s22,s52,s61,s89,s112,s553]
             ·rcases s264 with s264 | s264
              ·linarith only [s2,s3,s4,s5,s12,s34,s56,s264,s553]
              ·rcases s51 with s51 | s51 | s51
               ·linarith only [hc,s2,s3,s4,s5,s20,s22,s24,s34,s51,s56,s61,s282,s507,s553]
               ·rcases s54 with s54 | s54
                ·linarith only [hc,s2,s3,s4,s18,s20,s22,s24,s35,s51,s54,s56,s61,s264,s553]
                ·linarith only [hc,s2,s3,s4,s6,s10,s18,s20,s24,s35,s54,s56,s61,s264,s282,s553]
               ·linarith only [hc,s2,s3,s6,s8,s18,s20,s22,s24,s35,s51,s61,s88,s264,s507,s553]
            ·linarith only [hc,s2,s6,s18,s20,s24,s25,s35,s56,s59,s61,s88,s282,s507]
           ·rcases s86 with s86 | s86
            ·linarith only [s59,s86]
            ·rcases s507 with s507 | s507
             ·rcases s264 with s264 | s264
              ·linarith only [s3,s4,s5,s12,s34,s56,s86,s264]
              ·rcases s54 with s54 | s54
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s2,s3,s5,s20,s22,s24,s34,s51,s56,s61,s86,s88,s264,s507]
                ·linarith only [hc,s2,s3,s18,s20,s22,s24,s35,s51,s54,s56,s61,s86,s88,s264]
                ·linarith only [hc,s2,s3,s6,s18,s20,s22,s24,s35,s51,s54,s56,s61,s86,s88,s264]
               ·linarith only [hc,s2,s6,s10,s18,s20,s24,s35,s54,s56,s61,s86,s88,s264,s507]
             ·linarith only [hc,s2,s6,s18,s20,s24,s25,s35,s56,s61,s86,s88,s282,s507]
           ·linarith only [s20,s59,s61,s112]
          ·rcases s124 with s124 | s124
           ·linarith only [hc,s2,s3,s4,s5,s10,s20,s21,s24,s34,s56,s61,s84,s112,s124,s282]
           ·rcases s74 with s74 | s74
            ·rcases s608 with s608 | s608
             ·linarith only [hc,s2,s3,s4,s5,s10,s12,s18,s20,s21,s24,s25,s56,s61,s124,s608]
             ·rcases s52 with s52 | s52
              ·rcases s110 with s110 | s110
               ·rcases s59 with s59 | s59 | s59 | s59 | s59
                ·linarith only [s59,s89]
                ·linarith only [s5,s15,s34,s59,s84,s85]
                ·rcases s86 with s86 | s86
                 ·linarith only [s5,s6,s21,s59,s74,s86,s608]
                 ·rcases s58 with s58 | s58 | s58
                  ·linarith only [s58,s89]
                  ·linarith only [hc,s2,s5,s10,s20,s23,s24,s25,s52,s56,s58,s61,s86,s88,s282]
                  ·linarith only [hc,s2,s5,s6,s10,s20,s23,s24,s34,s52,s56,s58,s61,s86,s110,s282]
                ·rcases s86 with s86 | s86
                 ·linarith only [s59,s86]
                 ·rcases s58 with s58 | s58 | s58
                  ·linarith only [s58,s89]
                  ·linarith only [hc,s2,s5,s10,s20,s23,s24,s25,s52,s56,s58,s61,s86,s88,s282]
                  ·linarith only [hc,s2,s5,s6,s10,s20,s23,s24,s34,s52,s56,s58,s61,s86,s110,s282]
                ·linarith only [s34,s59,s74,s84]
               ·linarith only [hc,s2,s5,s6,s10,s18,s20,s23,s24,s25,s35,s52,s56,s61,s110,s282]
              ·rcases s58 with s58 | s58 | s58
               ·linarith only [s58,s89]
               ·linarith only [s3,s4,s22,s34,s52,s58,s74,s84]
               ·rcases s55 with s55 | s55
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s2,s3,s4,s5,s10,s20,s23,s24,s34,s52,s55,s56,s58,s61,s63,s84,s282]
                 ·linarith only [hc,s2,s3,s4,s5,s10,s20,s23,s24,s34,s52,s55,s56,s58,s61,s63,s84,s282]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s2,s3,s4,s5,s17,s20,s23,s24,s52,s55,s56,s58,s61,s63,s282]
                 ·linarith only [hc,s2,s3,s4,s5,s10,s20,s23,s24,s34,s52,s55,s56,s58,s61,s63,s84,s282]
            ·rcases s50 with s50 | s50
             ·linarith only [s50,s112]
             ·rcases s53 with s53 | s53
              ·linarith only [hc,s2,s6,s10,s18,s20,s25,s34,s50,s53,s56,s74,s84,s88,s282]
              ·rcases s58 with s58 | s58 | s58
               ·linarith only [s58,s89]
               ·linarith only [hc,s2,s6,s10,s20,s25,s34,s50,s53,s56,s58,s74,s84,s88,s282]
               ·rcases s81 with s81 | s81
                ·linarith only [hc,s2,s3,s4,s6,s10,s20,s24,s25,s53,s56,s58,s61,s74,s81,s282]
                ·rcases s67 with s67 | s67 | s67
                 ·linarith only [s67,s89]
                 ·linarith only [hc,s2,s3,s4,s5,s10,s17,s20,s21,s50,s53,s56,s58,s67,s81,s282]
                 ·rcases s51 with s51 | s51 | s51
                  ·linarith only [hc,s2,s6,s10,s20,s23,s24,s42,s51,s53,s56,s61,s67,s74,s81,s88,s282]
                  ·rcases s55 with s55 | s55
                   ·linarith only [hc,s2,s3,s4,s5,s10,s20,s23,s34,s42,s50,s51,s53,s55,s56,s58,s67,s81,s84]
                   ·rcases s63 with s63 | s63
                    ·linarith only [hc,s2,s3,s4,s5,s8,s14,s20,s21,s24,s41,s53,s55,s56,s63,s67,s81]
                    ·linarith only [hc,s2,s3,s5,s10,s14,s20,s21,s34,s50,s53,s55,s56,s63,s67,s81,s84,s88]
                  ·linarith only [hc,s2,s3,s4,s5,s10,s20,s23,s24,s42,s51,s56,s61,s67,s74,s81,s85,s282]
      ·rcases s495 with s495 | s495
       ·rcases s74 with s74 | s74
        ·rcases s59 with s59 | s59 | s59 | s59 | s59
         ·linarith only [s59,s88,s495]
         ·linarith only [s5,s15,s34,s59,s84,s85]
         ·rcases s112 with s112 | s112
          ·linarith only [hc,s2,s3,s4,s5,s9,s16,s18,s20,s24,s25,s59,s92,s112]
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [s58,s88,s495]
           ·rcases s52 with s52 | s52
            ·rcases s86 with s86 | s86
             ·linarith only [s3,s6,s22,s52,s58,s59,s74,s86,s88]
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [s61,s112]
              ·linarith only [hc,s2,s3,s5,s9,s20,s22,s24,s52,s58,s61,s86,s88,s92,s112]
              ·linarith only [hc,s2,s3,s5,s9,s20,s22,s23,s24,s52,s56,s58,s61,s86,s88,s92,s112]
            ·linarith only [s3,s4,s22,s34,s52,s58,s74,s84]
           ·rcases s53 with s53 | s53
            ·rcases s86 with s86 | s86
             ·linarith only [s3,s4,s16,s58,s86]
             ·rcases s87 with s87 | s87
              ·rcases s61 with s61 | s61 | s61
               ·linarith only [s61,s112]
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s2,s3,s5,s9,s20,s22,s24,s25,s51,s58,s61,s86,s87,s88]
                ·linarith only [hc,s2,s3,s4,s5,s9,s20,s22,s24,s25,s51,s58,s61,s86,s87]
                ·linarith only [hc,s2,s3,s5,s9,s20,s22,s24,s51,s58,s61,s74,s86,s87,s88]
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s2,s3,s5,s9,s20,s22,s23,s24,s51,s56,s59,s61,s86,s88,s92]
                ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s25,s34,s51,s56,s58,s59,s61,s84,s87]
                ·linarith only [hc,s2,s3,s5,s9,s20,s22,s23,s24,s51,s53,s56,s58,s61,s86,s87,s88]
              ·linarith only [s3,s4,s53,s56,s87,s92]
            ·rcases s61 with s61 | s61 | s61
             ·linarith only [s61,s112]
             ·linarith only [hc,s2,s3,s4,s5,s9,s13,s20,s25,s43,s53,s56,s58,s59,s61,s92]
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s2,s3,s4,s5,s9,s16,s20,s23,s25,s51,s53,s56,s58,s59,s61,s92]
              ·rcases s67 with s67 | s67 | s67
               ·linarith only [s67,s88,s495]
               ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s25,s51,s53,s56,s58,s61,s67,s92]
               ·rcases s312 with s312 | s312
                ·linarith only [hc,s2,s5,s9,s14,s17,s20,s23,s24,s25,s34,s51,s53,s56,s61,s67,s84,s88,s312]
                ·rcases s81 with s81 | s81
                 ·linarith only [hc,s2,s3,s4,s5,s9,s10,s17,s20,s24,s25,s34,s58,s61,s81,s84,s312]
                 ·rcases s55 with s55 | s55
                  ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s25,s34,s51,s53,s55,s56,s58,s61,s84,s312]
                  ·rcases s63 with s63 | s63
                   ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s42,s51,s55,s58,s61,s63,s67,s81,s84]
                   ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s51,s55,s56,s58,s61,s63,s81,s84]
              ·linarith only [hc,s2,s3,s4,s5,s12,s20,s22,s23,s24,s51,s53,s56,s58,s61,s92]
         ·rcases s86 with s86 | s86
          ·linarith only [s59,s86]
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [s58,s88,s495]
           ·rcases s53 with s53 | s53
            ·rcases s51 with s51 | s51 | s51
             ·rcases s61 with s61 | s61 | s61
              ·linarith only [hc,s2,s3,s5,s9,s11,s20,s22,s24,s51,s61,s86,s88,s92]
              ·linarith only [hc,s2,s3,s5,s9,s11,s20,s22,s24,s51,s61,s86,s88,s92]
              ·linarith only [hc,s2,s3,s5,s9,s11,s20,s22,s23,s24,s51,s56,s61,s86,s88,s92]
             ·linarith only [s3,s4,s22,s34,s51,s58,s74,s84]
             ·linarith only [hc,s2,s3,s6,s13,s20,s22,s34,s43,s51,s53,s56,s58,s74,s84,s88,s92]
            ·linarith only [hc,s2,s3,s4,s5,s9,s13,s20,s25,s34,s43,s53,s56,s58,s84,s86,s92]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s2,s5,s9,s11,s20,s24,s25,s58,s61,s86,s88,s92]
            ·rcases s53 with s53 | s53
             ·rcases s51 with s51 | s51 | s51
              ·linarith only [hc,s2,s3,s5,s9,s20,s22,s24,s34,s51,s61,s84,s86,s88,s92]
              ·linarith only [hc,s2,s3,s4,s5,s9,s20,s22,s24,s25,s51,s53,s58,s61,s86]
              ·linarith only [hc,s2,s3,s5,s20,s22,s24,s34,s51,s53,s58,s61,s84,s86,s88,s92]
             ·linarith only [hc,s2,s3,s4,s5,s9,s20,s25,s34,s53,s56,s58,s61,s84,s86,s92]
            ·rcases s51 with s51 | s51 | s51
             ·linarith only [hc,s2,s5,s9,s20,s23,s24,s25,s51,s56,s58,s61,s86,s88,s92]
             ·rcases s67 with s67 | s67 | s67
              ·linarith only [s67,s88,s495]
              ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s25,s51,s56,s58,s61,s67,s92]
              ·rcases s312 with s312 | s312
               ·linarith only [hc,s2,s3,s5,s9,s14,s17,s20,s23,s24,s25,s34,s51,s56,s61,s67,s84,s88,s312]
               ·rcases s81 with s81 | s81
                ·linarith only [hc,s2,s3,s4,s5,s9,s17,s20,s24,s25,s34,s56,s58,s61,s81,s84,s312]
                ·rcases s55 with s55 | s55
                 ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s51,s55,s56,s58,s61,s81,s84,s312]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s42,s51,s55,s58,s61,s63,s67,s81,s84]
                  ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s51,s55,s58,s61,s63,s81,s84,s312]
             ·linarith only [hc,s2,s3,s4,s5,s12,s20,s22,s23,s24,s51,s56,s58,s61,s86,s92]
         ·linarith only [s34,s59,s74,s84]
        ·rcases s50 with s50 | s50
         ·linarith only [hc,s2,s6,s11,s17,s20,s24,s25,s50,s56,s74,s88,s92]
         ·rcases s53 with s53 | s53
          ·linarith only [hc,s2,s6,s18,s20,s25,s34,s50,s53,s56,s74,s84,s88,s92]
          ·rcases s58 with s58 | s58 | s58
           ·linarith only [s58,s88,s495]
           ·linarith only [hc,s2,s6,s20,s25,s34,s50,s53,s56,s58,s74,s84,s88,s92]
           ·rcases s61 with s61 | s61 | s61
            ·linarith only [hc,s2,s6,s16,s20,s24,s29,s34,s56,s58,s61,s74,s84,s92]
            ·linarith only [hc,s2,s3,s4,s5,s9,s20,s25,s34,s50,s53,s56,s58,s61,s84,s92]
            ·rcases s67 with s67 | s67 | s67
             ·linarith only [s67,s88,s495]
             ·linarith only [hc,s2,s3,s4,s5,s9,s20,s25,s50,s53,s56,s58,s67,s92]
             ·rcases s312 with s312 | s312
              ·linarith only [hc,s2,s3,s4,s5,s9,s17,s20,s25,s34,s50,s53,s56,s58,s84,s312]
              ·rcases s81 with s81 | s81
               ·linarith only [hc,s2,s3,s4,s5,s9,s10,s17,s20,s24,s25,s34,s58,s61,s81,s84,s312]
               ·rcases s51 with s51 | s51 | s51
                ·linarith only [hc,s2,s3,s4,s5,s9,s10,s20,s23,s24,s34,s51,s58,s61,s81,s84,s92,s312]
                ·rcases s55 with s55 | s55
                 ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s25,s34,s51,s55,s56,s58,s61,s84,s312]
                 ·rcases s63 with s63 | s63
                  ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s42,s51,s55,s58,s61,s63,s67,s81,s84]
                  ·linarith only [hc,s2,s3,s4,s5,s9,s20,s23,s24,s34,s51,s55,s56,s58,s61,s63,s81,s84]
                ·linarith only [hc,s2,s3,s4,s5,s9,s12,s17,s20,s23,s24,s34,s51,s58,s61,s81,s84,s312]
       ·rcases s54 with s54 | s54
        ·linarith only [hc,s3,s4,s5,s9,s13,s16,s24,s34,s40,s43,s54,s84,s85,s495]
        ·linarith only [hc,s3,s4,s5,s13,s18,s24,s34,s40,s43,s54,s56,s84,s85,s92,s495]
    ·rcases s61 with s61 | s61 | s61
     ·linarith only [hc,s2,s6,s9,s11,s18,s20,s24,s25,s35,s61,s84,s88,s92]
     ·linarith only [hc,s2,s6,s9,s11,s18,s20,s24,s25,s35,s61,s84,s88,s92]
     ·rcases s51 with s51 | s51 | s51
      ·linarith only [hc,s2,s3,s6,s9,s10,s11,s20,s22,s23,s24,s35,s51,s61,s84,s88,s92]
      ·rcases s60 with s60 | s60
       ·linarith only [hc,s2,s4,s6,s9,s10,s11,s20,s23,s24,s25,s35,s51,s60,s61,s84,s88,s92]
       ·rcases s81 with s81 | s81
        ·linarith only [hc,s2,s6,s9,s10,s11,s18,s20,s24,s25,s35,s61,s81,s84,s88,s92]
        ·rcases s67 with s67 | s67 | s67
         ·rcases s344 with s344 | s344
          ·linarith only [hc,s4,s5,s6,s9,s11,s13,s21,s23,s24,s40,s43,s51,s67,s81,s344]
          ·rcases s1036 with s1036 | s1036
           ·rcases s56 with s56 | s56 | s56
            ·linarith only [s3,s56,s88]
            ·rcases s63 with s63 | s63
             ·linarith only [hc,s3,s4,s6,s8,s13,s17,s18,s24,s40,s43,s56,s63,s67,s81,s344,s1036]
             ·linarith only [hc,s3,s4,s6,s8,s13,s18,s24,s40,s43,s56,s63,s67,s81,s344,s1036]
            ·rcases s402 with s402 | s402
             ·rcases s985 with s985 | s985
              ·rcases s77 with s77 | s77
               ·linarith only [s56,s77]
               ·linarith only [s56,s77,s985]
              ·rcases s323 with s323 | s323
               ·rcases s55 with s55 | s55
                ·linarith only [hc,s3,s4,s6,s9,s11,s13,s21,s23,s24,s25,s43,s51,s55,s61,s67,s323,s985]
                ·rcases s63 with s63 | s63
                 ·linarith only [hc,s3,s5,s13,s20,s21,s23,s24,s43,s51,s55,s56,s61,s63,s67,s88,s92]
                 ·rcases s298 with s298 | s298
                  ·rcases s315 with s315 | s315
                   ·rcases s925 with s925 | s925
                    ·linarith only [s3,s4,s13,s18,s55,s56,s63,s92,s298,s925]
                    ·linarith only [hc,s3,s5,s9,s11,s15,s18,s20,s23,s24,s51,s55,s61,s67,s88,s315,s925]
                   ·linarith only [s3,s4,s5,s18,s34,s55,s56,s63,s298,s315,s402]
                  ·linarith only [hc,s3,s5,s9,s20,s21,s23,s24,s51,s55,s61,s63,s67,s88,s92,s298]
               ·linarith only [hc,s3,s4,s5,s9,s11,s18,s20,s21,s24,s25,s61,s67,s92,s323,s985]
             ·linarith only [hc,s6,s9,s11,s13,s24,s35,s40,s43,s67,s88,s402]
           ·linarith only [hc,s3,s4,s6,s9,s11,s13,s18,s23,s24,s40,s43,s51,s67,s344,s1036]
         ·linarith only [s3,s60,s67]
         ·rcases s56 with s56 | s56 | s56
          ·linarith only [s3,s56,s88]
          ·rcases s312 with s312 | s312
           ·linarith only [hc,s2,s4,s10,s14,s15,s20,s23,s24,s35,s42,s51,s56,s61,s67,s81,s84,s312]
           ·rcases s55 with s55 | s55
            ·rcases s54 with s54 | s54
             ·linarith only [hc,s2,s3,s5,s10,s14,s15,s20,s23,s24,s51,s54,s55,s56,s61,s67,s81,s88]
             ·linarith only [hc,s2,s3,s5,s10,s14,s15,s20,s23,s24,s51,s54,s55,s56,s61,s67,s81,s88]
            ·rcases s63 with s63 | s63
             ·linarith only [s3,s8,s55,s56,s63,s88,s312]
             ·linarith only [hc,s2,s3,s5,s14,s15,s20,s23,s24,s51,s55,s56,s61,s63,s67,s81,s88]
          ·rcases s169 with s169 | s169
           ·linarith only [hc,s2,s4,s5,s9,s14,s17,s20,s23,s24,s51,s56,s61,s67,s81,s88,s92,s169]
           ·rcases s54 with s54 | s54
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s2,s3,s5,s9,s14,s15,s20,s23,s24,s51,s54,s55,s56,s61,s67,s88,s169]
             ·linarith only [hc,s2,s3,s5,s9,s14,s15,s20,s23,s24,s51,s54,s55,s56,s61,s67,s88,s169]
            ·rcases s55 with s55 | s55
             ·linarith only [hc,s2,s3,s5,s9,s14,s15,s20,s23,s24,s51,s54,s55,s56,s61,s67,s88,s169]
             ·rcases s63 with s63 | s63
              ·rcases s627 with s627 | s627
               ·linarith only [hc,s2,s3,s5,s14,s20,s23,s24,s34,s51,s55,s56,s61,s63,s67,s88,s92,s627]
               ·linarith only [hc,s2,s3,s14,s20,s23,s24,s25,s35,s51,s55,s61,s63,s67,s88,s627]
              ·rcases s402 with s402 | s402
               ·rcases s293 with s293 | s293
                ·rcases s517 with s517 | s517
                 ·rcases s1298 with s1298 | s1298
                  ·linarith only [hc,s3,s5,s14,s20,s23,s24,s34,s51,s54,s56,s61,s63,s67,s88,s92,s293,s1298]
                  ·linarith only [hc,s2,s3,s6,s9,s15,s20,s23,s24,s35,s51,s55,s61,s63,s67,s88,s517,s1298]
                 ·linarith only [hc,s3,s5,s14,s20,s23,s24,s34,s51,s54,s56,s61,s63,s67,s88,s293,s402,s517]
                ·linarith only [hc,s2,s3,s5,s9,s14,s20,s23,s24,s51,s55,s61,s63,s67,s88,s92,s293]
               ·linarith only [hc,s2,s3,s5,s9,s14,s15,s20,s23,s24,s35,s51,s55,s61,s63,s67,s88,s402]
      ·linarith only [hc,s2,s6,s11,s17,s18,s20,s23,s24,s25,s35,s51,s61,s84,s88,s93]
