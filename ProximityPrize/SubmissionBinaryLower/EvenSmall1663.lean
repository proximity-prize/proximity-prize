import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem evenSmall16_63 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  159*v-159*i-12*b≤70*kd+62*r-78*w-24*e+8*(a-a%2)+24*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:3≤r
  ·linarith only[ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤0∨8≤kd-r+w:=by omega
  clear hg hm
  interval_cases r<;>rcases q with q|q<;>omega
 rcases gr with ge|⟨gg,gc⟩
 ·clear hg
  subst G
  have gap:kd-r+w≤8∨kd-r+w=16∨24≤kd-r+w:=by omega
  clear hm
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases bo:b=1<;>first | omega | (interval_cases e<;>grind)
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have pos:0≤35*y-35*a-8*(a%2)-24*e+54*i+47*b-19*v+35*d:=by
  clear * - hy hy' py dn side ii bi bn eu en an av v iv vn
  clear_value y d
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤3
  ·interval_cases a<;>by_cases iz:i=1<;>interval_cases e<;>omega
  omega
 unfold y d at pos
 linarith only[so,we,pos,gc]

theorem evenLow16_64 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  10616*v-10012*i-1416*b≤4703*kd+4108*r-5298*w-2665*e+760*(a-a%2)+1797*c+2986*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  have u20 : 0≤ (if 0<G then e else 0) := by clear * - en;split <;>omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-1416)*(-b)+(10616)*(-v)+(4703)*kd+(4108)*r+(2665)*(-e)+(5298)*(-w)+(760)*(2*(a/2))+(1797)*c+(2986)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u0,u11,u15,u17,u18,u19,u2,u20,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·linarith only[bad,hh1,hh2,hh3,u11,u17,u18,u2,u20,u3,u9]
     ·rcases lt_or_ge w (2) with hh4|hh4
      ·linarith only[bad,hh1,hh3,hh4,u11,u17,u18,u2,u20,u4,u9]
      ·linarith only[bad,hh0,hh4,u11,u15,u17,u2,u20,u3,u4,u6,u9]
    ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u18,u2,u20,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u20,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u19 : 0≤ (if 0<G then e else 0)-e ∧ 0≤ -((if 0<G then e else 0)-e) := by clear * - ge en;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-1416)*(-b)+(10616)*(-v)+(4703)*kd+(4108)*r+(2665)*(-e)+(5298)*(-w)+(760)*(2*(a/2))+(1797)*c+(2986)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u10,u20,u21,u23,u3,u4]
  ·rcases lt_or_ge ((kd-r+w)/8) (4) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge kd (14) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh4|hh4
      ·linarith only[hh2,hh4,u10,u14,u15,u2,u20,u23,u3,u4,u6,u9]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh2,hh3,hh4,hh5,u14,u15,u22,u23]
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·linarith only[hh0,hh2,hh4,hh6,u14,u15,u22,u23,u3,u4]
        ·linarith only[bad,hh0,hh1,hh2,hh5,hh6,u11,u14,u15,u16,u19,u2,u20,u23,u4]
     ·linarith only[bad,hh1,hh2,hh3,u0,u11,u13,u14,u15,u17,u19,u2,u20,u23,u6]
    ·rcases lt_or_ge (a/2) (1) with hh3|hh3
     ·rcases lt_or_ge kd (15) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh5|hh5
       ·rcases lt_or_ge v (1) with hh6|hh6
        ·rcases lt_or_ge r (13) with hh7|hh7
         ·linarith only[hh5,hh7,u10,u15,u2,u20,u23,u3,u4,u9]
         ·rcases lt_or_ge w (19) with hh8|hh8
          ·linarith only[bad,hh8,u0,u10,u11,u13,u17,u19,u2,u20,u23,u5,u9]
          ·rcases lt_or_ge ((r-e)/2) (7) with hh9|hh9
           ·rcases lt_or_ge kd (10) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·linarith only[hh10,hh11,hh8,u2,u3,u9]
             ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh12|hh12
              ·linarith only[bad,hh12,hh8,hh9,u11,u14,u15,u17,u19,u2,u3,u4,u9]
              ·linarith only[bad,hh11,hh12,hh3,hh6,hh7,hh9,u11,u14,u15,u16,u19,u2,u20,u23]
            ·linarith only[bad,hh10,hh5,hh6,hh9,u0,u11,u14,u15,u17,u19,u2,u6]
           ·linarith only[bad,hh3,hh6,hh9,u0,u11,u14,u16,u19,u2,u20,u23,u5,u9]
        ·linarith only[bad,hh5,hh6,u11,u13,u15,u17,u19,u2,u20,u23,u4,u5,u9]
       ·linarith only[hh2,hh3,hh4,hh5,u14,u15,u16,u20,u23,u5]
      ·linarith only[bad,hh1,hh3,hh4,u0,u11,u15,u16,u19,u2,u20,u21,u23,u5]
     ·rcases lt_or_ge a (3) with hh4|hh4
      ·rcases u12 with u12|u12
       ·rcases lt_or_ge kd (14) with hh6|hh6
        ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh7|hh7
         ·rcases lt_or_ge r (14) with hh8|hh8
          ·linarith only[hh3,hh7,hh8,u15,u16,u2,u20,u23,u3,u4,u9]
          ·linarith only[bad,hh3,hh4,hh7,hh8,u0,u11,u15,u19,u2,u20,u23,u5,u9]
         ·linarith only[hh2,hh4,hh6,hh7,u14,u15,u20,u23,u5]
        ·linarith only[bad,hh1,hh3,hh4,hh6,u0,u11,u12,u15,u19,u2,u20,u23,u5]
       ·linarith only[hh3,u12,u16]
      ·rcases lt_or_ge r (13) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u20,u22,u23,u5]
        ·rcases lt_or_ge w (24) with hh7|hh7
         ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh8|hh8
          ·linarith only[hh4,hh5,hh8,u15,u2,u20,u23,u3,u4,u9]
          ·linarith only[bad,hh2,hh3,hh6,hh7,hh8,u11,u14,u15,u19,u2,u4,u5]
         ·linarith only[hh5,hh7,u22,u23,u3,u4,u5]
       ·rcases lt_or_ge ((r-e)/2) (7) with hh6|hh6
        ·rcases lt_or_ge (a/2) (2) with hh7|hh7
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[hh4,hh6,hh9,u14,u15,u2,u20,u23,u3,u4,u6,u9]
           ·linarith only[bad,hh5,hh6,hh7,hh9,u0,u11,u12,u14,u15,u16,u19,u2,u20,u23]
          ·linarith only[hh4,u12]
         ·rcases lt_or_ge kd (14) with hh8|hh8
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[hh6,hh7,hh9,u14,u15,u16,u2,u20,u23,u3,u4,u6,u9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[hh10,hh5,hh6,hh8,hh9,u14,u15,u22,u23]
            ·rcases lt_or_ge w (25) with hh11|hh11
             ·linarith only[bad,hh10,hh11,hh5,hh6,hh7,hh9,u11,u14,u15,u19,u2,u4]
             ·linarith only[hh11,hh6,u14,u22,u23,u3,u4,u6]
          ·rcases u12 with u12|u12
           ·linarith only[bad,hh1,hh6,hh7,hh8,u0,u11,u12,u14,u15,u19,u2,u6]
           ·linarith only[hh4,u12]
        ·rcases lt_or_ge (a/2) (3) with hh7|hh7
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[bad,hh3,hh4,hh6,hh9,u11,u14,u15,u19,u2,u20,u23,u3,u5,u9]
           ·linarith only[bad,hh6,hh7,hh9,u0,u11,u12,u14,u15,u16,u19,u2,u20,u23,u5]
          ·linarith only[hh4,u12]
         ·rcases lt_or_ge kd (14) with hh8|hh8
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[bad,hh7,hh9,u11,u15,u16,u19,u2,u20,u23,u3,u4,u5,u9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[hh10,hh6,hh8,hh9,u14,u15,u22,u23,u5]
            ·rcases lt_or_ge kd (13) with hh11|hh11
             ·linarith only[hh11,hh6,hh9,u14,u15,u22,u23,u3,u4,u5]
             ·linarith only[bad,hh1,hh10,hh11,hh6,u11,u14,u15,u16,u19,u2,u20,u23,u4,u5]
          ·rcases u12 with u12|u12
           ·linarith only[bad,hh1,hh7,hh8,u0,u11,u12,u15,u16,u19,u2,u20,u23,u5]
           ·linarith only[hh7,u12,u16]
   ·linarith only[bad,hh1,u0,u11,u15,u16,u19,u2,u20,u21,u22,u23,u4,u5]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤14109*y-13119*a-4560*(a%2)+1926*e+17745*i+22605*b-7260*v+14109*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((14109)*y+(-13119)*a+(-4560)*(a-2*(a/2))+(1926)*e+(17745)*i+(22605)*b+(-7260)*v+(14109)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh0|hh0
  ·linarith only[bad,hh0,u0,u12,u14,u16,u2,u3,u5,u7]
  ·linarith only[bad,hh0,u0,u11,u12,u14,u15,u2,u5,u7]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]

theorem evenHigh16_64 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  11065*v-10012*i-2040*b≤4823*kd+4468*r-5177*w-7857*e+359*(a-a%2)+1075*c+0*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u8 : 0≤ kd+i := by clear * - kn;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-2040)*(-b)+(11065)*(-v)+(4823)*kd+(4468)*r+(7857)*(-e)+(5177)*(-w)+(359)*(2*(a/2))+(1075)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u0,u11,u15,u17,u18,u19,u2,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh4|hh4
      ·linarith only[bad,hh4,u0,u11,u15,u17,u18,u2,u6,u8,u9]
      ·linarith only[hh1,hh2,hh3,hh4,u15,u2,u3,u9]
     ·rcases lt_or_ge kd (0) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh5|hh5
       ·linarith only[bad,hh3,hh5,u11,u15,u17,u2,u4,u6,u8,u9]
       ·linarith only[hh1,hh4,hh5,u15,u2,u3,u4,u9]
      ·linarith only[bad,hh0,hh3,hh4,u11,u15,u17,u2,u4,u6,u9]
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh0,hh2,hh3,u0,u11,u15,u17,u2,u6,u9]
     ·rcases lt_or_ge kd (2) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u17,u18,u2,u4,u6,u9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[bad,hh0,hh4,hh5,u0,u11,u13,u14,u15,u16,u2,u4,u6]
       ·linarith only[bad,hh0,hh3,hh5,u0,u11,u14,u15,u17,u2,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-2040)*(-b)+(11065)*(-v)+(4823)*kd+(4468)*r+(7857)*(-e)+(5177)*(-w)+(359)*(2*(a/2))+(1075)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge w (19) with hh0|hh0
  ·linarith only[bad,hh0,u0,u10,u11,u13,u17,u2,u20,u23,u6,u9]
  ·rcases lt_or_ge w (21) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·linarith only[hh1,hh2,u10,u14,u20,u23,u6]
    ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh3|hh3
     ·linarith only[bad,hh0,hh3,u11,u15,u17,u2,u3,u4,u6,u9]
     ·rcases lt_or_ge kd (10) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh4,hh5,u2,u3,u9]
       ·rcases lt_or_ge kd (9) with hh6|hh6
        ·linarith only[bad,hh2,hh3,hh6,u11,u14,u15,u17,u2,u3,u4,u9]
        ·linarith only[bad,hh1,hh2,hh5,hh6,u11,u14,u17,u2,u4,u6]
      ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·linarith only[bad,hh4,hh5,hh6,u0,u11,u13,u14,u15,u17,u2,u20,u23,u6]
        ·linarith only[bad,hh1,hh2,hh6,u0,u11,u13,u14,u15,u16,u2,u21,u4]
       ·linarith only[bad,hh1,hh5,u0,u11,u14,u16,u2,u20,u23,u4,u6,u9]
   ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u11,u15,u16,u2,u20,u23,u3,u4,u6,u9]
    ·rcases lt_or_ge r (11) with hh3|hh3
     ·linarith only[hh3,u10,u20,u21,u23,u3,u4]
     ·rcases lt_or_ge a (1) with hh4|hh4
      ·linarith only[bad,hh2,hh3,hh4,u0,u11,u13,u15,u17,u2,u20,u23,u6]
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·linarith only[bad,hh2,hh4,hh5,u0,u11,u15,u17,u2,u20,u21,u23,u6]
       ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u22,u23,u6]
         ·rcases lt_or_ge w (23) with hh8|hh8
          ·linarith only[bad,hh2,hh3,hh7,hh8,u11,u15,u17,u2,u4,u6]
          ·linarith only[hh6,hh8,u14,u22,u23,u3,u4,u6]
        ·rcases lt_or_ge (a/2) (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u16,u20,u23,u5]
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge w (23) with hh9|hh9
           ·linarith only[bad,hh2,hh6,hh7,hh9,u0,u11,u12,u14,u15,u2,u5]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases lt_or_ge r (13) with hh11|hh11
             ·linarith only[hh10,hh11,hh9,u22,u23,u5]
             ·rcases lt_or_ge (a/2) (2) with hh12|hh12
              ·linarith only[hh11,hh12,hh9,u16,u20,u23]
              ·rcases lt_or_ge kd (14) with hh13|hh13
               ·linarith only[hh10,hh11,hh13,hh2,u15,u22,u23,u5]
               ·rcases lt_or_ge w (24) with hh14|hh14
                ·linarith only[bad,hh11,hh12,hh13,hh14,u0,u11,u12,u2,u6]
                ·rcases lt_or_ge ((r-e)/2) (7) with hh15|hh15
                 ·linarith only[hh10,hh14,hh15,u14,u22,u23,u6]
                 ·linarith only[bad,hh15,hh2,u0,u11,u12,u14,u15,u16,u2,u20,u22,u23,u6]
            ·rcases lt_or_ge kd (13) with hh11|hh11
             ·linarith only[hh11,hh2,hh6,u14,u15,u22,u23,u3,u4,u5]
             ·rcases lt_or_ge w (25) with hh12|hh12
              ·linarith only[bad,hh10,hh11,hh12,hh6,u11,u12,u14,u16,u2,u20,u23,u6]
              ·linarith only[bad,hh10,hh11,hh12,u11,u12,u16,u2,u20,u22,u23,u6]
          ·linarith only[hh7,u12,u16]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤14467*y-14439*a-2154*(a%2)-47142*e+16665*i+26709*b-8514*v+14469*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u1 : 0≤ i-b := by clear * - bi;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u8 : 0≤ a := by clear * - an;omega
  have u9 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - iv ii av;omega
  have u10 : 0≤ a-v := by clear * - an iv ii av;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((14467)*y+(-14439)*a+(-2154)*(a-2*(a/2))+(-47142)*e+(16665)*i+(26709)*b+(-8514)*v+(14469)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (-1) with hh0|hh0
  ·linarith only[bad,hh0,u14,u16,u2,u3,u4,u6,u7,u8]
  ·rcases lt_or_ge y (2) with hh1|hh1
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh3|hh3
     ·linarith only[hh1,hh3,u14,u2,u3,u4,u7,u8]
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,hh2,hh4,u0,u12,u13,u16,u2,u3,u7]
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·rcases lt_or_ge ((y-e)/2) (0) with hh6|hh6
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·rcases lt_or_ge b (1) with hh8|hh8
          ·linarith only[hh3,hh6,hh7,hh8,u12,u13,u14,u3,u6]
          ·rcases lt_or_ge d (1) with hh9|hh9
           ·linarith only[hh3,hh5,hh8,hh9,u1,u12,u14,u3]
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·linarith only[hh10,hh6,hh8,hh9,u13,u14,u3,u4,u6,u8]
            ·linarith only[bad,hh10,hh5,hh6,hh7,u1,u11,u12,u13,u14,u16]
         ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh8|hh8
          ·linarith only[hh6,hh7,hh8,u13,u14,u2,u3,u4,u6,u8]
          ·linarith only[bad,hh6,hh8,u10,u11,u12,u13,u14,u16,u2,u6]
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·linarith only[hh3,hh4,hh5,hh6,hh7,u0,u1,u10,u13,u14]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·linarith only[hh1,hh7,hh8,hh9,u14,u2,u3,u8]
           ·linarith only[bad,hh5,hh9,u0,u11,u12,u14,u16,u2,u6]
          ·linarith only[bad,hh3,hh5,hh6,hh8,u10,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[hh1,hh4,hh5,hh6,u11]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge ((y-e)/2) (0) with hh8|hh8
          ·linarith only[hh5,hh8,u11,u13,u3,u4,u6]
          ·rcases lt_or_ge d (2) with hh9|hh9
           ·rcases lt_or_ge b (1) with hh10|hh10
            ·linarith only[hh10,hh3,hh4,hh6,hh7,hh8,hh9,u13,u14,u4]
            ·linarith only[bad,hh10,hh3,hh6,hh7,hh8,u13,u14,u15,u4,u6]
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·linarith only[hh1,hh10,hh5,hh9,u14,u2,u3,u4]
            ·linarith only[bad,hh10,hh6,hh7,u11,u12,u14,u15,u2,u6]
         ·linarith only[hh1,hh4,hh7,u11,u3,u4]
    ·linarith only[hh1,hh2,u13,u5]
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·linarith only[hh1,hh2,u13,u6]
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh1,hh3,u0,u11,u12,u15,u2,u7]
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge y (4) with hh5|hh5
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u14,u2,u3,u7,u8]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[bad,hh2,hh6,hh7,hh8,u0,u13,u14,u15,u2,u6]
          ·linarith only[hh3,hh4,hh5,hh8,u11,u15]
         ·linarith only[hh4,hh5,hh7,u10,u12]
       ·rcases lt_or_ge ((y-e)/2) (2) with hh6|hh6
        ·linarith only[hh5,hh6,u13,u6]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u12,u13,u15,u2,u6,u7]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[hh7,hh8,u15]
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh9|hh9
           ·linarith only[bad,hh4,hh7,hh8,hh9,u14,u2,u3,u6,u7]
           ·rcases lt_or_ge a (3) with hh10|hh10
            ·rcases u9 with u9|u9
             ·linarith only[bad,hh10,hh6,hh8,hh9,u0,u13,u14,u2,u6,u9]
             ·linarith only[hh7,u9]
            ·rcases lt_or_ge (a/2) (3) with hh11|hh11
             ·rcases lt_or_ge y (6) with hh12|hh12
              ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh13|hh13
               ·linarith only[hh10,hh12,hh13,hh4,u14,u2,u3,u7]
               ·linarith only[bad,hh12,hh13,u0,u11,u12,u14,u15,u2,u6]
              ·rcases u9 with u9|u9
               ·rcases lt_or_ge ((y-e)/2) (3) with hh14|hh14
                ·linarith only[hh12,hh14,u13,u6]
                ·rcases lt_or_ge (a/2) (2) with hh15|hh15
                 ·linarith only[bad,hh14,hh15,hh9,u0,u13,u14,u15,u2,u6,u9]
                 ·rcases lt_or_ge ((y-e)/2) (4) with hh16|hh16
                  ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh17|hh17
                   ·linarith only[hh15,hh16,hh17,hh4,u13,u14,u15,u2,u3,u6,u7]
                   ·linarith only[bad,hh14,hh15,hh17,u0,u11,u13,u14,u2,u6,u9]
                  ·linarith only[bad,hh11,hh16,u0,u13,u15,u2,u6,u7,u9]
               ·linarith only[hh10,u9]
             ·linarith only[bad,hh11,hh4,u11,u12,u15,u2,u6,u7]
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·linarith only[bad,hh0,hh2,hh4,hh5,u10,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge y (4) with hh6|hh6
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u2,u3,u4,u7]
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·linarith only[bad,hh2,hh4,hh7,hh8,u13,u14,u15,u2,u4,u6]
          ·linarith only[hh3,hh6,hh8,u11,u3,u4]
        ·rcases lt_or_ge ((y-e)/2) (2) with hh7|hh7
         ·linarith only[hh6,hh7,u13,u6]
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·linarith only[bad,hh4,hh7,hh8,u13,u15,u2,u4,u6,u7]
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh9|hh9
           ·linarith only[bad,hh8,hh9,u14,u15,u2,u3,u4,u6,u7]
           ·rcases lt_or_ge (a/2) (2) with hh10|hh10
            ·linarith only[bad,hh10,hh4,hh7,hh9,u13,u14,u15,u2,u4,u6]
            ·rcases lt_or_ge y (6) with hh11|hh11
             ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
              ·linarith only[hh10,hh11,hh12,u14,u15,u2,u3,u4,u7]
              ·linarith only[bad,hh10,hh12,hh4,hh7,u11,u13,u14,u2,u4,u6]
             ·rcases lt_or_ge ((y-e)/2) (3) with hh12|hh12
              ·linarith only[hh11,hh12,u13,u6]
              ·rcases lt_or_ge a (5) with hh13|hh13
               ·linarith only[bad,hh10,hh12,hh13,hh4,hh9,u13,u14,u2,u4,u6]
               ·rcases lt_or_ge ((y-e)/2) (4) with hh14|hh14
                ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh15|hh15
                 ·linarith only[hh13,hh14,hh15,u13,u14,u2,u3,u4,u6,u7]
                 ·linarith only[bad,hh13,hh15,hh4,u11,u14,u15,u2,u4,u6]
                ·linarith only[bad,hh14,hh4,u11,u13,u15,u2,u4,u6,u7]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]
