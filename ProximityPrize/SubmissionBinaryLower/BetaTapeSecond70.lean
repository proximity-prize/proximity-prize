import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem a7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+6285350:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have av:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have ao:=info.floor.second lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - av;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f26:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have aq:0<= φ+t-2*(t/2):=by clear * - ao;omega
 have am:0<= φ+1:=by clear * - ao;omega
 have f33:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f34:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have ak:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have aj:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have al:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+6285350):=by clear * - bad64;omega
 rcases lt_or_ge (t/2) (0) with hh0|hh0
 ·linarith only[f13,f19,f26,f6,f7,hh0]
 ·rcases f20 with f20|f20
  ·rcases f22 with f22|f22
   ·linarith only[f20,f22]
   ·rcases lt_or_ge ρ (-1) with hh3|hh3
    ·rcases lt_or_ge t (2) with hh4|hh4
     ·linarith only[f13,f14,f19,f6,f8,hh3,hh4]
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·linarith only[f26,hh4,hh5]
      ·linarith only[bad,f10,f13,f20,f22,aq,am,f4,f6,f9,hh5]
    ·linarith only[bad,f10,f13,f14,f20,aq,f5,f6,f9,hh0,hh3]
  ·rcases ak with ak|ak|ak|ak|ak|ak|ak|ak|ak|ak|ak|ak
   ·linarith only[f20,ak]
   ·linarith only[f13,f20,ak,f6,f7]
   ·linarith only[f14,f20,ak,f7]
   ·linarith only[f14,f20,ak,f7]
   ·linarith only[f13,f19,f20,ak,f6,f7]
   ·linarith only[f13,f14,f20,ak,f6,f7]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,f20,hh3]
    ·rcases f23 with f23|f23|f23
     ·linarith only[f20,f23]
     ·rcases al with al|al|al
      ·linarith only[bad,f10,al,f13,f19,f23,am,ak,f4,f9]
      ·rcases aj with aj|aj|aj|aj
       ·linarith only[aj,f20]
       ·linarith only[bad,f10,al,aj,f13,f19,am,ak,f4,f9]
       ·linarith only[bad,f10,al,aj,f13,f19,am,ak,f4,f9]
       ·linarith only[bad,f10,al,aj,f13,f19,am,ak,f4,f9]
      ·rcases aj with aj|aj|aj|aj
       ·linarith only[aj,f20]
       ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
       ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
       ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
     ·linarith only[bad,f10,f11,f13,f19,f23,am,ak,f4,f9,hh3]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f13,f19,f20,f23,ak,f4,f5,f6,f9]
    ·linarith only[bad,f10,f13,f14,f19,f20,f23,ak,f5,f6,f9]
   ·linarith only[bad,f10,f13,f14,f20,ak,f4,f5,f6,f9]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f13,f19,f20,f23,am,ak,f4,f9]
    ·linarith only[bad,f10,f13,f14,f19,f20,f23,ak,f4,f9]
   ·linarith only[bad,f10,f13,f14,f19,f20,ak,f4,f9]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·rcases al with al|al|al
     ·linarith only[bad,f10,al,f13,f19,f23,am,ak,f4,f9]
     ·rcases aj with aj|aj|aj|aj
      ·linarith only[aj,f20]
      ·linarith only[bad,f10,al,aj,f13,f19,f23,ak,f4,f9]
      ·linarith only[bad,f10,al,aj,f13,f19,am,ak,f4,f9]
      ·linarith only[bad,f10,al,aj,f13,f19,am,ak,f4,f9]
     ·rcases aj with aj|aj|aj|aj
      ·linarith only[aj,f20]
      ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
      ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
      ·linarith only[bad,f10,aj,f13,f19,f23,am,ak,f4,f9]
    ·linarith only[bad,f10,f13,f19,f20,f23,ak,f4,f5,f9]
private theorem a8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+3000268:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aA:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have aw:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aA;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have al:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ \/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear * - first;omega
 have ao:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have av:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have aq:0<= φ+t-2*(t/2):=by clear * - aw;omega
 have am:0<= φ+1:=by clear * - aw;omega
 have f39:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f40:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aj:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have ak:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+3000268):=by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·rcases f20 with f20|f20
  ·rcases lt_or_ge (t/2) (0) with hh2|hh2
   ·linarith only[av,hh0,hh2]
   ·rcases f26 with f26|f26
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·rcases lt_or_ge φ (0) with hh6|hh6
       ·rcases lt_or_ge a (2) with hh7|hh7
        ·linarith only[f26,f8,hh4,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh8|hh8
         ·linarith only[f19,f20,f26,ao,hh7,hh8]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh9|hh9
          ·rcases lt_or_ge ρ (-1) with hh10|hh10
           ·rcases f24 with f24|f24
            ·rcases lt_or_ge t (2) with hh12|hh12
             ·linarith only[f13,f19,f26,f6,f8,hh10,hh12]
             ·rcases lt_or_ge (t/2) (1) with hh13|hh13
              ·linarith only[av,hh12,hh13]
              ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh14|hh14
               ·linarith only[f26,hh14]
               ·rcases lt_or_ge H (1) with hh15|hh15
                ·rcases lt_or_ge ρ (-2) with hh16|hh16
                 ·rcases al with al|al|al|al|al|al|al
                  ·rcases lt_or_ge (ρ/2) (-1) with hh18|hh18
                   ·rcases lt_or_ge (a/2) (4) with hh19|hh19
                    ·linarith only[al,f3,f4,f8,hh16,hh19]
                    ·rcases lt_or_ge t (4) with hh20|hh20
                     ·linarith only[f13,f19,f3,f4,f6,hh19,hh20]
                     ·rcases lt_or_ge (t/2) (2) with hh21|hh21
                      ·linarith only[av,hh20,hh21]
                      ·rcases lt_or_ge (a/2) (5) with hh22|hh22
                       ·linarith only[f20,f3,aq,f4,f6,hh15,hh21,hh22,hh6]
                       ·rcases lt_or_ge a (11) with hh23|hh23
                        ·linarith only[bad,f10,f20,al,f3,aq,f6,f9,hh21,hh22,hh23,hh6]
                        ·rcases lt_or_ge ρ (-4) with hh24|hh24
                         ·linarith only[f24,f8,hh24,hh9]
                         ·linarith only[bad,f10,f13,f19,f20,am,f4,f9,hh23,hh24]
                   ·linarith only[f12,hh16,hh18]
                  ·linarith only[al,hh14]
                  ·linarith only[f20,al]
                  ·linarith only[al,f8]
                  ·rcases lt_or_ge (a/2) (4) with hh18|hh18
                   ·linarith only[al,f3,f4,hh18]
                   ·rcases lt_or_ge (t/2) (2) with hh19|hh19
                    ·linarith only[f13,f19,al,av,f6,hh19]
                    ·rcases lt_or_ge ρ (-4) with hh20|hh20
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f10,f20,aq,f4,f6,f9,hh15,hh19,hh20,hh6]
                  ·linarith only[f26,al,f8,hh16]
                  ·linarith only[al,hh15]
                 ·linarith only[bad,f10,f20,aq,f4,f6,f9,hh13,hh15,hh16,hh6]
                ·linarith only[bad,f10,f19,f20,am,f4,f9,hh14,hh15]
            ·linarith only[bad,f10,f19,f24,f26,am,f4,f8,f9,hh10]
           ·linarith only[bad,f10,f13,f20,ao,am,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f10,f13,f19,f20,am,f4,f9,hh9]
       ·rcases lt_or_ge a (2) with hh7|hh7
        ·linarith only[f26,f8,hh4,hh7]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·linarith only[f3,f4,hh7,hh9]
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh10|hh10
           ·linarith only[bad,f10,f19,f20,f26,f3,ao,f6,f9,hh10,hh6,hh8,hh9]
           ·rcases lt_or_ge (a/2) (2) with hh11|hh11
            ·linarith only[bad,f10,f13,f20,f3,ao,f4,f8,f9,hh10,hh11,hh6]
            ·rcases lt_or_ge t (2) with hh12|hh12
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·rcases f24 with f24|f24
              ·rcases lt_or_ge (t/2) (1) with hh14|hh14
               ·linarith only[av,hh12,hh14]
               ·rcases lt_or_ge a (5) with hh15|hh15
                ·linarith only[bad,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh16|hh16
                 ·linarith only[f19,f20,f26,ao,hh15,hh16]
                 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh17|hh17
                  ·rcases al with al|al|al|al|al|al|al
                   ·linarith only[al,hh17]
                   ·linarith only[f20,f24,al,ao,f8,hh16]
                   ·linarith only[f20,al]
                   ·linarith only[al,f8]
                   ·linarith only[f24,al,hh17]
                   ·linarith only[bad,f10,f13,f20,al,ao,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f10,f19,f20,f26,al,f4,f9,hh6]
                  ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f10,f13,f19,f20,am,f5,f7,f9,hh4]
    ·linarith only[f20,f26]
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,f20,hh3]
    ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
     ·linarith only[f20,aj]
     ·linarith only[aj,hh0]
     ·linarith only[f11,f26,aj,f7,hh3]
     ·linarith only[f11,f20,f26,aj,f7,hh3]
     ·linarith only[f11,f19,aj,hh0,hh3]
     ·linarith only[f11,f26,aj,f7,hh0,hh3]
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[bad,f10,f11,f13,f19,am,f4,aj,f6,f9,hh3,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[av,hh5,hh6]
       ·rcases f23 with f23|f23|f23
        ·linarith only[f20,f23]
        ·rcases lt_or_ge a (4) with hh8|hh8
         ·linarith only[bad,f10,f11,f19,aq,f4,aj,f6,f9,hh3,hh5,hh6,hh8]
         ·rcases lt_or_ge (a/2) (2) with hh9|hh9
          ·linarith only[f3,f4,hh8,hh9]
          ·rcases f21 with f21|f21|f21|f21
           ·linarith only[f20,f21]
           ·rcases lt_or_ge t (3) with hh11|hh11
            ·linarith only[bad,f10,f13,f19,f21,f3,aq,aj,f6,f9,hh11,hh6,hh9]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh12|hh12
             ·rcases lt_or_ge t (4) with hh13|hh13
              ·rcases lt_or_ge ρ (0) with hh14|hh14
               ·linarith only[f13,f20,f23,ao,f6,hh12,hh13,hh14]
               ·linarith only[bad,f10,f13,f19,am,f4,aj,f6,f9,hh11,hh14]
              ·linarith only[bad,f10,f19,f21,f23,am,f4,aj,f6,f9,hh13]
             ·linarith only[bad,f10,f11,f13,f19,f21,ao,am,f4,f9,hh12,hh3]
           ·linarith only[bad,f10,f11,f13,f21,aq,am,f4,f6,f9,hh3,hh6]
           ·linarith only[bad,f10,f11,f13,f19,f21,f3,aq,f4,f6,f9,hh3,hh6,hh9]
        ·rcases lt_or_ge ρ (0) with hh8|hh8
         ·rcases lt_or_ge (ρ/2) (0) with hh9|hh9
          ·rcases lt_or_ge t (4) with hh10|hh10
           ·linarith only[f11,f20,f23,f6,hh10,hh3,hh8]
           ·linarith only[bad,f10,f11,f19,f23,am,f4,aj,f6,f9,hh10,hh3]
          ·linarith only[f12,hh8,hh9]
         ·linarith only[bad,f10,f13,f19,aq,am,f4,aj,f6,f9,hh6,hh8]
     ·rcases lt_or_ge ρ (1) with hh5|hh5
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f10,f11,f13,f19,f23,f4,aj,f6,f9,hh3,hh5]
       ·rcases lt_or_ge φ (2) with hh7|hh7
        ·linarith only[bad,f10,f11,f19,f26,f4,aj,f6,f9,hh3,hh5,hh7]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh8|hh8
         ·linarith only[f26,hh8]
         ·linarith only[bad,f10,f11,f20,f23,f4,f9,hh3,hh5,hh7,hh8]
      ·linarith only[bad,f10,f13,f19,f26,aj,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f10,f11,f13,f20,f26,f4,aj,f6,f9,hh0,hh3]
     ·rcases f24 with f24|f24
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f10,f11,f13,f19,f23,am,f4,aj,f9,hh3]
       ·linarith only[bad,f10,f11,f13,f19,f23,f24,f4,aj,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f19,f24,f26,f4,aj,f9,hh3]
     ·linarith only[bad,f10,f11,f13,f19,f26,f4,aj,f9,hh3]
     ·rcases lt_or_ge φ (3) with hh5|hh5
      ·rcases lt_or_ge t (1) with hh6|hh6
       ·linarith only[bad,f10,f11,f13,f19,f4,aj,f6,f9,hh3,hh5,hh6]
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh7|hh7
        ·linarith only[f26,hh7]
        ·rcases lt_or_ge φ (2) with hh8|hh8
         ·rcases f23 with f23|f23|f23
          ·linarith only[f20,f23]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh10|hh10
           ·linarith only[bad,f10,f19,f23,am,aj,f5,f6,f9,hh10,hh6]
           ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh11|hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh12|hh12
             ·linarith only[ao,aj,hh12,hh8]
             ·linarith only[ao,hh11,hh12]
            ·rcases f21 with f21|f21|f21|f21
             ·linarith only[f20,f21]
             ·rcases lt_or_ge (t/2) (1) with hh13|hh13
              ·linarith only[bad,f10,f11,f13,f19,av,f4,aj,f6,f9,hh10,hh13,hh3]
              ·rcases lt_or_ge (a/2) (2) with hh14|hh14
               ·linarith only[bad,f10,f11,f19,f3,av,f4,aj,f6,f9,hh10,hh13,hh14,hh3]
               ·linarith only[bad,f10,f13,f19,f21,f3,aq,f4,aj,f6,f9,hh13,hh14]
             ·linarith only[bad,f10,f11,f13,f21,am,f4,f6,f9,hh3,hh6]
             ·linarith only[bad,f10,f13,f20,f21,am,f4,f7,f9]
          ·rcases lt_or_ge (a/2) (1) with hh10|hh10
           ·linarith only[bad,f10,f11,f19,f3,f4,aj,f6,f9,hh10,hh3,hh6,hh8]
           ·rcases lt_or_ge a (3) with hh11|hh11
            ·linarith only[bad,f10,f11,f13,f19,f3,aj,f9,hh10,hh11,hh3,hh8]
            ·rcases lt_or_ge t (2) with hh12|hh12
             ·linarith only[f13,f20,f6,hh11,hh12]
             ·rcases lt_or_ge (a/2) (2) with hh13|hh13
              ·rcases lt_or_ge (t/2) (1) with hh14|hh14
               ·linarith only[av,hh12,hh14]
               ·rcases lt_or_ge φ (1) with hh15|hh15
                ·linarith only[bad,f10,f11,f19,f3,f4,aj,f6,f9,hh12,hh13,hh15,hh3]
                ·linarith only[bad,f10,f19,f23,f3,f4,aj,f6,f9,hh10,hh12,hh15]
              ·rcases lt_or_ge t (3) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f19,f23,f3,aj,f6,f9,hh13,hh14,hh3]
               ·linarith only[bad,f10,f19,f23,f3,am,f4,aj,f6,f9,hh13,hh14]
         ·rcases lt_or_ge (ρ/2) (0) with hh9|hh9
          ·rcases f23 with f23|f23|f23
           ·linarith only[f20,f23]
           ·rcases ak with ak|ak|ak
            ·linarith only[bad,f10,ak,f12,f13,f20,f23,f4,f9,hh8,hh9]
            ·rcases f21 with f21|f21|f21|f21
             ·linarith only[f20,f21]
             ·linarith only[bad,f10,ak,f12,f20,f21,f23,f4,f9,hh8,hh9]
             ·linarith only[bad,f10,ak,f12,f13,f20,f21,f4,f9,hh8,hh9]
             ·linarith only[bad,f10,ak,f12,f13,f20,f21,f4,f9,hh8,hh9]
            ·rcases f21 with f21|f21|f21|f21
             ·linarith only[f20,f21]
             ·linarith only[bad,f10,f12,f13,f20,f21,f23,f4,f9,hh8,hh9]
             ·linarith only[bad,f10,f12,f13,f20,f21,f23,f4,f9,hh8,hh9]
             ·linarith only[bad,f10,f12,f13,f20,f21,f23,f4,f9,hh8,hh9]
           ·linarith only[bad,f10,f11,f12,f20,f23,f4,f9,hh3,hh7,hh8,hh9]
          ·rcases lt_or_ge H (0) with hh10|hh10
           ·rcases f23 with f23|f23|f23
            ·linarith only[f20,f23]
            ·rcases ak with ak|ak|ak
             ·linarith only[bad,f10,ak,f13,f19,f23,f4,aj,f9,hh8]
             ·linarith only[bad,f10,ak,f12,f13,f19,f4,aj,f9,hh5,hh9]
             ·rcases f21 with f21|f21|f21|f21
              ·linarith only[f20,f21]
              ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh8]
              ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh8]
              ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh8]
            ·rcases lt_or_ge (a/2) (1) with hh12|hh12
             ·linarith only[f19,f3,f4,f6,hh10,hh12,hh6]
             ·linarith only[bad,f10,f13,f19,f23,f3,f4,aj,f9,hh12,hh8]
           ·linarith only[bad,f10,f12,f19,f4,aj,f9,hh10,hh5,hh7,hh9]
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·rcases ak with ak|ak|ak
        ·linarith only[bad,f10,ak,f13,f20,f23,f4,f5,f9,hh5]
        ·rcases f21 with f21|f21|f21|f21
         ·linarith only[f20,f21]
         ·linarith only[bad,f10,ak,f13,f19,f21,f23,f4,aj,f9]
         ·linarith only[bad,f10,ak,f13,f19,f21,f4,aj,f9,hh5]
         ·linarith only[bad,f10,ak,f13,f19,f21,f4,aj,f9,hh5]
        ·rcases f21 with f21|f21|f21|f21
         ·linarith only[f20,f21]
         ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh5]
         ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh5]
         ·linarith only[bad,f10,f13,f19,f21,f23,f4,aj,f9,hh5]
       ·rcases lt_or_ge t (1) with hh7|hh7
        ·linarith only[bad,f10,f13,f20,f26,aj,f5,f6,f9,hh5,hh7]
        ·linarith only[bad,f10,f19,f23,f26,f4,aj,f6,f9,hh5,hh7]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,f20,hh3]
    ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
     ·linarith only[f20,aj]
     ·linarith only[aj,hh0]
     ·linarith only[f11,f14,aj,f7,hh3]
     ·linarith only[f11,f14,f20,aj,f7,hh3]
     ·linarith only[f11,f19,f26,aj,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,aj,f6,f7,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,am,f4,aj,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,aj,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f20,f26,f4,aj,f6,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,aj,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,aj,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,aj,f7,f9,hh3]
private theorem a9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aD:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have aA:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aD;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26:0<= -a/\0<= -(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have am:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ak:0<=(8*a+20*ρ-8*τ)-1\/0<= -τ \/0<=H-a-1:=by clear * - pos d;omega
 have aB:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have aC:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have aq:0<= φ+t-2*(t/2):=by clear * - aA;omega
 have ao:0<= φ+1:=by clear * - aA;omega
 have av:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f40:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have aw:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f44:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have al:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aj:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases lt_or_ge φ (0) with hh1|hh1
  ·rcases lt_or_ge (t/2) (0) with hh2|hh2
   ·linarith only[f13,f19,aC,f6,f7,hh2]
   ·rcases f20 with f20|f20
    ·linarith only[bad,f10,f14,f20,f26,aq,f5,f6,f9,hh1,hh2]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f20,hh4]
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[f20,aj]
      ·linarith only[f13,f20,aj,f6,f7]
      ·linarith only[f11,f14,aj,f7,hh4]
      ·linarith only[f11,f14,f20,aj,f7,hh4]
      ·linarith only[f11,f19,aq,aj,hh1,hh2,hh4]
      ·linarith only[f11,f14,aq,aj,f7,hh1,hh2,hh4]
      ·linarith only[bad,f10,f11,f19,f26,aq,f4,aj,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,aj,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f11,f14,f20,f26,f4,aj,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f11,f19,f26,aq,f4,aj,f6,f9,hh1,hh2,hh4]
      ·linarith only[f11,f19,aj,hh1,hh4]
      ·linarith only[bad,f10,f11,f19,f26,aq,f4,aj,f6,f9,hh1,hh2,hh4]
  ·rcases f20 with f20|f20
   ·linarith only[bad,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·rcases ak with ak|ak|ak
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f20,f21]
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f20,f6,f7,hh5]
      ·rcases lt_or_ge τ (2) with hh6|hh6
       ·linarith only[bad,f10,f19,f26,ak,f5,f6,f9,hh1,hh5,hh6]
       ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
        ·linarith only[f20,aj]
        ·linarith only[aj,hh5]
        ·linarith only[ak,aj,f7,hh6]
        ·linarith only[f20,ak,aj,f7,hh6]
        ·linarith only[f19,aj,hh5,hh6]
        ·linarith only[ak,aj,f7,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,f4,aj,f6,f9,hh1,hh5,hh6]
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh8|hh8
         ·rcases al with al|al|al|al|al|al|al|al
          ·linarith only[f20,al]
          ·linarith only[al,hh5]
          ·linarith only[ak,al,f7,hh6]
          ·linarith only[f20,ak,al,f7,hh6]
          ·linarith only[f19,al,hh5,hh6]
          ·linarith only[ak,al,f7,hh5,hh6]
          ·linarith only[bad,f10,f19,f26,ak,al,f5,f6,f9,hh1,hh6]
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·linarith only[bad,f10,f19,f26,ak,aB,aj,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f10,f19,f26,aB,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f10,f19,f26,ak,av,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f10,f19,f26,ak,f4,aj,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,ak,f4,aj,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,ak,f4,aj,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,ak,f4,aj,f6,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[f20,ak]
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·linarith only[f14,f20,f26,hh4]
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[f20,aj]
      ·linarith only[f13,f20,aj,f6,f7]
      ·linarith only[bad,f10,f20,f26,ak,aj,f5,f7,f9,hh1,hh4]
      ·linarith only[f20,aj,f7,hh4]
      ·linarith only[bad,f10,f19,f26,ak,aj,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f20,f26,ak,aj,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f19,f26,ak,aj,f5,f7,f9,hh1,hh4]
      ·rcases lt_or_ge (t+4*τ-y) (9) with hh6|hh6
       ·linarith only[bad,f10,f19,f26,ak,aj,f5,f6,f7,f9,hh4,hh6]
       ·rcases lt_or_ge φ (1) with hh7|hh7
        ·linarith only[bad,f10,f19,f26,ak,aj,f5,f6,f7,f9,hh4,hh7]
        ·rcases lt_or_ge (t+4*τ-y) (10) with hh8|hh8
         ·linarith only[bad,f10,f19,f26,ak,f5,f6,f7,f9,hh4,hh7,hh8]
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·linarith only[bad,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh9]
          ·linarith only[bad,f10,f14,f19,f26,ak,aj,f5,f6,f7,f9,hh9]
      ·linarith only[bad,f10,f14,f20,f26,ak,aj,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f10,f19,f26,ak,aj,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f19,f26,ak,aj,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f14,f19,f26,ak,aj,f5,f7,f9,hh4]
 ·rcases lt_or_ge t (1) with hh1|hh1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·rcases f20 with f20|f20
   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh3|hh3
    ·linarith only[f14,f19,f20,f26,aB,hh3]
    ·rcases lt_or_ge a (3) with hh4|hh4
     ·linarith only[bad,f10,f20,am,aB,ao,f4,f6,f8,f9,hh1,hh3,hh4]
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[aC,hh5,hh6]
       ·rcases f22 with f22|f22
        ·linarith only[f20,f22]
        ·rcases lt_or_ge (a/2) (2) with hh8|hh8
         ·linarith only[bad,f10,f14,f20,am,f3,aq,f4,f6,f9,hh5,hh6,hh8]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (4) with hh9|hh9
          ·linarith only[bad,f10,f13,f19,f20,f22,am,f3,aq,f6,f9,hh6,hh8,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh10|hh10
           ·linarith only[f20,f22,f8,hh10,hh9]
           ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (3) with hh11|hh11
            ·linarith only[bad,f10,f13,f20,am,aq,av,f4,aw,f6,f8,f9,hh11,hh6,hh9]
            ·rcases lt_or_ge (a/2) (3) with hh12|hh12
             ·linarith only[bad,f10,f20,f22,am,f3,aq,av,f4,aw,f6,f9,hh11,hh12,hh6]
             ·rcases lt_or_ge t (4) with hh13|hh13
              ·linarith only[bad,f10,f13,f19,f20,f22,am,f3,ao,f6,f9,hh12,hh13]
              ·rcases lt_or_ge (a/2) (4) with hh14|hh14
               ·linarith only[bad,f10,f20,f22,am,f3,ao,f4,f6,f9,hh13,hh14]
               ·linarith only[bad,f10,f13,f19,f20,f22,am,f3,ao,f4,f9,hh14]
   ·rcases ak with ak|ak|ak
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f20,f21]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
       ·linarith only[f20,aj]
       ·linarith only[aj,hh1]
       ·linarith only[f11,f26,ak,aj,hh5]
       ·linarith only[f11,f20,f26,ak,aj,hh5]
       ·linarith only[f11,f19,aj,hh1,hh5]
       ·linarith only[f11,f13,f20,f21,f26,aj,f6,hh5]
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[bad,f10,f11,f13,f19,am,f3,ao,f4,aj,f9,hh5,hh7]
        ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (1) with hh8|hh8
         ·linarith only[f13,f20,f3,av,f4,aw,aj,f6,hh7,hh8]
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·linarith only[bad,f10,f19,f21,am,f3,ao,f4,aj,f9,hh7,hh9]
          ·linarith only[bad,f10,f13,f19,am,f3,ao,f4,aj,f9,hh7,hh9]
       ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (1) with hh7|hh7
        ·rcases al with al|al|al|al|al|al|al|al
         ·linarith only[f20,al]
         ·linarith only[al,hh1]
         ·linarith only[f13,f20,f21,f26,av,aw,al,f6,hh7]
         ·linarith only[f13,f20,f21,f26,av,aw,al,f6,hh7]
         ·linarith only[f11,f19,al,hh1,hh5]
         ·linarith only[f13,f20,f21,f26,av,aw,al,f6,hh7]
         ·rcases lt_or_ge t (2) with hh9|hh9
          ·linarith only[bad,f10,f11,f13,f19,am,f4,al,aj,f6,f9,hh5,hh9]
          ·linarith only[bad,f10,f19,f26,am,ak,av,f4,aw,aj,f6,f9,hh7,hh9]
         ·rcases lt_or_ge t (2) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh10|hh10
           ·linarith only[bad,f10,f19,f21,f26,am,aB,f4,aj,f6,f9,hh10,hh9]
           ·linarith only[bad,f10,f11,f13,f19,am,aB,ao,f4,f6,f9,hh10,hh5,hh9]
          ·linarith only[bad,f10,f19,f26,am,ak,f4,aw,al,aj,f6,f9,hh7,hh9]
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·linarith only[bad,f10,f11,f19,f21,am,ak,f4,aj,f6,f9,hh5,hh8]
         ·linarith only[bad,f10,f19,f26,am,ak,av,f4,aw,aj,f6,f9,hh7,hh8]
       ·linarith only[bad,f10,f11,f20,f21,f26,am,ak,f4,aj,f6,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,am,f4,aj,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,am,f4,aj,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,am,f4,aj,f9,hh5]
     ·linarith only[bad,f10,f13,f20,f21,f26,am,ao,f4,f9]
     ·linarith only[bad,f10,f13,f20,f21,f26,am,ao,f4,f9]
    ·linarith only[f20,ak]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f20,hh4]
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[f20,aj]
      ·linarith only[aj,hh1]
      ·linarith only[f11,f14,f26,aj,hh4]
      ·linarith only[f11,f14,f20,f26,aj,hh4]
      ·linarith only[f11,f19,f26,ak,aj,f6,hh4]
      ·linarith only[f11,f14,f20,f26,ak,aj,f6,hh4]
      ·linarith only[bad,f10,f11,f14,f19,am,ak,ao,f4,aj,f9,hh4]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f11,f14,f19,am,ak,f4,aj,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,f14,f19,f26,am,ak,f4,aj,f6,f9,hh6]
      ·linarith only[bad,f10,f11,f14,f20,f26,am,ak,f4,aj,f6,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,am,ak,f4,aj,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,am,ak,f4,aj,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,am,ak,f4,aj,f9,hh4]
private theorem ab {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-3972008:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have aq:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have ao:=info.floor.second lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aq;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22:0<=a-1/\0<= -(a-1):=by clear * - sim;omega
 have am:0<= φ+1:=by clear * - ao;omega
 have f32:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f33:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aj:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have al:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have ak:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-3972008):=by clear * - bad64;omega
 rcases lt_or_ge t (1) with hh0|hh0
 ·linarith only[f13,f19,f22,f6,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f14,f20,f22,am,f4,f6,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
    ·linarith only[f20,aj]
    ·linarith only[aj,hh0]
    ·linarith only[f11,f14,f22,aj,hh2]
    ·linarith only[f11,f14,f20,f22,aj,hh2]
    ·linarith only[f11,f19,aj,hh0,hh2]
    ·linarith only[f11,f14,f22,aj,hh0,hh2]
    ·linarith only[bad,f10,f11,f13,f19,f22,am,aj,f4,f9,hh2]
    ·rcases lt_or_ge H (1) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·rcases ak with ak|ak|ak
        ·linarith only[bad,f10,ak,f13,f19,f22,aj,f4,f6,f9,hh6]
        ·linarith only[bad,f10,ak,f13,f14,f19,f22,aj,f4,f6,f9]
        ·rcases lt_or_ge (t+4*τ-y) (15) with hh8|hh8
         ·linarith only[bad,f10,f13,f19,f22,aj,f4,f6,f9,hh6,hh8]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (-3) with hh9|hh9
          ·rcases lt_or_ge φ (4) with hh10|hh10
           ·linarith only[f19,f22,aj,f6,hh10,hh4,hh9]
           ·rcases lt_or_ge (a+y+ρ-2*τ) (-4) with hh11|hh11
            ·linarith only[bad,f10,f13,f14,f19,f22,aj,f4,f6,f9,hh11]
            ·linarith only[bad,f10,f13,f14,f19,f22,f4,f9,hh10,hh11]
          ·linarith only[bad,f10,f19,f22,aj,f4,f6,f9,hh4,hh8,hh9]
      ·linarith only[bad,f10,f11,al,f13,f19,f22,am,f4,f9,hh2,hh5]
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[f20,f22,f6,hh4,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh6|hh6
       ·linarith only[bad,f10,al,f14,f19,f22,aj,f4,f6,f9,hh5,hh6]
       ·linarith only[bad,f10,f11,al,f19,f22,am,f4,f6,f9,hh2,hh5,hh6]
    ·linarith only[bad,f10,f11,f13,f14,f20,f22,aj,f4,f6,f9,hh2]
    ·linarith only[bad,f10,f11,f13,f14,f19,f22,aj,f4,f9,hh2]
    ·linarith only[bad,f10,f11,f13,f14,f19,aj,f4,f9,hh2]
    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh4|hh4
     ·rcases lt_or_ge ρ (2) with hh5|hh5
      ·linarith only[f11,f14,f22,hh2,hh5]
      ·linarith only[bad,f10,f13,f14,f19,f22,aj,f4,f9,hh5]
     ·linarith only[bad,f10,f11,al,f13,f19,f22,am,f4,f9,hh2,hh4]
private theorem ai {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aD:=s.intt
 have mh:=s.mid (by decide)
 have aC:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have aA:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aD;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - yl yh;omega
 have f20:0<= -τ \/0<= -y:=by clear * - yu;omega
 have f22:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f24:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1\/0<= -(a%2)\/0<= -ρ-2/\0<=3*a-8*τ :=by clear * - pos d;omega
 have av:0<= τ-(2)\/0<=(0)-τ \/0<=(8*a+20*ρ-8*τ)-(5)\/0<=(3)-(8*a+20*ρ-8*τ)\/0<=H-1:=by clear * - e1 mh;omega
 have ak:0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<= -a:=by have aB:=s.ht;clear * - d e0 aB;omega
 have al:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ :=by clear * - aC;omega
 have ao:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have aw:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have aq:0<= φ+t-2*(t/2):=by clear * - aA;omega
 have am:0<= φ+1:=by clear * - aA;omega
 have f37:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f41:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f42:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aj:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1473349*(τ)+1468000*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge φ (0) with hh0|hh0
 ·rcases lt_or_ge (t/2) (0) with hh1|hh1
  ·linarith only[f13,f19,aw,f6,f7,hh1]
  ·rcases ak with ak|ak|ak
   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh3|hh3
    ·rcases lt_or_ge τ (1) with hh4|hh4
     ·linarith only[f19,ak,ao,f7,hh3,hh4]
     ·rcases f20 with f20|f20
      ·linarith only[f20,hh4]
      ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
       ·linarith only[aj,hh4]
       ·linarith only[f13,f19,aj,f6,f7]
       ·linarith only[bad,f10,f20,ak,aq,aj,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f19,ak,aq,aj,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[f20,aq,aj,hh0,hh1,hh4]
       ·linarith only[bad,f10,f20,ak,aq,aj,f5,f6,f9,hh0,hh1,hh4]
       ·rcases f22 with f22|f22
        ·rcases al with al|al|al
         ·rcases lt_or_ge (τ/2) (1) with hh9|hh9
          ·linarith only[f11,hh4,hh9]
          ·rcases lt_or_ge (t/2) (1) with hh10|hh10
           ·linarith only[bad,f10,f11,f13,f20,aw,am,f4,aj,f6,f9,hh10,hh9]
           ·linarith only[bad,f10,f11,f20,al,aq,am,f4,aj,f6,f9,hh10,hh9]
         ·linarith only[bad,f10,f13,f20,al,am,f4,aj,f9,hh4]
         ·linarith only[bad,f10,f13,f20,al,am,f4,aj,f9,hh4]
        ·rcases lt_or_ge (τ/2) (1) with hh8|hh8
         ·linarith only[f11,hh4,hh8]
         ·rcases lt_or_ge (t/2) (1) with hh9|hh9
          ·linarith only[bad,f10,f11,f13,f20,aw,am,f4,aj,f6,f9,hh8,hh9]
          ·linarith only[bad,f10,f11,f20,f22,aq,am,f4,aj,f6,f9,hh8,hh9]
       ·linarith only[bad,f10,f20,ak,aq,aj,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f19,ak,f4,aj,f5,f6,f9,hh0,hh4]
       ·linarith only[f20,ao,aj,hh0,hh3,hh4]
       ·linarith only[f20,aj,hh0,hh4]
       ·linarith only[ao,aj,hh0,hh3]
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh4|hh4
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[bad,f10,f13,f19,ao,am,f4,f6,f8,f9,hh3,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[aw,hh5,hh6]
       ·rcases al with al|al|al
        ·linarith only[bad,f10,ak,al,ao,aq,am,f4,f6,f7,f9,hh3,hh6]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[ak,hh8]
         ·rcases lt_or_ge ρ (-1) with hh9|hh9
          ·rcases lt_or_ge a (6) with hh10|hh10
           ·linarith only[ak,f8,hh10,hh9]
           ·rcases lt_or_ge (a/2) (3) with hh11|hh11
            ·linarith only[f3,f4,hh10,hh11]
            ·rcases lt_or_ge (t/2) (2) with hh12|hh12
             ·linarith only[f13,al,aw,f6,f8,hh10,hh12,hh4]
             ·linarith only[f13,f19,al,aq,f6,f8,hh0,hh12,hh4]
          ·linarith only[bad,f10,f19,al,aq,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f10,f13,f19,al,aq,f4,f6,f8,f9,hh0,hh6]
     ·rcases lt_or_ge (t+4*τ-y) (2) with hh5|hh5
      ·linarith only[bad,f10,f13,ao,am,f4,f6,f7,f9,hh3,hh4,hh5]
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh7|hh7
        ·rcases al with al|al|al
         ·linarith only[bad,f10,f12,f19,al,am,f4,f9,hh4,hh6,hh7]
         ·linarith only[f12,f13,f19,al,hh4,hh6,hh7]
         ·linarith only[f12,f19,al,hh4,hh6,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh8|hh8
         ·linarith only[ao,hh7,hh8]
         ·rcases lt_or_ge (ρ/2) (-1) with hh9|hh9
          ·rcases f22 with f22|f22
           ·rcases f20 with f20|f20
            ·linarith only[bad,f10,f13,f19,f20,am,f4,f9,hh4]
            ·rcases al with al|al|al
             ·linarith only[bad,f10,f12,f13,f19,f22,al,am,f4,f9,hh9]
             ·linarith only[bad,f10,f12,f13,f20,f22,al,am,f4,f9,hh9]
             ·linarith only[bad,f10,f12,f13,f20,f22,al,am,f4,f9,hh9]
           ·linarith only[bad,f10,f12,f13,f19,f22,am,f4,f9,hh4,hh9]
          ·rcases f20 with f20|f20
           ·linarith only[bad,f10,f13,f19,f20,am,f4,f9,hh4]
           ·linarith only[bad,f10,f12,f13,f20,ao,am,f4,f8,f9,hh8,hh9]
       ·linarith only[bad,f10,f12,f13,f19,ao,am,f4,f8,f9,hh3,hh6]
   ·rcases f20 with f20|f20
    ·linarith only[f20,ak]
    ·rcases f24 with f24|f24|f24|f24
     ·linarith only[f24,ak]
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[ak,aj]
      ·linarith only[f13,f19,aj,f6,f7]
      ·linarith only[bad,f10,f20,f24,ak,aq,aj,f5,f6,f9,hh0,hh1]
      ·linarith only[bad,f10,f19,f24,ak,aq,aj,f5,f6,f9,hh0,hh1]
      ·linarith only[f20,ak,aq,aj,hh0,hh1]
      ·linarith only[bad,f10,f20,f24,ak,aq,aj,f5,f6,f9,hh0,hh1]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·rcases lt_or_ge (τ/2) (1) with hh8|hh8
         ·linarith only[f11,ak,hh8]
         ·rcases lt_or_ge (t/2) (1) with hh9|hh9
          ·linarith only[bad,f10,f11,f13,f20,aw,am,f4,aj,f6,f9,hh8,hh9]
          ·linarith only[bad,f10,f11,f20,al,aq,am,f4,aj,f6,f9,hh8,hh9]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·linarith only[f11,ak,hh7]
        ·rcases lt_or_ge (t/2) (1) with hh8|hh8
         ·linarith only[bad,f10,f11,f13,f20,aw,am,f4,aj,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f11,f20,f22,aq,am,f4,aj,f6,f9,hh7,hh8]
      ·linarith only[bad,f10,f20,f24,ak,aq,aj,f5,f6,f9,hh0,hh1]
      ·linarith only[bad,f10,f19,f24,ak,f4,aj,f5,f6,f9,hh0]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
       ·linarith only[bad,f10,f13,f20,f22,ak,f4,aj,f9,hh0]
      ·linarith only[f20,ak,aj,hh0]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
        ·linarith only[bad,f10,f13,f20,ak,al,am,f4,aj,f9]
       ·linarith only[bad,f10,f13,f20,f22,ak,f4,aj,f9,hh0]
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[ak,aj]
      ·linarith only[f13,f19,aj,f6,f7]
      ·linarith only[bad,f10,f14,f20,f24,ak,aq,aj,f6,f9,hh0,hh1]
      ·linarith only[bad,f10,f14,f19,f24,aq,aj,f6,f7,f9,hh0,hh1]
      ·linarith only[f20,ak,aq,aj,hh0,hh1]
      ·linarith only[bad,f10,f13,f14,f20,f24,aq,am,aj,f6,f9,hh1]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·rcases lt_or_ge (τ/2) (1) with hh8|hh8
         ·linarith only[f11,ak,hh8]
         ·linarith only[bad,f10,f11,f13,f20,f24,al,am,aj,f9,hh8]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·linarith only[f11,ak,hh7]
        ·linarith only[bad,f10,f11,f13,f20,f22,f24,am,aj,f9,hh7]
      ·linarith only[bad,f10,f14,f20,f24,ak,aq,aj,f6,f9,hh0,hh1]
      ·linarith only[bad,f10,f14,f19,f24,ak,aq,aj,f6,f9,hh0,hh1]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·linarith only[bad,f10,f13,f20,f24,ak,al,aj,f9,hh0]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
       ·linarith only[bad,f10,f13,f20,f22,f24,ak,aj,f9,hh0]
      ·linarith only[f20,ak,aj,hh0]
      ·rcases f22 with f22|f22
       ·rcases al with al|al|al
        ·linarith only[bad,f10,f13,f20,f24,ak,al,aj,f9,hh0]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
        ·linarith only[bad,f10,f13,f20,f24,ak,al,am,aj,f9]
       ·linarith only[bad,f10,f13,f20,f22,f24,ak,aj,f9,hh0]
     ·rcases f22 with f22|f22
      ·rcases al with al|al|al
       ·linarith only[bad,f10,f19,f22,f24,ak,al,am,f4,f9]
       ·linarith only[bad,f10,f13,f20,f24,ak,al,am,f4,f9]
       ·linarith only[bad,f10,f13,f20,f24,ak,al,am,f4,f9]
      ·linarith only[bad,f10,f14,f19,f22,f24,ak,am,f4,f9]
   ·rcases f20 with f20|f20
    ·linarith only[bad,f10,f14,f19,f20,ak,aq,f5,f6,f9,hh0,hh1]
    ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,aj,f6,f7]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f19,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,ak,aq,aj,f5,f6,f9,hh0,hh1]
 ·rcases f22 with f22|f22
  ·rcases ak with ak|ak|ak
   ·rcases lt_or_ge a (1) with hh3|hh3
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
       ·linarith only[bad,f10,f13,f19,ak,aj,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,aj,f6,f7]
       ·linarith only[f19,ak,ao,aj,f7,hh5]
       ·linarith only[f19,ak,ao,aj,f7,hh5]
       ·linarith only[f13,f19,ak,ao,aj,f6,f7,hh5]
       ·linarith only[f13,f19,ak,ao,aj,f6,f7,hh5]
       ·linarith only[aj,hh4]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f13,f19,ak,f5,f9,hh0,hh3,hh7]
        ·rcases f20 with f20|f20
         ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f20,ak,aj,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f10,f13,f19,ak,ao,aj,f5,f6,f9,hh3,hh5]
       ·linarith only[bad,f10,f13,f19,ak,ao,aj,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,ak,ao,aj,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,ak,ao,aj,f5,f9,hh3,hh5]
      ·linarith only[ao,hh4,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f10,f13,f19,f20,ak,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,ak,f5,f9,hh0,hh3,hh4]
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·rcases lt_or_ge (a%2) (1) with hh7|hh7
        ·rcases f20 with f20|f20
         ·linarith only[bad,f10,f13,f19,f20,ak,f9,hh0,hh7]
         ·rcases al with al|al|al
          ·linarith only[bad,f10,f13,f19,f22,al,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,al,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,al,f9,hh0,hh5,hh7]
        ·rcases lt_or_ge y (1) with hh8|hh8
         ·rcases lt_or_ge t (2) with hh9|hh9
          ·linarith only[f13,f19,ak,f6,f8,hh5,hh9]
          ·rcases al with al|al|al
           ·linarith only[bad,f10,f19,ak,al,f4,f9,hh0,hh3,hh5]
           ·linarith only[bad,f10,f13,f22,al,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f10,f13,f22,al,f4,f6,f9,hh0,hh8,hh9]
         ·rcases lt_or_ge (t/2) (1) with hh9|hh9
          ·linarith only[f13,ak,aw,f6,f8,hh5,hh8,hh9]
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh10|hh10
           ·rcases f20 with f20|f20
            ·linarith only[f20,ak,ao,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11
            ·linarith only[f19,f22,ao,f8,hh10,hh11]
            ·rcases f20 with f20|f20
             ·linarith only[bad,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
       ·linarith only[bad,f10,f13,f19,f4,aj,f9,hh0,hh3,hh5]
       ·linarith only[aj,hh4]
       ·linarith only[bad,f10,f13,f4,aj,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,aj,hh3,hh5]
       ·linarith only[bad,f10,f13,f19,f4,aj,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f10,f13,f4,aj,f6,f9,hh0,hh3,hh4,hh5]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f13,f20,f4,aj,f6,f9,hh0,hh4,hh5]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[ak,hh8]
         ·linarith only[bad,f10,f20,f4,aj,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f10,f13,ak,f4,aj,f6,f9,hh3,hh4,hh5]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,aj,f6,f9,hh0,hh3,hh4,hh5]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,aj,f6,f9,hh0,hh3,hh4,hh5]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·rcases al with al|al|al
         ·linarith only[bad,f10,f13,f20,al,f4,aj,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,al,f4,aj,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,al,f4,aj,f6,f9,hh4,hh5]
   ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
    ·linarith only[ak,aj]
    ·linarith only[f13,f19,aj,f6,f7]
    ·linarith only[f14,ak,aj,f7]
    ·linarith only[f14,f19,ak,aj,f7]
    ·linarith only[f13,f19,ak,aj,f6,f7]
    ·linarith only[f13,f14,f19,ak,aj,f6,f7]
    ·rcases f20 with f20|f20
     ·linarith only[f20,ak]
     ·rcases al with al|al|al
      ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,ak,hh4]
     ·rcases f20 with f20|f20
      ·linarith only[f20,ak]
      ·linarith only[bad,f10,f11,f13,f20,f22,f4,aj,f5,f6,f9,hh4]
    ·rcases f20 with f20|f20
     ·linarith only[f20,ak]
     ·linarith only[bad,f10,f13,f20,f22,ak,f4,aj,f5,f6,f9]
    ·rcases f20 with f20|f20
     ·linarith only[f20,ak]
     ·rcases al with al|al|al
      ·linarith only[bad,f10,f13,f20,f22,ak,al,f4,aj,f9]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,aj,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f19,ak,f4,aj,f9]
    ·rcases f20 with f20|f20
     ·linarith only[f20,ak]
     ·rcases al with al|al|al
      ·rcases av with av|av|av|av|av
       ·linarith only[bad,f10,f13,f20,f22,av,al,f4,aj,f9]
       ·linarith only[av,ak]
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·linarith only[f11,ak,hh7]
        ·linarith only[bad,f10,f11,f13,f20,av,al,f4,aj,f9,hh7]
       ·linarith only[bad,f10,f19,av,ak,al,f4,aj,f5,f9]
       ·linarith only[bad,f10,f20,av,ak,al,f4,aj,f7,f9]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,ak,al,f4,f5,f9,hh0]
   ·rcases lt_or_ge (t+4*τ-y) (1) with hh3|hh3
    ·linarith only[bad,f10,f13,f14,f19,ak,f5,f6,f9,hh0,hh3]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
       ·linarith only[bad,f10,f13,f14,f19,ak,aj,f5,f9,hh0]
       ·linarith only[f13,f19,aj,f6,f7]
       ·linarith only[f14,f19,ao,aj,f7,hh5]
       ·linarith only[f14,f19,ao,aj,f7,hh5]
       ·linarith only[aj,hh3]
       ·linarith only[f13,f14,f19,ao,aj,f6,f7,hh5]
       ·linarith only[aj,hh4]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f13,f14,f19,ak,f5,f9,hh0,hh7]
        ·rcases f20 with f20|f20
         ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f14,f20,aj,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f10,f13,f14,f19,ak,ao,aj,f5,f6,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,ao,aj,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,ao,aj,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,ak,ao,aj,f5,f9,hh5]
      ·linarith only[ao,hh4,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f10,f13,f14,f19,f20,ak,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,ak,f5,f6,f9,hh0,hh3,hh4]
  ·rcases lt_or_ge (t+4*τ-y) (1) with hh2|hh2
   ·linarith only[bad,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh3|hh3
    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh4|hh4
     ·rcases aj with aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj|aj
      ·linarith only[bad,f10,f13,f14,f19,ao,aj,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,aj,f6,f7]
      ·linarith only[f14,f19,ao,aj,f7,hh4]
      ·linarith only[f14,f19,ao,aj,f7,hh4]
      ·linarith only[aj,hh2]
      ·linarith only[f13,f14,f19,ao,aj,f6,f7,hh4]
      ·linarith only[aj,hh3]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f14,f19,f22,ao,f4,aj,f6,f9,hh4,hh6]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f10,f13,f14,f20,aj,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f19,ao,f4,aj,f5,f6,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,ao,aj,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,ao,aj,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f19,f22,ao,f4,aj,f5,f9,hh4]
     ·linarith only[ao,hh3,hh4]
    ·rcases f20 with f20|f20
     ·linarith only[bad,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·rcases ak with ak|ak|ak
      ·rcases lt_or_ge a (1) with hh6|hh6
       ·linarith only[bad,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·rcases av with av|av|av|av|av
        ·linarith only[bad,f10,f13,f20,f22,av,f4,f9,hh0,hh3]
        ·linarith only[bad,f10,f13,f19,f22,av,f4,f9,hh0,hh6]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f10,f20,f22,av,f4,f6,f9,hh0,hh3,hh8]
        ·rcases lt_or_ge (t+4*τ-y) (2) with hh8|hh8
         ·linarith only[bad,f10,f19,f22,av,f4,f6,f9,hh0,hh6,hh8]
         ·rcases lt_or_ge t (1) with hh9|hh9
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·rcases lt_or_ge τ (1) with hh10|hh10
           ·linarith only[bad,f10,f20,f22,ak,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f10,f20,f22,av,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f10,f20,f22,av,ak,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f22,ak,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,ak,f5,f6,f9,hh0,hh2,hh3]
theorem KcR {j:ℕ} (lev:j=1) :
 kRE ⟨315536,1475712,0,315536,-1473349,0,1468000⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=a7 s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=a8 s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=a9 s div info lev
  by_cases ap:(1:ℤ)<=a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=ab s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=ai s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
