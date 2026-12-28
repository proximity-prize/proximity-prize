import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem a7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+6285350:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f7:0<=a:=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15:0<=(ucQ 1 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs <;> omega
 have f18:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f21:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f22:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f98:0<=(ucQ 1 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f102:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+6285350):=by clear * - bad64;omega
 rcases f19 with f19|f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·rcases lt_or_ge ρ (0) with hh1|hh1
  ·rcases f22 with f22|f22|f22
   ·linarith only[f19,f22]
   ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh1]
   ·linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1]
  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f7,f9,hh1]
private theorem a8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+3000268:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aC:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aC;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15:0<=(ucQ 1 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f18:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f21:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f22:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f25:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have f26:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ \/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear * - first;omega
 have f98:0<=(ucQ 1 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f102:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+3000268):=by clear * - bad64;omega
 rcases f19 with f19|f19
 ·rcases f25 with f25|f25
  ·rcases lt_or_ge H (0) with hh2|hh2
   ·rcases lt_or_ge t (0) with hh3|hh3
    ·linarith only[f13,f18,f6,f7,hh3]
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·linarith only[f25,f3,f4,f8,hh4,hh5]
      ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh5]
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f18,f3,f4,f6,hh4,hh5]
      ·rcases lt_or_ge (a/2) (2) with hh6|hh6
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh7|hh7
        ·rcases lt_or_ge ρ (-1) with hh8|hh8
         ·linarith only[f25,f3,f4,f8,hh6,hh8]
         ·linarith only[bad,f10,f13,f15,f19,f3,f4,f9,hh4,hh8]
        ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh7]
       ·rcases lt_or_ge t (2) with hh7|hh7
        ·linarith only[f13,f18,f3,f4,f6,hh6,hh7]
        ·rcases lt_or_ge (a/2) (3) with hh8|hh8
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh9|hh9
          ·rcases lt_or_ge ρ (-2) with hh10|hh10
           ·linarith only[f25,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f15,f19,f3,f6,f9,hh10,hh2,hh6,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh9]
         ·rcases lt_or_ge t (3) with hh9|hh9
          ·linarith only[f13,f18,f3,f4,f6,hh8,hh9]
          ·rcases f21 with f21|f21
           ·linarith only[f19,f21]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh11|hh11
            ·rcases f26 with f26|f26|f26|f26|f26|f26|f26
             ·linarith only[f26,hh11]
             ·linarith only[f19,f21,f26,f6,hh2,hh9]
             ·linarith only[f19,f26]
             ·linarith only[f26,f8]
             ·linarith only[f21,f26,hh11]
             ·linarith only[f19,f26,f6,hh2,hh9]
             ·linarith only[f26,hh2]
            ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh11]
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[bad,f10,f15,f18,f19,f25,f5,f6,f9,hh2,hh3]
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·linarith only[bad,f10,f15,f19,f25,f3,f4,f6,f9,hh3,hh4]
     ·rcases lt_or_ge ρ (-1) with hh5|hh5
      ·rcases f21 with f21|f21
       ·linarith only[f19,f21]
       ·rcases lt_or_ge (a/2) (2) with hh7|hh7
        ·linarith only[f25,f3,f4,f8,hh5,hh7]
        ·linarith only[bad,f10,f15,f19,f21,f3,f4,f9,hh2,hh7]
      ·linarith only[bad,f10,f15,f19,f3,f4,f9,hh2,hh4,hh5]
  ·linarith only[f19,f25]
 ·rcases f25 with f25|f25
  ·rcases lt_or_ge t (1) with hh2|hh2
   ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh3|hh3
    ·linarith only[f25,hh3]
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·linarith only[f13,f19,f25,f6,hh2,hh4]
     ·linarith only[bad,f10,f13,f16,f18,f25,f5,f7,f9,hh4]
   ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh3|hh3
    ·linarith only[f25,hh3]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases f17 with f17|f17|f17
      ·linarith only[bad,f10,f15,f17,f19,f5,f6,f9,hh2,hh3,hh4]
      ·linarith only[bad,f10,f13,f16,f17,f18,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f17,f18,f19,f4,f9,hh3]
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·rcases f22 with f22|f22|f22
       ·linarith only[f19,f22]
       ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh5]
       ·linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5]
      ·linarith only[bad,f10,f16,f18,f4,f5,f6,f9,hh2,hh4,hh5]
  ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]
private theorem a9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f7:0<=a:=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15:0<=(ucQ 1 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs <;> omega
 have f18:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f23:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear * - pol;omega
 have f25:0<= -a/\0<= -(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f26:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f98:0<=(ucQ 1 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aC:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have aD:0<= τ :=by exact s.ht
 have f102:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·rcases f20 with f20|f20|f20|f20
   ·linarith only[f19,f20]
   ·rcases lt_or_ge ρ (1) with hh3|hh3
    ·linarith only[f14,f19,f25,hh3]
    ·linarith only[bad,f10,f13,f14,f16,f18,f25,f5,f7,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·rcases f19 with f19|f19
  ·rcases f23 with f23|f23
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[aC,f13,f18,f25,hh3]
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[aC,aD,f13,f14,f18,hh4,hh5]
      ·rcases lt_or_ge (a/2) (2) with hh6|hh6
       ·linarith only[bad,f10,aC,f14,f15,f19,f26,f3,f4,f9,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f23,f26,f3,f4,f9,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f25,f26,f4,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f23,f25,f26,f4,f9]
  ·rcases f23 with f23|f23
   ·rcases f20 with f20|f20|f20|f20
    ·linarith only[f19,f20]
    ·rcases lt_or_ge H (2) with hh4|hh4
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·rcases lt_or_ge (a%2) (1) with hh6|hh6
       ·linarith only[bad,f10,f13,f15,f16,f18,f20,f25,f26,f9,hh6]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[aC,f13,f19,f23,hh5,hh7]
        ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh7]
      ·linarith only[bad,f10,aC,f15,f16,f18,f20,f26,f4,f9,hh4,hh5]
     ·linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh4]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·rcases lt_or_ge H (2) with hh3|hh3
    ·rcases lt_or_ge t (2) with hh4|hh4
     ·rcases lt_or_ge (a%2) (1) with hh5|hh5
      ·linarith only[bad,f10,f13,f15,f16,f18,f23,f25,f26,f9,hh5]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f15,f18,f19,f23,f26,f4,f9,hh3,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh6]
     ·linarith only[bad,f10,aC,f15,f16,f18,f23,f26,f4,f9,hh3,hh4]
    ·linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh3]
private theorem ab {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))-3972008:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15:0<=(ucQ 1 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f18:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<=a-1/\0<= -(a-1):=by clear * - sim;omega
 have f98:0<=(ucQ 1 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aD:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aC:0<= -τ \/0<= τ-2\/0<= -ρ \/0<= ρ-2\/0<=H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))-3972008):=by clear * - bad64;omega
 rcases f19 with f19|f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·rcases aC with aC|aC|aC|aC|aC
  ·linarith only[aC,f19]
  ·rcases f17 with f17|f17|f17
   ·linarith only[aC,f17]
   ·linarith only[bad,f10,f13,f14,f16,f17,f18,f4,f9]
   ·linarith only[bad,f10,aC,f13,f14,f17,f18,f4,f9]
  ·linarith only[aC,f14,f19,f21]
  ·linarith only[bad,f10,aC,f13,f14,f16,f18,f21,f4,f9]
  ·rcases lt_or_ge t (2) with hh2|hh2
   ·linarith only[aD,aC,f19,f21,hh2]
   ·linarith only[bad,f10,aD,f14,f15,f16,f18,f21,f4,f9,hh2]
private theorem ai {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have aI:=s.intt
 have mh:=s.mid (by decide)
 have aH:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aI;omega
 have f7:0<=a:=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15:0<=(ucQ 1 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 1 τ)-τ+1:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f18:0<=y/\0<=1-y:=by clear * - yl yh;omega
 have f19:0<= -τ \/0<= -y:=by clear * - yu;omega
 have f20:0<= τ-1\/0<= -(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have aG:=s.ht;clear * - do0 aG;omega
 have f21:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1\/0<= -(a%2)\/0<= -ρ-2/\0<=3*a-8*τ :=by clear * - pos d;omega
 have aD:0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<= -a:=by have aG:=s.ht;clear * - d e0 aG;omega
 have aC:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ :=by clear * - aH;omega
 have f98:0<=(ucQ 1 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have aF:0<= τ :=by exact s.ht
 have f102:0<=1-τ \/0<= τ-3\/0<=(ucQ 1 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-194787*(y)-1473349*(τ)+2777966*((ucQ 1 τ))+56593*(i)+221281*(m)-1001369*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge y (1) with hh0|hh0
 ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh1|hh1
  ·rcases lt_or_ge τ (1) with hh2|hh2
   ·linarith only[bad,f10,f13,f14,f15,f18,f5,f9,hh1,hh2]
   ·rcases lt_or_ge ρ (1) with hh3|hh3
    ·rcases f21 with f21|f21
     ·rcases f17 with f17|f17|f17
      ·linarith only[f17,f18,f21,hh1,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f17,f4,f9,hh0]
      ·linarith only[bad,f10,f13,f14,f17,f4,f9,hh0,hh2]
     ·rcases f23 with f23|f23|f23|f23
      ·linarith only[f23,hh2]
      ·rcases f17 with f17|f17|f17
       ·linarith only[f17,f18,f23,hh1,hh3]
       ·linarith only[bad,f10,f13,f16,f17,f23,f4,f9,hh0]
       ·linarith only[bad,f10,f13,f17,f23,f4,f9,hh0,hh2]
      ·linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f18,f23,f4,f9,hh1]
    ·linarith only[bad,f10,f13,f14,f16,f5,f7,f9,hh0,hh3]
  ·rcases f21 with f21|f21
   ·rcases f20 with f20|f20|f20
    ·rcases aC with aC|aC|aC
     ·linarith only[bad,f10,f13,f15,f20,aC,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,aC,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,aC,f4,f9,hh0,hh1]
    ·rcases aD with aD|aD|aD
     ·rcases aC with aC|aC|aC
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
     ·rcases aC with aC|aC|aC
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aD,aC,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f14,f15,f20,aD,f9,hh0,hh1]
    ·rcases lt_or_ge a (1) with hh4|hh4
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·rcases lt_or_ge τ (1) with hh6|hh6
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,f15,f21,aC,f4,f6,f9,hh0,hh5,hh6]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·linarith only[bad,f10,f15,f20,f3,f4,f6,f9,hh0,hh5,hh6,hh8]
         ·rcases lt_or_ge (ρ/2) (0) with hh9|hh9
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[aF,f12,f13,f18,f20,f6,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f21,f4,f6,f9,hh0,hh10,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,aF,f13,f15,aC,f4,f6,f9,hh0,hh5]
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,f13,f15,aC,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,aC,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,aC,f4,f9,hh0,hh1,hh6]
   ·rcases f20 with f20|f20|f20
    ·linarith only[bad,f10,f13,f15,f20,f21,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f13,f14,f15,f20,f21,f9,hh0,hh1]
    ·rcases lt_or_ge a (1) with hh4|hh4
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·rcases lt_or_ge τ (1) with hh6|hh6
       ·linarith only[bad,f10,f15,f20,f21,f4,f6,f9,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f4,f9,hh0,hh1,hh6]
 ·rcases lt_or_ge t (1) with hh1|hh1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·rcases f19 with f19|f19
   ·rcases f20 with f20|f20|f20
    ·linarith only[f19,f20]
    ·rcases aD with aD|aD|aD
     ·linarith only[bad,f10,f13,f15,f18,f19,f20,aD,f9]
     ·linarith only[f19,aD]
     ·linarith only[bad,f10,f14,f15,f18,f19,f20,aD,f6,f9,hh1]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (2) with hh4|hh4
     ·linarith only[bad,f10,f15,f19,f20,f5,f6,f9,hh0,hh1,hh4]
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·rcases lt_or_ge a (3) with hh7|hh7
        ·linarith only[aF,f20,hh5,hh7]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[f20,hh8]
         ·linarith only[bad,f10,f13,f15,f18,f19,f4,f9,hh8]
       ·linarith only[f12,hh5,hh6]
      ·linarith only[bad,f10,f15,f18,f19,f4,f6,f7,f9,hh1,hh5]
   ·linarith only[f19,hh0]
theorem K8y {j:ℕ} (lev:True) :
 kRE ⟨315536,1475712,0,-194787,-1473349,2777966,0⟩ ulU 1 5 j:=by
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
end ProofsBetaTapeOne70
section ProofsBetaTapeLater70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem aj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<=j) :
 0<=217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+6285350:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have aK:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aK;omega
 have f7:0<=a:=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have aJ:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f28:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have aI:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f32:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f33:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f34:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aF:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aC:0<=1-τ \/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<= -ρ-1\/0<= -y-1\/0<=y-2:=by have q0:=info.jet74 lev;clear * - q0;by_contra! bad;apply q0 <;> omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aG:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have aH:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+6285350):=by clear * - bad64;omega
 rcases f20 with f20|f20
 ·linarith only[bad,f10,f13,f14,f15,f20,f4,f9]
 ·rcases lt_or_ge (τ/2) (1) with hh1|hh1
  ·linarith only[f11,f20,hh1]
  ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh2|hh2
   ·rcases lt_or_ge ρ (1) with hh3|hh3
    ·rcases f17 with f17|f17|f17
     ·linarith only[aG,f14,f17,f20,hh2,hh3]
     ·rcases f23 with f23|f23|f23
      ·linarith only[f20,f23]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
     ·linarith only[bad,f10,f11,f13,f14,f17,f19,f4,f9,hh1]
    ·rcases lt_or_ge (τ/2) (2) with hh4|hh4
     ·linarith only[bad,f10,f11,f13,f15,f19,f5,f7,f9,hh3,hh4]
     ·rcases f17 with f17|f17|f17
      ·linarith only[f11,f17,hh4]
      ·rcases lt_or_ge (τ/2) (3) with hh6|hh6
       ·linarith only[f11,f17,hh6]
       ·rcases lt_or_ge (ρ/2) (1) with hh7|hh7
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh8|hh8
         ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
          ·linarith only[f20,aD]
          ·linarith only[f13,f20,aD,f6,f7]
          ·linarith only[bad,f10,f12,f13,f16,f19,aD,f5,f7,f9,hh7]
          ·linarith only[f12,f20,aD,f7,hh7]
          ·linarith only[bad,f10,f12,f13,f16,f19,aD,f5,f6,f7,f9,hh7]
          ·linarith only[bad,f10,f12,f13,f16,f19,aD,f5,f6,f7,f9,hh7]
          ·linarith only[bad,f10,f12,f13,f16,f19,aD,f4,f5,f6,f9,hh7]
          ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF
           ·linarith only[f20,aF]
           ·linarith only[f13,f20,aF,f6,f7]
           ·linarith only[f12,f13,f20,aI,aD,aF,f6,f7,hh7,hh8]
           ·linarith only[f12,f20,aF,f7,hh7]
           ·linarith only[f12,f13,f20,aI,aD,aF,f6,f7,hh7,hh8]
           ·linarith only[f12,f13,f20,aI,aD,aF,f6,f7,hh7,hh8]
           ·linarith only[bad,f10,f12,f13,f16,f19,aJ,aF,f4,f5,f6,f9,hh7]
           ·linarith only[bad,f10,f13,f14,f16,f20,aD,aF,f4,f5,f6,f9,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,aJ,aI,f4,f5,f6,f9,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f17,f19,f4,f5,f9,hh3]
   ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh3|hh3
    ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
     ·linarith only[f20,aD]
     ·linarith only[f13,f20,aD,f6,f7]
     ·linarith only[f11,aG,f19,aD,hh1,hh2]
     ·linarith only[f11,aG,f19,aD,hh1,hh2]
     ·linarith only[bad,f10,f11,aG,f13,f15,f19,aD,f5,f6,f9,hh1,hh2]
     ·linarith only[bad,f10,f11,aG,f13,f15,f19,aD,f5,f6,f9,hh1,hh2]
     ·linarith only[aJ,aI,aD,hh3]
     ·linarith only[bad,f10,f11,aG,f13,f15,f19,aI,aD,f5,f6,f9,hh1,hh2,hh3]
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·rcases lt_or_ge a (2) with hh5|hh5
      ·linarith only[bad,f10,f11,f15,f19,aJ,aI,f5,f6,f9,hh1,hh3,hh4,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[aH,f13,f20,f6,hh5,hh6]
       ·rcases f23 with f23|f23|f23
        ·linarith only[f20,f23]
        ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC|aC
         ·linarith only[f11,aC,hh1]
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[f11,aC,hh9]
          ·linarith only[bad,f10,f11,aG,f13,f16,f19,f23,f4,f9,hh2,hh9]
         ·linarith only[aH,aC,hh6]
         ·rcases f21 with f21|f21|f21|f21
          ·linarith only[f20,f21]
          ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f6,f9,aC]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f6,f9,aC,hh1]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f6,f9,aC,hh1]
         ·linarith only[bad,f10,aH,f15,f16,f19,f23,f4,f6,f9,aC,hh6]
         ·rcases lt_or_ge ρ (0) with hh9|hh9
          ·rcases f21 with f21|f21|f21|f21
           ·linarith only[f20,f21]
           ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f9,hh9]
           ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh9]
           ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh9]
          ·linarith only[bad,f10,aH,f13,f16,f19,aJ,aI,f4,f6,f9,hh3,hh6,hh9]
         ·linarith only[aC,hh4]
         ·rcases f21 with f21|f21|f21|f21
          ·linarith only[f20,f21]
          ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f9,aC]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,aC,hh1]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,aC,hh1]
         ·linarith only[f19,aC]
         ·linarith only[f19,aC]
        ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC|aC
         ·linarith only[f11,aC,hh1]
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[f11,aC,hh9]
          ·linarith only[bad,f10,f11,aG,f13,f16,f19,f23,f4,f9,hh2,hh9]
         ·linarith only[aH,aC,hh6]
         ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f6,f9,aC]
         ·linarith only[bad,f10,aH,f15,f16,f19,f23,f4,f6,f9,aC,hh6]
         ·rcases lt_or_ge ρ (0) with hh9|hh9
          ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f9,hh9]
          ·linarith only[bad,f10,aH,f13,f16,f19,aJ,aI,f4,f6,f9,hh3,hh6,hh9]
         ·linarith only[aC,hh4]
         ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f9,aC]
         ·linarith only[f19,aC]
         ·linarith only[f19,aC]
     ·linarith only[bad,f10,f13,f16,f19,aJ,aI,f4,f5,f6,f9,hh3,hh4]
private theorem ak {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<=j) :
 0<=217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+3000268:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aK:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aK;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f18:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f26:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have aH:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have aC:0<=t-2*(t/2)/\0<= -(t-2*(t/2)):=by clear * - te;omega
 have aI:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have aJ:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aG:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aF:0<=1-τ \/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<= -ρ-1\/0<= -y-1\/0<=y-2:=by have q0:=info.jet74 lev;clear * - q0;by_contra! bad;apply q0 <;> omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+3000268):=by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·rcases f20 with f20|f20
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge ρ (0) with hh3|hh3
    ·rcases lt_or_ge a (2) with hh4|hh4
     ·linarith only[f26,f8,hh3,hh4]
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[aC,hh5,hh6]
       ·rcases f22 with f22|f22
        ·linarith only[f20,f22]
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (2) with hh8|hh8
         ·linarith only[bad,f10,f15,f19,f20,f26,aC,aI,f4,f6,f9,hh6,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh9|hh9
          ·linarith only[aJ,hh8,hh9]
          ·rcases lt_or_ge (a/2) (2) with hh10|hh10
           ·linarith only[bad,f10,f15,f20,f26,f3,aC,f4,f6,f9,hh10,hh6]
           ·rcases lt_or_ge a (5) with hh11|hh11
            ·linarith only[bad,f10,f15,f20,f26,f3,aC,f6,f9,hh10,hh11,hh6]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12
             ·linarith only[f19,f20,f26,aH,hh11,hh12]
             ·rcases lt_or_ge a (7) with hh13|hh13
              ·linarith only[bad,f10,f13,f15,f20,aH,f4,f8,f9,hh12,hh13]
              ·rcases lt_or_ge (t/2) (2) with hh14|hh14
               ·linarith only[f13,f19,aC,f6,hh13,hh14]
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (2) with hh15|hh15
                ·linarith only[bad,f10,f15,f19,f20,f26,aC,aI,aJ,f4,f6,f9,hh14,hh15]
                ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (3) with hh16|hh16
                 ·linarith only[bad,f10,f15,f19,f20,f26,aH,aC,f4,f6,f9,hh14,hh16]
                 ·rcases lt_or_ge (a/2) (5) with hh17|hh17
                  ·linarith only[bad,f10,f13,f15,f20,f3,aH,f4,f8,f9,hh16,hh17]
                  ·rcases lt_or_ge (t/2) (3) with hh18|hh18
                   ·linarith only[bad,f10,f13,f15,f20,aH,aC,f4,f6,f8,f9,hh16,hh18]
                   ·linarith only[bad,f10,f13,f15,f20,f22,aC,f4,f6,f9,hh18]
    ·linarith only[bad,f10,f13,f15,f20,f5,f7,f9,hh3]
   ·linarith only[f20,f26]
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,f20,hh3]
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·rcases f21 with f21|f21|f21|f21
      ·linarith only[f20,f21]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[f11,f13,f20,f26,aC,f6,hh3,hh4,hh6]
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh7|hh7
        ·linarith only[f26,hh7]
        ·rcases lt_or_ge a (2) with hh8|hh8
         ·linarith only[f11,f26,hh3,hh4,hh8]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·linarith only[f3,f4,hh8,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh10|hh10
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh11|hh11
            ·rcases lt_or_ge τ (3) with hh12|hh12
             ·linarith only[f20,f26,aH,hh11,hh12,hh8]
             ·rcases lt_or_ge (τ/2) (2) with hh13|hh13
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f10,f11,f16,f20,f21,aH,f4,f9,hh11,hh13,hh4]
            ·linarith only[bad,f10,f11,f15,f19,f21,aH,f4,f9,hh10,hh11,hh3]
           ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF|aF|aF
            ·linarith only[f11,aF,hh3]
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[f11,aF,hh12]
             ·rcases f17 with f17|f17|f17
              ·linarith only[f11,f17,hh12]
              ·linarith only[bad,f10,f13,f16,f17,f19,f21,f4,f9,hh4]
              ·linarith only[bad,f10,f11,f13,f17,f19,f26,f4,f9,hh12]
            ·linarith only[aC,aF,hh6]
            ·rcases lt_or_ge (t/2) (2) with hh12|hh12
             ·linarith only[aC,aF,hh12]
             ·linarith only[bad,f10,f13,f15,f16,f19,f21,aC,f4,f6,f9,hh12]
            ·linarith only[bad,f10,f15,f16,f20,f3,aC,f6,f9,aF,hh10,hh6,hh9]
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·linarith only[f19,f3,f4,aF,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh13|hh13
              ·rcases lt_or_ge (t+4*τ-y) (11) with hh14|hh14
               ·linarith only[f20,f21,f3,aH,f4,f6,hh12,hh13,hh14]
               ·rcases lt_or_ge H (1) with hh15|hh15
                ·rcases lt_or_ge t (3) with hh16|hh16
                 ·rcases lt_or_ge τ (3) with hh17|hh17
                  ·linarith only[f20,f21,f3,aH,f4,hh12,hh13,hh15,hh17]
                  ·rcases lt_or_ge (τ/2) (2) with hh18|hh18
                   ·linarith only[f11,hh17,hh18]
                   ·linarith only[f11,f20,f21,f6,hh16,hh18,hh4]
                 ·rcases lt_or_ge ρ (0) with hh17|hh17
                  ·linarith only[f20,f21,aH,hh13,hh15,hh17]
                  ·rcases f17 with f17|f17|f17
                   ·linarith only[bad,f10,f13,f16,f17,f19,f4,f6,f9,hh16,hh17]
                   ·linarith only[bad,f10,f13,f16,f17,f19,f21,f4,f9,hh4]
                   ·linarith only[bad,f10,f13,f17,f19,f26,f3,f4,f9,hh12,hh17]
                ·linarith only[bad,f10,f15,f16,f19,f21,f3,f4,f9,hh12,hh15]
              ·rcases lt_or_ge t (3) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f15,f19,aH,f4,f6,f9,hh13,hh14,hh3]
               ·rcases lt_or_ge (t/2) (2) with hh15|hh15
                ·linarith only[aC,hh14,hh15]
                ·linarith only[bad,f10,f13,f15,f16,f19,f21,aC,f4,f6,f9,hh15]
            ·linarith only[aF,hh4]
            ·rcases lt_or_ge t (4) with hh12|hh12
             ·linarith only[f11,f20,f21,f6,aF,hh12,hh3]
             ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f6,f9,hh12]
            ·linarith only[f19,aF]
            ·linarith only[f19,aF]
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·linarith only[f11,f13,f20,f21,f6,hh3,hh4,hh6]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f6,f9,hh3,hh6]
      ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh3,hh4]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh5|hh5
      ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
       ·linarith only[f20,aD]
       ·linarith only[aD,hh0]
       ·linarith only[f11,aD,f7,hh3,hh4]
       ·linarith only[f20,aD,f7,hh4]
       ·linarith only[f11,f19,aD,hh0,hh3]
       ·linarith only[f11,aD,f7,hh0,hh3,hh4]
       ·linarith only[aJ,aD,hh5]
       ·rcases aG with aG|aG|aG|aG|aG|aG|aG|aG
        ·linarith only[f20,aG]
        ·linarith only[aG,hh0]
        ·linarith only[f20,aI,aG,aD,f7,hh0,hh4,hh5]
        ·linarith only[f20,aG,f7,hh4]
        ·linarith only[f20,aI,aG,aD,f7,hh0,hh4,hh5]
        ·linarith only[f20,aI,aG,aD,f7,hh0,hh4,hh5]
        ·linarith only[aI,aG,aD,hh5]
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·linarith only[f11,f20,aG,aD,f7,hh0,hh4,hh5,hh8]
         ·rcases f17 with f17|f17|f17
          ·linarith only[f11,f17,hh8]
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·linarith only[f11,f17,hh10]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh11|hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh12|hh12
             ·rcases f18 with f18|f18|f18
              ·linarith only[f18,f20,f26,aG,aD,f7,hh0,hh12]
              ·rcases lt_or_ge (τ/2) (5) with hh14|hh14
               ·linarith only[f11,f18,hh14]
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (-7) with hh15|hh15
                ·linarith only[bad,f10,f13,f16,f20,f26,f4,aG,f5,f6,f9,hh15]
                ·rcases f21 with f21|f21|f21|f21
                 ·linarith only[f20,f21]
                 ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-3) with hh17|hh17
                  ·linarith only[aD,hh15,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f19,f21,aI,aJ,f4,f6,f9,hh14,hh17]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f4,f7,f9,hh14]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f4,f7,f9,hh14]
              ·linarith only[bad,f10,f11,f13,f18,f19,f26,f4,f9,hh10]
             ·rcases f18 with f18|f18|f18
              ·linarith only[bad,f10,f16,f18,f20,f26,aH,aI,aJ,f4,f6,f9,hh11,hh12]
              ·rcases f21 with f21|f21|f21|f21
               ·linarith only[f20,f21]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,aI,aJ,f4,f6,f9,hh12]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,aI,aJ,f4,f6,f9,hh12]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,aI,aJ,f4,f6,f9,hh12]
              ·linarith only[bad,f10,f11,f13,f18,f19,f26,f4,f9,hh10]
            ·rcases lt_or_ge t (1) with hh12|hh12
             ·linarith only[bad,f10,f11,f13,f16,f19,aH,f4,f6,f9,hh10,hh11,hh12]
             ·rcases lt_or_ge (t/2) (1) with hh13|hh13
              ·linarith only[aC,hh12,hh13]
              ·rcases f21 with f21|f21|f21|f21
               ·linarith only[f20,f21]
               ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh15|hh15
                ·linarith only[bad,f10,f11,f16,f19,f21,aC,f4,f6,f9,hh10,hh13,hh15]
                ·rcases lt_or_ge a (4) with hh16|hh16
                 ·linarith only[bad,f10,f11,f16,f19,f21,aC,f4,f6,f9,hh10,hh13,hh16]
                 ·rcases lt_or_ge (a/2) (2) with hh17|hh17
                  ·linarith only[f3,f4,hh16,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f19,f21,f3,f4,f9,hh10,hh17]
               ·linarith only[bad,f10,f11,f13,f16,f19,f21,aC,f4,f6,f9,hh10,hh13]
               ·linarith only[bad,f10,f11,f13,f16,f19,f21,aC,f4,f6,f9,hh10,hh13]
          ·linarith only[bad,f10,f13,f17,f19,f26,f4,f5,f9,hh4]
      ·rcases lt_or_ge t (1) with hh6|hh6
       ·linarith only[bad,f10,f11,f13,f15,f19,aI,aJ,f4,f6,f9,hh3,hh5,hh6]
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·linarith only[aC,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f19,aC,aI,aJ,f4,f6,f9,hh4,hh5,hh7]
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·linarith only[f20,f26,aC,f6,f7,hh3]
    ·linarith only[bad,f10,f14,f15,f16,f19,f26,aC,f4,f6,f9,hh3]
private theorem al {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<=j) :
 0<=217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have aH:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aH;omega
 have f7:0<=a:=by clear * - ha;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f13:0<=H:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f17:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26:0<= -a/\0<= -(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have aD:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have aF:0<=t-2*(t/2)/\0<= -(t-2*(t/2)):=by clear * - te;omega
 have f97:0<=1-τ \/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<= -ρ-1\/0<= -y-1\/0<=y-2:=by have q0:=info.jet74 lev;clear * - q0;by_contra! bad;apply q0 <;> omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aC:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aG:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f13,f14,f15,f20,f26,f5,f9]
  ·rcases f21 with f21|f21|f21|f21
   ·linarith only[f20,f21]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[aC,f20,hh3]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·linarith only[f13,f20,aF,f6,f7,hh4]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,aF,f5,f6,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f4,f7,f9]
 ·rcases f20 with f20|f20
  ·rcases lt_or_ge t (1) with hh2|hh2
   ·linarith only[f13,f19,f26,f6,hh2]
   ·rcases f22 with f22|f22
    ·linarith only[f20,f22]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·linarith only[aF,hh2,hh4]
     ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh5|hh5
      ·linarith only[bad,f10,f15,f19,f20,f22,aD,aF,f4,f6,f9,hh4,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh6|hh6
       ·linarith only[bad,f10,aG,f14,f15,f19,f20,aD,aF,f4,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,aG,f13,f15,f20,f22,aD,f4,f9,hh6]
  ·rcases f21 with f21|f21|f21|f21
   ·linarith only[f20,f21]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[aC,f20,hh3]
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·linarith only[f13,f20,f26,aF,f6,hh5]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f14,f15,f19,aD,f3,aF,f4,f6,f9,hh4,hh5,hh6]
       ·rcases f17 with f17|f17|f17
        ·linarith only[bad,f10,f16,f17,f19,aD,f3,aF,f4,f6,f9,hh4,hh5,hh6]
        ·linarith only[bad,f10,f14,f16,f17,f19,aD,f3,aF,f4,f6,f9,hh4,hh5]
        ·linarith only[bad,f10,f13,f14,f17,f19,f26,aD,f4,f9,hh6]
     ·rcases lt_or_ge t (3) with hh5|hh5
      ·rcases lt_or_ge t (2) with hh6|hh6
       ·linarith only[f13,f20,f3,f4,f6,hh4,hh6]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[aC,f20,f21,f6,hh3,hh5,hh7]
        ·rcases f17 with f17|f17|f17
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[bad,f10,aC,f13,f16,f19,aD,f3,f6,f9,hh4,hh6,hh7,hh9]
          ·linarith only[aC,f17,hh9]
         ·rcases lt_or_ge (τ/2) (3) with hh9|hh9
          ·linarith only[aC,f17,hh9]
          ·linarith only[bad,f10,aC,f13,f16,f19,f21,aD,f3,f6,f9,hh4,hh5,hh9]
         ·linarith only[bad,f10,f13,f14,f17,f20,aD,f3,f6,f9,hh4,hh5,hh7]
      ·rcases lt_or_ge (t/2) (2) with hh6|hh6
       ·linarith only[aF,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,aD,aF,f4,f6,f9,hh6]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[aC,f20,hh3]
    ·linarith only[bad,f10,aC,f13,f15,f19,f21,f26,aD,f4,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,aD,f4,f9]
private theorem am {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<=j) :
 0<=217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))-3972008:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aF:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aF;omega
 have f8:0<= τ :=by clear * - ht;omega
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
 have f25:0<=t-2*(t/2)/\0<= -(t-2*(t/2)):=by clear * - te;omega
 have f97:0<=1-τ \/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<= -ρ-1\/0<= -y-1\/0<=y-2:=by have q0:=info.jet74 lev;clear * - q0;by_contra! bad;apply q0 <;> omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aD:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have aC:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))-3972008):=by clear * - bad64;omega
 rcases lt_or_ge t (1) with hh0|hh0
 ·linarith only[f13,f19,f22,f6,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f14,f15,f20,f22,f4,f6,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·linarith only[f25,hh0,hh3]
    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh4|hh4
     ·rcases lt_or_ge ρ (2) with hh5|hh5
      ·linarith only[f11,f14,f22,hh2,hh5]
      ·rcases aC with aC|aC|aC
       ·linarith only[bad,f10,aC,f16,f19,f22,f25,f4,f6,f9,hh3,hh5]
       ·linarith only[bad,f10,aC,f14,f16,f19,f22,f25,f4,f6,f9,hh3]
       ·linarith only[bad,f10,aC,f13,f14,f19,f22,f4,f9,hh5]
     ·linarith only[bad,f10,f11,aD,f15,f19,f22,f25,f4,f6,f9,hh2,hh3,hh4]
private theorem ao {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<=j) :
 0<=217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aK:=s.intt
 have mh:=s.mid (by decide)
 have aI:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aK;omega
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
 have f17:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f18:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - yl yh;omega
 have f20:0<= -τ \/0<= -y:=by clear * - yu;omega
 have f22:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f24:0<= -τ \/0<=(8*a+20*ρ-8*τ)-1\/0<= -(a%2)\/0<= -ρ-2/\0<=3*a-8*τ :=by clear * - pos d;omega
 have aF:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ :=by clear * - aI;omega
 have aG:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have aD:0<=t-2*(t/2)/\0<= -(t-2*(t/2)):=by clear * - te;omega
 have aH:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have aJ:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aC:0<=1-τ \/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<= -ρ-1\/0<= -y-1\/0<=y-2:=by have q0:=info.jet74 lev;clear * - q0;by_contra! bad;apply q0 <;> omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f113:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-265763*(y)-2259784*(τ)+2984468*((ucQ 2 τ))+56593*(i)+221281*(m)-1001369*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge y (1) with hh0|hh0
 ·rcases f22 with f22|f22
  ·rcases lt_or_ge a (1) with hh2|hh2
   ·rcases lt_or_ge (t+4*τ-y) (1) with hh3|hh3
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·rcases lt_or_ge τ (2) with hh7|hh7
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·linarith only[f19,aG,f7,hh6,hh8,hh9]
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f11,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f11,f17,hh10]
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·linarith only[f11,f17,hh12]
             ·rcases lt_or_ge ρ (3) with hh13|hh13
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·rcases lt_or_ge (τ/2) (4) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh14]
               ·rcases f18 with f18|f18|f18
                ·linarith only[f11,f18,hh14]
                ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh14]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,aG,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,aG,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·linarith only[aD,hh3,hh4]
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh5|hh5
      ·linarith only[bad,f10,f15,f16,f22,aD,f4,f6,f9,hh0,hh4,hh5]
      ·rcases aF with aF|aF|aF
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[bad,f10,f13,f15,aF,aD,f4,f6,f9,aC,hh0,hh4]
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·linarith only[f11,aC,hh8]
         ·rcases f17 with f17|f17|f17
          ·linarith only[f11,f17,hh8]
          ·linarith only[bad,f10,f13,f16,f17,aF,aD,f4,f6,f9,hh0,hh4]
          ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh8]
        ·linarith only[aD,aC,hh4]
        ·rcases lt_or_ge (t/2) (2) with hh8|hh8
         ·linarith only[aD,aC,hh8]
         ·linarith only[bad,f10,f13,f15,f16,aF,aD,f4,f6,f9,hh0,hh8]
        ·rcases lt_or_ge t (3) with hh8|hh8
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·linarith only[bad,f10,f14,f15,f16,f3,aD,f4,f6,f9,hh0,hh4,hh9]
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh10|hh10
           ·rcases lt_or_ge H (2) with hh11|hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh12|hh12
             ·rcases f17 with f17|f17|f17
              ·linarith only[f17,f19,f22,aD,aH,f6,hh11,hh12,hh4]
              ·linarith only[bad,f10,f13,f16,f17,aF,aD,f4,f6,f9,hh0,hh4]
              ·linarith only[bad,f10,f13,f14,f17,aD,aH,f4,f6,f9,hh0,hh12,hh4]
             ·rcases lt_or_ge (t+4*τ-y) (13) with hh13|hh13
              ·linarith only[aF,aD,f6,hh10,hh11,hh13,hh4]
              ·rcases lt_or_ge ρ (1) with hh14|hh14
               ·linarith only[f19,aF,hh10,hh11,hh14]
               ·linarith only[bad,f10,f13,f16,aD,aH,f4,f6,f9,hh0,hh12,hh14,hh4]
            ·linarith only[bad,f10,f14,f15,f16,f19,f3,f6,f9,hh11,hh8,hh9]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh11|hh11
            ·linarith only[aG,hh10,hh11]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (1) with hh12|hh12
             ·linarith only[aG,aD,aH,hh11,hh12,hh4]
             ·rcases lt_or_ge (t+4*τ-y) (8) with hh13|hh13
              ·linarith only[bad,f10,f15,aF,aD,f4,f6,f9,aC,hh0,hh13,hh4]
              ·linarith only[bad,f10,f15,aG,aD,f4,f6,f9,aC,hh0,hh11,hh13,hh4]
         ·linarith only[bad,f10,f15,f16,aF,f4,f6,f9,aC,hh0,hh8]
        ·rcases lt_or_ge (t/2) (2) with hh8|hh8
         ·linarith only[f13,aD,f6,aC,hh8]
         ·linarith only[bad,f10,f13,f15,f16,aF,aD,f4,f6,f9,hh0,hh8]
        ·rcases f17 with f17|f17|f17
         ·linarith only[bad,f10,f13,f16,f17,aD,f4,f6,f9,aC,hh0,hh4]
         ·linarith only[bad,f10,f13,f16,f17,aF,aD,f4,f6,f9,hh0,hh4]
         ·linarith only[bad,f10,f13,f14,f17,f4,f6,f9,aC,hh0,hh3]
        ·linarith only[bad,f10,f13,f15,f16,f19,aF,f4,f9,aC]
        ·linarith only[f19,aC]
        ·linarith only[f19,aC]
       ·rcases lt_or_ge (a/2) (2) with hh7|hh7
        ·linarith only[bad,f10,f15,f3,aF,aD,f4,f6,f8,f9,hh0,hh4,hh7]
        ·linarith only[bad,f10,f13,f15,f22,f3,aF,f4,f9,hh0,hh7]
       ·linarith only[bad,f10,f13,f15,aF,aD,f4,f6,f8,f9,hh0,hh4]
  ·rcases lt_or_ge a (1) with hh2|hh2
   ·rcases lt_or_ge (t+4*τ-y) (1) with hh3|hh3
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·rcases lt_or_ge τ (2) with hh7|hh7
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·linarith only[f19,aG,f7,hh6,hh8,hh9]
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f11,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f11,f17,hh10]
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·linarith only[f11,f17,hh12]
             ·rcases lt_or_ge ρ (3) with hh13|hh13
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·rcases lt_or_ge (τ/2) (4) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh14]
               ·rcases f18 with f18|f18|f18
                ·linarith only[f11,f18,hh14]
                ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh14]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,aG,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,aG,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·rcases f24 with f24|f24|f24|f24
     ·linarith only[bad,f10,f13,f15,f22,f24,f4,f6,f9,hh0,hh3]
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·linarith only[aD,hh3,hh5]
      ·rcases lt_or_ge a (2) with hh6|hh6
       ·linarith only[bad,f10,f15,f16,f24,aD,f4,f6,f9,hh0,hh5,hh6]
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[f3,f4,hh6,hh7]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[f24,hh8]
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[bad,f10,f13,f15,f22,aD,f4,f6,f9,aC,hh0,hh5]
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f11,aC,hh10]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f11,f17,hh10]
            ·linarith only[bad,f10,f13,f16,f17,f22,aD,f4,f6,f9,hh0,hh5]
            ·linarith only[bad,f10,f11,f13,f17,f24,f4,f9,hh0,hh10]
          ·linarith only[aD,aC,hh5]
          ·rcases lt_or_ge (a/2) (3) with hh10|hh10
           ·linarith only[bad,f10,f15,f16,f22,f3,f4,f6,f9,aC,hh0,hh10]
           ·linarith only[bad,f10,f13,f15,f16,f22,f3,f4,f9,hh0,hh10]
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh10|hh10
           ·rcases lt_or_ge H (2) with hh11|hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh12|hh12
             ·rcases f17 with f17|f17|f17
              ·linarith only[f17,f19,f24,aD,aH,f6,hh11,hh12,hh5]
              ·linarith only[bad,f10,f13,f16,f17,f22,aD,f4,f6,f9,hh0,hh5]
              ·linarith only[bad,f10,f13,f17,f24,aD,aH,f4,f6,f9,hh0,hh12,hh5]
             ·rcases lt_or_ge (t+4*τ-y) (13) with hh13|hh13
              ·linarith only[f22,aD,f6,hh0,hh10,hh11,hh13,hh5]
              ·rcases lt_or_ge ρ (1) with hh14|hh14
               ·linarith only[f19,f22,hh10,hh11,hh14]
               ·linarith only[bad,f10,f13,f16,aD,aH,f4,f6,f9,hh0,hh12,hh14,hh5]
            ·linarith only[bad,f10,f16,f19,f3,f4,f9,hh10,hh11,hh7,hh8]
           ·rcases lt_or_ge (a/2) (2) with hh11|hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh12|hh12
             ·linarith only[aG,hh10,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (1) with hh13|hh13
              ·linarith only[aG,aD,aH,hh12,hh13,hh5]
              ·rcases lt_or_ge (t+4*τ-y) (8) with hh14|hh14
               ·linarith only[bad,f10,f15,f22,f3,aD,f4,f6,f9,hh0,hh11,hh14,hh5]
               ·linarith only[bad,f10,f15,f3,aG,aD,f4,f6,f9,hh0,hh11,hh12,hh14,hh5]
            ·linarith only[f19,f3,f4,aC,hh11]
          ·rcases lt_or_ge t (3) with hh10|hh10
           ·linarith only[f13,f6,aC,hh10]
           ·rcases lt_or_ge (t/2) (2) with hh11|hh11
            ·linarith only[aD,hh10,hh11]
            ·linarith only[bad,f10,f13,f15,f16,f22,aD,f4,f6,f9,hh0,hh11]
          ·rcases f17 with f17|f17|f17
           ·linarith only[bad,f10,f13,f16,f17,f3,aD,f6,f9,aC,hh0,hh5,hh7]
           ·linarith only[bad,f10,f13,f16,f17,f22,aD,f4,f6,f9,hh0,hh5]
           ·linarith only[bad,f10,f13,f17,f24,f3,f4,f9,aC,hh0,hh7]
          ·linarith only[bad,f10,f13,f15,f16,f22,f4,f9,aC,hh0]
          ·linarith only[f19,aC]
          ·linarith only[f19,aC]
     ·rcases lt_or_ge (a/2) (1) with hh5|hh5
      ·linarith only[f24,f3,hh2,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[aD,hh3,hh6]
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[bad,f10,f13,f15,f22,f24,aD,f6,f9,aC,hh0,hh6]
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·linarith only[f11,aC,hh8]
         ·linarith only[bad,f10,f11,f13,f16,f22,f24,aD,f6,f9,hh0,hh6,hh8]
        ·linarith only[aD,aC,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f6,f9,aC,hh0]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[bad,f10,f15,f16,f22,f24,aD,f6,f9,hh0,hh6,hh8]
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·linarith only[bad,f10,f14,f15,f16,f24,aD,f6,f9,hh0,hh6,hh9]
          ·rcases lt_or_ge (a/2) (2) with hh10|hh10
           ·linarith only[f24,f3,hh10,hh9]
           ·linarith only[f19,f3,f4,aC,hh10]
        ·rcases lt_or_ge (a/2) (3) with hh8|hh8
         ·linarith only[f24,f3,aC,hh0,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f22,f24,f3,f9,hh0,hh8]
        ·linarith only[bad,f10,f13,f16,f22,f24,aD,f6,f9,aC,hh0,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f9,aC,hh0]
        ·linarith only[f19,aC]
        ·linarith only[f19,aC]
     ·linarith only[bad,f10,f13,f15,f16,f22,f24,f4,f9,hh0]
 ·rcases lt_or_ge t (1) with hh1|hh1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·rcases f20 with f20|f20
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·linarith only[aD,hh1,hh3]
    ·rcases aF with aF|aF|aF
     ·linarith only[bad,f10,f13,f15,f19,f20,aF,aD,f4,f6,f9,hh3]
     ·rcases lt_or_ge (a/2) (2) with hh5|hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh6|hh6
       ·linarith only[bad,f10,f14,f15,f20,aD,aH,aJ,f4,f6,f9,hh0,hh3,hh6]
       ·rcases lt_or_ge (ρ/2) (0) with hh7|hh7
        ·rcases lt_or_ge a (3) with hh8|hh8
         ·linarith only[f12,f14,f8,hh7,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh9|hh9
          ·linarith only[f14,f20,aG,hh0,hh8,hh9]
          ·linarith only[bad,f10,f13,f15,f19,f3,aG,f4,f8,f9,hh5,hh9]
        ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh7]
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·linarith only[f13,f3,f4,f6,hh0,hh5,hh6]
       ·rcases lt_or_ge (t/2) (2) with hh7|hh7
        ·linarith only[aD,hh6,hh7]
        ·rcases lt_or_ge ρ (-2) with hh8|hh8
         ·rcases lt_or_ge (ρ/2) (-1) with hh9|hh9
          ·rcases lt_or_ge (a/2) (4) with hh10|hh10
           ·linarith only[f14,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,f8,f9,hh10]
          ·linarith only[f12,hh8,hh9]
         ·linarith only[bad,f10,f13,f15,f19,f20,f3,aD,f6,f9,hh5,hh7,hh8]
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh6|hh6
       ·linarith only[f12,f14,f20,aG,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,aF,aG,f4,f8,f9,hh6]
      ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh5]
   ·linarith only[f20,hh0]
theorem K8z {j:ℕ} (lev:2<=j) :
 kRE ⟨217232,2262144,0,-265763,-2259784,2984468,0⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=aj s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=ak s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=al s div info lev
  by_cases ap:(1:ℤ)<=a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=am s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=ao s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeLater70
section ProofsBetaTapeFirst70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem aq {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0<=319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+6285350:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aJ:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have aH:=info.floor.first lev
 unfold zz at aH
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aJ;omega
 have f7:0<=a:=by clear * - ha;omega
 have f8:0<= τ :=by clear * - ht;omega
 have f9:0<=i:=by clear * - hn;omega
 have f10:0<=m:=by clear * - mn;omega
 have f11:0<= τ-2*(τ/2)/\0<= -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13:0<=H+1:=by clear * - mh;omega
 have f14:0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15:0<=(ucQ 2 τ):=by unfold ucQ;split_ifs <;> omega
 have f16:0<=(ucQ 2 τ)-τ+2:=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f25:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have aI:0<= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - aH;omega
 have aG:0<= φ+1:=by clear * - aH;omega
 have f34:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aC:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<= φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aF:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+6285350):=by clear * - bad64;omega
 rcases lt_or_ge (ρ/2) (0) with hh0|hh0
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh1|hh1
  ·rcases f20 with f20|f20
   ·linarith only[f14,f19,f20,f25,f7,hh1]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,aG,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f12,f14,f15,f20,f23,f25,aG,f4,f9,hh0,hh1]
  ·rcases f20 with f20|f20
   ·rcases f22 with f22|f22
    ·linarith only[f20,f22]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,aI,f4,f9,hh1]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f15,f16,f20,f23,aG,f4,f9,hh0]
    ·linarith only[bad,f10,f12,f14,f15,f19,f20,f23,aI,f4,f9,hh0,hh1]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f12,f13,f15,f19,f20,aG,f5,f7,f9,hh0]
  ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
   ·linarith only[f20,aD]
   ·linarith only[f13,f20,aD,f6,f7]
   ·linarith only[bad,f10,f12,f13,f15,f20,aG,aD,f5,f7,f9,hh0]
   ·linarith only[f12,f20,aD,f7,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,aG,aD,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f20,aG,aD,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,aG,aD,f4,f5,f9,hh0]
   ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh3|hh3
    ·rcases lt_or_ge τ (2) with hh4|hh4
     ·linarith only[bad,f10,f12,f13,f15,f20,aG,f5,f7,f9,hh0,hh4]
     ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
      ·linarith only[f20,aC]
      ·linarith only[f13,f20,aC,f6,f7]
      ·linarith only[f14,aC,f7,hh4]
      ·linarith only[f14,f20,aC,f7,hh4]
      ·linarith only[f13,f19,aC,f6,f7,hh4]
      ·linarith only[f13,f14,f20,aC,f6,f7,hh4]
      ·linarith only[aC,hh3]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh6|hh6
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f20,f23,aD,f4,aC,f9,hh6,hh7]
         ·linarith only[bad,f10,f14,f16,f20,f23,aD,f4,aC,f9,hh6,hh7]
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,f4,aC,f5,f9,hh7]
         ·linarith only[bad,f10,f13,f14,f16,f19,f23,aC,f5,f9,hh7]
       ·rcases lt_or_ge H (0) with hh7|hh7
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[bad,f10,f13,f15,f19,f25,aG,f5,f6,f9,hh4,hh6,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,aC,f6,f9,hh0,hh6,hh8]
        ·linarith only[bad,f10,f12,f15,f19,f25,f4,aC,f9,hh0,hh4,hh6,hh7]
      ·rcases lt_or_ge φ (1) with hh6|hh6
       ·linarith only[bad,f10,f12,f13,f15,f19,f4,aC,f6,f9,hh0,hh4,hh6]
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh7|hh7
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·rcases f23 with f23|f23|f23
          ·linarith only[f20,f23]
          ·linarith only[bad,f10,f13,f16,f20,f23,aD,f4,aC,f6,f9,hh7,hh8]
          ·linarith only[bad,f10,f14,f16,f20,f23,aD,f4,aC,f6,f9,hh7,hh8]
         ·rcases aF with aF|aF|aF
          ·linarith only[bad,f10,aF,f13,f16,f20,f5,f7,f9,hh6,hh8]
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·linarith only[aF,f11,hh10]
           ·rcases lt_or_ge (ρ/2) (1) with hh11|hh11
            ·rcases f23 with f23|f23|f23
             ·linarith only[f20,f23]
             ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,aC,f6,f9,hh10,hh11]
             ·linarith only[bad,f10,f11,f12,f14,f16,f20,f23,f4,aC,f6,f9,hh10,hh11]
            ·rcases lt_or_ge τ (7) with hh12|hh12
             ·linarith only[bad,f10,f12,f13,f16,f20,aC,f5,f6,f7,f9,hh11,hh12]
             ·rcases f23 with f23|f23|f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f16,f20,f23,f4,aC,f5,f6,f9,hh8]
              ·linarith only[bad,f10,f13,f14,f16,f20,f23,aC,f5,f6,f9,hh12]
          ·linarith only[bad,f10,aF,f13,f14,f20,f4,f9,hh6]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[bad,f10,f13,f15,f19,f25,f5,f6,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f6,f9,hh0,hh6,hh7,hh8]
    ·linarith only[bad,f10,f12,f13,f15,f19,aI,aD,f4,f5,f9,hh0,hh3]
private theorem av {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0<=319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+3000268:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aQ:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have aO:=info.floor.first lev
 unfold zz at aO
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aQ;omega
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
 have f17:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by unfold ucQ;split_ifs <;> omega
 have f19:0<=y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20:0<= -τ /\0<= -y\/0<= τ-1/\0<=y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21:0<= -τ \/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23:0<= -τ \/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have aK:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ \/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear * - first;omega
 have aH:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have aP:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have aN:0<= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - aO;omega
 have aI:0<= φ+1:=by clear * - aO;omega
 have aL:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0<= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have aM:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f39:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f40:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aC:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aG:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aF:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<= φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<= φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have f104:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aJ:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+3000268):=by clear * - bad64;omega
 rcases lt_or_ge ρ (0) with hh0|hh0
 ·rcases f26 with f26|f26
  ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2
   ·rcases lt_or_ge a (2) with hh3|hh3
    ·linarith only[f26,f8,hh0,hh3]
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·rcases f20 with f20|f20
      ·rcases lt_or_ge (a/2) (1) with hh6|hh6
       ·linarith only[f3,f4,hh3,hh6]
       ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (1) with hh7|hh7
        ·linarith only[bad,f10,f15,f19,f20,f26,f3,aI,aL,f6,f9,hh4,hh6,hh7]
        ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (1) with hh8|hh8
         ·linarith only[aM,hh4,hh7,hh8]
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·linarith only[bad,f10,f15,f20,f26,f3,aI,f6,f9,hh4,hh6,hh9]
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh10|hh10
           ·linarith only[f19,f20,f26,aH,hh10,hh9]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[bad,f10,f13,f15,f20,aH,aP,aI,f4,f6,f8,f9,hh10,hh11]
            ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (2) with hh12|hh12
             ·linarith only[bad,f10,f15,f19,f20,f26,aP,aN,aL,aM,f4,f6,f9,hh10,hh11,hh12]
             ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh13|hh13
              ·rcases lt_or_ge φ (2) with hh14|hh14
               ·rcases lt_or_ge ρ (-2) with hh15|hh15
                ·rcases f24 with f24|f24
                 ·rcases aK with aK|aK|aK|aK|aK|aK|aK
                  ·linarith only[aK,hh13]
                  ·linarith only[f24,aK,f8,hh15]
                  ·linarith only[f20,aK]
                  ·linarith only[aK,f8]
                  ·linarith only[f24,aK,hh13]
                  ·linarith only[f26,aK,f8,hh15]
                  ·linarith only[bad,f10,f15,f19,f20,f26,aK,aI,f4,f9]
                 ·linarith only[bad,f10,f15,f19,f24,f26,aI,f4,f8,f9,hh15]
                ·rcases lt_or_ge a (5) with hh16|hh16
                 ·rcases lt_or_ge (a/2) (2) with hh17|hh17
                  ·linarith only[bad,f10,f13,f15,f20,f3,aH,aI,f4,f8,f9,hh10,hh17]
                  ·linarith only[bad,f10,f15,f20,f3,aP,aI,f4,f6,f9,hh11,hh15,hh17]
                 ·linarith only[bad,f10,f13,f15,f19,f20,aI,f4,f9,hh15,hh16]
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh15|hh15
                ·rcases lt_or_ge ρ (-2) with hh16|hh16
                 ·linarith only[f19,f20,f26,aH,hh15,hh16]
                 ·linarith only[bad,f10,f15,f20,f26,aP,f4,f6,f9,hh11,hh14,hh16]
                ·rcases f24 with f24|f24
                 ·linarith only[bad,f10,f13,f15,f20,f24,aH,f4,f9,hh14,hh15]
                 ·linarith only[bad,f10,f13,f15,f20,f24,aH,f4,f8,f9,hh14,hh15]
              ·linarith only[bad,f10,f13,f15,f19,f20,aI,f4,f9,hh13]
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·rcases f21 with f21|f21|f21|f21
        ·linarith only[f20,f21]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,aI,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,aI,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,aI,f4,f9,hh0]
       ·linarith only[bad,f10,f15,f20,f23,f26,aI,f4,f9,hh0]
   ·linarith only[f12,hh0,hh2]
  ·linarith only[bad,f10,f14,f15,f19,f26,aI,f4,f9,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f13,f15,f19,f20,aI,f4,f7,f9,hh0]
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,f20,hh3]
    ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD|aD
     ·linarith only[f20,aD]
     ·linarith only[f13,f20,aD,f6,f7]
     ·linarith only[f11,f26,aD,f7,hh3]
     ·linarith only[f11,f20,f26,aD,f7,hh3]
     ·linarith only[f11,f13,f19,aD,f6,f7,hh3]
     ·linarith only[f11,f13,f20,f26,aD,f6,f7,hh3]
     ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF
      ·linarith only[f20,aF]
      ·linarith only[f13,f20,aF,f6,f7]
      ·linarith only[f11,f19,aF,aD,hh3]
      ·linarith only[f11,f19,aF,aD,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,aI,f4,aF,aD,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,aI,f4,aF,aD,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,aF,aD,f6,f9,hh0,hh3]
     ·rcases lt_or_ge ρ (1) with hh5|hh5
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[f20,aC]
        ·linarith only[f13,f20,aC,f6,f7]
        ·linarith only[f11,f23,aC,hh3,hh5]
        ·linarith only[f11,f20,f23,aC,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,aC,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,aC,f6,hh3,hh5]
        ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF
         ·linarith only[f20,aF]
         ·linarith only[f13,f20,aF,f6,f7]
         ·linarith only[f11,f19,aC,aF,hh3]
         ·linarith only[f11,f19,aC,aF,hh3]
         ·linarith only[f11,f13,f19,aC,aF,f6,hh3,hh5]
         ·linarith only[f11,f13,f19,aC,aF,f6,hh3,hh5]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aF,f6,f9,hh0,hh3]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[bad,f10,f16,f17,f19,f4,aD,f6,f9,hh0,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,aD,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f26,f4,aD,f6,f9,hh0,hh10]
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[f20,aC]
          ·linarith only[f13,f20,f3,f4,aC,f6,hh7]
          ·linarith only[f11,f3,f4,aC,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,aC,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,aC,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,aC,f6,hh0,hh3,hh7]
          ·linarith only[aH,aC,hh8]
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f20,f3,f4,aC,hh0,hh10,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f19,f23,f26,f4,aD,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,aH,aN,f4,f9,hh0,hh7,hh8]
      ·rcases lt_or_ge φ (2) with hh6|hh6
       ·linarith only[bad,f10,f13,f15,f19,f4,aD,f5,f9,hh5,hh6]
       ·rcases lt_or_ge (t+4*τ-y) (9) with hh7|hh7
        ·linarith only[bad,f10,f13,f16,f19,f5,f6,f7,f9,hh5,hh6,hh7]
        ·rcases lt_or_ge τ (3) with hh8|hh8
         ·linarith only[bad,f10,f13,f15,f20,f5,f7,f9,hh5,hh6,hh8]
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[f11,hh8,hh9]
          ·rcases f17 with f17|f17|f17
           ·linarith only[f11,f17,hh9]
           ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
            ·linarith only[f11,f17,hh11]
            ·rcases lt_or_ge (ρ/2) (1) with hh12|hh12
             ·rcases f23 with f23|f23|f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,aD,f9,hh11,hh12]
              ·linarith only[bad,f10,f11,f12,f16,f19,f23,f26,f4,aD,f9,hh11,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh13|hh13
              ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
               ·linarith only[f20,aC]
               ·linarith only[f13,f20,aC,f6,f7]
               ·linarith only[f20,f26,aH,aC,f7,hh13]
               ·linarith only[f20,f26,aH,aC,f7,hh13]
               ·linarith only[aC,hh7]
               ·linarith only[f13,f20,f26,aH,aC,f6,f7,hh13]
               ·linarith only[aH,aC,hh13]
               ·rcases f23 with f23|f23|f23
                ·linarith only[f20,f23]
                ·linarith only[bad,f10,f13,f16,f20,f23,f4,aC,aD,f5,f9,hh13]
                ·linarith only[bad,f10,f13,f16,f20,f23,f26,aC,aD,f5,f9,hh13]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,aH,f4,aD,f9,hh11,hh12,hh13]
           ·linarith only[bad,f10,f13,f17,f19,f26,f4,aD,f5,f9,hh5]
     ·rcases lt_or_ge ρ (1) with hh5|hh5
      ·rcases f23 with f23|f23|f23
       ·linarith only[f20,f23]
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[f20,aC]
        ·linarith only[f13,f20,aC,f6,f7]
        ·linarith only[f11,f23,aC,hh3,hh5]
        ·linarith only[f11,f20,f23,aC,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,aC,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,aC,f6,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f19,f4,aC,aD,f6,f9,hh0,hh3]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[bad,f10,f16,f17,f19,f23,f4,aD,f6,f9,hh0,hh10]
            ·linarith only[bad,f10,f13,f16,f17,f20,f23,f4,aD,f6,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f23,f4,aD,f6,f9,hh0,hh10]
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[f20,aC]
          ·linarith only[f13,f20,f3,f4,aC,f6,hh7]
          ·linarith only[f11,f3,f4,aC,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,aC,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,aC,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,aC,f6,hh0,hh3,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f3,f4,aC,aD,f6,f9,hh0,hh7]
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f20,f3,f4,aC,hh0,hh10,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,aD,f6,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,aH,aN,f4,f9,hh0,hh7,hh8]
      ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (0) with hh6|hh6
       ·rcases lt_or_ge (t+4*τ-y) (8) with hh7|hh7
        ·linarith only[bad,f10,f13,f16,f19,aD,f5,f6,f7,f9,hh5,hh7]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh8|hh8
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·linarith only[bad,f10,f13,f15,f20,aD,f5,f6,f7,f9,hh5,hh9]
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f11,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f11,f17,hh10]
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·linarith only[f11,f17,hh12]
             ·rcases lt_or_ge (ρ/2) (1) with hh13|hh13
              ·rcases f23 with f23|f23|f23
               ·linarith only[f20,f23]
               ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,aD,f6,f9,hh12,hh13]
               ·linarith only[bad,f10,f11,f12,f16,f20,f23,f26,f4,aD,f6,f9,hh12,hh13]
              ·rcases lt_or_ge φ (4) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f16,f19,f4,aD,f6,f9,hh12,hh14,hh5]
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh15|hh15
                ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
                 ·linarith only[f20,aC]
                 ·linarith only[f13,f20,aC,f6,f7]
                 ·linarith only[f20,f26,aH,aC,f7,hh15]
                 ·linarith only[f20,f26,aH,aC,f7,hh15]
                 ·linarith only[aC,hh7]
                 ·linarith only[f13,f20,f26,aH,aC,f6,f7,hh15]
                 ·linarith only[aH,aC,hh15]
                 ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (-2) with hh17|hh17
                  ·rcases lt_or_ge (t+4*τ-y) (26) with hh18|hh18
                   ·linarith only[f13,f20,f26,aC,f6,f7,hh15,hh18]
                   ·rcases aG with aG|aG|aG|aG|aG|aG|aG|aG
                    ·linarith only[f20,aG]
                    ·linarith only[f13,f20,aG,f6,f7]
                    ·linarith only[f20,f26,aL,aM,aG,f7,hh17,hh18]
                    ·linarith only[f20,f26,aL,aM,aG,f7,hh17,hh18]
                    ·linarith only[aG,hh7]
                    ·linarith only[f13,f20,f26,aG,f6,f7,hh18]
                    ·linarith only[f13,f20,aL,aM,aG,f6,f7,hh17]
                    ·rcases lt_or_ge (τ/2) (4) with hh20|hh20
                     ·linarith only[f11,f20,f26,aC,f7,hh15,hh20]
                     ·rcases aJ with aJ|aJ|aJ
                      ·linarith only[aJ,f11,hh20]
                      ·rcases lt_or_ge (τ/2) (5) with hh22|hh22
                       ·linarith only[aJ,f11,hh22]
                       ·rcases lt_or_ge ρ (4) with hh23|hh23
                        ·rcases f23 with f23|f23|f23
                         ·linarith only[f20,f23]
                         ·linarith only[bad,f10,f11,f13,f16,f20,f23,f4,aD,f6,f9,hh22,hh23]
                         ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,aD,f6,f9,hh22,hh23]
                        ·rcases lt_or_ge (ρ/2) (2) with hh24|hh24
                         ·linarith only[f12,hh23,hh24]
                         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh25|hh25
                          ·linarith only[f26,hh25]
                          ·rcases lt_or_ge (τ/2) (6) with hh26|hh26
                           ·linarith only[bad,f10,f11,f13,f16,f20,f5,f7,f9,hh14,hh23,hh26]
                           ·rcases lt_or_ge t (1) with hh27|hh27
                            ·linarith only[bad,f10,f11,f13,f16,f20,aD,f5,f6,f9,hh25,hh26,hh27]
                            ·linarith only[bad,f10,f13,f16,f19,f4,aD,f6,f9,hh23,hh25,hh27]
                      ·linarith only[bad,f10,aJ,f13,f20,f26,f4,f9,hh14]
                  ·rcases lt_or_ge (t+4*τ-y) (27) with hh18|hh18
                   ·linarith only[bad,f10,f16,f20,f26,aL,aM,aC,aD,f5,f6,f9,hh15,hh17,hh18]
                   ·rcases lt_or_ge a (1) with hh19|hh19
                    ·linarith only[bad,f10,f16,f19,f26,aL,aM,aC,f5,f6,f9,hh14,hh15,hh17,hh19]
                    ·rcases f23 with f23|f23|f23
                     ·linarith only[f20,f23]
                     ·linarith only[bad,f10,f13,f16,f19,f23,aL,aM,f4,aC,aD,f6,f9,hh15,hh17]
                     ·rcases aJ with aJ|aJ|aJ
                      ·linarith only[aJ,f20,f26,aC,hh15,hh19]
                      ·linarith only[bad,f10,aJ,f16,f19,f23,f26,aL,aM,f4,aD,f6,f9,hh17]
                      ·linarith only[bad,f10,aJ,f13,f20,f26,f4,f9,hh14]
                ·rcases lt_or_ge t (1) with hh16|hh16
                 ·linarith only[bad,f10,f11,f13,f16,f19,aH,f4,f6,f9,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,f10,f12,f13,f16,f19,aH,f4,f6,f9,hh13,hh14,hh15,hh16]
            ·rcases lt_or_ge (a+y+ρ-2*τ) (-5) with hh12|hh12
             ·rcases f23 with f23|f23|f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f17,f20,f23,f4,aD,f5,f6,f9,hh5]
              ·linarith only[bad,f10,f13,f17,f20,f23,f26,aD,f5,f6,f9,hh12]
             ·linarith only[bad,f10,f11,f13,f17,f19,aD,f5,f6,f9,hh10,hh12,hh5]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
            ·linarith only[f20,aC]
            ·linarith only[f13,f20,aC,f6,f7]
            ·linarith only[bad,f10,f13,f16,f20,aH,aC,aD,f5,f6,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f20,aH,aC,aD,f5,f6,f9,hh10,hh8]
            ·linarith only[aC,hh7]
            ·linarith only[bad,f10,f13,f16,f20,aH,aC,aD,f5,f6,f9,hh10,hh8]
            ·linarith only[aC,hh9]
            ·rcases f17 with f17|f17|f17
             ·linarith only[f17,f20,aC,f7,hh10,hh8]
             ·linarith only[bad,f10,f13,f16,f17,f20,f4,aD,f6,f9,hh5,hh8]
             ·linarith only[bad,f10,f13,f17,f20,f4,aD,f5,f6,f9,hh5,hh8]
           ·linarith only[bad,f10,f13,f16,f19,aH,aN,f5,f7,f9,hh10,hh5]
          ·linarith only[bad,f10,f13,f16,f19,aD,f5,f6,f9,hh5,hh7,hh9]
       ·rcases f24 with f24|f24
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,aL,aM,f4,aD,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f13,f16,f19,f23,aL,aM,f4,aD,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f16,f19,f24,aL,aM,f4,aD,f6,f9,hh5,hh6]
   ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
    ·linarith only[f20,aC]
    ·linarith only[f13,f20,aC,f6,f7]
    ·linarith only[bad,f10,f14,f15,f20,f26,aI,aC,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,aI,aC,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,aI,aC,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,aI,aC,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,aI,aC,f5,f9,hh0]
    ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD|aD
     ·linarith only[f20,aD]
     ·linarith only[f13,f20,aD,f6,f7]
     ·linarith only[bad,f10,f14,f15,f20,f26,aN,aC,aD,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,aN,aC,aD,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,aN,aC,aD,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,aN,aC,aD,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,aN,aC,aD,f5,f9,hh0]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh5|hh5
      ·rcases aG with aG|aG|aG|aG|aG|aG|aG|aG
       ·linarith only[f20,aG]
       ·linarith only[f13,f20,aG,f6,f7]
       ·linarith only[bad,f10,f14,f15,f19,f26,aG,aD,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f20,f26,aG,aD,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,aG,aD,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,aG,aD,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f4,aG,aD,f5,f6,f9]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[f14,f20,f26,aG,f6,hh5,hh7]
        ·linarith only[bad,f10,f14,f16,f19,f26,aD,f5,f7,f9,hh7]
      ·linarith only[bad,f10,f14,f15,f16,f19,f26,aL,aD,f5,f6,f9,hh5]
     ·rcases lt_or_ge τ (2) with hh5|hh5
      ·linarith only[bad,f10,f15,f20,f26,aI,f5,f7,f9,hh0,hh5]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·linarith only[bad,f10,f14,f15,f20,f26,f4,aD,f6,f9,hh5,hh6]
       ·rcases f17 with f17|f17|f17
        ·linarith only[bad,f10,f16,f17,f20,f26,aN,aC,f5,f7,f9,hh6]
        ·linarith only[bad,f10,f14,f16,f17,f20,f26,aD,f5,f6,f7,f9]
        ·linarith only[bad,f10,f14,f17,f20,f26,aN,aC,f5,f7,f9]
private theorem aw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0<=319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aM:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have aK:=info.floor.first lev
 unfold zz at aK
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aM;omega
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
 have aD:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have aJ:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have aL:0<= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - aK;omega
 have aI:0<= φ+1:=by clear * - aK;omega
 have f43:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f44:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aC:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aF:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<= φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have aH:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<= φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aG:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-281919*(if (1:ℤ)<=a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases lt_or_ge φ (0) with hh1|hh1
  ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh2|hh2
   ·rcases f20 with f20|f20
    ·linarith only[f14,f19,f20,aJ,f7,hh2]
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f20,f21]
     ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
      ·linarith only[f20,aC]
      ·linarith only[f13,f20,aC,f6,f7]
      ·linarith only[f14,f20,aJ,aC,f7,hh2]
      ·linarith only[f14,f20,aJ,aC,f7,hh2]
      ·linarith only[f20,f21,aJ,aC,f6,f7,hh2]
      ·linarith only[f20,f21,aJ,aC,f6,f7,hh2]
      ·linarith only[aJ,aC,hh2]
      ·linarith only[aL,aC,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f21,f26,aJ,aI,f4,f7,f9,hh2]
     ·linarith only[f20,f21,aJ,f7,hh2]
   ·rcases f20 with f20|f20
    ·linarith only[bad,f10,f13,f15,f20,f26,aL,f4,f8,f9,hh1,hh2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f26,aJ,aI,f4,f9,hh2]
  ·rcases f20 with f20|f20
   ·linarith only[bad,f10,f13,f14,f15,f19,f20,f26,f5,f9,hh1]
   ·rcases f21 with f21|f21|f21|f21
    ·linarith only[f20,f21]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f20,hh4]
     ·rcases aH with aH|aH|aH|aH|aH|aH|aH|aH|aH
      ·linarith only[f20,aH]
      ·linarith only[f13,f20,aH,f6,f7]
      ·linarith only[f11,f14,aH,f7,hh4]
      ·linarith only[f11,f14,f20,aH,f7,hh4]
      ·linarith only[f11,f13,f19,aH,f6,f7,hh4]
      ·linarith only[f11,f13,f20,f21,aH,f6,f7,hh4]
      ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,aH,f9,hh1,hh4]
      ·rcases lt_or_ge φ (2) with hh6|hh6
       ·rcases lt_or_ge t (1) with hh7|hh7
        ·linarith only[f13,f20,f6,f7,hh7]
        ·linarith only[bad,f10,f11,f15,f19,f26,f5,aH,f6,f9,hh4,hh6,hh7]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[f13,f20,f6,f7,hh8]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh9|hh9
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh10,hh6,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,aH,f6,f9,hh11,hh8]
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh6,hh8,hh9]
      ·rcases lt_or_ge φ (1) with hh6|hh6
       ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,aH,f6,f9,hh4,hh6]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[f13,f20,f6,f7,hh8]
         ·rcases lt_or_ge (t+4*τ-y) (9) with hh9|hh9
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f7,f9,hh6,hh7,hh8,hh9]
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh10|hh10
           ·rcases lt_or_ge τ (3) with hh11|hh11
            ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh11,hh6,hh7,hh8]
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[f11,hh11,hh12]
             ·rcases aG with aG|aG|aG
              ·linarith only[aG,f11,hh12]
              ·rcases lt_or_ge (τ/2) (3) with hh14|hh14
               ·linarith only[aG,f11,hh14]
               ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,aH,f6,f9,hh14,hh8]
              ·linarith only[bad,f10,aG,f14,f19,f26,f4,f6,f9,hh6,hh8]
           ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh10,hh6,hh8,hh9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
 ·rcases lt_or_ge t (1) with hh1|hh1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·rcases f20 with f20|f20
   ·rcases f22 with f22|f22
    ·linarith only[f20,f22]
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[f13,f14,f19,f6,f8,hh4,hh5]
      ·rcases lt_or_ge a (4) with hh6|hh6
       ·linarith only[bad,f10,f15,f20,f22,aD,aI,f4,f6,f9,hh5,hh6]
       ·rcases lt_or_ge (a/2) (2) with hh7|hh7
        ·linarith only[f3,f4,hh6,hh7]
        ·rcases lt_or_ge t (3) with hh8|hh8
         ·linarith only[bad,f10,f13,f15,f19,f20,f22,aD,f3,aI,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,aD,aI,f4,f6,f9,hh8]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,aD,aI,f4,f9,hh4]
   ·rcases f21 with f21|f21|f21|f21
    ·linarith only[f20,f21]
    ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF|aF
     ·linarith only[f20,aF]
     ·linarith only[aF,hh1]
     ·linarith only[bad,f10,f15,f20,f21,f26,aD,aI,f4,aF,f9]
     ·linarith only[bad,f10,f14,f15,f20,f21,f26,aD,aI,f4,aF,f9]
     ·linarith only[f13,f19,f20,f26,aF,f6]
     ·linarith only[f13,f20,f21,f26,aF,f6]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases lt_or_ge (a%2) (1) with hh6|hh6
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,aD,aF,f9,hh6]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,aD,f4,aF,f9,hh5,hh7]
        ·rcases lt_or_ge (t+4*τ-y) (9) with hh8|hh8
         ·linarith only[bad,f10,f13,f16,f19,f26,aD,f4,aF,f9,hh1,hh7,hh8]
         ·rcases lt_or_ge φ (2) with hh9|hh9
          ·linarith only[bad,f10,f13,f15,f19,f26,aD,f4,aF,f9,hh7,hh9]
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh10|hh10
           ·rcases lt_or_ge τ (3) with hh11|hh11
            ·linarith only[bad,f10,f13,f15,f20,f26,aD,f4,f9,hh11,hh7,hh9]
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[f11,hh11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,aD,f4,aF,f9,hh12]
           ·linarith only[bad,f10,f13,f16,f19,aD,f4,f6,f9,hh10,hh7,hh8,hh9]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases lt_or_ge (a%2) (1) with hh6|hh6
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,aD,f3,aI,f4,f9,hh7]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,aD,f4,aF,f9,hh5,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[f20,aC]
          ·linarith only[aC,hh1]
          ·linarith only[bad,f10,f13,f16,f19,f26,aD,f4,aC,aF,f9,hh7]
          ·linarith only[f20,f26,aC,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,aD,f4,aC,aF,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,aD,f4,aC,aF,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,aD,f4,aC,aF,f9,hh7]
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f20,f26,aC,hh10,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,aD,f4,aF,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,aD,aJ,aI,f4,f9,hh5,hh7,hh8]
     ·rcases lt_or_ge τ (2) with hh5|hh5
      ·linarith only[bad,f10,f13,f15,f20,f21,f26,aD,f4,aF,f9,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh6|hh6
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[f20,aC]
        ·linarith only[aC,hh1]
        ·linarith only[f14,f26,aC,hh5]
        ·linarith only[f14,f20,f26,aC,hh5]
        ·linarith only[f13,f19,f26,aC,f6,hh5]
        ·linarith only[f13,f20,f21,f26,aC,f6,hh5]
        ·linarith only[aJ,aC,hh6]
        ·linarith only[bad,f10,f13,f16,f20,f21,f26,aD,f4,aC,aF,f9,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f21,aD,aJ,aL,f4,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,aD,f4,aF,f6,f9]
     ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,aD,f4,aF,f6,f9]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases lt_or_ge (a%2) (1) with hh6|hh6
       ·rcases lt_or_ge (a/2) (1) with hh7|hh7
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,aD,f3,aI,f4,f9,hh7]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,aD,f4,aF,f6,f9,hh5,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[f20,aC]
          ·linarith only[aC,hh1]
          ·linarith only[f11,f26,aC,hh5,hh7]
          ·linarith only[f20,f26,aC,hh7]
          ·linarith only[f11,f19,aC,hh1,hh5]
          ·linarith only[f11,f26,aC,hh1,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f19,aD,aI,f4,aC,f9,hh5,hh7]
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f20,f26,aC,hh10,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,aD,f4,aF,f6,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,aD,aJ,aI,f4,f9,hh5,hh7,hh8]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases lt_or_ge (a/2) (1) with hh6|hh6
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[f11,f14,f3,f4,hh5,hh6,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC
          ·linarith only[f20,aC]
          ·linarith only[aC,hh1]
          ·linarith only[f11,f26,aC,hh5,hh7]
          ·linarith only[f20,f26,aC,hh7]
          ·linarith only[f11,f19,aC,hh1,hh5]
          ·linarith only[f11,f26,aC,hh1,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f19,aD,f4,aC,aF,f9,hh1,hh5,hh7]
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f20,f26,aC,hh10,hh7,hh8]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·rcases aG with aG|aG|aG
             ·linarith only[aG,f11,hh11]
             ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
              ·linarith only[aG,f11,hh13]
              ·rcases lt_or_ge φ (4) with hh14|hh14
               ·linarith only[bad,f10,f11,f13,f16,f19,aD,f4,aF,f6,f9,hh13,hh14,hh7]
               ·linarith only[bad,f10,f13,f16,f20,f21,f26,aD,f4,f9,hh14]
             ·linarith only[bad,f10,aG,f13,f20,f21,f26,aD,aI,f4,f9]
         ·linarith only[bad,f10,f11,f13,f15,f19,aD,aJ,aI,f4,f9,hh5,hh7,hh8]
       ·linarith only[bad,f10,f13,f16,f20,f21,aD,f3,aI,f4,f9,hh6]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,aD,aI,f4,f9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,aD,aI,f4,f9]
private theorem aA {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0<=319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-3972008:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have aK:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have aH:=info.floor.first lev
 unfold zz at aH
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aK;omega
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
 have f25:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f26:0<= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - aH;omega
 have aJ:0<= φ+1:=by clear * - aH;omega
 have f32:0<=(3*a+1)-(3*a+1)/\0<= -((3*a+1)-(3*a+1)):=by omega
 have f33:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aF:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<= φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aI:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have aL:=s.ha
  clear * - info aL
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have aC:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aG:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))-3972008):=by clear * - bad64;omega
 rcases lt_or_ge t (1) with hh0|hh0
 ·linarith only[f13,f19,f22,f6,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f14,f15,f20,f22,aJ,f4,f6,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3
    ·rcases aF with aF|aF|aF|aF|aF|aF|aF|aF
     ·linarith only[f20,aF]
     ·linarith only[aF,hh0]
     ·linarith only[f11,f14,f22,aF,hh2]
     ·linarith only[f11,f14,f20,f22,aF,hh2]
     ·linarith only[f11,f19,aF,hh0,hh2]
     ·linarith only[f11,f14,f22,aF,hh0,hh2]
     ·linarith only[bad,f10,f11,f13,f15,f19,f22,aJ,aF,f4,f9,hh2]
     ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD|aD|aD|aD|aD|aD
      ·linarith only[f20,aD]
      ·linarith only[aD,hh0]
      ·linarith only[f14,f20,f22,aF,aD,hh3]
      ·linarith only[f14,f20,f22,aF,aD,hh3]
      ·linarith only[f14,f20,f22,aF,aD,hh0,hh3]
      ·linarith only[f14,f20,f22,aF,aD,hh0,hh3]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,aC,f13,f16,f19,f22,aD,f4,f9,hh6]
        ·rcases lt_or_ge (τ/2) (3) with hh8|hh8
         ·linarith only[aC,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,aD,f4,f9,hh8]
        ·linarith only[bad,f10,aC,f13,f14,f20,f26,aF,f4,f9]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,aC,f13,f16,f19,f22,aD,f4,f9,hh6]
        ·rcases lt_or_ge (τ/2) (3) with hh8|hh8
         ·linarith only[aC,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,aD,f4,f9,hh8]
        ·linarith only[bad,f10,aC,f13,f14,f20,f26,aF,f4,f9]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f20,f22,aD,f4,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f16,f20,f22,aF,aD,f4,f9,hh0,hh3]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f19,f22,aD,f4,f9,hh0,hh6]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,aC,f13,f16,f19,f22,aD,f4,f9,hh0,hh6]
        ·rcases lt_or_ge (τ/2) (3) with hh8|hh8
         ·linarith only[aC,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,aD,f4,f9,hh0,hh8]
        ·linarith only[bad,f10,aC,f13,f14,f20,f26,aF,f4,f9]
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·rcases aC with aC|aC|aC
        ·linarith only[bad,f10,aC,f13,f16,f19,f22,aD,f4,f9,hh0,hh6]
        ·rcases lt_or_ge (τ/2) (3) with hh8|hh8
         ·linarith only[aC,f11,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-3) with hh9|hh9
          ·rcases lt_or_ge τ (7) with hh10|hh10
           ·linarith only[f14,f20,f22,aF,hh10,hh9]
           ·rcases lt_or_ge (τ/2) (4) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·rcases aG with aG|aG|aG
             ·linarith only[aG,f11,hh11]
             ·rcases lt_or_ge (τ/2) (5) with hh13|hh13
              ·linarith only[aG,f11,hh13]
              ·rcases lt_or_ge ρ (5) with hh14|hh14
               ·linarith only[f11,f14,f22,hh13,hh14]
               ·linarith only[bad,f10,f13,f14,f16,f19,f22,aD,f4,f9,hh0,hh14]
             ·linarith only[bad,f10,aG,f13,f14,f20,f26,aF,f4,f9]
          ·linarith only[bad,f10,f11,aI,f13,f16,f19,f22,f26,f4,f9,hh8,hh9]
        ·linarith only[bad,f10,aC,f13,f14,f20,f26,aF,f4,f9]
    ·linarith only[bad,f10,f11,aI,f13,f15,f19,f22,f26,f4,f9,hh2,hh3]
private theorem aB {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0<=319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have aP:=s.intt
 have mh:=s.mid (by decide)
 have aO:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have aL:=info.floor.first lev
 unfold zz at aL
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\0<= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\0<= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0<= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<= -((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear * - ha;omega
 have f6:0<=2*t-a-H-y/\0<= -(2*t-a-H-y):=by clear * - aP;omega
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
 have aH:0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<= -a:=by have aN:=s.ht;clear * - d e0 aN;omega
 have aF:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ :=by clear * - aO;omega
 have aI:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have aK:0<= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - aL;omega
 have aM:0<= φ+1:=by clear * - aL;omega
 have f42:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0<= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0<=(t+4*τ-y)-(t+4*τ-y)/\0<= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0<= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have aD:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,kls] at law
   omega
  unfold uiu ufA at eq
  omega
 have aC:0<= -τ \/0<= -t-1\/0<=1-a-ρ-6*τ \/0<= -(4*a+3*y+4*ρ+1)-1\/0<= -(t+4*τ-y)-1\/0<= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<= φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,kls,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0<=(ucQ 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ :=by clear * - dv;omega
 have f111:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112:0<= τ :=by exact s.ht
 have aG:0<=3-τ \/0<= τ-5\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have aJ:0<=7-τ \/0<= τ-9\/0<=(ucQ 2 τ)-τ :=by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad:0<= -1-(319067*((8*a+20*ρ-8*τ))+1447464*(H)+138397*(y)-1445360*(τ)+1445360*((ucQ 2 τ))+412960*(φ)+56593*(i)+221281*(m)-1001369*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge φ (0) with hh0|hh0
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh1|hh1
  ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
   ·linarith only[f14,f19,aI,aD,f7,hh1]
   ·linarith only[f13,f19,aD,f6,f7]
   ·linarith only[f14,f19,aI,aD,f7,hh1]
   ·linarith only[f14,f19,aI,aD,f7,hh1]
   ·linarith only[f13,f14,f19,aI,aD,f6,f7,hh1]
   ·linarith only[f13,f14,f19,aI,aD,f6,f7,hh1]
   ·linarith only[aI,aD,hh1]
   ·linarith only[aK,aD,hh0]
  ·rcases lt_or_ge t (1) with hh2|hh2
   ·linarith only[bad,f10,f13,f15,aK,f4,f6,f7,f8,f9,hh0,hh1,hh2]
   ·rcases aH with aH|aH|aH
    ·rcases lt_or_ge (a+y+ρ-2*τ) (2) with hh4|hh4
     ·rcases lt_or_ge y (1) with hh5|hh5
      ·rcases f22 with f22|f22
       ·rcases aF with aF|aF|aF
        ·linarith only[bad,f10,f13,f15,aF,aK,f4,f8,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f15,aF,aM,f4,f6,f8,f9,hh2,hh4,hh5]
        ·linarith only[bad,f10,f13,f15,aF,aM,f4,f6,f8,f9,hh2,hh5]
       ·linarith only[bad,f10,f13,f15,f22,aK,f4,f8,f9,hh0,hh1,hh5]
      ·rcases f20 with f20|f20
       ·linarith only[bad,f10,f15,f20,aH,aM,f5,f6,f9,hh2,hh4,hh5]
       ·linarith only[f20,hh5]
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh5|hh5
      ·linarith only[aI,hh4,hh5]
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·rcases lt_or_ge a (4) with hh7|hh7
        ·linarith only[bad,f10,f13,f15,f19,aK,f4,f8,f9,hh0,hh5,hh7]
        ·rcases lt_or_ge (a/2) (2) with hh8|hh8
         ·linarith only[f3,f4,hh7,hh8]
         ·rcases f22 with f22|f22
          ·rcases lt_or_ge (a+y+ρ-2*τ) (4) with hh10|hh10
           ·rcases aF with aF|aF|aF
            ·linarith only[bad,f10,f12,f15,f19,f22,f3,aF,aM,f4,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f19,f3,aF,aM,f8,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f15,f22,f3,aF,aM,f9,hh10,hh7,hh8]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh11|hh11
            ·linarith only[aI,hh10,hh11]
            ·rcases lt_or_ge ρ (-2) with hh12|hh12
             ·rcases f20 with f20|f20
              ·linarith only[bad,f10,f13,f15,f19,f20,f22,aM,f4,f9,hh12]
              ·rcases aF with aF|aF|aF
               ·linarith only[bad,f10,f13,f15,f20,f22,aF,aK,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,aF,aK,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,aF,aK,f4,f9,hh0,hh11]
             ·linarith only[bad,f10,f13,f15,f19,f3,aK,f4,f9,hh0,hh11,hh12,hh8]
          ·linarith only[bad,f10,f13,f15,f19,f22,f3,aK,f4,f9,hh0,hh5,hh8]
       ·linarith only[bad,f10,f12,f13,f15,f19,aI,aM,f4,f8,f9,hh5,hh6]
    ·rcases f20 with f20|f20
     ·linarith only[f20,aH]
     ·rcases aF with aF|aF|aF
      ·linarith only[bad,f10,f13,f15,f20,aH,aF,aK,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aH,aF,aK,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,aH,aF,aK,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f14,f15,f19,aH,aI,aM,f5,f6,f9,hh1,hh2]
 ·rcases f22 with f22|f22
  ·rcases aH with aH|aH|aH
   ·rcases lt_or_ge a (1) with hh3|hh3
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
       ·linarith only[bad,f10,f13,f15,f19,aH,aD,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,aD,f6,f7]
       ·linarith only[f19,aH,aI,aD,f7,hh5]
       ·linarith only[f19,aH,aI,aD,f7,hh5]
       ·linarith only[f13,f19,aH,aI,aD,f6,f7,hh5]
       ·linarith only[f13,f19,aH,aI,aD,f6,f7,hh5]
       ·linarith only[aD,hh4]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f13,f15,f19,aH,f5,f9,hh0,hh3,hh7]
        ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
         ·linarith only[bad,f10,f13,f15,f19,f4,aC,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,aC,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,aC,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,aC,f7,hh7]
         ·linarith only[bad,f10,f13,f15,f19,aC,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f15,f19,aC,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[aC,hh4]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·rcases lt_or_ge τ (3) with hh11|hh11
            ·linarith only[f19,aD,f7,hh10,hh11,hh7]
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[f11,hh11,hh12]
             ·rcases aG with aG|aG|aG
              ·linarith only[aG,f11,hh12]
              ·linarith only[bad,f10,aG,f13,f16,f19,aH,aC,f5,f9,hh3]
              ·linarith only[bad,f10,aG,f13,f19,aH,f5,f9,hh0,hh3]
           ·rcases f20 with f20|f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
            ·linarith only[bad,f10,f13,f15,f20,aI,f5,f9,hh0,hh10,hh3,hh7]
          ·linarith only[bad,f10,f13,f15,f16,f19,aC,f5,f9,hh3,hh9]
         ·rcases f20 with f20|f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·rcases lt_or_ge (t+4*τ-y) (7) with hh10|hh10
           ·linarith only[bad,f10,f13,f15,f20,aC,f5,f6,f7,f9,hh10,hh7]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh11|hh11
            ·rcases lt_or_ge φ (1) with hh12|hh12
             ·linarith only[bad,f10,f13,f15,f20,aC,f5,f6,f7,f9,hh12,hh7]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13
              ·rcases lt_or_ge τ (3) with hh14|hh14
               ·linarith only[f19,aD,f7,hh13,hh14,hh7]
               ·rcases lt_or_ge (τ/2) (2) with hh15|hh15
                ·linarith only[f11,hh14,hh15]
                ·rcases aG with aG|aG|aG
                 ·linarith only[aG,f11,hh15]
                 ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                  ·linarith only[aG,f11,hh17]
                  ·rcases lt_or_ge ρ (3) with hh18|hh18
                   ·linarith only[f11,aH,hh17,hh18,hh3]
                   ·rcases aJ with aJ|aJ|aJ
                    ·linarith only[bad,f10,aJ,f13,f16,f19,aC,f5,f6,f7,f9,hh18]
                    ·rcases lt_or_ge (τ/2) (5) with hh20|hh20
                     ·linarith only[aJ,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f16,f19,aH,aC,f5,f6,f9,hh20,hh3]
                    ·linarith only[bad,f10,aJ,f13,f19,aH,f5,f9,hh12,hh3]
                 ·linarith only[bad,f10,aG,f13,f19,aH,f5,f9,hh12,hh3]
              ·linarith only[bad,f10,f13,f15,f20,aI,f5,f9,hh12,hh13,hh3,hh7]
            ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh12|hh12
             ·rcases lt_or_ge φ (1) with hh13|hh13
              ·linarith only[f13,f19,aC,f6,f7,hh12,hh13]
              ·linarith only[bad,f10,f13,f16,f19,f5,f9,hh11,hh13,hh3]
             ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh12,hh3,hh7]
      ·linarith only[aI,hh4,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f10,f13,f15,f19,f20,aH,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f15,f20,aH,f5,f9,hh0,hh3,hh4]
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·rcases lt_or_ge H (1) with hh5|hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh6|hh6
       ·rcases f20 with f20|f20
        ·linarith only[f19,f20,aH,aI,f6,hh4,hh5,hh6]
        ·rcases aF with aF|aF|aF
         ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
          ·linarith only[f19,aH,aI,aD,f6,hh4,hh5,hh6]
          ·linarith only[aD,hh4]
          ·linarith only[bad,f10,f15,f19,aF,f4,aD,f6,f9,hh0,hh4,hh5]
          ·linarith only[bad,f10,f15,f19,aF,f4,aD,f6,f9,hh0,hh4,hh5]
          ·linarith only[bad,f10,f15,f20,aF,f4,aD,f6,f9,hh0,hh4,hh5]
          ·linarith only[bad,f10,f15,f20,aF,f4,aD,f6,f9,hh0,hh4,hh5]
          ·linarith only[bad,f10,f15,f20,aF,f4,aD,f6,f9,hh0,hh4,hh5]
          ·rcases lt_or_ge (a/2) (1) with hh10|hh10
           ·linarith only[f20,f3,f4,f6,hh10,hh4,hh5]
           ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
            ·linarith only[bad,f10,f13,f15,f19,f3,aH,aD,aC,f9,hh0,hh10,hh6]
            ·linarith only[aC,hh4]
            ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,aC,f9,hh0,hh10]
            ·linarith only[bad,f10,f15,f19,f3,aF,f4,aC,f9,hh0,hh10,hh5]
            ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,aC,f6,f9,hh0,hh10]
            ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,aC,f9,hh0,hh10,hh4]
            ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,aC,f9,hh0,hh10]
            ·rcases lt_or_ge (t+4*τ-y) (9) with hh12|hh12
             ·linarith only[bad,f10,f13,f15,f19,f3,aF,f4,aC,f6,f9,hh10,hh12]
             ·rcases lt_or_ge ρ (1) with hh13|hh13
              ·linarith only[bad,f10,f15,f19,f3,aF,f4,f9,hh0,hh10,hh13,hh5]
              ·linarith only[bad,f10,f13,f16,f19,f3,aF,f4,aC,f9,hh10,hh13]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh12|hh12
             ·rcases lt_or_ge ρ (1) with hh13|hh13
              ·linarith only[f19,aF,aD,hh12,hh13,hh5]
              ·linarith only[bad,f10,f13,f16,f19,f3,aF,f4,aC,f9,hh10,hh13,hh4]
             ·linarith only[bad,f10,f13,f15,f19,f3,aF,aI,f4,f9,hh0,hh10,hh12]
         ·linarith only[bad,f10,f15,f20,aF,aI,f4,f6,f9,hh0,hh4,hh5,hh6]
         ·linarith only[aF,aI,f6,hh4,hh5,hh6]
       ·rcases lt_or_ge a (2) with hh7|hh7
        ·linarith only[bad,f10,f13,f15,f19,aI,f4,f8,f9,hh0,hh6,hh7]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·linarith only[f3,f4,hh7,hh8]
         ·rcases f20 with f20|f20
          ·rcases lt_or_ge (ρ/2) (0) with hh10|hh10
           ·rcases lt_or_ge y (1) with hh11|hh11
            ·rcases lt_or_ge t (2) with hh12|hh12
             ·linarith only[f12,f13,f19,aH,f6,f8,hh10,hh12]
             ·linarith only[bad,f10,f13,f15,f20,f22,f4,f6,f9,hh0,hh11,hh12]
            ·rcases lt_or_ge a (3) with hh12|hh12
             ·linarith only[f12,aH,f8,hh10,hh12]
             ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh13|hh13
              ·linarith only[aH,hh13]
              ·linarith only[bad,f10,f13,f15,f20,f4,f9,hh0,hh11,hh13]
           ·linarith only[bad,f10,f12,f13,f15,f19,f20,f3,f9,hh0,hh10,hh7,hh8]
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[bad,f10,f13,f15,f20,aI,f4,f6,f8,f9,hh0,hh10,hh6]
           ·rcases aF with aF|aF|aF
            ·linarith only[bad,f10,f16,f19,aF,f4,f6,f9,hh0,hh10,hh5]
            ·linarith only[bad,f10,f13,f15,f20,f22,aF,f4,f6,f9,hh0,hh10]
            ·linarith only[bad,f10,f13,f15,f20,f22,aF,f4,f6,f9,hh0,hh10]
      ·rcases lt_or_ge τ (1) with hh6|hh6
       ·linarith only[bad,f10,f15,f19,aH,f4,f9,hh0,hh5,hh6]
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·linarith only[f11,hh6,hh7]
        ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
         ·linarith only[aC,hh6]
         ·linarith only[aC,hh4]
         ·linarith only[f11,aH,aC,hh3,hh7]
         ·linarith only[f11,f19,aH,aC,hh3,hh7]
         ·linarith only[f11,f19,aC,hh4,hh7]
         ·linarith only[f11,aH,aC,hh3,hh4,hh7]
         ·rcases f20 with f20|f20
          ·linarith only[f20,hh6]
          ·rcases aF with aF|aF|aF
           ·linarith only[bad,f10,f11,f15,f20,aF,f4,aC,f9,hh0,hh5,hh7]
           ·linarith only[bad,f10,f11,f15,f20,aF,f4,aC,f9,hh0,hh5,hh7]
           ·linarith only[bad,f10,f11,f15,f20,aF,f4,aC,f9,hh0,hh5,hh7]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·rcases lt_or_ge ρ (1) with hh10|hh10
           ·linarith only[f11,f3,aH,f4,hh10,hh7,hh9]
           ·rcases aG with aG|aG|aG
            ·rcases f20 with f20|f20
             ·linarith only[f20,hh6]
             ·linarith only[bad,f10,aG,f16,f20,f4,aC,f9,hh10,hh3,hh5]
            ·linarith only[bad,f10,aG,f16,f19,f3,aH,f4,aC,f9,hh5,hh9]
            ·linarith only[bad,f10,aG,f19,aH,f4,f9,hh0,hh5]
          ·rcases aF with aF|aF|aF
           ·linarith only[bad,f10,f15,f16,f19,f3,aF,f4,aC,f9,hh5,hh9]
           ·linarith only[bad,f10,f11,f15,f19,f3,aF,f4,f9,hh0,hh5,hh7,hh9]
           ·linarith only[bad,f10,f11,f15,f19,f3,aF,f4,f9,hh0,hh5,hh7,hh9]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·rcases lt_or_ge ρ (1) with hh10|hh10
           ·linarith only[f11,f3,aH,f4,hh10,hh7,hh9]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh11|hh11
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[bad,f10,f11,f15,f19,f4,f9,hh0,hh10,hh12,hh3,hh5]
             ·rcases aG with aG|aG|aG
              ·linarith only[aG,f11,hh12]
              ·rcases lt_or_ge (τ/2) (3) with hh14|hh14
               ·linarith only[aG,f11,hh14]
               ·rcases lt_or_ge (ρ/2) (1) with hh15|hh15
                ·linarith only[f11,f12,f3,aH,f4,hh14,hh15,hh9]
                ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh16|hh16
                 ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
                  ·linarith only[aD,hh6]
                  ·linarith only[aD,hh4]
                  ·linarith only[f19,aH,aI,aD,hh16,hh3]
                  ·linarith only[f19,aH,aI,aD,hh16,hh3]
                  ·linarith only[f19,aH,aI,aD,hh16,hh3,hh4]
                  ·linarith only[f19,aH,aI,aD,hh16,hh3,hh4]
                  ·linarith only[aI,aD,hh16]
                  ·rcases lt_or_ge φ (5) with hh18|hh18
                   ·linarith only[aD,aC,hh16,hh18,hh4]
                   ·rcases lt_or_ge (t+4*τ-y) (28) with hh19|hh19
                    ·linarith only[f19,aH,aD,hh16,hh19,hh3,hh4]
                    ·rcases lt_or_ge (τ/2) (4) with hh20|hh20
                     ·linarith only[f11,f19,aH,aD,hh16,hh20,hh3]
                     ·linarith only[bad,f10,f11,f16,f3,aH,f4,aC,f9,hh18,hh20,hh4,hh5,hh9]
                 ·rcases f20 with f20|f20
                  ·linarith only[f20,hh6]
                  ·linarith only[bad,f10,f11,f16,f20,f3,aI,f4,f9,hh0,hh14,hh16,hh5,hh9]
              ·linarith only[bad,f10,aG,f19,aH,f4,f9,hh0,hh5]
            ·linarith only[bad,f10,f16,f19,f4,aC,f9,hh10,hh11,hh3,hh4,hh5]
          ·rcases aF with aF|aF|aF
           ·linarith only[bad,f10,f15,f16,f19,f3,aF,f4,aC,f6,f9,hh5,hh9]
           ·linarith only[bad,f10,f11,f15,f19,f3,aF,f4,f9,hh0,hh5,hh7,hh9]
           ·linarith only[bad,f10,f11,f15,f19,f3,aF,f4,f9,hh0,hh5,hh7,hh9]
   ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
    ·linarith only[f11,aH,hh3]
    ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
     ·linarith only[aH,aC]
     ·linarith only[f13,f19,aC,f6,f7]
     ·linarith only[f11,f14,aC,f7,hh3]
     ·linarith only[f11,f14,f19,aC,f7,hh3]
     ·linarith only[f11,f13,f19,aC,f6,f7,hh3]
     ·linarith only[f11,f13,f14,f19,aC,f6,f7,hh3]
     ·rcases f20 with f20|f20
      ·linarith only[f20,aH]
      ·rcases aF with aF|aF|aF
       ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f9,hh0,hh3]
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh5|hh5
      ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
       ·linarith only[aH,aD]
       ·linarith only[f13,f19,aD,f6,f7]
       ·linarith only[f11,f14,aD,f7,hh3]
       ·linarith only[f11,f14,f19,aD,f7,hh3]
       ·linarith only[f11,f13,f19,aD,f6,f7,hh3]
       ·linarith only[f11,f13,f14,f19,aD,f6,f7,hh3]
       ·linarith only[aI,aD,hh5]
       ·rcases lt_or_ge τ (3) with hh7|hh7
        ·linarith only[f14,f19,aD,f7,hh5,hh7]
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·linarith only[f11,hh7,hh8]
         ·rcases aG with aG|aG|aG
          ·linarith only[aG,f11,hh8]
          ·rcases f20 with f20|f20
           ·linarith only[f20,aH]
           ·rcases aF with aF|aF|aF
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·linarith only[aG,f11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,aF,aC,f5,f9,hh0,hh12]
            ·linarith only[bad,f10,aG,f13,f16,f20,aF,f4,f5,f9,hh0]
            ·linarith only[bad,f10,aG,f13,f16,f20,aF,f4,f5,f9,hh0]
          ·linarith only[bad,f10,aG,f11,f13,f19,f22,f4,aC,f7,f9,hh8]
      ·rcases f20 with f20|f20
       ·linarith only[f20,aH]
       ·rcases lt_or_ge t (1) with hh7|hh7
        ·linarith only[bad,f10,f11,f13,f15,f20,aI,f5,f6,f9,hh0,hh3,hh5,hh7]
        ·rcases aF with aF|aF|aF
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh9|hh9
          ·rcases lt_or_ge a (2) with hh10|hh10
           ·linarith only[bad,f10,f11,f15,f20,aI,f5,f6,f9,hh0,hh10,hh3,hh5,hh7]
           ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
            ·linarith only[aH,aD]
            ·linarith only[aD,hh7]
            ·linarith only[f11,f14,aD,hh10,hh3]
            ·linarith only[f11,f14,f19,aD,hh10,hh3]
            ·linarith only[f11,f20,aD,hh3,hh7]
            ·linarith only[f11,f14,aD,hh10,hh3,hh7]
            ·linarith only[aI,aD,hh9]
            ·rcases lt_or_ge (a/2) (1) with hh12|hh12
             ·linarith only[f3,f4,hh10,hh12]
             ·linarith only[bad,f10,f13,f16,f19,f3,aF,aD,aC,f9,hh10,hh12,hh9]
          ·linarith only[bad,f10,f13,f15,f20,aH,aF,aI,f4,f9,hh0,hh9]
         ·linarith only[bad,f10,f13,f15,f20,aH,aF,f4,aC,f6,f9,hh7]
         ·linarith only[bad,f10,f13,f15,f20,aH,aF,f4,f6,f9,hh0,hh7]
     ·rcases lt_or_ge φ (1) with hh5|hh5
      ·rcases f20 with f20|f20
       ·linarith only[f20,aH]
       ·rcases aF with aF|aF|aF
        ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,aF,f4,aC,f6,f9,hh3,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh6|hh6
       ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
        ·linarith only[aH,aD]
        ·linarith only[f13,f19,aD,f6,f7]
        ·linarith only[f11,f14,aD,f7,hh3]
        ·linarith only[f11,f14,f19,aD,f7,hh3]
        ·linarith only[f11,f13,f19,aD,f6,f7,hh3]
        ·linarith only[f11,f13,f14,f19,aD,f6,f7,hh3]
        ·linarith only[aI,aD,hh6]
        ·rcases lt_or_ge τ (3) with hh8|hh8
         ·linarith only[f14,f19,aD,f7,hh6,hh8]
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[f11,hh8,hh9]
          ·rcases aG with aG|aG|aG
           ·linarith only[aG,f11,hh9]
           ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
            ·linarith only[aG,f11,hh11]
            ·rcases lt_or_ge ρ (3) with hh12|hh12
             ·rcases f20 with f20|f20
              ·linarith only[f20,aH]
              ·rcases aF with aF|aF|aF
               ·rcases lt_or_ge (ρ/2) (1) with hh15|hh15
                ·linarith only[bad,f10,f11,f12,f16,f19,f22,aF,f4,aC,f6,f9,hh11,hh15]
                ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh16|hh16
                 ·linarith only[bad,f10,f16,f19,f22,aF,f4,aD,aC,f6,f9,hh12,hh16]
                 ·linarith only[bad,f10,f11,f12,f13,f16,f20,aI,f4,aC,f6,f9,hh11,hh15,hh16]
               ·linarith only[bad,f10,f11,f13,f16,f20,aF,f4,f9,hh11,hh12,hh5]
               ·linarith only[bad,f10,f11,f13,f16,f20,aF,f4,f9,hh11,hh12,hh5]
             ·rcases f20 with f20|f20
              ·linarith only[f20,aH]
              ·rcases aJ with aJ|aJ|aJ
               ·linarith only[bad,f10,aJ,f13,f16,f19,aC,f5,f6,f7,f9,hh12]
               ·rcases lt_or_ge (τ/2) (5) with hh15|hh15
                ·linarith only[aJ,f11,hh15]
                ·rcases aF with aF|aF|aF
                 ·linarith only[bad,f10,f11,f13,f16,f19,f22,aF,aC,f5,f6,f9,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,aF,aC,f5,f6,f9,hh12,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,aF,aC,f5,f6,f9,hh12,hh15]
               ·linarith only[bad,f10,aJ,f13,f20,f22,f4,aC,f5,f6,f9,hh12]
           ·rcases f20 with f20|f20
            ·linarith only[f20,aH]
            ·linarith only[bad,f10,aG,f11,f13,f20,f22,f4,aC,f5,f6,f9,hh9]
       ·rcases f20 with f20|f20
        ·linarith only[f20,aH]
        ·rcases lt_or_ge t (1) with hh8|hh8
         ·linarith only[bad,f10,f11,f13,f15,f20,aI,f4,f6,f9,hh3,hh5,hh6,hh8]
         ·rcases aF with aF|aF|aF
          ·rcases lt_or_ge a (2) with hh10|hh10
           ·linarith only[bad,f10,f11,f15,f20,aI,f5,f6,f9,hh10,hh3,hh5,hh6,hh8]
           ·rcases lt_or_ge (a/2) (1) with hh11|hh11
            ·linarith only[f3,f4,hh10,hh11]
            ·linarith only[bad,f10,f13,f16,f19,f3,aF,f9,hh10,hh11,hh5]
          ·linarith only[bad,f10,f13,f15,f20,aH,aF,f4,f6,f9,hh5,hh8]
          ·linarith only[bad,f10,f13,f15,f20,aH,aF,f4,f6,f9,hh5,hh8]
   ·rcases lt_or_ge (t+4*τ-y) (1) with hh3|hh3
    ·rcases f20 with f20|f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,aH,f5,f9,hh0]
     ·linarith only[bad,f10,f13,f14,f15,f20,aH,f5,f6,f9,hh0,hh3]
    ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh5|hh5
      ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
       ·linarith only[bad,f10,f13,f14,f15,f19,aH,aD,f5,f9,hh0]
       ·linarith only[f13,f19,aD,f6,f7]
       ·linarith only[f14,f19,aI,aD,f7,hh5]
       ·linarith only[f14,f19,aI,aD,f7,hh5]
       ·linarith only[aD,hh3]
       ·linarith only[f13,f14,f19,aI,aD,f6,f7,hh5]
       ·linarith only[aD,hh4]
       ·rcases lt_or_ge ρ (1) with hh7|hh7
        ·linarith only[bad,f10,f13,f14,f15,f19,aH,f5,f9,hh0,hh7]
        ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
         ·linarith only[bad,f10,f13,f15,f19,f4,aC,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,aC,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,aC,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,aC,f7,hh7]
         ·linarith only[aC,hh3]
         ·linarith only[bad,f10,f13,f15,f19,aC,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[aC,hh4]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·rcases lt_or_ge τ (3) with hh11|hh11
            ·linarith only[f19,aD,f7,hh10,hh11,hh7]
            ·rcases lt_or_ge (τ/2) (2) with hh12|hh12
             ·linarith only[f11,hh11,hh12]
             ·rcases aG with aG|aG|aG
              ·linarith only[aG,f11,hh12]
              ·rcases f20 with f20|f20
               ·linarith only[f20,hh11]
               ·linarith only[bad,f10,aG,f13,f14,f16,f20,aH,aC,f5,f9]
              ·linarith only[bad,f10,aG,f13,f14,f19,aH,f5,f9,hh0]
           ·rcases f20 with f20|f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
            ·linarith only[bad,f10,f13,f15,f20,aH,aI,f5,f9,hh0,hh10,hh7]
          ·linarith only[bad,f10,f13,f15,f16,f19,aH,aC,f5,f9,hh9]
         ·rcases f20 with f20|f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·rcases lt_or_ge (t+4*τ-y) (7) with hh10|hh10
           ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh10,hh7]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh11|hh11
            ·rcases lt_or_ge φ (1) with hh12|hh12
             ·linarith only[bad,f10,f13,f15,f20,aH,aC,f5,f6,f9,hh10,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13
              ·rcases lt_or_ge τ (3) with hh14|hh14
               ·linarith only[f19,aD,f7,hh13,hh14,hh7]
               ·rcases lt_or_ge (τ/2) (2) with hh15|hh15
                ·linarith only[f11,hh14,hh15]
                ·rcases aG with aG|aG|aG
                 ·linarith only[aG,f11,hh15]
                 ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                  ·linarith only[aG,f11,hh17]
                  ·rcases lt_or_ge ρ (3) with hh18|hh18
                   ·linarith only[f11,f14,aH,hh17,hh18]
                   ·rcases aJ with aJ|aJ|aJ
                    ·linarith only[bad,f10,aJ,f13,f16,f19,aC,f5,f6,f7,f9,hh18]
                    ·rcases lt_or_ge (τ/2) (5) with hh20|hh20
                     ·linarith only[aJ,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f14,f16,f19,aH,aC,f5,f6,f9,hh20]
                    ·linarith only[bad,f10,aJ,f13,f14,f19,aH,f5,f9,hh12]
                 ·linarith only[bad,f10,aG,f13,f14,f19,aH,f5,f9,hh12]
              ·linarith only[bad,f10,f13,f15,f20,aH,aI,f5,f9,hh12,hh13,hh7]
            ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh12|hh12
             ·rcases lt_or_ge φ (1) with hh13|hh13
              ·linarith only[f13,f19,aC,f6,f7,hh12,hh13]
              ·linarith only[bad,f10,f13,f16,f19,aH,f5,f9,hh11,hh13]
             ·linarith only[bad,f10,f13,f15,f20,aH,f5,f6,f9,hh0,hh10,hh12]
      ·linarith only[aI,hh4,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f10,f13,f14,f15,f19,f20,aH,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f15,f20,aH,f5,f6,f9,hh0,hh3,hh4]
  ·rcases lt_or_ge (t+4*τ-y) (1) with hh2|hh2
   ·rcases f20 with f20|f20
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,f5,f6,f9,hh0,hh2]
   ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh3|hh3
    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh4|hh4
     ·rcases aD with aD|aD|aD|aD|aD|aD|aD|aD
      ·linarith only[bad,f10,f13,f14,f15,f19,aI,aD,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,aD,f6,f7]
      ·linarith only[f14,f19,aI,aD,f7,hh4]
      ·linarith only[f14,f19,aI,aD,f7,hh4]
      ·linarith only[aD,hh2]
      ·linarith only[f13,f14,f19,aI,aD,f6,f7,hh4]
      ·linarith only[aD,hh3]
      ·rcases lt_or_ge ρ (1) with hh6|hh6
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[bad,f10,f13,f14,f15,f19,aD,aC,f5,f9,hh0,hh4]
        ·linarith only[f13,f19,aC,f6,f7]
        ·linarith only[f14,f19,aD,aC,hh4,hh6]
        ·linarith only[f14,f19,aD,aC,hh4,hh6]
        ·linarith only[aC,hh2]
        ·linarith only[f14,f19,f22,aD,aC,f6,hh4,hh6]
        ·linarith only[aC,hh3]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·linarith only[f14,f19,f3,f4,aD,hh4,hh6,hh8]
         ·linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8]
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·linarith only[f14,f19,f3,f4,aD,hh4,hh6,hh8]
         ·linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8]
       ·rcases aC with aC|aC|aC|aC|aC|aC|aC|aC|aC
        ·linarith only[bad,f10,f13,f15,f19,f4,aC,f7,f9,hh0,hh6]
        ·linarith only[f13,f19,aC,f6,f7]
        ·linarith only[bad,f10,f13,f15,f19,aC,f5,f7,f9,hh0,hh6]
        ·linarith only[f19,aC,f7,hh6]
        ·linarith only[aC,hh2]
        ·linarith only[bad,f10,f13,f15,f19,aC,f5,f6,f7,f9,hh0,hh6]
        ·linarith only[aC,hh3]
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh8|hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9
          ·rcases lt_or_ge τ (3) with hh10|hh10
           ·linarith only[f19,aD,f7,hh10,hh6,hh9]
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f11,hh10,hh11]
            ·rcases aG with aG|aG|aG
             ·linarith only[aG,f11,hh11]
             ·rcases f20 with f20|f20
              ·linarith only[f20,hh10]
              ·rcases lt_or_ge (τ/2) (3) with hh14|hh14
               ·linarith only[aG,f11,hh14]
               ·linarith only[bad,f10,f11,f13,f16,f20,f22,aC,f5,f9,hh14,hh6]
             ·linarith only[bad,f10,aG,f13,f14,f19,f22,f5,f9,hh0]
          ·rcases f20 with f20|f20
           ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
           ·linarith only[bad,f10,f13,f15,f20,aI,f4,aC,f5,f9,hh6,hh9]
         ·rcases f20 with f20|f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
          ·rcases lt_or_ge φ (2) with hh10|hh10
           ·linarith only[bad,f10,f13,f15,f20,f4,aC,f5,f9,hh10,hh6]
           ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh11|hh11
            ·rcases lt_or_ge τ (3) with hh12|hh12
             ·linarith only[f19,f7,hh11,hh12,hh8]
             ·rcases lt_or_ge (τ/2) (2) with hh13|hh13
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f10,f11,f13,f16,f20,f4,aC,f9,hh13,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f20,f4,f5,f9,hh10,hh11,hh6]
        ·rcases f20 with f20|f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
         ·rcases lt_or_ge (t+4*τ-y) (7) with hh9|hh9
          ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh6,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh10|hh10
           ·rcases lt_or_ge φ (1) with hh11|hh11
            ·linarith only[bad,f10,f13,f15,f20,aC,f5,f6,f9,hh11,hh6,hh9]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh12|hh12
             ·rcases lt_or_ge τ (3) with hh13|hh13
              ·linarith only[f19,aD,f7,hh12,hh13,hh6]
              ·rcases lt_or_ge (τ/2) (2) with hh14|hh14
               ·linarith only[f11,hh13,hh14]
               ·rcases aG with aG|aG|aG
                ·linarith only[aG,f11,hh14]
                ·rcases lt_or_ge (τ/2) (3) with hh16|hh16
                 ·linarith only[aG,f11,hh16]
                 ·rcases lt_or_ge ρ (3) with hh17|hh17
                  ·rcases lt_or_ge (ρ/2) (1) with hh18|hh18
                   ·linarith only[bad,f10,f11,f12,f14,f16,f19,f22,f4,f9,hh11,hh16,hh18]
                   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-4) with hh19|hh19
                    ·linarith only[bad,f10,f14,f16,f19,f22,f4,aD,aC,f6,f9,hh17,hh19]
                    ·linarith only[bad,f10,f11,f12,f13,f16,f20,aI,f4,aC,f6,f9,hh16,hh18,hh19]
                  ·rcases aJ with aJ|aJ|aJ
                   ·linarith only[bad,f10,aJ,f13,f16,f19,aC,f5,f6,f7,f9,hh17]
                   ·rcases lt_or_ge (τ/2) (5) with hh19|hh19
                    ·linarith only[aJ,f11,hh19]
                    ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,aC,f5,f6,f9,hh19]
                   ·linarith only[bad,f10,aJ,f13,f19,f22,f5,f7,f9,hh11]
                ·linarith only[bad,f10,aG,f13,f14,f19,f22,f5,f9,hh11]
             ·linarith only[bad,f10,f13,f15,f20,aI,f4,f5,f9,hh11,hh12,hh6]
           ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh11|hh11
            ·rcases lt_or_ge φ (1) with hh12|hh12
             ·linarith only[f13,f19,aC,f6,f7,hh11,hh12]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13
              ·rcases aG with aG|aG|aG
               ·rcases lt_or_ge (τ/2) (2) with hh15|hh15
                ·linarith only[f11,f19,aD,f7,hh13,hh15,hh6]
                ·linarith only[aG,f11,hh15]
               ·rcases lt_or_ge (τ/2) (3) with hh15|hh15
                ·linarith only[aG,f11,hh15]
                ·linarith only[bad,f10,f11,f13,f16,f19,f4,aC,f6,f9,hh10,hh15,hh6]
               ·linarith only[bad,f10,aG,f13,f14,f19,f22,f5,f9,hh12]
              ·linarith only[bad,f10,f13,f15,f20,aI,f4,f5,f9,hh12,hh13,hh6]
            ·linarith only[bad,f10,f13,f15,f20,f4,aC,f5,f6,f9,hh11,hh6]
     ·linarith only[aI,hh3,hh4]
    ·rcases f20 with f20|f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
     ·rcases lt_or_ge a (1) with hh5|hh5
      ·linarith only[bad,f10,f13,f15,f20,f5,f6,f9,hh0,hh2,hh3,hh5]
      ·rcases lt_or_ge t (1) with hh6|hh6
       ·linarith only[f13,f19,f6,hh5,hh6]
       ·rcases aH with aH|aH|aH
        ·rcases lt_or_ge τ (1) with hh8|hh8
         ·linarith only[bad,f10,f15,f20,f22,aH,f4,f6,f9,hh0,hh6,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f4,f9,hh0,hh3,hh8]
        ·linarith only[bad,f10,f13,f15,f20,f22,aH,f4,f9,hh0,hh3]
        ·linarith only[aH,hh5]
theorem K8A {j:ℕ} (lev:j=0) :
 kRE ⟨319067,1447464,0,138397,-1445360,1445360,412960⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=aq s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=av s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=aw s div info lev
  by_cases ap:(1:ℤ)<=a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=aA s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=aB s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeFirst70
