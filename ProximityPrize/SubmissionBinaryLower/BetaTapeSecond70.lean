import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJg {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f27 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 <= φ+1 := by clear * - floor0;omega
 have f33 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f34 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f39 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge (t/2) 0
 ·linarith only[f13,f19,f26,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain f22|f22:=f22
   ·linarith only[f20,f22]
   ·obtain hh3|hh3:=lt_or_ge ρ (-1)
    ·obtain hh4|hh4:=lt_or_ge t 2
     ·linarith only[f13,f14,f19,f6,f8,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f26,hh4,hh5]
      ·linarith only[bad,f10,f13,f20,f22,f27,f28,f4,f6,f9,hh5]
    ·linarith only[bad,f10,f13,f14,f20,f27,f5,f6,f9,hh0,hh3]
  ·obtain f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39:=f39
   ·linarith only[f20,f39]
   ·linarith only[f13,f20,f39,f6,f7]
   ·linarith only[f14,f20,f39,f7]
   ·linarith only[f14,f20,f39,f7]
   ·linarith only[f13,f19,f20,f39,f6,f7]
   ·linarith only[f13,f14,f20,f39,f6,f7]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f23|f23|f23:=f23
     ·linarith only[f20,f23]
     ·obtain f116|f116|f116|f116:=f116
      ·linarith only[f116,f20]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
     ·linarith only[bad,f10,f11,f13,f19,f23,f28,f39,f4,f9,hh3]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f13,f19,f20,f23,f39,f4,f5,f6,f9]
    ·linarith only[bad,f10,f13,f14,f19,f20,f23,f39,f5,f6,f9]
   ·linarith only[bad,f10,f13,f14,f20,f39,f4,f5,f6,f9]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f13,f19,f20,f23,f28,f39,f4,f9]
    ·linarith only[bad,f10,f13,f14,f19,f20,f23,f39,f4,f9]
   ·linarith only[bad,f10,f13,f14,f19,f20,f39,f4,f9]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·obtain f104|f104|f104:=f104
     ·linarith only[bad,f10,f104,f13,f19,f23,f28,f39,f4,f9]
     ·obtain f116|f116|f116|f116:=f116
      ·linarith only[f116,f20]
      ·linarith only[bad,f10,f104,f116,f13,f19,f23,f39,f4,f9]
      ·linarith only[bad,f10,f104,f116,f13,f19,f28,f39,f4,f9]
      ·linarith only[bad,f10,f104,f116,f13,f19,f28,f39,f4,f9]
     ·obtain f116|f116|f116|f116:=f116
      ·linarith only[f116,f20]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f10,f116,f13,f19,f23,f28,f39,f4,f9]
    ·linarith only[bad,f10,f13,f19,f20,f23,f39,f4,f5,f9]
private theorem uDJh {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 <= (8*a+20*ρ-8*τ)-a+11 \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;omega
 have f27 : 0 <= (8*a+20*ρ-8*τ)-(-3) \/ 0 <= (-5)-(8*a+20*ρ-8*τ) \/ 0 <= τ-(1) \/ 0 <= (-1)-τ \/ 0 <= a-(8) \/ 0 <= (6)-a \/ 0 <= H-5 := by clear * - first;omega
 have f31 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f33 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 <= φ+1 := by clear * - floor0;omega
 have f39 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f32,hh0,hh2]
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·linarith only[f19,f20,f26,f31,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f26,f6,f8,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f32,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·linarith only[f26,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·linarith only[f19,f20,f26,f31,hh10,hh15]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f12,f27,f3,f4,f8,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·linarith only[f13,f19,f3,f4,f6,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·linarith only[f32,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·linarith only[bad,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·linarith only[bad,f10,f19,f24,f26,f34,f4,f8,f9,hh10]
           ·linarith only[bad,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
    ·linarith only[f20,f26]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f26,f45,f7,hh3]
     ·linarith only[f11,f20,f26,f45,f7,hh3]
     ·linarith only[f11,f19,f45,hh0,hh3]
     ·linarith only[f11,f26,f45,f7,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·linarith only[bad,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6]
           ·linarith only[bad,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·linarith only[bad,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7]
      ·linarith only[bad,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
private theorem uDJi {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 <= -a /\ 0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0) \/ 0 <= a-1 /\ 0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1 /\ 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -τ \/ 0 <= H-a-1 := by clear * - pos d;omega
 have f35 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f37 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 <= φ+1 := by clear * - floor0;omega
 have f39 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f13,f19,f36,f6,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[f11,f14,f49,f7,hh4]
      ·linarith only[f11,f14,f20,f49,f7,hh4]
      ·linarith only[f11,f19,f37,f49,hh1,hh2,hh4]
      ·linarith only[f11,f14,f37,f49,f7,hh1,hh2,hh4]
      ·linarith only[bad,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[f11,f19,f49,hh1,hh4]
      ·linarith only[bad,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f20,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·linarith only[f20,f49]
        ·linarith only[f49,hh5]
        ·linarith only[f28,f49,f7,hh6]
        ·linarith only[f20,f28,f49,f7,hh6]
        ·linarith only[f19,f49,hh5,hh6]
        ·linarith only[f28,f49,f7,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·linarith only[f20,f48]
          ·linarith only[f48,hh5]
          ·linarith only[f28,f48,f7,hh6]
          ·linarith only[f20,f28,f48,f7,hh6]
          ·linarith only[f19,f48,hh5,hh6]
          ·linarith only[f28,f48,f7,hh5,hh6]
          ·linarith only[bad,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[bad,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[f20,f49,f7,hh4]
      ·linarith only[bad,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f36,hh5,hh6]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·linarith only[f20,f22,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·linarith only[bad,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
       ·linarith only[f20,f49]
       ·linarith only[f49,hh1]
       ·linarith only[f11,f26,f28,f49,hh5]
       ·linarith only[f11,f20,f26,f28,f49,hh5]
       ·linarith only[f11,f19,f49,hh1,hh5]
       ·linarith only[f11,f13,f20,f21,f26,f49,f6,hh5]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[bad,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f13,f20,f3,f39,f4,f42,f49,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·linarith only[f13,f20,f36,f6,hh10,hh9]
           ·linarith only[bad,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9]
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f20,f48]
         ·linarith only[f48,hh1]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f11,f19,f48,hh1,hh5]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f10,f13,f20,f21,f26,f27,f38,f4,f9]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f49,hh1]
      ·linarith only[f11,f14,f26,f49,hh4]
      ·linarith only[f11,f14,f20,f26,f49,hh4]
      ·linarith only[f11,f19,f26,f28,f49,f6,hh4]
      ·linarith only[f11,f14,f20,f26,f28,f49,f6,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
private theorem uDJj {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 <= a-1 /\ 0 <= -(a-1) := by clear * - sim;omega
 have f27 : 0 <= φ+1 := by clear * - floor0;omega
 have f32 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f19,f22,f6,hh0]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f14,f20,f22,f27,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f20,hh2]
   ·obtain f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38:=f38
    ·linarith only[f20,f38]
    ·linarith only[f38,hh0]
    ·linarith only[f11,f14,f22,f38,hh2]
    ·linarith only[f11,f14,f20,f22,f38,hh2]
    ·linarith only[f11,f19,f38,hh0,hh2]
    ·linarith only[f11,f14,f22,f38,hh0,hh2]
    ·linarith only[bad,f10,f11,f13,f19,f22,f27,f38,f4,f9,hh2]
    ·obtain hh4|hh4:=lt_or_ge H 1
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f19,f22,f38,f4,f6,f9,hh6]
      ·linarith only[bad,f10,f11,f113,f13,f19,f22,f27,f4,f9,hh2,hh5]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f20,f22,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·linarith only[bad,f10,f113,f14,f19,f22,f38,f4,f6,f9,hh5,hh6]
       ·linarith only[bad,f10,f11,f113,f19,f22,f27,f4,f6,f9,hh2,hh5,hh6]
    ·linarith only[bad,f10,f11,f13,f14,f20,f22,f38,f4,f6,f9,hh2]
    ·linarith only[bad,f10,f11,f13,f14,f19,f22,f38,f4,f9,hh2]
    ·linarith only[bad,f10,f11,f13,f14,f19,f38,f4,f9,hh2]
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·linarith only[f11,f14,f22,hh2,hh5]
      ·linarith only[bad,f10,f13,f14,f19,f22,f38,f4,f9,hh5]
     ·linarith only[bad,f10,f11,f113,f13,f19,f22,f27,f4,f9,hh2,hh4]
private theorem uDJk {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f8 : 0 <= τ := by clear * - ht;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - yl yh;omega
 have f20 : 0 <= -τ \/ 0 <= -y := by clear * - yu;omega
 have f22 : 0 <= (8*a+20*ρ-8*τ)-a+3*y \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -(a%2) \/ 0 <= -ρ-2 /\ 0 <= 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 <= τ-(2) \/ 0 <= (0)-τ \/ 0 <= (8*a+20*ρ-8*τ)-(5) \/ 0 <= (3)-(8*a+20*ρ-8*τ) \/ 0 <= H-1 := by clear * - e1 mh;omega
 have f30 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f35 : 0 <= φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 <= φ+1 := by clear * - floor0;omega
 have f37 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f41 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f42 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) \/ 0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)+315536*(y)-1468734*(τ)+1566816*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge (t/2) 0
  ·linarith only[f13,f19,f34,f6,f7,hh1]
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge τ 1
      ·linarith only[f19,f30,f33,f7,hh3,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[f20,hh5]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f47,hh5]
        ·linarith only[f13,f19,f47,f6,f7]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·obtain hh9|hh9:=lt_or_ge ρ (-1)
          ·obtain hh10|hh10:=lt_or_ge a 6
           ·linarith only[f30,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            ·linarith only[f13,f31,f8,hh10,hh11,hh4]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·linarith only[f13,f31,f33,f8,hh10,hh12,hh4]
             ·linarith only[f13,f19,f31,f33,f8,hh12,hh4]
          ·linarith only[bad,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            ·linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9]
              ·linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·linarith only[bad,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              ·obtain f31|f31|f31:=f31
               ·linarith only[bad,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5]
               ·linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·linarith only[bad,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5]
      ·linarith only[bad,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f14,f30,f35,f47,f7,hh0,hh1]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f30,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[bad,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·linarith only[bad,f10,f13,f20,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·linarith only[bad,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5]
           ·linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f13,f14,f19,f30,f47,f6,f7]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]
theorem uBYi {j:ℕ} (lev:j=1) :
 uAC6 ⟨315536,1475712,0,315536,-1468734,0,1566816⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJg s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJh s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJi s div info lev
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJj s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJk s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
