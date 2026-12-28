import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def rateTwoJ076: Rate:=⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩
private theorem uDJK76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H+1:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f25: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f28: 0≤φ+1:=by clear * - floor0;omega
 have f37: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge (ρ/2) 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f20|f20:=f20
   ·linarith only[f14,f19,f20,f25,f7,hh1]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,f28,f4,f9,hh0,hh1]
    ·first | linarith only[bad,f10,f12,f14,f15,f20,f23,f25,f28,f4,f9,hh0,hh1] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,f27,f4,f9,hh1]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f15,f16,f20,f23,f28,f4,f9,hh0]
    ·linarith only[bad,f10,f12,f14,f15,f19,f20,f23,f27,f4,f9,hh0,hh1]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f12,f13,f15,f19,f20,f28,f5,f7,f9,hh0]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[f20,f37]
   ·linarith only[f13,f20,f37,f6,f7]
   ·linarith only[bad,f10,f12,f13,f15,f20,f28,f37,f5,f7,f9,hh0]
   ·linarith only[f12,f20,f37,f7,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f20,f28,f37,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) (-1)
    ·obtain hh4|hh4:=lt_or_ge τ 2
     ·linarith only[bad,f10,f12,f13,f15,f20,f28,f5,f7,f9,hh0,hh4]
     ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
      ·linarith only[f20,f40]
      ·linarith only[f13,f20,f40,f6,f7]
      ·linarith only[f14,f40,f7,hh4]
      ·linarith only[f14,f20,f40,f7,hh4]
      ·linarith only[f13,f19,f40,f6,f7,hh4]
      ·linarith only[f13,f14,f20,f40,f6,f7,hh4]
      ·linarith only[f40,hh3]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f9,hh6,hh7]
         ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f9,hh6,hh7]
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,f4,f40,f5,f9,hh7]
         ·linarith only[bad,f10,f13,f14,f16,f19,f23,f40,f5,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge H 0
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f28,f5,f6,f9,hh4,hh6,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f40,f6,f9,hh0,hh6,hh8]
        ·linarith only[bad,f10,f12,f15,f19,f25,f4,f40,f9,hh0,hh4,hh6,hh7]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f12,f13,f15,f19,f4,f40,f6,f9,hh0,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·obtain f23|f23|f23:=f23
          ·linarith only[f20,f23]
          ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
          ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·linarith only[bad,f10,f104,f13,f16,f20,f5,f7,f9,hh6,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f104,f11,hh10]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain f23|f23|f23:=f23
             ·linarith only[f20,f23]
             ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
             ·linarith only[bad,f10,f11,f12,f14,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 7
             ·linarith only[bad,f10,f12,f13,f16,f20,f40,f5,f6,f7,f9,hh11,hh12]
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f16,f20,f23,f4,f40,f5,f6,f9,hh8]
              ·linarith only[bad,f10,f13,f14,f16,f20,f23,f40,f5,f6,f9,hh12]
          ·linarith only[bad,f10,f104,f13,f14,f20,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f5,f6,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f6,f9,hh0,hh6,hh7,hh8]
    ·linarith only[bad,f10,f12,f13,f15,f19,f27,f37,f4,f5,f9,hh0,hh3]

private theorem uDJL76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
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
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H+1:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+12∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24: 0≤(8*a+20*ρ-8*τ)-a+11∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26: 0≤(8*a+20*ρ-8*τ)+7∨0≤ H-a-1∧0≤τ-1:=by clear * - d pos;omega
 have f27: 0≤(8*a+20*ρ-8*τ)-(-3)∨0≤(-5)-(8*a+20*ρ-8*τ)∨0≤τ-(1)∨0≤(-1)-τ∨0≤ a-(8)∨0≤(6)-a∨0≤ H-5:=by clear * - first;omega
 have f31: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32: 0≤(t)-2*(t/2)∧0≤1-(t)+2*(t/2):=by omega
 have f33: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f34: 0≤φ+1:=by clear * - floor0;omega
 have f35: 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f38: 0≤(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)∧0≤1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge ρ 0
 ·obtain f26|f26:=f26
  ·obtain hh2|hh2:=lt_or_ge (ρ/2) 0
   ·obtain hh3|hh3:=lt_or_ge a 2
    ·linarith only[f26,f8,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain f20|f20:=f20
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·linarith only[f3,f4,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
        ·linarith only[bad,f10,f15,f19,f20,f26,f3,f34,f35,f6,f9,hh4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f38,hh4,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f15,f20,f26,f3,f34,f6,f9,hh4,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[f19,f20,f26,f31,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[bad,f10,f13,f15,f20,f31,f32,f34,f4,f6,f8,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 2
             ·linarith only[bad,f10,f15,f19,f20,f26,f32,f33,f35,f38,f4,f6,f9,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 0
              ·obtain hh14|hh14:=lt_or_ge φ 2
               ·obtain hh15|hh15:=lt_or_ge ρ (-2)
                ·obtain f24|f24:=f24
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·linarith only[f27,hh13]
                  ·linarith only[f24,f27,f8,hh15]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·linarith only[f24,f27,hh13]
                  ·linarith only[f26,f27,f8,hh15]
                  ·linarith only[bad,f10,f15,f19,f20,f26,f27,f34,f4,f9]
                 ·first | linarith only[bad,f10,f15,f19,f24,f26,f34,f4,f8,f9,hh15] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
                ·obtain hh16|hh16:=lt_or_ge a 5
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[bad,f10,f13,f15,f20,f3,f31,f34,f4,f8,f9,hh10,hh17]
                  ·linarith only[bad,f10,f15,f20,f3,f32,f34,f4,f6,f9,hh11,hh15,hh17]
                 ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f9,hh15,hh16]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·obtain hh16|hh16:=lt_or_ge ρ (-2)
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·linarith only[bad,f10,f15,f20,f26,f32,f4,f6,f9,hh11,hh14,hh16]
                ·obtain f24|f24:=f24
                 ·linarith only[bad,f10,f13,f15,f20,f24,f31,f4,f9,hh14,hh15]
                 ·linarith only[bad,f10,f13,f15,f20,f24,f31,f4,f8,f9,hh14,hh15]
              ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f9,hh13]
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
       ·first | linarith only[bad,f10,f15,f20,f23,f26,f34,f4,f9,hh0] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
   ·linarith only[f12,hh0,hh2]
  ·first | linarith only[bad,f10,f14,f15,f19,f26,f34,f4,f9,hh0] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f7,f9,hh0]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·linarith only[f20,f46]
     ·linarith only[f13,f20,f46,f6,f7]
     ·linarith only[f11,f26,f46,f7,hh3]
     ·linarith only[f11,f20,f26,f46,f7,hh3]
     ·linarith only[f11,f13,f19,f46,f6,f7,hh3]
     ·linarith only[f11,f13,f20,f26,f46,f6,f7,hh3]
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·linarith only[f20,f45]
      ·linarith only[f13,f20,f45,f6,f7]
      ·linarith only[f11,f19,f45,f46,hh3]
      ·linarith only[f11,f19,f45,f46,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·linarith only[f20,f43]
        ·linarith only[f13,f20,f43,f6,f7]
        ·linarith only[f11,f23,f43,hh3,hh5]
        ·linarith only[f11,f20,f23,f43,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,f43,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,f43,f6,hh3,hh5]
        ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
         ·linarith only[f20,f45]
         ·linarith only[f13,f20,f45,f6,f7]
         ·linarith only[f11,f19,f43,f45,hh3]
         ·linarith only[f11,f19,f43,f45,hh3]
         ·linarith only[f11,f13,f19,f43,f45,f6,hh3,hh5]
         ·linarith only[f11,f13,f19,f43,f45,f6,hh3,hh5]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[bad,f10,f16,f17,f19,f4,f46,f6,f9,hh0,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f46,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f26,f4,f46,f6,f9,hh0,hh10]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·linarith only[f20,f43]
          ·linarith only[f13,f20,f3,f4,f43,f6,hh7]
          ·linarith only[f11,f3,f4,f43,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,f43,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,f43,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,f43,f6,hh0,hh3,hh7]
          ·linarith only[f31,f43,hh8]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f3,f4,f43,hh0,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f19,f23,f26,f4,f46,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·linarith only[bad,f10,f13,f15,f19,f4,f46,f5,f9,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 9
        ·linarith only[bad,f10,f13,f16,f19,f5,f6,f7,f9,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f10,f13,f15,f20,f5,f7,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[f11,hh8,hh9]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f17,hh11]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f46,f9,hh11,hh12]
              ·linarith only[bad,f10,f11,f12,f16,f19,f23,f26,f4,f46,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
              ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
               ·linarith only[f20,f43]
               ·linarith only[f13,f20,f43,f6,f7]
               ·linarith only[f20,f26,f31,f43,f7,hh13]
               ·linarith only[f20,f26,f31,f43,f7,hh13]
               ·linarith only[f43,hh7]
               ·linarith only[f13,f20,f26,f31,f43,f6,f7,hh13]
               ·linarith only[f31,f43,hh13]
               ·obtain f23|f23|f23:=f23
                ·linarith only[f20,f23]
                ·linarith only[bad,f10,f13,f16,f20,f23,f4,f43,f46,f5,f9,hh13]
                ·linarith only[bad,f10,f13,f16,f20,f23,f26,f43,f46,f5,f9,hh13]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f31,f4,f46,f9,hh11,hh12,hh13]
           ·linarith only[bad,f10,f13,f17,f19,f26,f4,f46,f5,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·linarith only[f20,f43]
        ·linarith only[f13,f20,f43,f6,f7]
        ·linarith only[f11,f23,f43,hh3,hh5]
        ·linarith only[f11,f20,f23,f43,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,f43,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,f43,f6,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f46,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[bad,f10,f16,f17,f19,f23,f4,f46,f6,f9,hh0,hh10]
            ·linarith only[bad,f10,f13,f16,f17,f20,f23,f4,f46,f6,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f23,f4,f46,f6,f9,hh0,hh10]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·linarith only[f20,f43]
          ·linarith only[f13,f20,f3,f4,f43,f6,hh7]
          ·linarith only[f11,f3,f4,f43,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,f43,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,f43,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,f43,f6,hh0,hh3,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f3,f4,f43,f46,f6,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f3,f4,f43,hh0,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 0
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 8
        ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f7,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[bad,f10,f13,f15,f20,f46,f5,f6,f7,f9,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain f23|f23|f23:=f23
               ·linarith only[f20,f23]
               ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f46,f6,f9,hh12,hh13]
               ·linarith only[bad,f10,f11,f12,f16,f20,f23,f26,f4,f46,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f4,f46,f6,f9,hh12,hh14,hh5]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
                 ·linarith only[f20,f43]
                 ·linarith only[f13,f20,f43,f6,f7]
                 ·linarith only[f20,f26,f31,f43,f7,hh15]
                 ·linarith only[f20,f26,f31,f43,f7,hh15]
                 ·linarith only[f43,hh7]
                 ·linarith only[f13,f20,f26,f31,f43,f6,f7,hh15]
                 ·linarith only[f31,f43,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (-2)
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 26
                   ·linarith only[f13,f20,f26,f43,f6,f7,hh15,hh18]
                   ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
                    ·linarith only[f20,f44]
                    ·linarith only[f13,f20,f44,f6,f7]
                    ·linarith only[f20,f26,f35,f38,f44,f7,hh17,hh18]
                    ·linarith only[f20,f26,f35,f38,f44,f7,hh17,hh18]
                    ·linarith only[f44,hh7]
                    ·linarith only[f13,f20,f26,f44,f6,f7,hh18]
                    ·linarith only[f13,f20,f35,f38,f44,f6,f7,hh17]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·linarith only[f11,f20,f26,f43,f7,hh15,hh20]
                     ·obtain f108|f108|f108:=f108
                      ·linarith only[f108,f11,hh20]
                      ·obtain hh22|hh22:=lt_or_ge (τ/2) 5
                       ·linarith only[f108,f11,hh22]
                       ·obtain hh23|hh23:=lt_or_ge ρ 4
                        ·obtain f23|f23|f23:=f23
                         ·linarith only[f20,f23]
                         ·linarith only[bad,f10,f11,f13,f16,f20,f23,f4,f46,f6,f9,hh22,hh23]
                         ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh22,hh23]
                        ·obtain hh24|hh24:=lt_or_ge (ρ/2) 2
                         ·linarith only[f12,hh23,hh24]
                         ·obtain hh25|hh25:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                          ·linarith only[f26,hh25]
                          ·obtain hh26|hh26:=lt_or_ge φ 8
                           ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f7,f9,hh23,hh26]
                           ·obtain hh27|hh27:=lt_or_ge t 1
                            ·linarith only[bad,f10,f13,f16,f20,f5,f6,f9,hh25,hh26,hh27]
                            ·linarith only[bad,f10,f13,f16,f19,f4,f46,f6,f9,hh23,hh25,hh27]
                      ·linarith only[bad,f10,f108,f13,f20,f26,f4,f9,hh14]
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 27
                   ·linarith only[bad,f10,f16,f20,f26,f35,f38,f43,f46,f5,f6,f9,hh15,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge a 1
                    ·linarith only[bad,f10,f16,f19,f26,f35,f38,f43,f5,f6,f9,hh14,hh15,hh17,hh19]
                    ·obtain f23|f23|f23:=f23
                     ·linarith only[f20,f23]
                     ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f43,f46,f6,f9,hh15,hh17]
                     ·obtain f108|f108|f108:=f108
                      ·linarith only[f108,f20,f26,f43,hh15,hh19]
                      ·linarith only[bad,f10,f108,f16,f19,f23,f26,f35,f38,f4,f46,f6,f9,hh17]
                      ·linarith only[bad,f10,f108,f13,f20,f26,f4,f9,hh14]
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f11,f13,f16,f19,f31,f4,f6,f9,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,f10,f12,f13,f16,f19,f31,f4,f6,f9,hh13,hh14,hh15,hh16]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-5)
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f17,f20,f23,f4,f46,f5,f6,f9,hh5]
              ·linarith only[bad,f10,f13,f17,f20,f23,f26,f46,f5,f6,f9,hh12]
             ·linarith only[bad,f10,f11,f13,f17,f19,f46,f5,f6,f9,hh10,hh12,hh5]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) (-2)
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
            ·linarith only[f20,f43]
            ·linarith only[f13,f20,f43,f6,f7]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[f43,hh7]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[f43,hh9]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f20,f43,f7,hh10,hh8]
             ·linarith only[bad,f10,f13,f16,f17,f20,f4,f46,f6,f9,hh5,hh8]
             ·linarith only[bad,f10,f13,f17,f20,f4,f46,f5,f6,f9,hh5,hh8]
           ·linarith only[bad,f10,f13,f16,f19,f31,f33,f5,f7,f9,hh10,hh5]
          ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f9,hh5,hh7,hh9]
       ·obtain f24|f24:=f24
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f16,f19,f24,f35,f38,f4,f46,f6,f9,hh5,hh6]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20,f43,f6,f7]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,f34,f43,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,f34,f43,f5,f9,hh0]
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·linarith only[f20,f46]
     ·linarith only[f13,f20,f46,f6,f7]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,f33,f43,f46,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,f33,f43,f46,f5,f9,hh0]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
      ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
       ·linarith only[f20,f44]
       ·linarith only[f13,f20,f44,f6,f7]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f20,f26,f44,f46,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f4,f44,f46,f5,f6,f9]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f14,f20,f26,f44,f6,hh5,hh7]
        ·linarith only[bad,f10,f14,f16,f19,f26,f46,f5,f7,f9,hh7]
      ·linarith only[bad,f10,f14,f15,f16,f19,f26,f35,f46,f5,f6,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f15,f20,f26,f34,f5,f7,f9,hh0,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f15,f20,f26,f4,f46,f6,f9,hh5,hh6]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f16,f17,f20,f26,f33,f43,f5,f7,f9,hh6]
        ·linarith only[bad,f10,f14,f16,f17,f20,f26,f46,f5,f6,f7,f9]
        ·linarith only[bad,f10,f14,f17,f20,f26,f33,f43,f5,f7,f9]

private theorem uDJM76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26: 0≤-a∧0≤-(if (1:ℤ)≤ a then (1:ℤ) else 0)∨0≤ a-1∧0≤(if (1:ℤ)≤ a then (1:ℤ) else 0)-1∧0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27: 0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f35: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f38: 0≤φ+1:=by clear * - floor0;omega
 have f47: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0):=by clear * - zB;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
   ·obtain f20|f20:=f20
    ·linarith only[f14,f19,f20,f35,f7,hh2]
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[f20,f47]
      ·linarith only[f13,f20,f47,f6,f7]
      ·linarith only[f14,f20,f35,f47,f7,hh2]
      ·linarith only[f14,f20,f35,f47,f7,hh2]
      ·linarith only[f20,f21,f35,f47,f6,f7,hh2]
      ·linarith only[f20,f21,f35,f47,f6,f7,hh2]
      ·linarith only[f35,f47,hh2]
      ·linarith only[f37,f47,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f21,f26,f35,f38,f4,f7,f9,hh2]
     ·linarith only[f20,f21,f35,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f26,f37,f4,f8,f9,hh1,hh2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f26,f35,f38,f4,f9,hh2]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f10,f13,f14,f15,f19,f20,f26,f5,f9,hh1]
   ·obtain f21|f21|f21|f21:=f21
    ·linarith only[f20,f21]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
      ·linarith only[f20,f50]
      ·linarith only[f13,f20,f50,f6,f7]
      ·linarith only[f11,f14,f50,f7,hh4]
      ·linarith only[f11,f14,f20,f50,f7,hh4]
      ·linarith only[f11,f13,f19,f50,f6,f7,hh4]
      ·linarith only[f11,f13,f20,f21,f50,f6,f7,hh4]
      ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[f13,f20,f6,f7,hh7]
        ·linarith only[bad,f10,f11,f15,f19,f26,f5,f50,f6,f9,hh4,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,f7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh10,hh6,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh11,hh8]
          ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
           rcases divided with zP|zP
           ·by_cases hExc:1≤ a
            ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w84: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
             linarith only[w60,w84]
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
             have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
             have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
             have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w67: -φ+2≤(0:ℤ):=by clear * - hh6 zP dv ht hExc;omega
             have w68: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht hExc;omega
             have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1≤(0:ℤ):=by clear * - hh9 zP dv ht hExc;omega
             have w82: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w4,w23,w39,w59,w60,w67,w68,w69,w70,w82,zL]
           ·by_cases hExc:1≤ a
            ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w84: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
             linarith only[w60,w84]
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
             have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
             have w37: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
             have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w67: -φ+2≤(0:ℤ):=by clear * - hh6 zP dv ht hExc;omega
             have w68: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht hExc;omega
             have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1≤(0:ℤ):=by clear * - hh9 zP dv ht hExc;omega
             linarith only[w2,w3,w4,w23,w37,w39,w59,w60,w67,w68,w69,w70,zL]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f6,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,f7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 9
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f7,f9,hh6,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh11,hh6,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f104,f11,hh14]
               ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh14,hh8]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·by_cases hExc:1≤ a
                ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w88: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
                 linarith only[w60,w88]
                ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2)-283376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
                 have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
                 have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
                 have w31: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht hExc;omega
                 have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
                 have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w64: -4*a-20*ρ+8*τ-4*H+4≤(0:ℤ):=by clear * - f21 zP dv ht hExc;omega
                 have w66: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f50 zP dv ht hExc;omega
                 have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
                 have w73: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht hExc;omega
                 have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w4,w23,w31,w39,w59,w60,w64,w66,w69,w73,w74,zL]
               ·by_cases hExc:1≤ a
                ·have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w85: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w74,w85]
                ·have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w85: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w74,w85]
           ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh10,hh6,hh8,hh9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f14,f19,f6,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge H 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f20,f3,f4,f6,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f3,f38,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f27,f38,f4,f6,f9,hh8]
       ·linarith only[bad,f10,f15,f20,f22,f27,f38,f4,f6,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,f27,f38,f4,f9,hh4]
   ·obtain f21|f21|f21|f21:=f21
    ·linarith only[f20,f21]
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·linarith only[f20,f49]
     ·linarith only[f49,hh1]
     ·linarith only[bad,f10,f15,f20,f21,f26,f27,f38,f4,f49,f9]
     ·linarith only[bad,f10,f14,f15,f20,f21,f26,f27,f38,f4,f49,f9]
     ·linarith only[f13,f19,f20,f26,f49,f6]
     ·linarith only[f13,f20,f21,f26,f49,f6]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f49,f9,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 9
         ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f49,f9,hh1,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·linarith only[bad,f10,f13,f15,f19,f26,f27,f4,f49,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f13,f15,f20,f26,f27,f4,f9,hh11,hh7,hh9]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh12]
           ·linarith only[bad,f10,f13,f16,f19,f27,f4,f6,f9,hh10,hh7,hh8,hh9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f4,f49,f9,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f20,f47]
        ·linarith only[f47,hh1]
        ·linarith only[f14,f26,f47,hh5]
        ·linarith only[f14,f20,f26,f47,hh5]
        ·linarith only[f13,f19,f26,f47,f6,hh5]
        ·linarith only[f13,f20,f21,f26,f47,f6,hh5]
        ·linarith only[f35,f47,hh6]
        ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f47,f49,f9,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f21,f27,f35,f37,f4,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f49,f6,f9]
     ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f6,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f3,f4,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[f11,f26,f47,hh5,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[f11,f19,f47,hh1,hh5]
          ·linarith only[f11,f26,f47,hh1,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f19,f27,f4,f47,f49,f9,hh1,hh5,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·obtain f104|f104|f104:=f104
             ·linarith only[f104,f11,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f104,f11,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f27,f4,f49,f6,f9,hh13,hh14,hh7]
               ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f9,hh14]
             ·linarith only[bad,f10,f104,f13,f20,f21,f26,f27,f38,f4,f9]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
       ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh6]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f38,f4,f9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f38,f4,f9]

private theorem uDJN76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0≤ a-1∧0≤-(a-1):=by clear * - sim;omega
 have f26: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f27: 0≤φ+1:=by clear * - floor0;omega
 have f36: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f118: 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f19,f22,f6,hh0]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f14,f15,f20,f22,f27,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f20,hh2]
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
     ·linarith only[f20,f36]
     ·linarith only[f36,hh0]
     ·linarith only[f11,f14,f22,f36,hh2]
     ·linarith only[f11,f14,f20,f22,f36,hh2]
     ·linarith only[f11,f19,f36,hh0,hh2]
     ·linarith only[f11,f14,f22,f36,hh0,hh2]
     ·linarith only[bad,f10,f11,f13,f15,f19,f22,f27,f36,f4,f9,hh2]
     ·obtain f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38:=f38
      ·linarith only[f20,f38]
      ·linarith only[f38,hh0]
      ·linarith only[f14,f20,f22,f36,f38,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh0,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh0,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f20,f22,f38,f4,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f16,f20,f22,f36,f38,f4,f9,hh0,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh6]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
          ·obtain hh10|hh10:=lt_or_ge τ 7
           ·linarith only[f14,f20,f22,f36,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 4
            ·linarith only[f11,hh10,hh11]
            ·obtain f108|f108|f108:=f108
             ·linarith only[f108,f11,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f108,f11,hh13]
              ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh13]
             ·linarith only[bad,f10,f108,f13,f14,f20,f26,f36,f4,f9]
          ·linarith only[bad,f10,f11,f118,f13,f16,f19,f22,f26,f4,f9,hh8,hh9]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
    ·linarith only[bad,f10,f11,f118,f13,f15,f19,f22,f26,f4,f9,hh2,hh3]

private theorem uDJO76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - yl yh;omega
 have f20: 0≤-τ∨0≤-y:=by clear * - yu;omega
 have f22: 0≤(8*a+20*ρ-8*τ)-a+3*y∨0≤(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f30: 0≤(8*a+20*ρ-8*τ)-1∨0≤τ-1∨0≤-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31: 0≤(8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0≤(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0≤(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f36: 0≤φ+1:=by clear * - floor0;omega
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f13,f19,f45,f6,f7]
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh1]
   ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh1]
   ·linarith only[f33,f45,hh1]
   ·linarith only[f35,f45,hh0]
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f15,f35,f4,f6,f7,f8,f9,hh0,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain f22|f22:=f22
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f13,f15,f31,f35,f4,f8,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f15,f31,f36,f4,f6,f8,f9,hh2,hh4,hh5]
        ·linarith only[bad,f10,f13,f15,f31,f36,f4,f6,f8,f9,hh2,hh5]
       ·linarith only[bad,f10,f13,f15,f22,f35,f4,f8,f9,hh0,hh1,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[bad,f10,f15,f20,f30,f36,f5,f6,f9,hh2,hh4,hh5]
       ·linarith only[f20,hh5]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
      ·linarith only[f33,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 4
        ·first | linarith only[bad,f10,f13,f15,f19,f35,f4,f8,f9,hh0,hh5,hh7] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[f3,f4,hh7,hh8]
         ·obtain f22|f22:=f22
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f12,f15,f19,f22,f3,f31,f36,f4,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f19,f3,f31,f36,f8,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f15,f22,f3,f31,f36,f9,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·linarith only[f33,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge a 7
             ·linarith only[bad,f10,f13,f15,f19,f3,f35,f8,f9,hh0,hh11,hh12,hh8]
             ·obtain f20|f20:=f20
              ·first | linarith only[bad,f10,f13,f15,f19,f20,f22,f36,f4,f9,hh12] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
              ·obtain f31|f31|f31:=f31
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
          ·linarith only[bad,f10,f13,f15,f19,f22,f3,f35,f4,f9,hh0,hh5,hh8]
       ·linarith only[bad,f10,f12,f13,f15,f19,f33,f36,f4,f8,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f14,f15,f19,f30,f33,f36,f5,f6,f9,hh1,hh2]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[bad,f10,f13,f15,f19,f30,f45,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f19,f30,f33,f45,f7,hh5]
       ·linarith only[f19,f30,f33,f45,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f45,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f45,f6,f7,hh5]
       ·linarith only[f45,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f15,f19,f30,f5,f9,hh0,hh3,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,f48,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,f48,f7,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[f48,hh4]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
           ·linarith only[bad,f10,f13,f15,f20,f48,f5,f9,hh3,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[f19,f45,f7,hh11,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·obtain f104|f104|f104:=f104
               ·linarith only[f104,f11,hh13]
               ·linarith only[bad,f10,f104,f13,f16,f19,f30,f48,f5,f9,hh3]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                 have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                 have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w75: -((τ)/2)+2≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w6,w8,w25,w33,w64,w65,w70,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh11,hh3,hh7,hh9]
           ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
            rcases divided with zP|zP
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
             have w69: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             have w84: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w6,w7,w25,w65,w69,w71,w72,w84,zL]
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             linarith only[w2,w3,w6,w7,w25,w42,w43,w65,w71,w72,zL]
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f7,f9,hh10,hh7]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f7,f9,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·linarith only[f19,f45,f7,hh13,hh14,hh7]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,hh14,hh15]
                ·obtain f104|f104|f104:=f104
                 ·linarith only[f104,f11,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·linarith only[f104,f11,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·linarith only[f11,f30,hh17,hh18,hh3]
                   ·obtain f108|f108|f108:=f108
                    ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh18]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·linarith only[f108,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f16,f19,f30,f48,f5,f6,f9,hh20,hh3]
                    ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                     rcases divided with zP|zP
                     ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                      have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                      have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                      have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                      have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                      have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                      have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                      have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                      have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                      have w80: -ρ+3≤(0:ℤ):=by clear * - hh18 zP dv ht;omega
                      have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w2,w3,w5,w6,w7,w25,w64,w65,w70,w80,w81,zL]
                     ·have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      have w92: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w81,w92]
                 ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                  rcases divided with zP|zP
                  ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                   have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                   have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                   have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                   have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                   have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                   have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                   have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                   have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                   have w77: -((τ)/2)+2≤(0:ℤ):=by clear * - hh15 zP dv ht;omega
                   have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w2,w3,w5,w6,w7,w25,w33,w64,w65,w70,w77,w78,zL]
                  ·have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   have w89: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w78,w89]
              ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh12,hh13,hh3,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                have w87: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w7,w25,w65,w73,w74,w75,w87,zL]
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                linarith only[w2,w3,w6,w7,w25,w43,w65,w73,w74,w75,zL]
             ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh12,hh3,hh7]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f15,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f15,f22,f31,f4,f6,f9,hh0,hh4,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f12,f13,f19,f30,f6,f8,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f22,f4,f6,f9,hh0,hh10,hh5,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f19,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f31,f4,f6,f8,f9,hh0,hh4,hh5]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,hh6,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f48,hh6]
         ·linarith only[f48,hh4]
         ·linarith only[f11,f30,f48,hh3,hh7]
         ·linarith only[f11,f19,f30,f48,hh3,hh7]
         ·linarith only[f11,f48,hh4,hh5,hh7]
         ·linarith only[f11,f30,f48,hh3,hh4,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[f11,f3,f30,f4,hh10,hh7,hh9]
           ·obtain f104|f104|f104:=f104
            ·linarith only[bad,f10,f104,f16,f4,f48,f6,f9,hh10,hh3,hh4,hh5]
            ·linarith only[bad,f10,f104,f16,f3,f30,f4,f48,f6,f9,hh4,hh5,hh9]
            ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
             rcases divided with zP|zP
             ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w24: a-2*((a)/2)-1≤(0:ℤ):=by clear * - f4 zP dv ht;omega
              have w60: -a-H-y+2*t≤(0:ℤ):=by clear * - f111 zP dv ht;omega
              have w63: -7*a-20*ρ+8*τ-3*y≤(0:ℤ):=by clear * - f22 zP dv ht;omega
              have w66: -t+1≤(0:ℤ):=by clear * - hh4 zP dv ht;omega
              have w67: y-1≤(-1:ℤ):=by clear * - hh5 zP dv ht;omega
              have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
              have w71: ((a)/2)-1≤(-1:ℤ):=by clear * - hh9 zP dv ht;omega
              have w72: -ρ+1≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w2,w3,w24,w60,w63,w66,w67,w70,w71,w72,w73,zL]
             ·have w73: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w84: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w73,w84]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f9,hh10,hh9]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh5,hh9]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[f11,f3,f30,f4,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[bad,f10,f11,f15,f4,f6,f9,hh0,hh10,hh12,hh3,hh4,hh5]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f104,f11,hh14]
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[f11,f12,f3,f30,f4,hh14,hh15,hh9]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
                  ·linarith only[f45,hh6]
                  ·linarith only[f45,hh4]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3,hh4]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3,hh4]
                  ·linarith only[f33,f45,hh16]
                  ·obtain hh18|hh18:=lt_or_ge φ 5
                   ·linarith only[f45,f48,hh16,hh18,hh4]
                   ·obtain hh19|hh19:=lt_or_ge (t+4*τ-y) 28
                    ·linarith only[f19,f30,f45,hh16,hh19,hh3,hh4]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·linarith only[f11,f19,f30,f45,hh16,hh20,hh3]
                     ·linarith only[bad,f10,f11,f16,f3,f30,f4,f48,f6,f9,hh20,hh4,hh5,hh9]
                 ·linarith only[bad,f10,f11,f16,f3,f33,f4,f6,f9,hh0,hh14,hh16,hh4,hh5,hh9]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                have w24: a-2*((a)/2)-1≤(0:ℤ):=by clear * - f4 zP dv ht;omega
                have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                have w63: -7*a-20*ρ+8*τ-3*y≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                have w66: -t+1≤(0:ℤ):=by clear * - hh4 zP dv ht;omega
                have w67: y-1≤(-1:ℤ):=by clear * - hh5 zP dv ht;omega
                have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                have w71: ((a)/2)-1≤(-1:ℤ):=by clear * - hh9 zP dv ht;omega
                have w74: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w4,w24,w33,w63,w66,w67,w70,w71,w74,w75,zL]
               ·have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w86: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w75,w86]
            ·linarith only[bad,f10,f16,f3,f4,f48,f6,f9,hh10,hh11,hh4,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f6,f9,hh10,hh9]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30,f33,hh3,hh5,hh6]
        ·linarith only[f20,hh5]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[bad,f10,f13,f15,f19,f33,f4,f8,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f3,f4,hh7,hh8]
         ·obtain f20|f20:=f20
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·linarith only[bad,f10,f13,f15,f20,f3,f30,f9,hh0,hh10,hh5,hh8]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 0
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 1
             ·linarith only[f30,hh12]
             ·linarith only[bad,f10,f13,f15,f20,f4,f9,hh0,hh12,hh5]
            ·linarith only[bad,f10,f12,f13,f15,f20,f3,f9,hh0,hh11,hh5,hh7,hh8]
          ·linarith only[f20,hh5]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f30,hh3]
    ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
     ·linarith only[f30,f48]
     ·linarith only[f13,f19,f48,f6,f7]
     ·linarith only[f11,f14,f48,f7,hh3]
     ·linarith only[f11,f14,f19,f48,f7,hh3]
     ·linarith only[f11,f13,f19,f48,f6,f7,hh3]
     ·linarith only[f11,f13,f14,f19,f48,f6,f7,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·obtain f31|f31|f31:=f31
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[f30,f45]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f11,f14,f45,f7,hh3]
       ·linarith only[f11,f14,f19,f45,f7,hh3]
       ·linarith only[f11,f13,f19,f45,f6,f7,hh3]
       ·linarith only[f11,f13,f14,f19,f45,f6,f7,hh3]
       ·linarith only[f33,f45,hh5]
       ·obtain hh7|hh7:=lt_or_ge τ 3
        ·linarith only[f14,f19,f45,f7,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·linarith only[f104,f11,hh8]
          ·obtain f20|f20:=f20
           ·linarith only[f20,f30]
           ·obtain f31|f31|f31:=f31
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f104,f11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,f31,f48,f5,f9,hh0,hh12]
            ·linarith only[bad,f10,f104,f13,f16,f20,f31,f4,f5,f9,hh0]
            ·linarith only[bad,f10,f104,f13,f16,f20,f31,f4,f5,f9,hh0]
          ·linarith only[bad,f10,f104,f11,f13,f19,f22,f4,f48,f7,f9,hh8]
      ·obtain f20|f20:=f20
       ·linarith only[f20,f30]
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f15,f20,f33,f5,f6,f9,hh0,hh3,hh5,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh0,hh10,hh3,hh5,hh7]
           ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
            ·linarith only[f30,f45]
            ·linarith only[f45,hh7]
            ·linarith only[f11,f14,f45,hh10,hh3]
            ·linarith only[f11,f14,f19,f45,hh10,hh3]
            ·linarith only[f11,f20,f45,hh3,hh7]
            ·linarith only[f11,f14,f45,hh10,hh3,hh7]
            ·linarith only[f33,f45,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 1
             ·linarith only[f3,f4,hh10,hh12]
             ·linarith only[bad,f10,f13,f16,f19,f3,f31,f45,f48,f9,hh10,hh12,hh9]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f33,f4,f9,hh0,hh9]
         ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f48,f6,f9,hh7]
         ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh0,hh7]
     ·obtain hh5|hh5:=lt_or_ge φ 1
      ·obtain f20|f20:=f20
       ·linarith only[f20,f30]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
        ·linarith only[f30,f45]
        ·linarith only[f13,f19,f45,f6,f7]
        ·linarith only[f11,f14,f45,f7,hh3]
        ·linarith only[f11,f14,f19,f45,f7,hh3]
        ·linarith only[f11,f13,f19,f45,f6,f7,hh3]
        ·linarith only[f11,f13,f14,f19,f45,f6,f7,hh3]
        ·linarith only[f33,f45,hh6]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[f14,f19,f45,f7,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[f11,hh8,hh9]
          ·obtain f104|f104|f104:=f104
           ·linarith only[f104,f11,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f104,f11,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 3
             ·obtain f20|f20:=f20
              ·linarith only[f20,f30]
              ·obtain f31|f31|f31:=f31
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[bad,f10,f11,f12,f16,f19,f22,f31,f4,f48,f6,f9,hh11,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·linarith only[bad,f10,f16,f19,f22,f31,f4,f45,f48,f6,f9,hh12,hh16]
                 ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh11,hh15,hh16]
               ·linarith only[bad,f10,f11,f13,f16,f20,f31,f4,f9,hh11,hh12,hh5]
               ·linarith only[bad,f10,f11,f13,f16,f20,f31,f4,f9,hh11,hh12,hh5]
             ·obtain f20|f20:=f20
              ·linarith only[f20,f30]
              ·obtain f108|f108|f108:=f108
               ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh12]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f108,f11,hh15]
                ·obtain f31|f31|f31:=f31
                 ·linarith only[bad,f10,f11,f13,f16,f19,f22,f31,f48,f5,f6,f9,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
               ·linarith only[bad,f10,f108,f13,f20,f22,f4,f48,f5,f6,f9,hh12]
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30]
            ·linarith only[bad,f10,f104,f11,f13,f20,f22,f4,f48,f5,f6,f9,hh9]
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f11,f13,f15,f20,f33,f4,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh10,hh3,hh5,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 1
            ·linarith only[f3,f4,hh10,hh11]
            ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
             rcases divided with zP|zP
             ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
              have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
              have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
              have w65: -((τ)/2)+1≤(0:ℤ):=by clear * - hh3 zP dv ht;omega
              have w67: -φ+1≤(0:ℤ):=by clear * - hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y≤(0:ℤ):=by clear * - f31 zP dv ht;omega
              have w72: -a+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -((a)/2)+1≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
              have w85: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w2,w3,w6,w7,w33,w65,w67,w71,w72,w73,w85,zL]
             ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
              have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
              have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w67: -φ+1≤(0:ℤ):=by clear * - hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y≤(0:ℤ):=by clear * - f31 zP dv ht;omega
              have w72: -a+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -((a)/2)+1≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
              linarith only[w2,w3,w6,w7,w42,w43,w67,w71,w72,w73,zL]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh5,hh8]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh5,hh8]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f30,f5,f9,hh0]
     ·linarith only[bad,f10,f13,f14,f15,f20,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[bad,f10,f13,f14,f15,f19,f30,f45,f5,f9,hh0]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f14,f19,f33,f45,f7,hh5]
       ·linarith only[f14,f19,f33,f45,f7,hh5]
       ·linarith only[f45,hh3]
       ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh5]
       ·linarith only[f45,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f14,f15,f19,f30,f5,f9,hh0,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,f48,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,f48,f7,hh7]
         ·linarith only[f48,hh3]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[f48,hh4]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
           ·linarith only[bad,f10,f13,f15,f20,f30,f48,f5,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[f19,f45,f7,hh11,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·obtain f104|f104|f104:=f104
               ·linarith only[f104,f11,hh13]
               ·obtain f20|f20:=f20
                ·linarith only[f20,hh12]
                ·linarith only[bad,f10,f104,f13,f14,f16,f20,f30,f48,f5,f9]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                 have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                 have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w75: -((τ)/2)+2≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w6,w8,w9,w25,w33,w64,w70,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh11,hh7,hh9]
           ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
            rcases divided with zP|zP
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
             have w69: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             have w84: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w6,w7,w25,w64,w69,w71,w72,w84,zL]
            ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             linarith only[w2,w3,w6,w7,w25,w42,w43,w64,w71,w72,zL]
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh10,hh7]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[bad,f10,f13,f15,f20,f30,f48,f5,f6,f9,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·linarith only[f19,f45,f7,hh13,hh14,hh7]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,hh14,hh15]
                ·obtain f104|f104|f104:=f104
                 ·linarith only[f104,f11,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·linarith only[f104,f11,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·linarith only[f11,f14,f30,hh17,hh18]
                   ·obtain f108|f108|f108:=f108
                    ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh18]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·linarith only[f108,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f14,f16,f19,f30,f48,f5,f6,f9,hh20]
                    ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                     rcases divided with zP|zP
                     ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                      have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                      have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                      have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                      have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                      have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                      have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                      have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                      have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                      have w80: -ρ+3≤(0:ℤ):=by clear * - hh18 zP dv ht;omega
                      have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w2,w3,w5,w6,w7,w9,w25,w64,w70,w80,w81,zL]
                     ·have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      have w92: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w81,w92]
                 ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                  rcases divided with zP|zP
                  ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                   have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                   have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                   have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                   have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                   have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                   have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                   have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                   have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                   have w77: -((τ)/2)+2≤(0:ℤ):=by clear * - hh15 zP dv ht;omega
                   have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w64,w70,w77,w78,zL]
                  ·have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   have w89: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w78,w89]
              ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh12,hh13,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                have w87: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w7,w25,w64,w73,w74,w75,w87,zL]
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                linarith only[w2,w3,w6,w7,w25,w43,w64,w73,w74,w75,zL]
             ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh10,hh12]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f14,f15,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·linarith only[bad,f10,f13,f14,f15,f19,f33,f45,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f45,f6,f7]
      ·linarith only[f14,f19,f33,f45,f7,hh4]
      ·linarith only[f14,f19,f33,f45,f7,hh4]
      ·linarith only[f45,hh2]
      ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh4]
      ·linarith only[f45,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[bad,f10,f13,f14,f15,f19,f45,f48,f5,f9,hh0,hh4]
        ·linarith only[f13,f19,f48,f6,f7]
        ·linarith only[f14,f19,f45,f48,hh4,hh6]
        ·linarith only[f14,f19,f45,f48,hh4,hh6]
        ·linarith only[f48,hh2]
        ·linarith only[f14,f19,f22,f45,f48,f6,hh4,hh6]
        ·linarith only[f48,hh3]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f14,f19,f3,f4,f45,hh4,hh6,hh8]
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f14,f19,f3,f4,f45,hh4,hh6,hh8]
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh6]
        ·linarith only[f13,f19,f48,f6,f7]
        ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh6]
        ·linarith only[f19,f48,f7,hh6]
        ·linarith only[f48,hh2]
        ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh6]
        ·linarith only[f48,hh3]
        ·obtain hh8|hh8:=lt_or_ge φ 2
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
          ·linarith only[bad,f10,f13,f15,f20,f4,f48,f5,f9,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 2
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[f19,f45,f7,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain f20|f20:=f20
               ·linarith only[f20,hh11]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·linarith only[f104,f11,hh15]
                ·linarith only[bad,f10,f11,f13,f16,f20,f22,f48,f5,f9,hh15,hh6]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                have w19: a-2*((a)/2)≤(1:ℤ):=by clear * - f3 zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                have w69: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                have w74: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w8,w19,w25,w33,w63,w69,w74,w75,zL]
               ·have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w86: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w75,w86]
           ·obtain f20|f20:=f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh10,hh6,hh8]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[f19,f7,hh10,hh11,hh9]
            ·obtain f20|f20:=f20
             ·linarith only[f20,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh11,hh13]
              ·linarith only[bad,f10,f11,f13,f16,f20,f4,f48,f9,hh13,hh6,hh9]
           ·obtain f20|f20:=f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f20,f4,f5,f9,hh10,hh6,hh8]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 7
          ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge φ 1
            ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 3
              ·linarith only[f19,f45,f7,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 2
               ·linarith only[f11,hh13,hh14]
               ·obtain f104|f104|f104:=f104
                ·linarith only[f104,f11,hh14]
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 3
                 ·linarith only[f104,f11,hh16]
                 ·obtain hh17|hh17:=lt_or_ge ρ 3
                  ·obtain hh18|hh18:=lt_or_ge (ρ/2) 1
                   ·linarith only[bad,f10,f11,f12,f14,f16,f19,f22,f4,f9,hh11,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                    ·linarith only[bad,f10,f14,f16,f19,f22,f4,f45,f48,f6,f9,hh17,hh19]
                    ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh16,hh18,hh19]
                  ·obtain f108|f108|f108:=f108
                   ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh17]
                   ·obtain hh19|hh19:=lt_or_ge (τ/2) 5
                    ·linarith only[f108,f11,hh19]
                    ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f48,f5,f6,f9,hh19]
                   ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                    rcases divided with zP|zP
                    ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                     have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                     have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                     have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                     have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                     have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                     have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                     have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                     have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                     have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                     have w79: -ρ+3≤(0:ℤ):=by clear * - hh17 zP dv ht;omega
                     have w80: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     linarith only[w2,w3,w5,w6,w7,w9,w25,w63,w69,w79,w80,zL]
                    ·have w80: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     have w91: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     linarith only[w80,w91]
                ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                 rcases divided with zP|zP
                 ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                  have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                  have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                  have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                  have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                  have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                  have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                  have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                  have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                  have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                  have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                  have w76: -((τ)/2)+2≤(0:ℤ):=by clear * - hh14 zP dv ht;omega
                  have w77: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w63,w69,w76,w77,zL]
                 ·have w77: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  have w88: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  linarith only[w77,w88]
             ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh11,hh12,hh6]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) (-2)
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[f13,f19,f48,f6,f7,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain f104|f104|f104:=f104
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,f19,f45,f7,hh13,hh15,hh6]
                ·linarith only[f104,f11,hh15]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·linarith only[f104,f11,hh15]
                ·linarith only[bad,f10,f11,f13,f16,f19,f4,f48,f6,f9,hh10,hh15,hh6]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1553212*a+6392000*ρ-4001624*τ+1443200*H+138872*y+1445824*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+2007176*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                 have w19: a-2*((a)/2)≤(1:ℤ):=by clear * - f3 zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w67: -2*((a+ρ-2*τ+y)/2)+a+y+ρ-2*τ≤(0:ℤ):=by clear * - f45 zP dv ht;omega
                 have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
                 have w75: ((a+ρ-2*τ+y)/2)+1≤(-1:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w5,w6,w7,w19,w25,w67,w69,w72,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
              ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh12,hh13,hh6]
            ·linarith only[bad,f10,f13,f15,f20,f4,f48,f5,f6,f9,hh11,hh6]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[f13,f19,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 1
         ·linarith only[bad,f10,f15,f20,f22,f30,f4,f6,f9,hh0,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f4,f9,hh0,hh3,hh8]
      ·linarith only[bad,f10,f13,f15,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh2,hh3]

theorem uBYX76 {j:ℕ} (lev:j=0):
 uAC676 ⟨319600,1443200,0,138872,-1444824,1445824,413600⟩ rateTwoJ076 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJK76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJL76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJM76 s div info lev
  by_cases ap: (1:ℤ)≤ a <;> norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJN76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

end ProximityPrize.SubmissionBinaryLower.ufn.J60

set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
def rateTwoJ0Flat76: Rate:=⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
private theorem uDJKFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H+1:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f25: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f28: 0≤φ+1:=by clear * - floor0;omega
 have f37: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge (ρ/2) 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f20|f20:=f20
   ·linarith only[f14,f19,f20,f25,f7,hh1]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,f28,f4,f9,hh0,hh1]
    ·first | linarith only[bad,f10,f12,f14,f15,f20,f23,f25,f28,f4,f9,hh0,hh1] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,f27,f4,f9,hh1]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f15,f16,f20,f23,f28,f4,f9,hh0]
    ·linarith only[bad,f10,f12,f14,f15,f19,f20,f23,f27,f4,f9,hh0,hh1]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f12,f13,f15,f19,f20,f28,f5,f7,f9,hh0]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[f20,f37]
   ·linarith only[f13,f20,f37,f6,f7]
   ·linarith only[bad,f10,f12,f13,f15,f20,f28,f37,f5,f7,f9,hh0]
   ·linarith only[f12,f20,f37,f7,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f20,f28,f37,f5,f6,f7,f9,hh0]
   ·linarith only[bad,f10,f12,f13,f15,f19,f28,f37,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) (-1)
    ·obtain hh4|hh4:=lt_or_ge τ 2
     ·linarith only[bad,f10,f12,f13,f15,f20,f28,f5,f7,f9,hh0,hh4]
     ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
      ·linarith only[f20,f40]
      ·linarith only[f13,f20,f40,f6,f7]
      ·linarith only[f14,f40,f7,hh4]
      ·linarith only[f14,f20,f40,f7,hh4]
      ·linarith only[f13,f19,f40,f6,f7,hh4]
      ·linarith only[f13,f14,f20,f40,f6,f7,hh4]
      ·linarith only[f40,hh3]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f9,hh6,hh7]
         ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f9,hh6,hh7]
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,f4,f40,f5,f9,hh7]
         ·linarith only[bad,f10,f13,f14,f16,f19,f23,f40,f5,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge H 0
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f28,f5,f6,f9,hh4,hh6,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f40,f6,f9,hh0,hh6,hh8]
        ·linarith only[bad,f10,f12,f15,f19,f25,f4,f40,f9,hh0,hh4,hh6,hh7]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f12,f13,f15,f19,f4,f40,f6,f9,hh0,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·obtain f23|f23|f23:=f23
          ·linarith only[f20,f23]
          ·linarith only[bad,f10,f13,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
          ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·linarith only[bad,f10,f104,f13,f16,f20,f5,f7,f9,hh6,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f104,f11,hh10]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain f23|f23|f23:=f23
             ·linarith only[f20,f23]
             ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
             ·linarith only[bad,f10,f11,f12,f14,f16,f20,f23,f4,f40,f6,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 7
             ·linarith only[bad,f10,f12,f13,f16,f20,f40,f5,f6,f7,f9,hh11,hh12]
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f16,f20,f23,f4,f40,f5,f6,f9,hh8]
              ·linarith only[bad,f10,f13,f14,f16,f20,f23,f40,f5,f6,f9,hh12]
          ·linarith only[bad,f10,f104,f13,f14,f20,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f13,f15,f19,f25,f5,f6,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f16,f19,f25,f4,f6,f9,hh0,hh6,hh7,hh8]
    ·linarith only[bad,f10,f12,f13,f15,f19,f27,f37,f4,f5,f9,hh0,hh3]

private theorem uDJLFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490:=by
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
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H+1:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+12∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24: 0≤(8*a+20*ρ-8*τ)-a+11∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26: 0≤(8*a+20*ρ-8*τ)+7∨0≤ H-a-1∧0≤τ-1:=by clear * - d pos;omega
 have f27: 0≤(8*a+20*ρ-8*τ)-(-3)∨0≤(-5)-(8*a+20*ρ-8*τ)∨0≤τ-(1)∨0≤(-1)-τ∨0≤ a-(8)∨0≤(6)-a∨0≤ H-5:=by clear * - first;omega
 have f31: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32: 0≤(t)-2*(t/2)∧0≤1-(t)+2*(t/2):=by omega
 have f33: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f34: 0≤φ+1:=by clear * - floor0;omega
 have f35: 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f38: 0≤(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)∧0≤1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge ρ 0
 ·obtain f26|f26:=f26
  ·obtain hh2|hh2:=lt_or_ge (ρ/2) 0
   ·obtain hh3|hh3:=lt_or_ge a 2
    ·linarith only[f26,f8,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain f20|f20:=f20
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·linarith only[f3,f4,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
        ·linarith only[bad,f10,f15,f19,f20,f26,f3,f34,f35,f6,f9,hh4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f38,hh4,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f15,f20,f26,f3,f34,f6,f9,hh4,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[f19,f20,f26,f31,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[bad,f10,f13,f15,f20,f31,f32,f34,f4,f6,f8,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 2
             ·linarith only[bad,f10,f15,f19,f20,f26,f32,f33,f35,f38,f4,f6,f9,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 0
              ·obtain hh14|hh14:=lt_or_ge φ 2
               ·obtain hh15|hh15:=lt_or_ge ρ (-2)
                ·obtain f24|f24:=f24
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·linarith only[f27,hh13]
                  ·linarith only[f24,f27,f8,hh15]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·linarith only[f24,f27,hh13]
                  ·linarith only[f26,f27,f8,hh15]
                  ·linarith only[bad,f10,f15,f19,f20,f26,f27,f34,f4,f9]
                 ·first | linarith only[bad,f10,f15,f19,f24,f26,f34,f4,f8,f9,hh15] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
                ·obtain hh16|hh16:=lt_or_ge a 5
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[bad,f10,f13,f15,f20,f3,f31,f34,f4,f8,f9,hh10,hh17]
                  ·linarith only[bad,f10,f15,f20,f3,f32,f34,f4,f6,f9,hh11,hh15,hh17]
                 ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f9,hh15,hh16]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·obtain hh16|hh16:=lt_or_ge ρ (-2)
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·linarith only[bad,f10,f15,f20,f26,f32,f4,f6,f9,hh11,hh14,hh16]
                ·obtain f24|f24:=f24
                 ·linarith only[bad,f10,f13,f15,f20,f24,f31,f4,f9,hh14,hh15]
                 ·linarith only[bad,f10,f13,f15,f20,f24,f31,f4,f8,f9,hh14,hh15]
              ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f9,hh13]
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
        ·linarith only[bad,f10,f13,f15,f20,f21,f23,f34,f4,f9,hh0]
       ·first | linarith only[bad,f10,f15,f20,f23,f26,f34,f4,f9,hh0] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
   ·linarith only[f12,hh0,hh2]
  ·first | linarith only[bad,f10,f14,f15,f19,f26,f34,f4,f9,hh0] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f13,f15,f19,f20,f34,f4,f7,f9,hh0]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·linarith only[f20,f46]
     ·linarith only[f13,f20,f46,f6,f7]
     ·linarith only[f11,f26,f46,f7,hh3]
     ·linarith only[f11,f20,f26,f46,f7,hh3]
     ·linarith only[f11,f13,f19,f46,f6,f7,hh3]
     ·linarith only[f11,f13,f20,f26,f46,f6,f7,hh3]
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·linarith only[f20,f45]
      ·linarith only[f13,f20,f45,f6,f7]
      ·linarith only[f11,f19,f45,f46,hh3]
      ·linarith only[f11,f19,f45,f46,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f34,f4,f45,f46,f6,f9,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
      ·linarith only[bad,f10,f11,f13,f15,f19,f4,f45,f46,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·linarith only[f20,f43]
        ·linarith only[f13,f20,f43,f6,f7]
        ·linarith only[f11,f23,f43,hh3,hh5]
        ·linarith only[f11,f20,f23,f43,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,f43,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,f43,f6,hh3,hh5]
        ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
         ·linarith only[f20,f45]
         ·linarith only[f13,f20,f45,f6,f7]
         ·linarith only[f11,f19,f43,f45,hh3]
         ·linarith only[f11,f19,f43,f45,hh3]
         ·linarith only[f11,f13,f19,f43,f45,f6,hh3,hh5]
         ·linarith only[f11,f13,f19,f43,f45,f6,hh3,hh5]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
         ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f45,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[bad,f10,f16,f17,f19,f4,f46,f6,f9,hh0,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f46,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f26,f4,f46,f6,f9,hh0,hh10]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·linarith only[f20,f43]
          ·linarith only[f13,f20,f3,f4,f43,f6,hh7]
          ·linarith only[f11,f3,f4,f43,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,f43,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,f43,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,f43,f6,hh0,hh3,hh7]
          ·linarith only[f31,f43,hh8]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f3,f4,f43,hh0,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f19,f23,f26,f4,f46,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·linarith only[bad,f10,f13,f15,f19,f4,f46,f5,f9,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 9
        ·linarith only[bad,f10,f13,f16,f19,f5,f6,f7,f9,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f10,f13,f15,f20,f5,f7,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[f11,hh8,hh9]
          ·obtain f17|f17|f17:=f17
           ·linarith only[f11,f17,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f17,hh11]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f46,f9,hh11,hh12]
              ·linarith only[bad,f10,f11,f12,f16,f19,f23,f26,f4,f46,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
              ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
               ·linarith only[f20,f43]
               ·linarith only[f13,f20,f43,f6,f7]
               ·linarith only[f20,f26,f31,f43,f7,hh13]
               ·linarith only[f20,f26,f31,f43,f7,hh13]
               ·linarith only[f43,hh7]
               ·linarith only[f13,f20,f26,f31,f43,f6,f7,hh13]
               ·linarith only[f31,f43,hh13]
               ·obtain f23|f23|f23:=f23
                ·linarith only[f20,f23]
                ·linarith only[bad,f10,f13,f16,f20,f23,f4,f43,f46,f5,f9,hh13]
                ·linarith only[bad,f10,f13,f16,f20,f23,f26,f43,f46,f5,f9,hh13]
              ·linarith only[bad,f10,f11,f12,f13,f16,f19,f31,f4,f46,f9,hh11,hh12,hh13]
           ·linarith only[bad,f10,f13,f17,f19,f26,f4,f46,f5,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
        ·linarith only[f20,f43]
        ·linarith only[f13,f20,f43,f6,f7]
        ·linarith only[f11,f23,f43,hh3,hh5]
        ·linarith only[f11,f20,f23,f43,hh3,hh5]
        ·linarith only[f11,f13,f19,f23,f43,f6,hh3,hh5]
        ·linarith only[f11,f13,f20,f23,f43,f6,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f19,f4,f43,f46,f6,f9,hh0,hh3]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f11,f23,hh3,hh5,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[f11,f23,hh3,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f13,f20,f6,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[bad,f10,f16,f17,f19,f23,f4,f46,f6,f9,hh0,hh10]
            ·linarith only[bad,f10,f13,f16,f17,f20,f23,f4,f46,f6,f9,hh5]
            ·linarith only[bad,f10,f13,f17,f19,f23,f4,f46,f6,f9,hh0,hh10]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f11,f26,f3,f4,hh3,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
          ·linarith only[f20,f43]
          ·linarith only[f13,f20,f3,f4,f43,f6,hh7]
          ·linarith only[f11,f3,f4,f43,hh0,hh3,hh7]
          ·linarith only[f20,f3,f4,f43,hh0,hh7]
          ·linarith only[f11,f13,f19,f3,f4,f43,f6,hh3,hh7]
          ·linarith only[f11,f13,f20,f3,f4,f43,f6,hh0,hh3,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f3,f4,f43,f46,f6,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f3,f4,f43,hh0,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh11,hh5]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f33,f4,f9,hh0,hh7,hh8]
      ·obtain hh6|hh6:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 0
       ·obtain hh7|hh7:=lt_or_ge (t+4*τ-y) 8
        ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f7,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[bad,f10,f13,f15,f20,f46,f5,f6,f7,f9,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain f23|f23|f23:=f23
               ·linarith only[f20,f23]
               ·linarith only[bad,f10,f11,f12,f13,f16,f20,f23,f4,f46,f6,f9,hh12,hh13]
               ·linarith only[bad,f10,f11,f12,f16,f20,f23,f26,f4,f46,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f4,f46,f6,f9,hh12,hh14,hh5]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
                 ·linarith only[f20,f43]
                 ·linarith only[f13,f20,f43,f6,f7]
                 ·linarith only[f20,f26,f31,f43,f7,hh15]
                 ·linarith only[f20,f26,f31,f43,f7,hh15]
                 ·linarith only[f43,hh7]
                 ·linarith only[f13,f20,f26,f31,f43,f6,f7,hh15]
                 ·linarith only[f31,f43,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (-2)
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 26
                   ·linarith only[f13,f20,f26,f43,f6,f7,hh15,hh18]
                   ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
                    ·linarith only[f20,f44]
                    ·linarith only[f13,f20,f44,f6,f7]
                    ·linarith only[f20,f26,f35,f38,f44,f7,hh17,hh18]
                    ·linarith only[f20,f26,f35,f38,f44,f7,hh17,hh18]
                    ·linarith only[f44,hh7]
                    ·linarith only[f13,f20,f26,f44,f6,f7,hh18]
                    ·linarith only[f13,f20,f35,f38,f44,f6,f7,hh17]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·linarith only[f11,f20,f26,f43,f7,hh15,hh20]
                     ·obtain f108|f108|f108:=f108
                      ·linarith only[f108,f11,hh20]
                      ·obtain hh22|hh22:=lt_or_ge (τ/2) 5
                       ·linarith only[f108,f11,hh22]
                       ·obtain hh23|hh23:=lt_or_ge ρ 4
                        ·obtain f23|f23|f23:=f23
                         ·linarith only[f20,f23]
                         ·linarith only[bad,f10,f11,f13,f16,f20,f23,f4,f46,f6,f9,hh22,hh23]
                         ·linarith only[bad,f10,f11,f16,f20,f23,f26,f4,f46,f6,f9,hh22,hh23]
                        ·obtain hh24|hh24:=lt_or_ge (ρ/2) 2
                         ·linarith only[f12,hh23,hh24]
                         ·obtain hh25|hh25:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                          ·linarith only[f26,hh25]
                          ·obtain hh26|hh26:=lt_or_ge φ 8
                           ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f7,f9,hh23,hh26]
                           ·obtain hh27|hh27:=lt_or_ge t 1
                            ·linarith only[bad,f10,f13,f16,f20,f5,f6,f9,hh25,hh26,hh27]
                            ·linarith only[bad,f10,f13,f16,f19,f4,f46,f6,f9,hh23,hh25,hh27]
                      ·linarith only[bad,f10,f108,f13,f20,f26,f4,f9,hh14]
                  ·obtain hh18|hh18:=lt_or_ge (t+4*τ-y) 27
                   ·linarith only[bad,f10,f16,f20,f26,f35,f38,f43,f46,f5,f6,f9,hh15,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge a 1
                    ·linarith only[bad,f10,f16,f19,f26,f35,f38,f43,f5,f6,f9,hh14,hh15,hh17,hh19]
                    ·obtain f23|f23|f23:=f23
                     ·linarith only[f20,f23]
                     ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f43,f46,f6,f9,hh15,hh17]
                     ·obtain f108|f108|f108:=f108
                      ·linarith only[f108,f20,f26,f43,hh15,hh19]
                      ·linarith only[bad,f10,f108,f16,f19,f23,f26,f35,f38,f4,f46,f6,f9,hh17]
                      ·linarith only[bad,f10,f108,f13,f20,f26,f4,f9,hh14]
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f11,f13,f16,f19,f31,f4,f6,f9,hh12,hh14,hh15,hh16]
                 ·linarith only[bad,f10,f12,f13,f16,f19,f31,f4,f6,f9,hh13,hh14,hh15,hh16]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-5)
             ·obtain f23|f23|f23:=f23
              ·linarith only[f20,f23]
              ·linarith only[bad,f10,f13,f17,f20,f23,f4,f46,f5,f6,f9,hh5]
              ·linarith only[bad,f10,f13,f17,f20,f23,f26,f46,f5,f6,f9,hh12]
             ·linarith only[bad,f10,f11,f13,f17,f19,f46,f5,f6,f9,hh10,hh12,hh5]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) (-2)
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
            ·linarith only[f20,f43]
            ·linarith only[f13,f20,f43,f6,f7]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[f43,hh7]
            ·linarith only[bad,f10,f13,f16,f20,f31,f43,f46,f5,f6,f9,hh10,hh8]
            ·linarith only[f43,hh9]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f20,f43,f7,hh10,hh8]
             ·linarith only[bad,f10,f13,f16,f17,f20,f4,f46,f6,f9,hh5,hh8]
             ·linarith only[bad,f10,f13,f17,f20,f4,f46,f5,f6,f9,hh5,hh8]
           ·linarith only[bad,f10,f13,f16,f19,f31,f33,f5,f7,f9,hh10,hh5]
          ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f9,hh5,hh7,hh9]
       ·obtain f24|f24:=f24
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
         ·linarith only[bad,f10,f13,f16,f19,f23,f35,f38,f4,f46,f6,f9,hh5,hh6]
        ·linarith only[bad,f10,f13,f16,f19,f24,f35,f38,f4,f46,f6,f9,hh5,hh6]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20,f43,f6,f7]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,f34,f43,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f20,f26,f34,f43,f5,f6,f7,f9]
    ·linarith only[bad,f10,f14,f15,f19,f26,f34,f43,f5,f9,hh0]
    ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
     ·linarith only[f20,f46]
     ·linarith only[f13,f20,f46,f6,f7]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,f33,f43,f46,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f20,f26,f33,f43,f46,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f19,f26,f33,f43,f46,f5,f9,hh0]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
      ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
       ·linarith only[f20,f44]
       ·linarith only[f13,f20,f44,f6,f7]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f20,f26,f44,f46,f5,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f44,f46,f5,f6,f7,f9]
       ·linarith only[bad,f10,f14,f15,f19,f26,f4,f44,f46,f5,f6,f9]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f14,f20,f26,f44,f6,hh5,hh7]
        ·linarith only[bad,f10,f14,f16,f19,f26,f46,f5,f7,f9,hh7]
      ·linarith only[bad,f10,f14,f15,f16,f19,f26,f35,f46,f5,f6,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f15,f20,f26,f34,f5,f7,f9,hh0,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f15,f20,f26,f4,f46,f6,f9,hh5,hh6]
       ·obtain f17|f17|f17:=f17
        ·linarith only[bad,f10,f16,f17,f20,f26,f33,f43,f5,f7,f9,hh6]
        ·linarith only[bad,f10,f14,f16,f17,f20,f26,f46,f5,f6,f7,f9]
        ·linarith only[bad,f10,f14,f17,f20,f26,f33,f43,f5,f7,f9]

private theorem uDJMFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26: 0≤-a∧0≤-(if (1:ℤ)≤ a then (1:ℤ) else 0)∨0≤ a-1∧0≤(if (1:ℤ)≤ a then (1:ℤ) else 0)-1∧0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27: 0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f35: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f38: 0≤φ+1:=by clear * - floor0;omega
 have f47: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0):=by clear * - zB;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
   ·obtain f20|f20:=f20
    ·linarith only[f14,f19,f20,f35,f7,hh2]
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[f20,f47]
      ·linarith only[f13,f20,f47,f6,f7]
      ·linarith only[f14,f20,f35,f47,f7,hh2]
      ·linarith only[f14,f20,f35,f47,f7,hh2]
      ·linarith only[f20,f21,f35,f47,f6,f7,hh2]
      ·linarith only[f20,f21,f35,f47,f6,f7,hh2]
      ·linarith only[f35,f47,hh2]
      ·linarith only[f37,f47,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f21,f26,f35,f38,f4,f7,f9,hh2]
     ·linarith only[f20,f21,f35,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f26,f37,f4,f8,f9,hh1,hh2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f26,f35,f38,f4,f9,hh2]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f10,f13,f14,f15,f19,f20,f26,f5,f9,hh1]
   ·obtain f21|f21|f21|f21:=f21
    ·linarith only[f20,f21]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
      ·linarith only[f20,f50]
      ·linarith only[f13,f20,f50,f6,f7]
      ·linarith only[f11,f14,f50,f7,hh4]
      ·linarith only[f11,f14,f20,f50,f7,hh4]
      ·linarith only[f11,f13,f19,f50,f6,f7,hh4]
      ·linarith only[f11,f13,f20,f21,f50,f6,f7,hh4]
      ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge φ 2
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[f13,f20,f6,f7,hh7]
        ·linarith only[bad,f10,f11,f15,f19,f26,f5,f50,f6,f9,hh4,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,f7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh10,hh6,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh11,hh8]
          ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
           rcases divided with zP|zP
           ·by_cases hExc:1≤ a
            ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w84: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
             linarith only[w60,w84]
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
             have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
             have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
             have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w67: -φ+2≤(0:ℤ):=by clear * - hh6 zP dv ht hExc;omega
             have w68: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht hExc;omega
             have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1≤(0:ℤ):=by clear * - hh9 zP dv ht hExc;omega
             have w82: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w4,w23,w39,w59,w60,w67,w68,w69,w70,w82,zL]
           ·by_cases hExc:1≤ a
            ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w84: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
             linarith only[w60,w84]
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
             have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
             have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
             have w37: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
             have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
             have w67: -φ+2≤(0:ℤ):=by clear * - hh6 zP dv ht hExc;omega
             have w68: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht hExc;omega
             have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
             have w70: -2*a-5*ρ+2*τ+1≤(0:ℤ):=by clear * - hh9 zP dv ht hExc;omega
             linarith only[w2,w3,w4,w23,w37,w39,w59,w60,w67,w68,w69,w70,zL]
      ·obtain hh6|hh6:=lt_or_ge φ 1
       ·linarith only[bad,f10,f11,f13,f15,f19,f26,f4,f50,f6,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f26,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,f7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 9
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f7,f9,hh6,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f15,f19,f26,f5,f6,f7,f9,hh11,hh6,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f104,f11,hh14]
               ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh14,hh8]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·by_cases hExc:1≤ a
                ·have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w88: -(if 1≤ a then (1:ℤ) else 0)≤(-1:ℤ):=by clear * - zP dv ht hExc;omega
                 linarith only[w60,w88]
                ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2)-280376*(if 1≤ a then (1:ℤ) else 0) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht hExc;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht hExc;omega
                 have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht hExc;omega
                 have w23: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht hExc;omega
                 have w31: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht hExc;omega
                 have w39: y-1≤(0:ℤ):=by clear * - f19 zP dv ht hExc;omega
                 have w59: a≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w60: (if 1≤ a then (1:ℤ) else 0)≤(0:ℤ):=by clear * - f26 zP dv ht hExc;omega
                 have w64: -4*a-20*ρ+8*τ-4*H+4≤(0:ℤ):=by clear * - f21 zP dv ht hExc;omega
                 have w66: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f50 zP dv ht hExc;omega
                 have w69: -t+1≤(0:ℤ):=by clear * - hh8 zP dv ht hExc;omega
                 have w73: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht hExc;omega
                 have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w4,w23,w31,w39,w59,w60,w64,w66,w69,w73,w74,zL]
               ·by_cases hExc:1≤ a
                ·have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w85: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w74,w85]
                ·have w74: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w85: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht hExc;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w74,w85]
           ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh10,hh6,hh8,hh9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f4,f7,f9,hh1]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f14,f19,f6,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge H 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f20,f3,f4,f6,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f3,f38,f6,f9,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f27,f38,f4,f6,f9,hh8]
       ·linarith only[bad,f10,f15,f20,f22,f27,f38,f4,f6,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,f27,f38,f4,f9,hh4]
   ·obtain f21|f21|f21|f21:=f21
    ·linarith only[f20,f21]
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·linarith only[f20,f49]
     ·linarith only[f49,hh1]
     ·linarith only[bad,f10,f15,f20,f21,f26,f27,f38,f4,f49,f9]
     ·linarith only[bad,f10,f14,f15,f20,f21,f26,f27,f38,f4,f49,f9]
     ·linarith only[f13,f19,f20,f26,f49,f6]
     ·linarith only[f13,f20,f21,f26,f49,f6]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f49,f9,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 9
         ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f49,f9,hh1,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·linarith only[bad,f10,f13,f15,f19,f26,f27,f4,f49,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[bad,f10,f13,f15,f20,f26,f27,f4,f9,hh11,hh7,hh9]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh12]
           ·linarith only[bad,f10,f13,f16,f19,f27,f4,f6,f9,hh10,hh7,hh8,hh9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f4,f49,f9,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f20,f47]
        ·linarith only[f47,hh1]
        ·linarith only[f14,f26,f47,hh5]
        ·linarith only[f14,f20,f26,f47,hh5]
        ·linarith only[f13,f19,f26,f47,f6,hh5]
        ·linarith only[f13,f20,f21,f26,f47,f6,hh5]
        ·linarith only[f35,f47,hh6]
        ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f47,f49,f9,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f21,f27,f35,f37,f4,f9,hh5,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f49,f6,f9]
     ·linarith only[bad,f10,f13,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f26,f3,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f6,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·linarith only[bad,f10,f13,f16,f19,f26,f27,f4,f47,f49,f9,hh1,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh11]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f20,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f11,f14,f3,f4,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
         ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
          ·linarith only[f20,f47]
          ·linarith only[f47,hh1]
          ·linarith only[f11,f26,f47,hh5,hh7]
          ·linarith only[f20,f26,f47,hh7]
          ·linarith only[f11,f19,f47,hh1,hh5]
          ·linarith only[f11,f26,f47,hh1,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f19,f27,f4,f47,f49,f9,hh1,hh5,hh7]
          ·obtain hh10|hh10:=lt_or_ge τ 3
           ·linarith only[f20,f26,f47,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 2
            ·linarith only[f11,hh10,hh11]
            ·obtain f104|f104|f104:=f104
             ·linarith only[f104,f11,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f104,f11,hh13]
              ·obtain hh14|hh14:=lt_or_ge φ 4
               ·linarith only[bad,f10,f11,f13,f16,f19,f27,f4,f49,f6,f9,hh13,hh14,hh7]
               ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f9,hh14]
             ·linarith only[bad,f10,f104,f13,f20,f21,f26,f27,f38,f4,f9]
         ·linarith only[bad,f10,f11,f13,f15,f19,f27,f35,f38,f4,f9,hh5,hh7,hh8]
       ·linarith only[bad,f10,f13,f16,f20,f21,f27,f3,f38,f4,f9,hh6]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f38,f4,f9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f27,f38,f4,f9]

private theorem uDJNFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0≤ a-1∧0≤-(a-1):=by clear * - sim;omega
 have f26: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f27: 0≤φ+1:=by clear * - floor0;omega
 have f36: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f118: 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f115: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f19,f22,f6,hh0]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f14,f15,f20,f22,f27,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f20,hh2]
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
     ·linarith only[f20,f36]
     ·linarith only[f36,hh0]
     ·linarith only[f11,f14,f22,f36,hh2]
     ·linarith only[f11,f14,f20,f22,f36,hh2]
     ·linarith only[f11,f19,f36,hh0,hh2]
     ·linarith only[f11,f14,f22,f36,hh0,hh2]
     ·linarith only[bad,f10,f11,f13,f15,f19,f22,f27,f36,f4,f9,hh2]
     ·obtain f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38:=f38
      ·linarith only[f20,f38]
      ·linarith only[f38,hh0]
      ·linarith only[f14,f20,f22,f36,f38,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh0,hh3]
      ·linarith only[f14,f20,f22,f36,f38,hh0,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f20,f22,f38,f4,f9,hh6]
      ·linarith only[bad,f10,f13,f14,f16,f20,f22,f36,f38,f4,f9,hh0,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh6]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh8]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·obtain f104|f104|f104:=f104
        ·linarith only[bad,f10,f104,f13,f16,f19,f22,f38,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 3
         ·linarith only[f104,f11,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
          ·obtain hh10|hh10:=lt_or_ge τ 7
           ·linarith only[f14,f20,f22,f36,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 4
            ·linarith only[f11,hh10,hh11]
            ·obtain f108|f108|f108:=f108
             ·linarith only[f108,f11,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f108,f11,hh13]
              ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f38,f4,f9,hh0,hh13]
             ·linarith only[bad,f10,f108,f13,f14,f20,f26,f36,f4,f9]
          ·linarith only[bad,f10,f11,f118,f13,f16,f19,f22,f26,f4,f9,hh8,hh9]
        ·linarith only[bad,f10,f104,f13,f14,f20,f26,f36,f4,f9]
    ·linarith only[bad,f10,f11,f118,f13,f15,f19,f22,f26,f4,f9,hh2,hh3]

private theorem uDJOFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4: 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5: 0≤ a-(a%2):=by clear * - ha;omega
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0≤ a:=by clear * - ha;omega
 have f8: 0≤τ:=by clear * - ht;omega
 have f9: 0≤ i:=by clear * - hn;omega
 have f10: 0≤ m:=by clear * - mn;omega
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13: 0≤ H:=by clear * - mh;omega
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0≤ y∧0≤1-y:=by clear * - yl yh;omega
 have f20: 0≤-τ∨0≤-y:=by clear * - yu;omega
 have f22: 0≤(8*a+20*ρ-8*τ)-a+3*y∨0≤(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f30: 0≤(8*a+20*ρ-8*τ)-1∨0≤τ-1∨0≤-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31: 0≤(8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0≤(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0≤(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f36: 0≤φ+1:=by clear * - floor0;omega
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98: 0≤(ucQ76 2 τ):=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111: 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0):=by clear * - zB;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f13,f19,f45,f6,f7]
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f14,f19,f33,f45,f7,hh1]
   ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh1]
   ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh1]
   ·linarith only[f33,f45,hh1]
   ·linarith only[f35,f45,hh0]
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[bad,f10,f13,f15,f35,f4,f6,f7,f8,f9,hh0,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain f22|f22:=f22
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f13,f15,f31,f35,f4,f8,f9,hh0,hh1,hh5]
        ·linarith only[bad,f10,f15,f31,f36,f4,f6,f8,f9,hh2,hh4,hh5]
        ·linarith only[bad,f10,f13,f15,f31,f36,f4,f6,f8,f9,hh2,hh5]
       ·linarith only[bad,f10,f13,f15,f22,f35,f4,f8,f9,hh0,hh1,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[bad,f10,f15,f20,f30,f36,f5,f6,f9,hh2,hh4,hh5]
       ·linarith only[f20,hh5]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
      ·linarith only[f33,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 4
        ·first | linarith only[bad,f10,f13,f15,f19,f35,f4,f8,f9,hh0,hh5,hh7] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[f3,f4,hh7,hh8]
         ·obtain f22|f22:=f22
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f12,f15,f19,f22,f3,f31,f36,f4,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f19,f3,f31,f36,f8,f9,hh10,hh8]
            ·linarith only[bad,f10,f13,f15,f22,f3,f31,f36,f9,hh10,hh7,hh8]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·linarith only[f33,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge a 7
             ·linarith only[bad,f10,f13,f15,f19,f3,f35,f8,f9,hh0,hh11,hh12,hh8]
             ·obtain f20|f20:=f20
              ·first | linarith only[bad,f10,f13,f15,f19,f20,f22,f36,f4,f9,hh12] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
              ·obtain f31|f31|f31:=f31
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
               ·linarith only[bad,f10,f13,f15,f20,f22,f31,f35,f4,f9,hh0,hh11]
          ·linarith only[bad,f10,f13,f15,f19,f22,f3,f35,f4,f9,hh0,hh5,hh8]
       ·linarith only[bad,f10,f12,f13,f15,f19,f33,f36,f4,f8,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f14,f15,f19,f30,f33,f36,f5,f6,f9,hh1,hh2]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[bad,f10,f13,f15,f19,f30,f45,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f19,f30,f33,f45,f7,hh5]
       ·linarith only[f19,f30,f33,f45,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f45,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f45,f6,f7,hh5]
       ·linarith only[f45,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f15,f19,f30,f5,f9,hh0,hh3,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,f48,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,f48,f7,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[f48,hh4]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
           ·linarith only[bad,f10,f13,f15,f20,f48,f5,f9,hh3,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[f19,f45,f7,hh11,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·obtain f104|f104|f104:=f104
               ·linarith only[f104,f11,hh13]
               ·linarith only[bad,f10,f104,f13,f16,f19,f30,f48,f5,f9,hh3]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                 have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                 have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w75: -((τ)/2)+2≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w6,w8,w25,w33,w64,w65,w70,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh11,hh3,hh7,hh9]
           ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
            rcases divided with zP|zP
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
             have w69: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             have w84: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w6,w7,w25,w65,w69,w71,w72,w84,zL]
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             linarith only[w2,w3,w6,w7,w25,w42,w43,w65,w71,w72,zL]
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f7,f9,hh10,hh7]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f7,f9,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·linarith only[f19,f45,f7,hh13,hh14,hh7]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,hh14,hh15]
                ·obtain f104|f104|f104:=f104
                 ·linarith only[f104,f11,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·linarith only[f104,f11,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·linarith only[f11,f30,hh17,hh18,hh3]
                   ·obtain f108|f108|f108:=f108
                    ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh18]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·linarith only[f108,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f16,f19,f30,f48,f5,f6,f9,hh20,hh3]
                    ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                     rcases divided with zP|zP
                     ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                      have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                      have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                      have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                      have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                      have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                      have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                      have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                      have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                      have w80: -ρ+3≤(0:ℤ):=by clear * - hh18 zP dv ht;omega
                      have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w2,w3,w5,w6,w7,w25,w64,w65,w70,w80,w81,zL]
                     ·have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      have w92: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w81,w92]
                 ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                  rcases divided with zP|zP
                  ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                   have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                   have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                   have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                   have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                   have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                   have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                   have w64: -8*a-20*ρ+8*τ+1≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                   have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                   have w77: -((τ)/2)+2≤(0:ℤ):=by clear * - hh15 zP dv ht;omega
                   have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w2,w3,w5,w6,w7,w25,w33,w64,w65,w70,w77,w78,zL]
                  ·have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   have w89: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w78,w89]
              ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh12,hh13,hh3,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                have w87: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w7,w25,w65,w73,w74,w75,w87,zL]
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w65: a-1≤(-1:ℤ):=by clear * - hh3 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                linarith only[w2,w3,w6,w7,w25,w43,w65,w73,w74,w75,zL]
             ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh12,hh3,hh7]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f15,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge y 1
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f15,f22,f31,f4,f6,f9,hh0,hh4,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f12,f13,f19,f30,f6,f8,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f22,f4,f6,f9,hh0,hh10,hh5,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f19,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f31,f4,f6,f8,f9,hh0,hh4,hh5]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,hh6,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f48,hh6]
         ·linarith only[f48,hh4]
         ·linarith only[f11,f30,f48,hh3,hh7]
         ·linarith only[f11,f19,f30,f48,hh3,hh7]
         ·linarith only[f11,f48,hh4,hh5,hh7]
         ·linarith only[f11,f30,f48,hh3,hh4,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
          ·linarith only[bad,f10,f11,f13,f15,f31,f4,f48,f9,hh0,hh5,hh7]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[f11,f3,f30,f4,hh10,hh7,hh9]
           ·obtain f104|f104|f104:=f104
            ·linarith only[bad,f10,f104,f16,f4,f48,f6,f9,hh10,hh3,hh4,hh5]
            ·linarith only[bad,f10,f104,f16,f3,f30,f4,f48,f6,f9,hh4,hh5,hh9]
            ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
             rcases divided with zP|zP
             ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w24: a-2*((a)/2)-1≤(0:ℤ):=by clear * - f4 zP dv ht;omega
              have w60: -a-H-y+2*t≤(0:ℤ):=by clear * - f111 zP dv ht;omega
              have w63: -7*a-20*ρ+8*τ-3*y≤(0:ℤ):=by clear * - f22 zP dv ht;omega
              have w66: -t+1≤(0:ℤ):=by clear * - hh4 zP dv ht;omega
              have w67: y-1≤(-1:ℤ):=by clear * - hh5 zP dv ht;omega
              have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
              have w71: ((a)/2)-1≤(-1:ℤ):=by clear * - hh9 zP dv ht;omega
              have w72: -ρ+1≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w2,w3,w24,w60,w63,w66,w67,w70,w71,w72,w73,zL]
             ·have w73: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w84: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w73,w84]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f9,hh10,hh9]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh5,hh9]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[f11,f3,f30,f4,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[bad,f10,f11,f15,f4,f6,f9,hh0,hh10,hh12,hh3,hh4,hh5]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f104,f11,hh14]
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[f11,f12,f3,f30,f4,hh14,hh15,hh9]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
                  ·linarith only[f45,hh6]
                  ·linarith only[f45,hh4]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3,hh4]
                  ·linarith only[f19,f30,f33,f45,hh16,hh3,hh4]
                  ·linarith only[f33,f45,hh16]
                  ·obtain hh18|hh18:=lt_or_ge φ 5
                   ·linarith only[f45,f48,hh16,hh18,hh4]
                   ·obtain hh19|hh19:=lt_or_ge (t+4*τ-y) 28
                    ·linarith only[f19,f30,f45,hh16,hh19,hh3,hh4]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 4
                     ·linarith only[f11,f19,f30,f45,hh16,hh20,hh3]
                     ·linarith only[bad,f10,f11,f16,f3,f30,f4,f48,f6,f9,hh20,hh4,hh5,hh9]
                 ·linarith only[bad,f10,f11,f16,f3,f33,f4,f6,f9,hh0,hh14,hh16,hh4,hh5,hh9]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w4: 2*t-a-H-y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                have w24: a-2*((a)/2)-1≤(0:ℤ):=by clear * - f4 zP dv ht;omega
                have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                have w63: -7*a-20*ρ+8*τ-3*y≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                have w66: -t+1≤(0:ℤ):=by clear * - hh4 zP dv ht;omega
                have w67: y-1≤(-1:ℤ):=by clear * - hh5 zP dv ht;omega
                have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                have w71: ((a)/2)-1≤(-1:ℤ):=by clear * - hh9 zP dv ht;omega
                have w74: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w4,w24,w33,w63,w66,w67,w70,w71,w74,w75,zL]
               ·have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w86: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w75,w86]
            ·linarith only[bad,f10,f16,f3,f4,f48,f6,f9,hh10,hh11,hh4,hh5,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f15,f16,f19,f3,f31,f4,f48,f6,f9,hh10,hh9]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
            ·linarith only[bad,f10,f11,f13,f15,f31,f4,f9,hh0,hh10,hh5,hh7]
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f4,f48,f9,hh10,hh4,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
            ·linarith only[bad,f10,f13,f16,f3,f31,f4,f48,f9,hh10,hh4,hh5,hh9]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30,f33,hh3,hh5,hh6]
        ·linarith only[f20,hh5]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[bad,f10,f13,f15,f19,f33,f4,f8,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f3,f4,hh7,hh8]
         ·obtain f20|f20:=f20
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·linarith only[bad,f10,f13,f15,f20,f3,f30,f9,hh0,hh10,hh5,hh8]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 0
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 1
             ·linarith only[f30,hh12]
             ·linarith only[bad,f10,f13,f15,f20,f4,f9,hh0,hh12,hh5]
            ·linarith only[bad,f10,f12,f13,f15,f20,f3,f9,hh0,hh11,hh5,hh7,hh8]
          ·linarith only[f20,hh5]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f30,hh3]
    ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
     ·linarith only[f30,f48]
     ·linarith only[f13,f19,f48,f6,f7]
     ·linarith only[f11,f14,f48,f7,hh3]
     ·linarith only[f11,f14,f19,f48,f7,hh3]
     ·linarith only[f11,f13,f19,f48,f6,f7,hh3]
     ·linarith only[f11,f13,f14,f19,f48,f6,f7,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·obtain f31|f31|f31:=f31
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
       ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[f30,f45]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f11,f14,f45,f7,hh3]
       ·linarith only[f11,f14,f19,f45,f7,hh3]
       ·linarith only[f11,f13,f19,f45,f6,f7,hh3]
       ·linarith only[f11,f13,f14,f19,f45,f6,f7,hh3]
       ·linarith only[f33,f45,hh5]
       ·obtain hh7|hh7:=lt_or_ge τ 3
        ·linarith only[f14,f19,f45,f7,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,hh7,hh8]
         ·obtain f104|f104|f104:=f104
          ·linarith only[f104,f11,hh8]
          ·obtain f20|f20:=f20
           ·linarith only[f20,f30]
           ·obtain f31|f31|f31:=f31
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f104,f11,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f19,f31,f48,f5,f9,hh0,hh12]
            ·linarith only[bad,f10,f104,f13,f16,f20,f31,f4,f5,f9,hh0]
            ·linarith only[bad,f10,f104,f13,f16,f20,f31,f4,f5,f9,hh0]
          ·linarith only[bad,f10,f104,f11,f13,f19,f22,f4,f48,f7,f9,hh8]
      ·obtain f20|f20:=f20
       ·linarith only[f20,f30]
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[bad,f10,f11,f13,f15,f20,f33,f5,f6,f9,hh0,hh3,hh5,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh0,hh10,hh3,hh5,hh7]
           ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
            ·linarith only[f30,f45]
            ·linarith only[f45,hh7]
            ·linarith only[f11,f14,f45,hh10,hh3]
            ·linarith only[f11,f14,f19,f45,hh10,hh3]
            ·linarith only[f11,f20,f45,hh3,hh7]
            ·linarith only[f11,f14,f45,hh10,hh3,hh7]
            ·linarith only[f33,f45,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 1
             ·linarith only[f3,f4,hh10,hh12]
             ·linarith only[bad,f10,f13,f16,f19,f3,f31,f45,f48,f9,hh10,hh12,hh9]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f33,f4,f9,hh0,hh9]
         ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f48,f6,f9,hh7]
         ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh0,hh7]
     ·obtain hh5|hh5:=lt_or_ge φ 1
      ·obtain f20|f20:=f20
       ·linarith only[f20,f30]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
        ·linarith only[bad,f10,f11,f13,f15,f20,f31,f4,f48,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
       ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
        ·linarith only[f30,f45]
        ·linarith only[f13,f19,f45,f6,f7]
        ·linarith only[f11,f14,f45,f7,hh3]
        ·linarith only[f11,f14,f19,f45,f7,hh3]
        ·linarith only[f11,f13,f19,f45,f6,f7,hh3]
        ·linarith only[f11,f13,f14,f19,f45,f6,f7,hh3]
        ·linarith only[f33,f45,hh6]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[f14,f19,f45,f7,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[f11,hh8,hh9]
          ·obtain f104|f104|f104:=f104
           ·linarith only[f104,f11,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f104,f11,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 3
             ·obtain f20|f20:=f20
              ·linarith only[f20,f30]
              ·obtain f31|f31|f31:=f31
               ·obtain hh15|hh15:=lt_or_ge (ρ/2) 1
                ·linarith only[bad,f10,f11,f12,f16,f19,f22,f31,f4,f48,f6,f9,hh11,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                 ·linarith only[bad,f10,f16,f19,f22,f31,f4,f45,f48,f6,f9,hh12,hh16]
                 ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh11,hh15,hh16]
               ·linarith only[bad,f10,f11,f13,f16,f20,f31,f4,f9,hh11,hh12,hh5]
               ·linarith only[bad,f10,f11,f13,f16,f20,f31,f4,f9,hh11,hh12,hh5]
             ·obtain f20|f20:=f20
              ·linarith only[f20,f30]
              ·obtain f108|f108|f108:=f108
               ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh12]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f108,f11,hh15]
                ·obtain f31|f31|f31:=f31
                 ·linarith only[bad,f10,f11,f13,f16,f19,f22,f31,f48,f5,f6,f9,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f20,f31,f48,f5,f6,f9,hh12,hh15]
               ·linarith only[bad,f10,f108,f13,f20,f22,f4,f48,f5,f6,f9,hh12]
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30]
            ·linarith only[bad,f10,f104,f11,f13,f20,f22,f4,f48,f5,f6,f9,hh9]
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[bad,f10,f11,f13,f15,f20,f33,f4,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge a 2
           ·linarith only[bad,f10,f11,f15,f20,f33,f5,f6,f9,hh10,hh3,hh5,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 1
            ·linarith only[f3,f4,hh10,hh11]
            ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
             rcases divided with zP|zP
             ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
              have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
              have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
              have w65: -((τ)/2)+1≤(0:ℤ):=by clear * - hh3 zP dv ht;omega
              have w67: -φ+1≤(0:ℤ):=by clear * - hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y≤(0:ℤ):=by clear * - f31 zP dv ht;omega
              have w72: -a+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -((a)/2)+1≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
              have w85: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              linarith only[w2,w3,w6,w7,w33,w65,w67,w71,w72,w73,w85,zL]
             ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
              have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
              have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
              have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
              have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
              have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
              have w67: -φ+1≤(0:ℤ):=by clear * - hh5 zP dv ht;omega
              have w71: -4*a-20*ρ+8*τ-4*H+4*y≤(0:ℤ):=by clear * - f31 zP dv ht;omega
              have w72: -a+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
              have w73: -((a)/2)+1≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
              linarith only[w2,w3,w6,w7,w42,w43,w67,w71,w72,w73,zL]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh5,hh8]
          ·linarith only[bad,f10,f13,f15,f20,f30,f31,f4,f6,f9,hh5,hh8]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f30,f5,f9,hh0]
     ·linarith only[bad,f10,f13,f14,f15,f20,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
       ·linarith only[bad,f10,f13,f14,f15,f19,f30,f45,f5,f9,hh0]
       ·linarith only[f13,f19,f45,f6,f7]
       ·linarith only[f14,f19,f33,f45,f7,hh5]
       ·linarith only[f14,f19,f33,f45,f7,hh5]
       ·linarith only[f45,hh3]
       ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh5]
       ·linarith only[f45,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f13,f14,f15,f19,f30,f5,f9,hh0,hh7]
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh7]
         ·linarith only[f13,f19,f48,f6,f7]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh7]
         ·linarith only[f19,f48,f7,hh7]
         ·linarith only[f48,hh3]
         ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh7]
         ·linarith only[f48,hh4]
         ·obtain hh9|hh9:=lt_or_ge φ 2
          ·obtain f20|f20:=f20
           ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
           ·linarith only[bad,f10,f13,f15,f20,f30,f48,f5,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[f19,f45,f7,hh11,hh12,hh7]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·obtain f104|f104|f104:=f104
               ·linarith only[f104,f11,hh13]
               ·obtain f20|f20:=f20
                ·linarith only[f20,hh12]
                ·have ht6:6≤τ:=by clear * - f104 dv;omega
                 have hphi:8*τ-6≤5*φ:=by clear * - f48 f30 f7 f19 f20 hh10;omega
                 linarith only[bad,f10,f13,f14,f16,f19,f30,f5,f9,ht6,hphi]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                 have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                 have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                 have w70: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w75: -((τ)/2)+2≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w6,w8,w9,w25,w33,w64,w70,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh11,hh7,hh9]
           ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
            rcases divided with zP|zP
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
             have w69: -ρ+1≤(0:ℤ):=by clear * - hh7 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             have w84: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             linarith only[w2,w3,w6,w7,w25,w64,w69,w71,w72,w84,zL]
            ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
             have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
             have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
             have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
             have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
             have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
             have w42: -(ucQ76 2 τ)≤(0:ℤ):=by clear * - f15 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
             have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
             have w71: -φ+2≤(0:ℤ):=by clear * - hh9 zP dv ht;omega
             have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
             linarith only[w2,w3,w6,w7,w25,w42,w43,w64,w71,w72,zL]
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge (t+4*τ-y) 7
           ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh10,hh7]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 2
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[bad,f10,f13,f15,f20,f30,f48,f5,f6,f9,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain hh14|hh14:=lt_or_ge τ 3
               ·linarith only[f19,f45,f7,hh13,hh14,hh7]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,hh14,hh15]
                ·obtain f104|f104|f104:=f104
                 ·linarith only[f104,f11,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 3
                  ·linarith only[f104,f11,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 3
                   ·linarith only[f11,f14,f30,hh17,hh18]
                   ·obtain f108|f108|f108:=f108
                    ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh18]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 5
                     ·linarith only[f108,f11,hh20]
                     ·linarith only[bad,f10,f11,f13,f14,f16,f19,f30,f48,f5,f6,f9,hh20]
                    ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                     rcases divided with zP|zP
                     ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                      have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                      have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                      have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                      have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                      have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                      have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                      have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                      have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                      have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                      have w80: -ρ+3≤(0:ℤ):=by clear * - hh18 zP dv ht;omega
                      have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w2,w3,w5,w6,w7,w9,w25,w64,w70,w80,w81,zL]
                     ·have w81: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      have w92: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                      linarith only[w81,w92]
                 ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                  rcases divided with zP|zP
                  ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                   have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                   have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                   have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                   have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                   have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                   have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                   have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                   have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                   have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                   have w70: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                   have w77: -((τ)/2)+2≤(0:ℤ):=by clear * - hh15 zP dv ht;omega
                   have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w64,w70,w77,w78,zL]
                  ·have w78: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   have w89: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                   linarith only[w78,w89]
              ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh12,hh13,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                have w87: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w7,w25,w64,w73,w74,w75,w87,zL]
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w43: -(ucQ76 2 τ)+τ-2≤(0:ℤ):=by clear * - f16 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w64: a≤(0:ℤ):=by clear * - f30 zP dv ht;omega
                have w73: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh11 zP dv ht;omega
                have w74: a+y+ρ-2*τ+2≤(-1:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -φ+1≤(0:ℤ):=by clear * - hh13 zP dv ht;omega
                linarith only[w2,w3,w6,w7,w25,w43,w64,w73,w74,w75,zL]
             ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh10,hh12]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f10,f13,f14,f15,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·obtain f20|f20:=f20
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
    ·linarith only[bad,f10,f13,f14,f15,f20,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
      ·linarith only[bad,f10,f13,f14,f15,f19,f33,f45,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f45,f6,f7]
      ·linarith only[f14,f19,f33,f45,f7,hh4]
      ·linarith only[f14,f19,f33,f45,f7,hh4]
      ·linarith only[f45,hh2]
      ·linarith only[f13,f14,f19,f33,f45,f6,f7,hh4]
      ·linarith only[f45,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[bad,f10,f13,f14,f15,f19,f45,f48,f5,f9,hh0,hh4]
        ·linarith only[f13,f19,f48,f6,f7]
        ·linarith only[f14,f19,f45,f48,hh4,hh6]
        ·linarith only[f14,f19,f45,f48,hh4,hh6]
        ·linarith only[f48,hh2]
        ·linarith only[f14,f19,f22,f45,f48,f6,hh4,hh6]
        ·linarith only[f48,hh3]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f14,f19,f3,f4,f45,hh4,hh6,hh8]
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f14,f19,f3,f4,f45,hh4,hh6,hh8]
         ·first | linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8] | (unfold ucQ76 ucQ at zB;split_ifs at zB <;> omega)
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[bad,f10,f13,f15,f19,f4,f48,f7,f9,hh0,hh6]
        ·linarith only[f13,f19,f48,f6,f7]
        ·linarith only[bad,f10,f13,f15,f19,f48,f5,f7,f9,hh0,hh6]
        ·linarith only[f19,f48,f7,hh6]
        ·linarith only[f48,hh2]
        ·linarith only[bad,f10,f13,f15,f19,f48,f5,f6,f7,f9,hh0,hh6]
        ·linarith only[f48,hh3]
        ·obtain hh8|hh8:=lt_or_ge φ 2
         ·obtain f20|f20:=f20
          ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
          ·linarith only[bad,f10,f13,f15,f20,f4,f48,f5,f9,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 2
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[f19,f45,f7,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,hh11,hh12]
             ·obtain f104|f104|f104:=f104
              ·linarith only[f104,f11,hh12]
              ·obtain f20|f20:=f20
               ·linarith only[f20,hh11]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·linarith only[f104,f11,hh15]
                ·linarith only[bad,f10,f11,f13,f16,f20,f22,f48,f5,f9,hh15,hh6]
              ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
               rcases divided with zP|zP
               ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                have w8: y-1≤(0:ℤ):=by clear * - yh zP dv ht;omega
                have w19: a-2*((a)/2)≤(1:ℤ):=by clear * - f3 zP dv ht;omega
                have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                have w69: -φ-a-y-ρ+2*τ-1≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                have w74: -((τ)/2)+2≤(0:ℤ):=by clear * - hh12 zP dv ht;omega
                have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w2,w3,w6,w8,w19,w25,w33,w63,w69,w74,w75,zL]
               ·have w75: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                have w86: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                linarith only[w75,w86]
           ·obtain f20|f20:=f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh10,hh6,hh8]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-2)
           ·obtain hh11|hh11:=lt_or_ge τ 3
            ·linarith only[f19,f7,hh10,hh11,hh9]
            ·obtain f20|f20:=f20
             ·linarith only[f20,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh11,hh13]
              ·linarith only[bad,f10,f11,f13,f16,f20,f4,f48,f9,hh13,hh6,hh9]
           ·obtain f20|f20:=f20
            ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh6,hh8]
            ·linarith only[bad,f10,f13,f15,f20,f4,f5,f9,hh10,hh6,hh8]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh0,hh6]
         ·obtain hh9|hh9:=lt_or_ge (t+4*τ-y) 7
          ·linarith only[bad,f10,f13,f15,f20,f5,f6,f7,f9,hh0,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·obtain hh11|hh11:=lt_or_ge φ 1
            ·linarith only[bad,f10,f13,f15,f20,f48,f5,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 3
              ·linarith only[f19,f45,f7,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 2
               ·linarith only[f11,hh13,hh14]
               ·obtain f104|f104|f104:=f104
                ·linarith only[f104,f11,hh14]
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 3
                 ·linarith only[f104,f11,hh16]
                 ·obtain hh17|hh17:=lt_or_ge ρ 3
                  ·obtain hh18|hh18:=lt_or_ge (ρ/2) 1
                   ·linarith only[bad,f10,f11,f12,f14,f16,f19,f22,f4,f9,hh11,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
                    ·linarith only[bad,f10,f14,f16,f19,f22,f4,f45,f48,f6,f9,hh17,hh19]
                    ·linarith only[bad,f10,f11,f12,f13,f16,f20,f33,f4,f48,f6,f9,hh16,hh18,hh19]
                  ·obtain f108|f108|f108:=f108
                   ·linarith only[bad,f10,f108,f13,f16,f19,f48,f5,f6,f7,f9,hh17]
                   ·obtain hh19|hh19:=lt_or_ge (τ/2) 5
                    ·linarith only[f108,f11,hh19]
                    ·linarith only[bad,f10,f11,f13,f14,f16,f19,f22,f48,f5,f6,f9,hh19]
                   ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                    rcases divided with zP|zP
                    ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                     have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                     have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                     have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                     have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                     have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                     have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                     have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                     have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                     have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                     have w79: -ρ+3≤(0:ℤ):=by clear * - hh17 zP dv ht;omega
                     have w80: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     linarith only[w2,w3,w5,w6,w7,w9,w25,w63,w69,w79,w80,zL]
                    ·have w80: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f108 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     have w91: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                     linarith only[w80,w91]
                ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                 rcases divided with zP|zP
                 ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                  have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                  have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                  have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                  have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                  have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                  have w9: -8*a-20*ρ+8*τ≤(0:ℤ):=by clear * - d zP dv ht;omega
                  have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                  have w33: -τ+2*((τ)/2)≤(0:ℤ):=by clear * - f11 zP dv ht;omega
                  have w63: -4*a-20*ρ+8*τ-4*H≤(0:ℤ):=by clear * - f22 zP dv ht;omega
                  have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                  have w76: -((τ)/2)+2≤(0:ℤ):=by clear * - hh14 zP dv ht;omega
                  have w77: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  linarith only[w2,w3,w5,w6,w7,w9,w25,w33,w63,w69,w76,w77,zL]
                 ·have w77: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  have w88: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                  linarith only[w77,w88]
             ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh11,hh12,hh6]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) (-2)
            ·obtain hh12|hh12:=lt_or_ge φ 1
             ·linarith only[f13,f19,f48,f6,f7,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
              ·obtain f104|f104|f104:=f104
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 2
                ·linarith only[f11,f19,f45,f7,hh13,hh15,hh6]
                ·linarith only[f104,f11,hh15]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 3
                ·linarith only[f104,f11,hh15]
                ·linarith only[bad,f10,f11,f13,f16,f19,f4,f48,f6,f9,hh10,hh15,hh6]
               ·have divided: τ % 4=0∨τ % 4=2:=by clear * - dv;omega
                rcases divided with zP|zP
                ·have zL: 1567612*a+6392000*ρ-4006424*τ+1443200*H+138272*y+1450624*(ucQ76 2 τ)+413600*φ+56791*i+224671*m+1978376*((a)/2) < 0:=by clear * - zB;omega
                 have w2: -m≤(0:ℤ):=by clear * - mn zP dv ht;omega
                 have w3: -i≤(0:ℤ):=by clear * - hn zP dv ht;omega
                 have w5: -2*t+a+H+y≤(0:ℤ):=by clear * - tt0 zP dv ht;omega
                 have w6: -H≤(0:ℤ):=by clear * - mh zP dv ht;omega
                 have w7: -y≤(0:ℤ):=by clear * - yl zP dv ht;omega
                 have w19: a-2*((a)/2)≤(1:ℤ):=by clear * - f3 zP dv ht;omega
                 have w25: -2*((a)/2)≤(0:ℤ):=by clear * - f5 zP dv ht;omega
                 have w67: -2*((a+ρ-2*τ+y)/2)+a+y+ρ-2*τ≤(0:ℤ):=by clear * - f45 zP dv ht;omega
                 have w69: -2*φ-a-y-ρ+2*τ+t-2≤(0:ℤ):=by clear * - f48 zP dv ht;omega
                 have w72: -2*a-5*ρ+2*τ+2≤(0:ℤ):=by clear * - hh10 zP dv ht;omega
                 have w75: ((a+ρ-2*τ+y)/2)+1≤(-1:ℤ):=by clear * - hh13 zP dv ht;omega
                 have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w2,w3,w5,w6,w7,w19,w25,w67,w69,w72,w75,w76,zL]
                ·have w76: -(ucQ76 2 τ)+τ≤(0:ℤ):=by clear * - f104 zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 have w87: (ucQ76 2 τ)-τ≤(-2:ℤ):=by clear * - zP dv ht;first | omega | (unfold ucQ76 ucQ at *;split_ifs at * <;> omega)
                 linarith only[w76,w87]
              ·linarith only[bad,f10,f13,f15,f20,f33,f4,f5,f9,hh12,hh13,hh6]
            ·linarith only[bad,f10,f13,f15,f20,f4,f48,f5,f6,f9,hh11,hh6]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f13,f15,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge t 1
        ·linarith only[f13,f19,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 1
         ·linarith only[bad,f10,f15,f20,f22,f30,f4,f6,f9,hh0,hh7,hh8]
         ·linarith only[bad,f10,f13,f15,f20,f22,f4,f9,hh0,hh3,hh8]
      ·linarith only[bad,f10,f13,f15,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f10,f13,f15,f20,f30,f5,f6,f9,hh0,hh2,hh3]

theorem uBYXFlat76 {j:ℕ} (lev:j=0):
 uAC676 ⟨319600,1443200,0,138272,-1449624,1450624,413600⟩ rateTwoJ0Flat76 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJKFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJLFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJMFlat76 s div info lev
  by_cases ap: (1:ℤ)≤ a <;> norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJNFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJOFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

theorem uBYXFlatEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤ W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,989188,56791,280376,224671⟩:Rate).total
  ((⟨319600,1443200,0,138272,-1449624,1450624,413600⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
   4006410 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


end ProximityPrize.SubmissionBinaryLower.ufn.J60
