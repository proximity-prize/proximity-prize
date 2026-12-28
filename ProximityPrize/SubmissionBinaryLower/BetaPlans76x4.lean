import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76

set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60

def rateTwoDeepTrade76 : Rate:=⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
private theorem uDJWTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490:=by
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
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f34 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f35 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f38 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f39 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f40 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f42 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))+2964490) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge ρ 0
    ·obtain hh4|hh4:=lt_or_ge a 2
     ·linarith only[f26,f8,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 2
         ·linarith only[bad,f10,f15,f19,f20,f26,f32,f33,f4,f6,f9,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
          ·linarith only[f35,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f10,f15,f20,f26,f3,f32,f4,f6,f9,hh10,hh6]
           ·obtain hh11|hh11:=lt_or_ge a 5
            ·linarith only[bad,f10,f15,f20,f26,f3,f32,f6,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
             ·linarith only[f19,f20,f26,f31,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge ρ (-2)
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·obtain hh15|hh15:=lt_or_ge (t/2) 2
                ·linarith only[f13,f31,f32,f6,f8,hh12,hh13,hh15]
                ·linarith only[bad,f10,f15,f20,f3,f31,f32,f4,f6,f8,f9,hh12,hh14,hh15]
               ·obtain hh15|hh15:=lt_or_ge t 4
                ·linarith only[f13,f19,f3,f4,f6,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 2
                 ·linarith only[bad,f10,f15,f19,f20,f26,f3,f33,f35,f6,f9,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·linarith only[bad,f10,f15,f20,f22,f3,f6,f9,hh14,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (t/2) 3
                   ·obtain hh19|hh19:=lt_or_ge ρ (-3)
                    ·linarith only[f13,f19,f26,f32,f6,f8,hh18,hh19]
                    ·linarith only[bad,f10,f13,f15,f20,f3,f4,f9,hh14,hh19]
                   ·linarith only[bad,f10,f13,f15,f20,f22,f32,f4,f6,f9,hh18]
              ·linarith only[bad,f10,f13,f15,f20,f31,f4,f9,hh12,hh13]
    ·linarith only[bad,f10,f13,f15,f20,f5,f7,f9,hh3]
   ·linarith only[f20,f26]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain f21|f21|f21|f21:=f21
      ·linarith only[f20,f21]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f11,f13,f20,f26,f32,f6,hh3,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·linarith only[f11,f26,hh3,hh4,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 0
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[f20,f26,f31,hh11,hh12,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f10,f11,f16,f20,f21,f31,f4,f9,hh11,hh13,hh4]
            ·linarith only[bad,f10,f11,f15,f19,f21,f31,f4,f9,hh10,hh11,hh3]
           ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
            ·linarith only[f11,f97,hh3]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 2
             ·linarith only[f11,f97,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f11,f17,hh12]
              ·linarith only[bad,f10,f13,f16,f17,f19,f21,f4,f9,hh4]
              ·linarith only[bad,f10,f11,f13,f17,f19,f26,f4,f9,hh12]
            ·linarith only[f32,f97,hh6]
            ·obtain hh12|hh12:=lt_or_ge (t/2) 2
             ·linarith only[f32,f97,hh12]
             ·linarith only[bad,f10,f13,f15,f16,f19,f21,f32,f4,f6,f9,hh12]
            ·linarith only[bad,f10,f15,f16,f20,f3,f32,f6,f9,f97,hh10,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f97,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 11
               ·linarith only[f20,f21,f3,f31,f4,f6,hh12,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge H 1
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·obtain hh17|hh17:=lt_or_ge τ 3
                  ·linarith only[f20,f21,f3,f31,f4,hh12,hh13,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 2
                   ·linarith only[f11,hh17,hh18]
                   ·linarith only[f11,f20,f21,f6,hh16,hh18,hh4]
                 ·obtain hh17|hh17:=lt_or_ge ρ 0
                  ·linarith only[f20,f21,f31,hh13,hh15,hh17]
                  ·obtain f17|f17|f17:=f17
                   ·linarith only[bad,f10,f13,f16,f17,f19,f4,f6,f9,hh16,hh17]
                   ·linarith only[bad,f10,f13,f16,f17,f19,f21,f4,f9,hh4]
                   ·linarith only[bad,f10,f13,f17,f19,f26,f3,f4,f9,hh12,hh17]
                ·linarith only[bad,f10,f15,f16,f19,f21,f3,f4,f9,hh12,hh15]
              ·obtain hh14|hh14:=lt_or_ge t 3
               ·linarith only[bad,f10,f11,f13,f15,f19,f31,f4,f6,f9,hh13,hh14,hh3]
               ·obtain hh15|hh15:=lt_or_ge (t/2) 2
                ·linarith only[f32,hh14,hh15]
                ·linarith only[bad,f10,f13,f15,f16,f19,f21,f32,f4,f6,f9,hh15]
            ·linarith only[f97,hh4]
            ·obtain hh12|hh12:=lt_or_ge t 4
             ·linarith only[f11,f20,f21,f6,f97,hh12,hh3]
             ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f6,f9,hh12]
            ·linarith only[f19,f97]
            ·linarith only[f19,f97]
      ·obtain hh6|hh6:=lt_or_ge t 3
       ·linarith only[f11,f13,f20,f21,f6,hh3,hh4,hh6]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f6,f9,hh3,hh6]
      ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
       ·linarith only[f20,f43]
       ·linarith only[f43,hh0]
       ·linarith only[f11,f43,f7,hh3,hh4]
       ·linarith only[f20,f43,f7,hh4]
       ·linarith only[f11,f19,f43,hh0,hh3]
       ·linarith only[f11,f43,f7,hh0,hh3,hh4]
       ·linarith only[f35,f43,hh5]
       ·obtain f42|f42|f42|f42|f42|f42|f42|f42:=f42
        ·linarith only[f20,f42]
        ·linarith only[f42,hh0]
        ·linarith only[f20,f33,f42,f43,f7,hh0,hh4,hh5]
        ·linarith only[f20,f42,f7,hh4]
        ·linarith only[f20,f33,f42,f43,f7,hh0,hh4,hh5]
        ·linarith only[f20,f33,f42,f43,f7,hh0,hh4,hh5]
        ·linarith only[f33,f42,f43,hh5]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,f20,f42,f43,f7,hh0,hh4,hh5,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f11,f17,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2)
             ·obtain f18|f18|f18:=f18
              ·linarith only[f18,f20,f26,f42,f43,f7,hh0,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·linarith only[f11,f18,hh14]
               ·obtain hh15|hh15:=lt_or_ge ρ 4
                ·obtain f21|f21|f21|f21:=f21
                 ·linarith only[f20,f21]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f4,f9,hh14,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f4,f9,hh14,hh15]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f4,f9,hh14,hh15]
                ·obtain f21|f21|f21|f21:=f21
                 ·linarith only[f20,f21]
                 ·linarith only[bad,f10,f13,f16,f19,f21,f26,f5,f9,hh15]
                 ·linarith only[bad,f10,f13,f16,f19,f21,f26,f5,f9,hh15]
                 ·linarith only[bad,f10,f13,f16,f19,f21,f26,f5,f9,hh15]
              ·linarith only[bad,f10,f11,f13,f18,f19,f26,f4,f9,hh10]
             ·obtain f18|f18|f18:=f18
              ·linarith only[bad,f10,f16,f18,f20,f26,f31,f33,f35,f4,f6,f9,hh11,hh12]
              ·obtain f21|f21|f21|f21:=f21
               ·linarith only[f20,f21]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,f33,f35,f4,f6,f9,hh12]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,f4,f7,f9]
               ·linarith only[bad,f10,f13,f16,f18,f19,f21,f33,f35,f4,f6,f9,hh12]
              ·linarith only[bad,f10,f11,f13,f18,f19,f26,f4,f9,hh10]
            ·obtain hh12|hh12:=lt_or_ge t 1
             ·linarith only[bad,f10,f11,f13,f16,f19,f31,f4,f6,f9,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f32,hh12,hh13]
              ·obtain f21|f21|f21|f21:=f21
               ·linarith only[f20,f21]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-3)
                ·linarith only[bad,f10,f13,f16,f19,f21,f31,f32,f4,f6,f9,hh13,hh15]
                ·obtain hh16|hh16:=lt_or_ge (a/2) 2
                 ·linarith only[bad,f10,f11,f13,f16,f19,f3,f31,f4,f9,hh10,hh15,hh16]
                 ·linarith only[bad,f10,f11,f13,f16,f19,f21,f3,f9,hh10,hh16,hh4]
               ·linarith only[bad,f10,f11,f13,f16,f19,f21,f32,f4,f6,f9,hh10,hh13]
               ·linarith only[bad,f10,f11,f13,f16,f19,f21,f32,f4,f6,f9,hh10,hh13]
          ·linarith only[bad,f10,f13,f17,f19,f26,f4,f5,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge t 1
       ·linarith only[bad,f10,f11,f13,f15,f19,f33,f35,f4,f6,f9,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f32,hh6,hh7]
        ·linarith only[bad,f10,f13,f16,f19,f32,f33,f35,f4,f6,f9,hh4,hh5,hh7]
   ·obtain hh3|hh3:=lt_or_ge (t/2) 1
    ·linarith only[f20,f26,f32,f6,f7,hh3]
    ·linarith only[bad,f10,f14,f15,f16,f19,f26,f32,f4,f6,f9,hh3]

private theorem uDJXTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((ucQ76 2 τ))+76791*(i)+244671*(m)-933588*((a%2))-348376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f13,f14,f15,f20,f26,f5,f9]
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f13,f20,f36,f6,f7,hh4]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f36,f5,f6,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f4,f7,f9]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f19,f26,f6,hh2]
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f19,f20,f22,f27,f36,f4,f6,f9,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f113,f14,f15,f19,f20,f27,f36,f4,f6,f9,hh4,hh6]
       ·linarith only[bad,f10,f113,f13,f15,f20,f22,f27,f4,f9,hh6]
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f20,f26,f36,f6,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f14,f15,f19,f27,f3,f36,f4,f6,f9,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 2
        ·linarith only[bad,f10,f110,f13,f16,f19,f27,f36,f4,f6,f9,hh5,hh6,hh7]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f110,f17,hh7]
         ·linarith only[bad,f10,f14,f16,f17,f19,f27,f3,f36,f4,f6,f9,hh4,hh5]
         ·linarith only[bad,f10,f13,f14,f17,f19,f26,f27,f4,f9,hh6]
     ·obtain hh5|hh5:=lt_or_ge t 3
      ·obtain hh6|hh6:=lt_or_ge t 2
       ·linarith only[f13,f20,f3,f4,f6,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f110,f20,f21,f6,hh3,hh5,hh7]
        ·obtain f17|f17|f17:=f17
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 2
          ·linarith only[bad,f10,f110,f13,f16,f19,f27,f3,f6,f9,hh4,hh6,hh7,hh9]
          ·linarith only[f110,f17,hh9]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 3
          ·linarith only[f110,f17,hh9]
          ·linarith only[bad,f10,f110,f13,f16,f19,f21,f27,f3,f6,f9,hh4,hh5,hh9]
         ·linarith only[bad,f10,f13,f14,f17,f20,f27,f3,f6,f9,hh4,hh5,hh7]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 2
       ·linarith only[f36,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f27,f36,f4,f6,f9,hh6]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f110,f20,hh3]
    ·linarith only[bad,f10,f110,f13,f15,f19,f21,f26,f27,f4,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f19,f20,f21,f26,f27,f4,f9]


theorem uBYgTrade76 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ rateTwoDeepTrade76 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0≤a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uDJWTrade76 site div info lev
  norm_num [rateTwoDeepTrade76,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=uDJXTrade76 site div info lev
  by_cases ap:1≤a <;> norm_num [rateTwoDeepTrade76,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢ <;> linarith only[p]
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uBYg76 lev site div pole info
  norm_num [rateTwoDeep76,rateTwoDeepTrade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
def rateTwoJ1Trade76 : Rate:=⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
private theorem uDJhTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))+2984490) := by clear * - bad64;omega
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
                      ·linarith only[bad,f98,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f98,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f98,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f98,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f98,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f98,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·linarith only[bad,f98,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f98,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f98,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f98,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f98,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f98,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f98,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f98,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f98,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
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
      ·linarith only[bad,f98,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f98,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f98,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f98,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f98,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·linarith only[bad,f98,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f98,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f98,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f98,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f98,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·linarith only[bad,f98,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f98,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f98,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f98,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f98,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f98,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]

private theorem uDJiTrade76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((ucQ76 2 τ))+1562000*(φ)+76791*(i)+244671*(m)-913588*((a%2))-344000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f13,f19,f36,f6,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[f11,f14,f49,f7,hh4]
      ·linarith only[f11,f14,f20,f49,f7,hh4]
      ·linarith only[f11,f19,f37,f49,hh1,hh2,hh4]
      ·linarith only[f11,f14,f37,f49,f7,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[f11,f19,f49,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f20,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f98,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·linarith only[f20,f49]
        ·linarith only[f49,hh5]
        ·linarith only[f28,f49,f7,hh6]
        ·linarith only[f20,f28,f49,f7,hh6]
        ·linarith only[f19,f49,hh5,hh6]
        ·linarith only[f28,f49,f7,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·linarith only[f20,f48]
          ·linarith only[f48,hh5]
          ·linarith only[f28,f48,f7,hh6]
          ·linarith only[f20,f28,f48,f7,hh6]
          ·linarith only[f19,f48,hh5,hh6]
          ·linarith only[f28,f48,f7,hh5,hh6]
          ·linarith only[bad,f98,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f98,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f98,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f98,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[f20,f49,f7,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f98,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f98,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f98,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f36,hh5,hh6]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f98,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·linarith only[f20,f22,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f98,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f98,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·have divided : τ % 4 = 0 ∨ τ % 4 = 2 := by clear * - dv; omega
               rcases divided with hParity|hParity
               ·by_cases hExc:1≤a
                ·have negLinear : 1615500*a+6322720*ρ-4001822*τ+1470912*H+315511*y+5000*(ucQ76 2 τ)+1562000*φ+76791*i+244671*m+1827176*((a)/2)-344000*(if 1≤a then (1:ℤ) else 0) < 0 := by clear * - bad64; omega
                 have dual2 : -m≤(0:ℤ) := by clear * - mn hParity dv ht hExc; omega
                 have dual3 : -i≤(0:ℤ) := by clear * - hn hParity dv ht hExc; omega
                 have dual5 : -2*t+a+H+y≤(0:ℤ) := by clear * - tt0 hParity dv ht hExc; omega
                 have dual6 : -H≤(0:ℤ) := by clear * - mh hParity dv ht hExc; omega
                 have dual40 : -(ucQ76 2 τ)≤(0:ℤ) := by clear * - f15 hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 have dual42 : -y≤(0:ℤ) := by clear * - f19 hParity dv ht hExc; omega
                 have dual44 : (if 1≤a then (1:ℤ) else 0)-1≤(0:ℤ) := by clear * - f27 hParity dv ht hExc; omega
                 have dual50 : -φ-1≤(0:ℤ) := by clear * - f38 hParity dv ht hExc; omega
                 have dual81 : τ≤(0:ℤ) := by clear * - f20 hParity dv ht hExc; omega
                 have dual90 : -2*a-5*ρ+2*τ+2≤(0:ℤ) := by clear * - hh10 hParity dv ht hExc; omega
                 have dual92 : -((a)/2)+3≤(0:ℤ) := by clear * - hh12 hParity dv ht hExc; omega
                 have dual93 : t-4≤(-1:ℤ) := by clear * - hh13 hParity dv ht hExc; omega
                 linarith only[dual2,dual3,dual5,dual6,dual40,dual42,dual44,dual50,dual81,dual90,dual92,dual93,negLinear]
                ·have dual84 : -a+3≤(0:ℤ) := by clear * - hh4 hParity dv ht hExc; omega
                 have dual108 : a≤(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 linarith only[dual84,dual108]
               ·by_cases hExc:1≤a
                ·have dual40 : -(ucQ76 2 τ)≤(0:ℤ) := by clear * - f15 hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 have dual81 : τ≤(0:ℤ) := by clear * - f20 hParity dv ht hExc; omega
                 have dual104 : (ucQ76 2 τ)-τ≤(-2:ℤ) := by clear * - hParity dv ht hExc; first | omega | (unfold ucQ76 ucQ at *; split_ifs at * <;> omega)
                 linarith only[dual40,dual81,dual104]
                ·have dual84 : -a+3≤(0:ℤ) := by clear * - hh4 hParity dv ht hExc; omega
                 have dual108 : a≤(0:ℤ) := by clear * - hParity dv ht hExc; omega
                 linarith only[dual84,dual108]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f98,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f98,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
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
        ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f13,f20,f3,f39,f4,f42,f49,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·linarith only[f13,f20,f36,f6,hh10,hh9]
           ·first | linarith only[bad,f98,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f20,f48]
         ·linarith only[f48,hh1]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f11,f19,f48,hh1,hh5]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f98,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f98,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f98,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f98,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f98,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f98,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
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
      ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f98,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]


theorem uBYiTrade76 {j:ℕ} (lev:j=1) :
 uAC676 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ rateTwoJ1Trade76 2 5 j:=by
 intro k a H ρ τ y t φ i m site div pole info
 have cap:=site.kind
 have par:0≤a%2:=Int.emod_nonneg _ (by decide)
 have fi:=site.nn
 have fm:=site.mn
 interval_cases k
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uDJhTrade76 site div info lev
  norm_num [rateTwoJ1Trade76,Rate.pen,Rate.node,Mix.eval] at p ⊢
  linarith only[p]
 ·have p:=uDJiTrade76 site div info lev
  by_cases ap:1≤a <;> norm_num [rateTwoJ1Trade76,Rate.pen,Rate.node,Mix.eval,ap] at p ⊢ <;> linarith only[p]
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
 ·have p:=uBYi76 lev site div pole info
  norm_num [rateTwoJ176,rateTwoJ1Trade76,Rate.pen,Rate.node] at p ⊢
  linarith only[p,par,fi,fm]
theorem uBYgTradeEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6226243,2964490,3936928,933588,76791,348376,244671⟩:Rate).total
  ((⟨217832,2257344,0,-255312,-2257169,2906816,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6226243,2964490,3936928,933588,76791,348376,244671⟩
   3999610 500 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
theorem uBYiTradeEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,2984490,3936928,913588,76791,344000,244671⟩:Rate).total
  ((⟨316136,1470912,0,315511,-1472734,5000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,2984490,3936928,913588,76791,344000,244671⟩
   4001610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]

end ProximityPrize.SubmissionBinaryLower.ufn.J60

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
open uzs
private theorem ufcStep0:
  affineMoments 1048575 3172 6102 3173 = ![5035551,10648511848,0,11165757986760676,26566129690000338373,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3172 6102 6103 = ![14330976,53756046018,0,56367225888847866,243160989282954462883,0,0,0]:=by
 apply udB 1048575 3172 6102 3173 1465 0 3172 0 3173 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=by
 apply udB 1048575 3172 6102 6103 1586 1 3171 2 3171 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3171 6098 3172 = ![5032378,10638447092,0,11155204340270354,26532653523333036989,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3171 6098 6098 = ![14312187,53645722634,0,56251543580905421,242473981353950595389,0,0,0]:=by
 apply udB 1048575 3171 6098 3172 1463 0 3171 0 3172 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3171 6098 6099 = ![14315358,53665059392,0,56271819616899236,242597624621440879259,0,0,0]:=by
 rw[show (6099:ℕ)=6098+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3171 6098 9269 = ![19342978,89640192717,5316706565,93994434414772431,515466755545889978334,42836625887018355965,40852240927745,8430964294375]:=by
 apply udB 1048575 3171 6098 6099 1585 1 3171 2 3169 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=by
 rw[show (9270:ℕ)=9269+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=
 ufaStep4
open ucT.Weighted udo
abbrev base:ℕ:=1863
abbrev slopeCap:ℕ:=3172
abbrev regularDepth:ℕ:=1311
abbrev threeDepth:ℕ:=937
abbrev finiteDepth:ℕ:=130
abbrev ordinateCap:ℕ:=6102
abbrev priceDegree:ℕ:=18790
abbrev priceWeight:ℕ:=20341813383
abbrev priceGap:ℕ:=160679999
abbrev auxSeed (q:ℕ):=940130262*q
abbrev priceSeed (q:ℕ):=940263486*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,615,10848846917,120,193,428052,6316706183,(if q=1 then 17163455948 else 31169646178),0,0⟩
theorem uzE (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5667430) (three:nFinite≤45000) (hv:nThree≤94168)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (wf:1048574≤ WF)
  (credit:(slopeCap:ℤ)*G+2*(finiteDepth:ℤ)*((nFinite:ℤ)-fitFinite)≤priceGap+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order credit ⊢
 omega
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A→(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1863+r+t+b) k slopeCap≤ l+2*r):
  (2*1863:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uhD f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130) ui7)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3174∧missed f i marks=1311:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=130:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3174):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1311 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3174 s 1311 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (ui7 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1311 J q (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130) ui7):=by
  rw[uzc _ s J q _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1311:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1311=missed f i marks)∨(∃ j,e j=i∧130=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uCPK (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1311) (fun _=> 130) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=> by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂; simp) (by
   intro i
   cases i with
   | inl a=> exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3174 s 1311 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 130) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3172:ℤ)*(T+1)-q*localMoment m 3172 -
  ((rankKerD (m-k) 3171:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3171)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1863 2
 let a:=primaryCost q T H 1863 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1863 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2800 3-c)+nReg*(primaryCost q T H 3174 2-c) +
  nFin*(primaryCost q T H 1993 2-c)+nSh*(primaryCost q T H 1993 1-a)
theorem uzF {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1863 2
 let a:=primaryCost q T H 1863 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1863 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2800 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3174 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 1993 2-c else 0) +
    (if i∈uno f then primaryCost q T H 1993 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(3172+2*m)≤ T+1) (c:q*(3171+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 3172 q T):ℤ)-Fintype.card (Seeds (m-k) 3171 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 3172 q T p
 have b:=udb (m-k) 3171 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 3172 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(3172+2*m)≤ T+1∧q*(3171+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3172 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 3171 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1))=429260:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1))=4205813820:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=> 130)):ℤ) -
   Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=> 130) (fun _=> 3)) ≤
   n*(1287780*((T:ℤ)+1)+4205813820*H):=by
 have single:
   (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 3 i.val).card)) ≤
    1287780*((T:ℤ)+1)+4205813820*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
    1287780*((T:ℤ)+1)+4205813820*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(3*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3172:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=> 130)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=> 130) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1))=4149706990:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=> 130)):ℤ) -
   Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=> 130) (fun _=> 1)) ≤
   n*(429260*((T:ℤ)+1)+4149706990*H):=by
 have single:
   (∑ i:Fin 130,(((ugH 3172 9274 T H i.val).card:ℤ)-(ugN 3172 9274 T H 1 i.val).card)) ≤
    429260*((T:ℤ)+1)+4149706990*H:=by
  have hsum:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
    429260*((T:ℤ)+1)+4149706990*H:=by
   have hsplit:(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9274+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 130,((3172:ℤ)+2*i+1)*(1*(i:ℤ)+9274+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤9274+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3172:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3172 9274 T H (fun _=> 130)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugH 3172 9274 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3172 9274 T H (fun _=> 130) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 130,((ugN 3172 9274 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 3172 9274 T H (fun _=> 130)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 3172 9274 T H (fun _=> 130) ui7) ≤
   n₁*(1287780*((T:ℤ)+1)+4205813820*H) +
   n₂*(429260*((T:ℤ)+1)+4149706990*H) +
   n₄*(429260*((T:ℤ)+1)+4149706990*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 11001363863-2622*(n₀+n₁+E)+(-748)*n₃+260*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=940130262*q
 (W+1)*((T+1)*19361768-q*89775679330-h*5321740528) -
  (T+1)*94136502250529588+q*516531414464262085662+h*42902300822325755135 -
  tau*((T+1)*5321740528-q*40914873501736-h*8441612799880)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=940130262*q
 (W-WF+2)*((T-H+1)*19342979-q*89640201986-h*5316709736) -
  (T-H+1)*93994444134010935+q*515466845633511671910+h*42836656706723652149 -
  tau*((T-H+1)*5316709736-q*40852270319744-h*8430974349616)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=940130262*q
 let c:=primaryCost q T H 1863 2
 let a:=primaryCost q T H 1863 1
 2097152*c+n₀*(primaryCost q T H 1863 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2800 3-c)+nReg*(primaryCost q T H 3174 2-c) +
  f*(primaryCost q T H 1993 1-a) +
  nReg*(5554707*((T:ℤ)+3172*H+1)-92232534784*q)+f*(1287780*((T:ℤ)+1)+4205813820*H)-r₄*(858520*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6102+3172)+3172*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(6102+3172-5)+3171*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6102+3172)+3172*tau≤ W∧1048575*(6098+3171)+3171*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(6102+3172)+h*3172≤ auxSeed q+1∧q*(6102+3172-5)+h*3171≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 3172 q (auxSeed q) 6102 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 3171 q (auxSeed q-H) 6098 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1861 3171=6569985072∧localMoment 1861 3171=17027109088731:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1862 3171=6577623927∧localMoment 1862 3171=17050689379458:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1863 3171=6585267816∧localMoment 1863 3171=17074291711554:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1863 3172=6587004132∧localMoment 1863 3172=17081954652834:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3172 3171=21281926562∧localMoment 3172 3171=71705793011853:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3174 3172=21317165899∧localMoment 3174 3172=71860166245727:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2800 3172=16101268400∧localMoment 2800 3172=50633232481300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2797 3171=16058964312∧localMoment 2797 3171=50463851452353:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1993 3172=7624199577∧localMoment 1993 3172=20343725052384:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1991 3171=7605604072∧localMoment 1991 3171=20281666273506:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1992 3171=7613905732∧localMoment 1992 3171=20308213056918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 1993 2-primaryCost q T H 1863 2 +
   (429260*((T:ℤ)+1)+4149706990*H) ≤
  primaryCost q T H 1993 1-primaryCost q T H 1863 1 +
   (1287780*((T:ℤ)+1)+4205813820*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3172 q T 6102 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3171 q (T-H) 6098 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3174 3172 1311 6102 q (T+3172*H)):ℤ)
   = 5554707*((T:ℤ)+3172*H+1)-92232534784*q:=by
  have rcpt:=ubo.uvV 3174 3172 1311 6102 q (T+3172*H) (by decide) (by decide) (by
   dsimp [T,auxSeed]
   rcases hq with rfl|rfl <;> omega)
  rw[show ubo.usd 3174 3172 1311 6102=553395208704 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 3172-1=3171 by decide,show 6102-4=6098 by decide,
  show 6102+3172=9274 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uASu,Nat.cast_add] at positive
 rw[rr]
 rw[uAX7,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
 ·linarith only[hG,hn0,hn3,hf,hr,htau0,hEhi,hInvoice]
attribute [local irreducible] rankKerD localMoment in
theorem paid_j1Trade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1048483763840≤4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+1048483763840≤4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hMark,hGlo,hn0,hn1,hEhi,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hMark,hGlo,hn0,hn1,hEhi,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
private theorem uzL {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(slopeCap:ℤ)*G_val f.WF f.k (Az z)+
    2*(finiteDepth:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤priceGap+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card≤45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY≤ priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
open uzs
private theorem ufcStep0:
  affineMoments 1048575 3104 6274 3105 = ![4822065,9978459840,0,10463158537498080,24360848864929904760,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3104 6274 6275 = ![14663330,56129072850,0,58855522303275470,259938313319988307620,0,0,0]:=by
 apply udB 1048575 3104 6274 3105 1585 0 3104 0 3105 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=by
 apply udB 1048575 3104 6274 6275 1552 1 3103 2 3103 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3103 6270 3104 = ![4818960,9968821920,0,10453052460353040,24329479601471700600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3103 6270 6270 = ![14644641,56016876718,0,58737876278077843,259222337050277219410,0,0,0]:=by
 apply udB 1048575 3103 6270 3104 1583 0 3103 0 3104 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3103 6270 6271 = ![14647744,56036332528,0,58758277149235840,259350250512437860600,0,0,0]:=by
 rw[show (6271:ℕ)=6270+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3103 6270 9373 = ![19462048,91204019313,4982000705,95634224360627007,531423257646573495830,40860818118713018140,38967961006557,7730816586207]:=by
 apply udB 1048575 3103 6270 6271 1551 1 3103 2 3101 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=by
 rw[show (9374:ℕ)=9373+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=
 ufaStep4
open ucT.Weighted udo
abbrev base:ℕ:=1959
abbrev slopeCap:ℕ:=3104
abbrev regularDepth:ℕ:=1145
abbrev threeDepth:ℕ:=584
abbrev finiteDepth:ℕ:=83
abbrev ordinateCap:ℕ:=6274
abbrev priceDegree:ℕ:=18690
abbrev priceWeight:ℕ:=20240568007
abbrev priceGap:ℕ:=162669999
abbrev auxSeed (q:ℕ):=928670148*q
abbrev priceSeed (q:ℕ):=928800516*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,623,11264222823,115,190,428055,6394657733,(if q=1 then 17656783404 else 32117325123),0,0⟩
theorem uzE (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5667430) (three:nFinite≤45000) (hv:nThree≤94168)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (wf:1048574≤ WF)
  (credit:(slopeCap:ℤ)*G+2*(finiteDepth:ℤ)*((nFinite:ℤ)-fitFinite)≤priceGap+1) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order credit ⊢
 omega
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A→(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1959+r+t+b) k slopeCap≤ l+2*r):
  (2*1959:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uhD f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83) ui7)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=3104∧missed f i marks=1145:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=83:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R→ℕ) (s J q T:ℕ)
  (h: ∀ i,m i=3104):
  (∑ i,Fintype.card (ubo.TightTests (m i) s 1145 J q T)) =
   Fintype.card R*Fintype.card (ubo.TightTests 3104 s 1145 J q T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (ui7 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (primary f (r j) marks) s 1145 J q (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83) ui7):=by
  rw[uzc _ s J q _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1145:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1145=missed f i marks)∨(∃ j,e j=i∧83=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uCPK (W:=W f marks)
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1145) (fun _=> 83) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=> by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (1:K[X]) one_ne_zero (fun _=>by simp) 0 (W f marks) (by simp)
  (by intro u h₁ h₂; simp) (by
   intro i
   cases i with
   | inl a=> exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1)
  (by
   have empty:Fintype.card (uwS 0 J s (T+s*H) (1:K[X]).natDegree)=0:=
    Fintype.card_eq_zero_iff.mpr ⟨fun y=>Fin.elim0 y.1⟩
   simpa only[empty,add_zero] using budget)
 rw[Fintype.card_fin] at loss
 refine ⟨Q,E,qn,qd,loss,seed,wt,ord,?_⟩
 intro z hz P fits hp hf hit load
 exact van z hz P fits hp hf hit isCoprime_one_left load
noncomputable def uo2 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.TightTests 3104 s 1145 J q (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 83) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3104:ℤ)*(T+1)-q*localMoment m 3104 -
  ((rankKerD (m-k) 3103:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3103)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1959 2
 let a:=primaryCost q T H 1959 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1959 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2543 3-c)+nReg*(primaryCost q T H 3104 2-c) +
  nFin*(primaryCost q T H 2042 2-c)+nSh*(primaryCost q T H 2042 1-a)
theorem uzF {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1959 2
 let a:=primaryCost q T H 1959 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1959 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2543 3-c else 0) +
    (if i∈regular f then primaryCost q T H 3104 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 2042 2-c else 0) +
    (if i∈uno f then primaryCost q T H 2042 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(3104+2*m)≤ T+1) (c:q*(3103+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 3104 q T):ℤ)-Fintype.card (Seeds (m-k) 3103 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 3104 q T p
 have b:=udb (m-k) 3103 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 3104 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(3104+2*m)≤ T+1∧q*(3103+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 3104 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 3103 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1))=264521:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1))=2568467619:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=> 83)):ℤ) -
   Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=> 83) (fun _=> 3)) ≤
   n*(793563*((T:ℤ)+1)+2568467619*H):=by
 have single:
   (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 3 i.val).card)) ≤
    793563*((T:ℤ)+1)+2568467619*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
    793563*((T:ℤ)+1)+2568467619*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(3*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3104:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=> 83)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=> 83) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1))=2546586329:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=> 83)):ℤ) -
   Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=> 83) (fun _=> 1)) ≤
   n*(264521*((T:ℤ)+1)+2546586329*H):=by
 have single:
   (∑ i:Fin 83,(((ugH 3104 9378 T H i.val).card:ℤ)-(ugN 3104 9378 T H 1 i.val).card)) ≤
    264521*((T:ℤ)+1)+2546586329*H:=by
  have hsum:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
    264521*((T:ℤ)+1)+2546586329*H:=by
   have hsplit:(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(9378+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 83,((3104:ℤ)+2*i+1)*(1*(i:ℤ)+9378+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤9378+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3104:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 3104 9378 T H (fun _=> 83)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugH 3104 9378 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 3104 9378 T H (fun _=> 83) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 83,((ugN 3104 9378 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 3104 9378 T H (fun _=> 83)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 3104 9378 T H (fun _=> 83) ui7) ≤
   n₁*(793563*((T:ℤ)+1)+2568467619*H) +
   n₂*(264521*((T:ℤ)+1)+2546586329*H) +
   n₄*(264521*((T:ℤ)+1)+2546586329*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 10588658839-2290*(n₀+n₁+E)+(-1122)*n₃+166*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=928670148*q
 (W+1)*((T+1)*19480738-q*91340311858-h*4986821216) -
  (T+1)*95777137277265598+q*532508415915907267468+h*40923890249104896776 -
  tau*((T+1)*4986821216-q*39028111349024-h*7740795039840)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=928670148*q
 (W-WF+2)*((T-H+1)*19462049-q*91204028686-h*4982003808) -
  (T-H+1)*95634234188917379+q*531423349767139152586+h*40860848615898042456 -
  tau*((T-H+1)*4982003808-q*38967990090976-h*7730826214816)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=928670148*q
 let c:=primaryCost q T H 1959 2
 let a:=primaryCost q T H 1959 1
 2097152*c+n₀*(primaryCost q T H 1959 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2543 3-c)+nReg*(primaryCost q T H 3104 2-c) +
  f*(primaryCost q T H 2042 1-a) +
  nReg*(4940675*((T:ℤ)+3104*H+1)-81433992695*q)+f*(793563*((T:ℤ)+1)+2568467619*H)-r₄*(529042*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(6274+3104)+3104*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(6274+3104-5)+3103*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(6274+3104)+3104*tau≤ W∧1048575*(6270+3103)+3103*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(6274+3104)+h*3104≤ auxSeed q+1∧q*(6274+3104-5)+h*3103≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 3104 q (auxSeed q) 6274 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 3103 q (auxSeed q-H) 6270 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1957 3103=7196131668∧localMoment 1957 3103=18814395452457:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1958 3103=7204125203∧localMoment 1958 3103=18839468246500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1959 3103=7212123800∧localMoment 1959 3103=18864563761330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1959 3104=7214043620∧localMoment 1959 3104=18873028887650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 3102 3103=19913567663∧localMoment 3102 3103=65632317995002:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 3104 3104=19947281760∧localMoment 3104 3104=65776784052600:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2543 3104=12784596824∧localMoment 2543 3104=37834792663772:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2540 3103=12748002190∧localMoment 2540 3103=37697777104295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 2042 3104=7895838156∧localMoment 2042 3104=21037208529561:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 2040 3103=7876912940∧localMoment 2040 3103=20973871907170:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 2041 3103=7885330024∧localMoment 2041 3103=21000871920626:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 2042 2-primaryCost q T H 1959 2 +
   (264521*((T:ℤ)+1)+2546586329*H) ≤
  primaryCost q T H 2042 1-primaryCost q T H 1959 1 +
   (793563*((T:ℤ)+1)+2568467619*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 3104 q T 6274 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 3103 q (T-H) 6270 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.TightTests 3104 3104 1145 6274 q (T+3104*H)):ℤ)
   = 4940675*((T:ℤ)+3104*H+1)-81433992695*q:=by
  have rcpt:=ubo.uvV 3104 3104 1145 6274 q (T+3104*H) (by decide) (by decide) (by
   dsimp [T,auxSeed]
   rcases hq with rfl|rfl <;> omega)
  rw[show ubo.usd 3104 3104 1145 6274=488603956170 by decide] at rcpt
  zify at rcpt
  omega
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 3104-1=3103 by decide,show 6274-4=6270 by decide,
  show 6274+3104=9378 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uASu,Nat.cast_add] at positive
 rw[rr]
 rw[uAX7,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
attribute [local irreducible] rankKerD localMoment in
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hSites:2*E≤t+tau)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
 ·linarith only[hNo,hSites,hn0,hn1,hf,hr,hNoDirect,hTrade]
attribute [local irreducible] rankKerD localMoment in
theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
 ·linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hElo,hInvoice]
attribute [local irreducible] rankKerD localMoment in
theorem paid_j1Trade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+274000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hr_le,hn0,hn1,hn3,hElo,hInvoice,hTrade,hFourthCount]
attribute [local irreducible] rankKerD localMoment in
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1048483763840≤4000125*t+6226368*n₀+3014615*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+348376*E+933588*tau+1048483763840≤4000125*t+6226368*n₀+2964615*n₁+76791*f+244671*r₄)
  (hFourthCount:r₄≤n₁):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 ·unfold affineWeight
  linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hInvoice,hFourthCount]
 rcases hq with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;>
  norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,affineDebt,primaryCost,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,localBaseS.1,localBaseS.2,
   usM.1,usM.2,localRegS.1,localRegS.2,usO.1,usO.2,usN.1,usN.2,
   umq.1,umq.2,usL.1,usL.2,umr.1,umr.2]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
 ·linarith only[hn0,hn1,hn3,hf,hElo,hInvoice,hTrade,hFourthCount]
private theorem uzL {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(slopeCap:ℤ)*G_val f.WF f.k (Az z)+
    2*(finiteDepth:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤priceGap+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card≤45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY≤ priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' wf (credit z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376


namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def rateTwoJ1Flat76 : Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem uDJgFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f27 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f33 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f39 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+6291243) := by clear * - bad64;omega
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
      ·linarith only[bad,f98,f10,f13,f20,f22,f27,f28,f4,f6,f9,hh5]
    ·linarith only[bad,f98,f10,f13,f14,f20,f27,f5,f6,f9,hh0,hh3]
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
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
     ·linarith only[bad,f98,f10,f11,f13,f19,f23,f28,f39,f4,f9,hh3]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f98,f10,f13,f19,f20,f23,f39,f4,f5,f6,f9]
    ·linarith only[bad,f98,f10,f13,f14,f19,f20,f23,f39,f5,f6,f9]
   ·linarith only[bad,f98,f10,f13,f14,f20,f39,f4,f5,f6,f9]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f98,f10,f13,f19,f20,f23,f28,f39,f4,f9]
    ·linarith only[bad,f98,f10,f13,f14,f19,f20,f23,f39,f4,f9]
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f39,f4,f9]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·obtain f104|f104|f104:=f104
     ·linarith only[bad,f98,f10,f104,f13,f19,f23,f28,f39,f4,f9]
     ·obtain f116|f116|f116|f116:=f116
      ·linarith only[f116,f20]
      ·linarith only[bad,f98,f10,f104,f116,f13,f19,f23,f39,f4,f9]
      ·linarith only[bad,f98,f10,f104,f116,f13,f19,f28,f39,f4,f9]
      ·linarith only[bad,f98,f10,f104,f116,f13,f19,f28,f39,f4,f9]
     ·obtain f116|f116|f116|f116:=f116
      ·linarith only[f116,f20]
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
      ·linarith only[bad,f98,f10,f116,f13,f19,f23,f28,f39,f4,f9]
    ·linarith only[bad,f98,f10,f13,f19,f20,f23,f39,f4,f5,f9]

private theorem uDJhFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+3014490) := by clear * - bad64;omega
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
                      ·linarith only[bad,f98,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f98,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f98,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f98,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f98,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f98,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·linarith only[bad,f98,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f98,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f98,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f98,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f98,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f98,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f98,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f98,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f98,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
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
      ·linarith only[bad,f98,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f98,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f98,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f98,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f98,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·linarith only[bad,f98,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f98,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f98,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f98,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f98,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·linarith only[bad,f98,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f98,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f98,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f98,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f98,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f98,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]

private theorem uDJiFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f26|f26:=f26
 ·obtain hh1|hh1:=lt_or_ge φ 0
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f13,f19,f36,f6,f7,hh2]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f20,f26,f37,f5,f6,f9,hh1,hh2]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f20,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[f11,f14,f49,f7,hh4]
      ·linarith only[f11,f14,f20,f49,f7,hh4]
      ·linarith only[f11,f19,f37,f49,hh1,hh2,hh4]
      ·linarith only[f11,f14,f37,f49,f7,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f49,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
      ·linarith only[f11,f19,f49,hh1,hh4]
      ·linarith only[bad,f98,f10,f11,f19,f26,f37,f4,f49,f6,f9,hh1,hh2,hh4]
  ·obtain f20|f20:=f20
   ·linarith only[bad,f98,f10,f13,f14,f19,f20,f26,f5,f9,hh1]
   ·obtain f28|f28|f28:=f28
    ·obtain f21|f21|f21|f21:=f21
     ·linarith only[f20,f21]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f20,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f98,f10,f19,f26,f28,f5,f6,f9,hh1,hh5,hh6]
       ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
        ·linarith only[f20,f49]
        ·linarith only[f49,hh5]
        ·linarith only[f28,f49,f7,hh6]
        ·linarith only[f20,f28,f49,f7,hh6]
        ·linarith only[f19,f49,hh5,hh6]
        ·linarith only[f28,f49,f7,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f4,f49,f6,f9,hh1,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
         ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
          ·linarith only[f20,f48]
          ·linarith only[f48,hh5]
          ·linarith only[f28,f48,f7,hh6]
          ·linarith only[f20,f28,f48,f7,hh6]
          ·linarith only[f19,f48,hh5,hh6]
          ·linarith only[f28,f48,f7,hh5,hh6]
          ·linarith only[bad,f98,f10,f19,f26,f28,f48,f5,f6,f9,hh1,hh6]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·linarith only[bad,f98,f10,f19,f26,f28,f35,f49,f5,f6,f9,hh10,hh5]
           ·linarith only[bad,f98,f10,f19,f26,f35,f5,f6,f9,hh1,hh10,hh5,hh6]
         ·linarith only[bad,f98,f10,f19,f26,f28,f39,f5,f6,f9,hh1,hh6,hh8]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
        ·linarith only[bad,f98,f10,f19,f26,f28,f4,f49,f6,f9,hh5,hh6]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f4,f7,f9,hh1]
    ·linarith only[f20,f28]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f14,f20,f26,hh4]
     ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
      ·linarith only[f20,f49]
      ·linarith only[f13,f20,f49,f6,f7]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[f20,f49,f7,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f20,f26,f28,f49,f5,f6,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·obtain hh6|hh6:=lt_or_ge (t+4*τ-y) 9
       ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge φ 1
        ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f6,f7,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge τ 3
         ·linarith only[bad,f98,f10,f13,f20,f26,f5,f7,f9,hh4,hh7,hh8]
         ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f6,f7,f9,hh8]
      ·linarith only[bad,f98,f10,f14,f20,f26,f28,f49,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f19,f26,f28,f49,f5,f7,f9,hh1,hh4]
      ·linarith only[bad,f98,f10,f14,f19,f26,f28,f49,f5,f7,f9,hh4]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f19,f26,f6,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·linarith only[f14,f19,f20,f26,f35,hh3]
    ·obtain hh4|hh4:=lt_or_ge a 3
     ·linarith only[bad,f98,f10,f20,f27,f35,f38,f4,f6,f8,f9,hh1,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f13,f19,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f36,hh5,hh6]
       ·obtain f22|f22:=f22
        ·linarith only[f20,f22]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·linarith only[bad,f98,f10,f14,f20,f27,f3,f37,f4,f6,f9,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a+y+ρ-2*τ) 4
          ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f37,f6,f9,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) 2
           ·linarith only[f20,f22,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 3
            ·linarith only[bad,f98,f10,f13,f20,f27,f37,f39,f4,f42,f6,f8,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 3
             ·linarith only[bad,f98,f10,f20,f22,f27,f3,f37,f39,f4,f42,f6,f9,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 4
               ·linarith only[bad,f98,f10,f20,f22,f27,f3,f38,f4,f6,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge t 5
                ·linarith only[bad,f98,f10,f13,f19,f20,f22,f27,f3,f38,f6,f9,hh14,hh15]
                ·linarith only[bad,f98,f10,f13,f20,f22,f27,f38,f4,f6,f9,hh15]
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
        ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f4,f49,f9,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
         ·linarith only[f13,f20,f3,f39,f4,f42,f49,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f3,f38,f49,f9,hh5,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (t/2) 1
           ·linarith only[f13,f20,f36,f6,hh10,hh9]
           ·first | linarith only[bad,f98,f10,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh10,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
       ·obtain hh7|hh7:=lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) 1
        ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
         ·linarith only[f20,f48]
         ·linarith only[f48,hh1]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·linarith only[f11,f19,f48,hh1,hh5]
         ·linarith only[f13,f20,f21,f26,f39,f42,f48,f6,hh7]
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f27,f4,f48,f49,f6,f9,hh5,hh9]
          ·linarith only[bad,f98,f10,f19,f26,f27,f28,f39,f4,f42,f49,f6,f9,hh7,hh9]
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
           ·linarith only[f20,f26,f28,f35,hh10,hh9]
           ·linarith only[bad,f98,f10,f11,f13,f19,f27,f35,f38,f4,f42,f48,f6,f9,hh10,hh5,hh7]
          ·linarith only[bad,f98,f10,f19,f21,f26,f27,f4,f42,f48,f49,f6,f9,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge ρ 1
         ·linarith only[bad,f98,f10,f11,f19,f21,f27,f28,f4,f49,f6,f9,hh5,hh8]
         ·linarith only[bad,f98,f10,f19,f26,f27,f38,f39,f4,f42,f49,f6,f9,hh7,hh8]
       ·linarith only[bad,f98,f10,f11,f20,f21,f26,f27,f28,f4,f49,f6,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
       ·linarith only[bad,f98,f10,f11,f13,f19,f21,f26,f27,f4,f49,f9,hh5]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
     ·linarith only[bad,f98,f10,f13,f20,f21,f26,f27,f38,f4,f9]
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
      ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f38,f4,f49,f9,hh4]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f11,f14,f19,f27,f28,f4,f49,f6,f9,hh4,hh6]
       ·linarith only[bad,f98,f10,f14,f19,f26,f27,f28,f4,f49,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f14,f20,f26,f27,f28,f4,f49,f6,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]
      ·linarith only[bad,f98,f10,f11,f14,f19,f26,f27,f28,f4,f49,f9,hh4]

private theorem uDJjFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f19,f22,f6,hh0]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f98,f10,f14,f20,f22,f27,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f20,hh2]
   ·obtain f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38:=f38
    ·linarith only[f20,f38]
    ·linarith only[f38,hh0]
    ·linarith only[f11,f14,f22,f38,hh2]
    ·linarith only[f11,f14,f20,f22,f38,hh2]
    ·linarith only[f11,f19,f38,hh0,hh2]
    ·linarith only[f11,f14,f22,f38,hh0,hh2]
    ·linarith only[bad,f98,f10,f11,f13,f19,f22,f27,f38,f4,f9,hh2]
    ·obtain hh4|hh4:=lt_or_ge H 1
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f11,f14,f22,hh2,hh6]
       ·linarith only[bad,f98,f10,f13,f14,f19,f22,f38,f4,f6,f9,hh6]
      ·linarith only[bad,f98,f10,f11,f113,f13,f19,f22,f27,f4,f9,hh2,hh5]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f20,f22,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
       ·linarith only[bad,f98,f10,f113,f14,f19,f22,f38,f4,f6,f9,hh5,hh6]
       ·linarith only[bad,f98,f10,f11,f113,f19,f22,f27,f4,f6,f9,hh2,hh5,hh6]
    ·linarith only[bad,f98,f10,f11,f13,f14,f20,f22,f38,f4,f6,f9,hh2]
    ·linarith only[bad,f98,f10,f11,f13,f14,f19,f22,f38,f4,f9,hh2]
    ·linarith only[bad,f98,f10,f11,f13,f14,f19,f38,f4,f9,hh2]
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·linarith only[f11,f14,f22,hh2,hh5]
      ·linarith only[bad,f98,f10,f13,f14,f19,f22,f38,f4,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f113,f13,f19,f22,f27,f4,f9,hh2,hh4]

private theorem uDJkFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0:=by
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
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 ≤ τ-(2) ∨ 0 ≤ (0)-τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-(5) ∨ 0 ≤ (3)-(8*a+20*ρ-8*τ) ∨ 0 ≤ H-1 := by clear * - e1 mh;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f35 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f37 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f41 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+314511*(y)-1480734*(τ)+13000*((ucQ76 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-979588*((a%2))+0) := by clear * - bad64;omega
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
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f98,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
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
          ·linarith only[bad,f98,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f98,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f98,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f98,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f98,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·linarith only[bad,f98,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              ·obtain f31|f31|f31:=f31
               ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·first | linarith only[bad,f98,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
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
       ·linarith only[bad,f98,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f98,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f98,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·first
         | (clear * - bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze; omega)
         | linarith only[bad,f98,f8,f9,f10,f11,f19,f20,f30,f47,ze,hh0,hh3,hh4,hh5]
         | (clear * - bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3 <;> omega)
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f98,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·first | linarith only[bad,f98,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f98,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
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
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f98,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f98,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f98,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f98,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f98,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f98,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f98,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f98,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f98,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f98,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f98,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]

theorem uBYiFlat76 {j:ℕ} (lev:j=1) :
 uAC676 ⟨316136,1470912,0,314511,-1480734,13000,1562000⟩ rateTwoJ1Flat76 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJgFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJhFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJiFlat76 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJjFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJkFlat76 s div info lev
  norm_num [rateTwoJ1Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

theorem uBYiFlatEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,979588,56791,271000,224671⟩:Rate).total
  ((⟨316136,1470912,0,314511,-1480734,13000,1562000⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
   4009610 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total, Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


end ProximityPrize.SubmissionBinaryLower.ufn.J60
