import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def ulU4Exceptional76 : Rate:=⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩
private theorem uDJPExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f24 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f25 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f26 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f27 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
 ·obtain hh1|hh1:=lt_or_ge (τ/2) 1
  ·linarith only[f11,f19,hh1]
  ·obtain hh2|hh2:=lt_or_ge (τ/4) 1
   ·linarith only[f11,f24,hh1,hh2]
   ·obtain hh3|hh3:=lt_or_ge (ρ/2) 1
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f12,f13,f14,f17,f19,f27,f6,hh3,hh4]
      ·obtain f20|f20|f20|f20:=f20
       ·linarith only[f19,f20]
       ·linarith only[bad,f10,f12,f14,f16,f17,f18,f20,f4,f9,hh3]
       ·linarith only[bad,f10,f12,f13,f16,f17,f18,f20,f4,f9,hh3]
       ·linarith only[bad,f10,f12,f13,f16,f17,f18,f20,f4,f9,hh3]
      ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
     ·obtain hh5|hh5:=lt_or_ge H 3
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f15,f18,f24,f27,f5,f6,f9,hh2,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f26,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[f14,f19,f25,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f24,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f24,hh11]
             ·obtain f20|f20|f20|f20:=f20
              ·linarith only[f19,f20]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
             ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
          ·linarith only[f25,f26,f27,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge t 4
             ·obtain hh13|hh13:=lt_or_ge (t/2) 2
              ·linarith only[f13,f24,f26,f27,f6,hh10,hh13,hh2,hh9]
              ·linarith only[f26,hh12,hh13]
             ·linarith only[bad,f10,f15,f16,f18,f20,f4,f6,f9,hh12,hh5]
            ·linarith only[bad,f10,f13,f15,f18,f19,f20,f4,f9,hh10]
            ·linarith only[bad,f10,f13,f15,f18,f20,f24,f27,f4,f6,f9,hh2,hh9]
           ·linarith only[bad,f10,f13,f16,f18,f25,f26,f4,f6,f9,hh10,hh7,hh8]
      ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
     ·obtain hh5|hh5:=lt_or_ge τ 5
      ·linarith only[f12,f19,f25,f7,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/2) 3
       ·linarith only[f11,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 2
        ·linarith only[f11,f24,hh6,hh7]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f17,f24,hh7]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 5
          ·linarith only[f11,f17,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/4) 3
           ·linarith only[f11,f24,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 2
            ·obtain f20|f20|f20|f20:=f20
             ·linarith only[f19,f20]
             ·linarith only[bad,f10,f12,f14,f16,f18,f20,f24,f4,f9,hh10,hh11]
             ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh10,hh11]
             ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
             ·obtain hh13|hh13:=lt_or_ge ρ 5
              ·obtain f20|f20|f20|f20:=f20
               ·linarith only[f19,f20]
               ·linarith only[bad,f10,f14,f16,f19,f20,f25,f4,f9,hh12,hh13]
               ·linarith only[f13,f14,f19,f20,f25,hh12,hh13]
               ·linarith only[f14,f19,f20,f25,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a+y+ρ-2*τ) (-20)
               ·obtain hh15|hh15:=lt_or_ge τ 14
                ·linarith only[bad,f10,f13,f16,f18,f5,f7,f9,hh13,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 4
                 ·linarith only[f24,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 3
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·linarith only[bad,f10,f12,f16,f18,f20,f24,f4,f5,f9,hh16,hh17]
                   ·linarith only[bad,f10,f13,f16,f18,f20,f24,f4,f7,f9,hh16]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (a+y+ρ-2*τ) (-25)
                   ·obtain hh19|hh19:=lt_or_ge τ 17
                    ·linarith only[bad,f10,f12,f13,f16,f18,f5,f7,f9,hh17,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[f11,hh19,hh20]
                     ·obtain f20|f20|f20|f20:=f20
                      ·linarith only[f19,f20]
                      ·linarith only[bad,f10,f11,f13,f14,f16,f18,f20,f5,f9,hh20]
                      ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f9,hh13,hh20]
                      ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f9,hh13,hh20]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f5,f7,f9,hh17,hh18]
               ·linarith only[bad,f10,f13,f16,f18,f5,f7,f9,hh13,hh14]
             ·obtain hh13|hh13:=lt_or_ge a 1
              ·linarith only[bad,f10,f13,f16,f18,f24,f25,f5,f9,hh10,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge t 1
               ·linarith only[f13,f19,f6,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (t/2) 1
                ·linarith only[f26,hh14,hh15]
                ·linarith only[bad,f10,f12,f13,f16,f18,f25,f26,f4,f6,f9,hh11,hh12,hh15]
         ·linarith only[bad,f10,f12,f13,f14,f17,f18,f4,f5,f9,hh3]
     ·linarith only[bad,f10,f12,f13,f15,f18,f24,f25,f4,f9,hh2,hh3,hh4]

private theorem uDJQExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 ≤ m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 ≤ τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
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
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f24 : 0 ≤ 1-a ∨ 0 ≤ -H ∨ 0 ≤ 3-τ ∨ 0 ≤ i-1 := by clear * - pay;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f30 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f34 : 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t ∧ 0 ≤ -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t) := by clear * - hrz;omega
 have f35 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ 7-τ ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) ∧ 0 ≤ 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2) := by clear * - hard d;omega
 have f36 : 0 ≤ τ-(5) ∨ 0 ≤ (3)-τ ∨ 0 ≤ a-(4) ∨ 0 ≤ (2)-a ∨ 0 ≤ ρ-(1) ∨ 0 ≤ (-1)-ρ ∨ 0 ≤ H-(5) ∨ 0 ≤ (3)-H ∨ 0 ≤ m-1 := by clear * - hit;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·obtain hh1|hh1:=lt_or_ge t 0
  ·linarith only[f13,f18,f6,f7,hh1]
  ·obtain f25|f25:=f25
   ·obtain hh3|hh3:=lt_or_ge ρ 0
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
      ·linarith only[f13,f18,f19,f25,f34,f6,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       ·linarith only[f13,f18,f19,f25,f33,f6,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[bad,f10,f15,f19,f25,f3,f33,f4,f6,f8,f9,hh6,hh7]
        ·obtain f21|f21:=f21
         ·linarith only[f19,f21]
         ·obtain hh9|hh9:=lt_or_ge H 0
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·linarith only[f18,f19,f25,f33,f6,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·linarith only[f18,f19,f25,f3,f31,f4,hh11,hh7]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge (t/2) 2
              ·linarith only[bad,f10,f13,f15,f19,f31,f32,f4,f6,f8,f9,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 0
               ·linarith only[f19,f21,f32,f6,hh13,hh14,hh9]
               ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
             ·linarith only[bad,f10,f12,f13,f15,f19,f31,f4,f8,f9,hh11,hh12]
          ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
     ·linarith only[f12,hh3,hh4]
    ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh3]
   ·linarith only[f19,f25]
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f19,hh2]
   ·obtain hh3|hh3:=lt_or_ge (τ/4) 1
    ·linarith only[f11,f30,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
     ·obtain hh5|hh5:=lt_or_ge τ 6
      ·linarith only[f13,f19,f25,f33,f6,f7,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 2
       ·linarith only[f30,hh5,hh6]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f30,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 5
         ·linarith only[f11,f17,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/4) 3
          ·linarith only[f11,f30,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 5
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 2
             ·linarith only[bad,f10,f12,f16,f18,f20,f25,f30,f4,f9,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f30,f32,f6,hh10,hh13,hh9]
              ·obtain f24|f24|f24|f24:=f24
               ·linarith only[f24,f25,f30,hh10,hh9]
               ·obtain hh15|hh15:=lt_or_ge τ 13
                ·linarith only[bad,f10,f12,f16,f18,f24,f32,f4,f6,f9,hh12,hh13,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 7
                 ·linarith only[f11,hh15,hh16]
                 ·linarith only[bad,f10,f11,f16,f18,f20,f24,f4,f9,hh10,hh16]
               ·linarith only[f24,hh5]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                ·linarith only[f25,hh15]
                ·obtain hh16|hh16:=lt_or_ge a 2
                 ·linarith only[f25,f30,hh10,hh16,hh9]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[f3,f4,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 2
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 7
                     ·linarith only[f11,f12,f19,f31,hh12,hh16,hh19,hh20]
                     ·linarith only[f11,f25,f3,f4,hh10,hh18,hh20]
                    ·linarith only[bad,f10,f16,f18,f24,f3,f30,f31,f32,f4,f6,hh13,hh18,hh19,hh9]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f3,f4,hh12,hh18]
            ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh10,hh9]
            ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4)
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 7
             ·linarith only[f11,f13,f19,f33,f6,f7,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 4
              ·linarith only[f11,f30,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (ρ/2) 3
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·linarith only[bad,f10,f12,f16,f18,f20,f25,f30,f4,f9,hh13,hh14]
                ·linarith only[bad,f10,f12,f13,f16,f18,f20,f30,f4,f9,hh13,hh14]
                ·linarith only[bad,f10,f12,f13,f16,f18,f20,f30,f4,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-12)
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-6)
                 ·obtain hh17|hh17:=lt_or_ge (τ/4) 5
                  ·linarith only[f19,f25,f30,f31,f7,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 8
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f16,f18,f20,f25,f30,f4,f9,hh17,hh18]
                    ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh17,hh18]
                    ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 4
                    ·linarith only[f12,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                     ·linarith only[f25,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 11
                      ·linarith only[bad,f10,f11,f13,f16,f18,f5,f7,f9,hh18,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 6
                       ·linarith only[f11,f30,hh21,hh22]
                       ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                 ·linarith only[bad,f10,f12,f13,f16,f18,f31,f33,f4,f6,f9,hh14,hh15,hh16]
                ·obtain hh16|hh16:=lt_or_ge a 1
                 ·linarith only[bad,f10,f13,f16,f18,f30,f31,f5,f9,hh13,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge t 1
                  ·linarith only[f13,f19,f6,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (t/2) 1
                   ·linarith only[f32,hh17,hh18]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f31,f32,f4,f6,f9,hh14,hh15,hh18]
            ·linarith only[bad,f10,f13,f16,f18,f33,f4,f5,f6,f9,hh10,hh11]
        ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[f25,f30,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·obtain hh8|hh8:=lt_or_ge (t/2) 1
         ·linarith only[f13,f19,f32,f6,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
          ·linarith only[f19,f25,f3,f31,f4,hh5,hh7,hh9]
          ·linarith only[f18,f3,f30,f31,f4,hh3,hh5,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 1
         ·linarith only[f13,f19,f3,f32,f4,f6,hh7,hh8]
         ·obtain f24|f24|f24|f24:=f24
          ·linarith only[f24,f3,f4,hh7]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge ρ 1
             ·linarith only[f19,f20,f24,f31,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f24,f31,f32,f6,hh10,hh12,hh13,hh8]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f30,hh14,hh15]
                ·linarith only[bad,f10,f16,f18,f20,f24,f30,f4,f9,hh15,hh5]
            ·linarith only[bad,f10,f13,f16,f19,f20,f3,f31,f32,f6,f9,hh10,hh7,hh8]
            ·linarith only[f19,f20,f24,f31,f32,f6,hh10,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[f18,f3,f30,f31,f4,hh10,hh11,hh3,hh5]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 5
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f13,f30,f31,f32,f6,hh10,hh14,hh16,hh3]
                 ·obtain hh17|hh17:=lt_or_ge ρ 0
                  ·linarith only[bad,f10,f15,f18,f20,f24,f30,f4,f9,hh17,hh3]
                  ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                ·linarith only[bad,f10,f13,f15,f18,f20,f3,f30,f4,f9,hh11,hh3]
                ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh14,hh3]
               ·linarith only[bad,f10,f13,f16,f18,f3,f31,f4,f9,hh10,hh11,hh14]
              ·obtain hh14|hh14:=lt_or_ge a 5
               ·linarith only[bad,f10,f13,f15,f18,f3,f30,f31,f9,hh10,hh11,hh14,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f19,f6,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge a 8
                  ·linarith only[bad,f10,f15,f16,f18,f32,f4,f6,f9,hh13,hh16,hh17]
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                   ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh17,hh3]
                   ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh17,hh3]
             ·linarith only[f12,hh12,hh5]
          ·linarith only[f24,f30,hh3]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f19,f25,f3,f32,f33,f4,hh10,hh11,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f30,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f30,hh12]
              ·obtain f20|f20|f20|f20:=f20
               ·linarith only[f19,f20]
               ·linarith only[bad,f10,f16,f17,f18,f20,f24,f33,f4,f6,hh4,hh5]
               ·linarith only[f13,f17,f19,f20,f33,f6,hh10,hh5]
               ·linarith only[f13,f17,f19,f20,f33,f6,hh10,hh5]
              ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
           ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f36,hh12]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f11,f30,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f30,hh13]
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
               ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
            ·linarith only[f30,f36,hh3]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f3,f36,f4,hh12]
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 5
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[bad,f10,f13,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (a/2) 3
                 ·obtain hh17|hh17:=lt_or_ge (t/2) 2
                  ·linarith only[f32,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                   ·obtain hh19|hh19:=lt_or_ge τ 5
                    ·linarith only[f19,f25,f32,f33,f36,hh17,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 3
                      ·linarith only[f11,hh19,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f24,f25,f3,f33,f4,f6,hh10,hh16,hh21]
                     ·linarith only[f13,f19,f20,f33,f36,f6,hh18,hh5]
                     ·linarith only[f13,f19,f20,f33,f36,f6,hh18]
                   ·linarith only[bad,f10,f15,f18,f24,f25,f3,f30,f33,f4,f6,hh16,hh18,hh3]
                 ·obtain f20|f20|f20|f20:=f20
                  ·linarith only[f19,f20]
                  ·obtain hh18|hh18:=lt_or_ge ρ 0
                   ·linarith only[bad,f10,f15,f18,f20,f24,f25,f3,f4,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f32,hh15,hh19]
                    ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                  ·linarith only[f13,f20,f30,f36,hh14,hh3]
                  ·linarith only[bad,f10,f13,f15,f18,f20,f24,f3,f30,hh14,hh16,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[bad,f10,f13,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (a/2) 3
                 ·linarith only[bad,f10,f15,f16,f18,f24,f3,f4,f6,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge t 4
                  ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·obtain hh19|hh19:=lt_or_ge a 8
                    ·linarith only[bad,f10,f15,f16,f18,f24,f4,f6,hh14,hh17,hh19]
                    ·linarith only[bad,f10,f13,f15,f16,f18,f20,f24,f4,hh19]
                   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f24,f4,f6,hh17]
                   ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,f6,hh17,hh3]
              ·linarith only[f12,hh13,hh5]
            ·linarith only[bad,f10,f15,f18,f24,f25,f3,f30,f33,f36,f6,hh10,hh3,hh7]
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 5
             ·linarith only[bad,f10,f15,f18,f24,f30,f33,f36,f4,f6,hh10,hh12,hh3]
             ·obtain hh13|hh13:=lt_or_ge (a%2) 1
              ·linarith only[bad,f10,f13,f15,f16,f18,f24,f33,f36,f6,hh10,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 2
               ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh14,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f19,f3,f6,hh13,hh14,hh15]
                ·linarith only[bad,f10,f13,f16,f18,f24,f33,f36,f4,f6,hh10,hh15]
            ·obtain f20|f20|f20|f20:=f20
             ·linarith only[f19,f20]
             ·linarith only[bad,f10,f15,f18,f20,f24,f25,f30,f36,f4,hh3]
             ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f36,f4,hh3]
             ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f36,f4,hh3]
            ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 5
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[f13,f18,f30,f33,f6,hh10,hh12,hh13,hh3]
              ·obtain hh14|hh14:=lt_or_ge (t/2) 2
               ·linarith only[f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (a/2) 2
                ·linarith only[f18,f3,f32,f36,f4,f6,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
                 ·obtain hh17|hh17:=lt_or_ge τ 5
                  ·linarith only[f19,f25,f3,f31,f4,hh15,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 3
                   ·linarith only[f11,hh17,hh18]
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f11,f16,f18,f20,f24,f31,f33,f4,f6,hh10,hh16,hh18]
                    ·linarith only[bad,f10,f11,f13,f16,f18,f20,f24,f4,hh18,hh5]
                    ·linarith only[bad,f10,f11,f13,f16,f18,f20,f24,f4,hh18,hh5]
                 ·obtain hh17|hh17:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                  ·linarith only[f31,f32,f33,hh14,hh16,hh17]
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                   ·linarith only[f13,f18,f20,f30,f32,f6,hh12,hh14,hh3]
                   ·linarith only[f20,f30,hh12,hh3,hh6]
             ·obtain hh13|hh13:=lt_or_ge (a/2) 2
              ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh13,hh3]
              ·obtain hh14|hh14:=lt_or_ge (ρ/2) 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh13,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f19,f6,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (t/2) 2
                  ·linarith only[f32,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge a 8
                   ·linarith only[bad,f10,f15,f16,f18,f24,f32,f4,f6,hh12,hh17,hh18]
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f13,f15,f16,f18,f20,f24,f4,hh18]
                    ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,hh18,hh3]
                    ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,hh18,hh3]
               ·linarith only[f12,hh14,hh5]
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
             ·linarith only[f25,hh12]
             ·obtain hh13|hh13:=lt_or_ge H 4
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 5
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f18,f30,f33,f6,hh10,hh14,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[f18,f3,f32,f4,f6,hh13,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
                   ·obtain hh19|hh19:=lt_or_ge τ 5
                    ·linarith only[f19,f25,f3,f31,f4,hh17,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 3
                     ·linarith only[f11,hh19,hh20]
                     ·obtain f20|f20|f20|f20:=f20
                      ·linarith only[f19,f20]
                      ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
                      ·linarith only[bad,f11,f13,f16,f18,f20,f24,f36,f4,hh20,hh5]
                      ·linarith only[bad,f11,f13,f16,f18,f20,f24,f36,f4,hh20,hh5]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                    ·linarith only[f31,f32,f33,hh16,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·linarith only[bad,f15,f18,f20,f24,f30,f33,f36,f4,f6,hh14,hh19,hh3]
                     ·linarith only[f13,f18,f20,f30,f32,f6,hh14,hh16,hh3]
                     ·linarith only[f20,f30,hh14,hh3,hh6]
               ·obtain hh15|hh15:=lt_or_ge (a/2) 2
                ·linarith only[bad,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh13,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) 1
                 ·obtain hh17|hh17:=lt_or_ge a 5
                  ·linarith only[bad,f15,f18,f24,f3,f30,f33,f36,f6,hh10,hh14,hh15,hh17,hh3]
                  ·obtain hh18|hh18:=lt_or_ge t 3
                   ·linarith only[f13,f19,f6,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f32,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·linarith only[bad,f15,f16,f18,f20,f24,f32,f36,f4,f6,hh14,hh19]
                     ·linarith only[bad,f13,f15,f18,f20,f24,f30,f32,f36,f4,f6,hh19,hh3]
                     ·linarith only[bad,f13,f15,f18,f20,f24,f30,f32,f36,f4,f6,hh19,hh3]
                 ·linarith only[f12,hh16,hh5]
              ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·linarith only[f12,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[bad,f10,f13,f15,f18,f30,f32,f33,f5,f6,f9,hh3,hh4,hh7]
        ·linarith only[bad,f10,f13,f16,f18,f32,f33,f4,f6,f9,hh4,hh5,hh7]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f19,f25,f32,f6,f7,hh2]
   ·obtain hh3|hh3:=lt_or_ge (ρ/2) 1
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
     ·obtain hh5|hh5:=lt_or_ge τ 5
      ·linarith only[f14,f19,f31,f7,hh4,hh5]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12,f14,f24,hh3,hh5]
       ·linarith only[f18,f24,f25,f32,f6,hh2]
       ·linarith only[f24,hh5]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f30,hh7,hh8]
         ·linarith only[bad,f10,f12,f14,f16,f18,f24,f25,f30,f4,hh3,hh8]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·linarith only[f31,f32,f33,hh2,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f19,f30,hh6]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12,f18,f24,f30,f31,hh3,hh4,hh6]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,f30,hh6]
        ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
         ·linarith only[bad,f10,f14,f16,f18,f24,f25,f31,f36,f4,hh4]
         ·linarith only[f30,f36,hh6]
         ·linarith only[bad,f10,f14,f15,f16,f18,f24,f25,f36,f4]
         ·linarith only[bad,f10,f15,f18,f24,f30,f31,f33,f36,f4,f6,hh4,hh5,hh6]
         ·linarith only[bad,f10,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
         ·linarith only[bad,f10,f14,f15,f18,f24,f25,f30,f36,f4,hh6]
         ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
         ·linarith only[bad,f10,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
         ·linarith only[bad,f14,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 2
     ·linarith only[bad,f10,f12,f13,f16,f18,f30,f32,f5,f6,f9,hh2,hh3,hh4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f30,hh4]
      ·obtain f35|f35|f35|f35:=f35
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 5
        ·linarith only[f11,f17,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 3
         ·linarith only[f11,f30,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 2
          ·linarith only[bad,f10,f12,f16,f18,f25,f30,f35,f4,f9,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
           ·linarith only[f35,hh10]
           ·linarith only[bad,f10,f16,f18,f25,f30,f32,f4,f6,f9,hh10,hh2,hh8]
       ·linarith only[f17,f35]
       ·linarith only[bad,f10,f12,f13,f16,f18,f25,f34,f35,f4,f6,f9,hh3]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 5
        ·linarith only[f11,f17,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 3
         ·linarith only[f11,f30,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((t+(a+y+ρ-2*τ+t)/2)/4) (-1)
          ·linarith only[bad,f10,f14,f16,f18,f25,f32,f34,f35,f4,f6,f9,hh2,hh9]
          ·linarith only[bad,f10,f14,f16,f18,f25,f30,f34,f35,f4,f6,f9,hh8,hh9]
      ·linarith only[bad,f10,f12,f13,f14,f17,f18,f4,f5,f9,hh3]

private theorem uDJRExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp:=s.umi
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f34 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f37 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f19,f36,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f14,f25,f34,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·linarith only[f12,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a+y+ρ-2*τ) (-5)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[bad,f10,f15,f18,f25,f36,f5,f6,f9,hh5,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f34,hh11]
             ·linarith only[bad,f10,f14,f16,f17,f18,f25,f36,f5,f6,f9,hh5]
             ·linarith only[bad,f10,f11,f13,f14,f17,f18,f25,f4,f9,hh10]
         ·linarith only[bad,f10,f16,f18,f25,f36,f5,f6,f9,hh5,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f18,f25,f6,hh2]
   ·obtain f21|f21:=f21
    ·linarith only[f19,f21]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f18,f19,f21,f26,f36,f4,f6,f9,hh4,hh5]
      ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f14,f19,f35,hh5,hh6,hh7]
        ·linarith only[bad,f10,f14,f16,f18,f20,f26,f4,f9,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,f19,f25,f35,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f34,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f34,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 5
             ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f4,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f36,f6,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 7
               ·linarith only[bad,f10,f11,f16,f18,f25,f26,f36,f4,f6,f9,hh12,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 4
                ·linarith only[f11,f34,hh14,hh15]
                ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f36,f4,f6,f9,hh13,hh15]
          ·linarith only[bad,f10,f13,f14,f17,f18,f25,f26,f4,f9,hh6]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f14,f15,f18,f20,f26,f34,f4,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[f12,f19,f20,f34,f6,hh4,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·linarith only[f36,hh8,hh9]
          ·linarith only[bad,f10,f16,f18,f20,f26,f35,f36,f4,f6,f9,hh5,hh7,hh9]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f25,f36,f6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
         ·linarith only[f35,f36,f37,hh5,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f15,f16,f18,f26,f37,f4,f6,f9,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]

private theorem uDJSExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f23 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f24 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f26 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f18,f21,f6,hh0]
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f14,f15,f19,f21,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f19,hh2]
   ·obtain hh3|hh3:=lt_or_ge (τ/4) 1
    ·linarith only[f11,f23,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f25,hh0,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 3
       ·linarith only[f14,f19,f21,f25,f26,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f19,f21,f25,f26,hh4,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f23,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f23,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f23,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a%2) 1
             ·linarith only[bad,f10,f14,f16,f18,f21,f23,f25,f6,f9,hh11,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
              ·obtain hh14|hh14:=lt_or_ge ρ 6
               ·linarith only[f14,f21,f23,hh11,hh14]
               ·linarith only[bad,f10,f14,f16,f18,f21,f25,f4,f6,f9,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f18,f21,f23,f24,f4,f9,hh11,hh13]
          ·linarith only[bad,f10,f13,f14,f17,f18,f21,f4,f9,hh6]
      ·linarith only[bad,f10,f14,f15,f18,f21,f23,f26,f4,f6,f9,hh3,hh5]

private theorem uDJTExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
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
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ H-a := by clear * - pos d;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f32 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f21|f21:=f21
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[f32,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ 2
         ·linarith only[f14,f32,hh2,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh11,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f32,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f32,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·linarith only[f11,f17,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 3
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                 ·obtain hh17|hh17:=lt_or_ge τ 13
                  ·linarith only[f14,f18,f33,f7,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 7
                   ·linarith only[f11,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (τ/4) 4
                    ·linarith only[f11,f32,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ 7
                     ·linarith only[f14,f32,hh19,hh2,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 9
                      ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh20,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 5
                       ·linarith only[f11,f32,hh21,hh22]
                       ·first | linarith only[bad,f10,f13,f14,f16,f32,f5,f9,hh0,hh2,hh22] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                 ·linarith only[bad,f10,f13,f16,f32,f33,f4,f9,hh0,hh15,hh16,hh2]
              ·linarith only[bad,f10,f11,f13,f14,f17,f5,f9,hh0,hh11,hh2]
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh2,hh7,hh8]
     ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh4]
    ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh3]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f18,f6,hh2,hh3]
    ·obtain f30|f30|f30:=f30
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[bad,f10,f14,f15,f3,f32,f34,f4,f6,f9,hh0,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,f14,f3,f32,f4,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[bad,f10,f11,f12,f15,f34,f4,f6,f9,hh0,hh10,hh2,hh5,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·linarith only[bad,f10,f11,f16,f21,f3,f34,f4,f6,f9,hh0,hh13,hh5,hh8]
             ·linarith only[bad,f10,f12,f13,f14,f17,f4,f6,f9,hh0,hh3,hh9]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·linarith only[f21,hh0,hh2,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 2
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f18,f21,f30,f34,f35,f6,hh10,hh12,hh5]
             ·linarith only[bad,f10,f14,f15,f3,f32,f35,f4,f6,f9,hh0,hh12,hh6,hh7]
            ·linarith only[f12,hh10,hh11]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·linarith only[f12,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 6
             ·linarith only[bad,f10,f16,f3,f34,f4,f6,f9,hh0,hh10,hh12,hh5,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f32,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f32,hh13]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f11,f17,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 3
                 ·linarith only[f11,f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 2
                  ·linarith only[f12,f14,f3,f32,f4,hh16,hh17,hh6]
                  ·obtain hh18|hh18:=lt_or_ge a 3
                   ·first | linarith only[bad,f10,f12,f14,f16,f3,f34,f6,f9,hh0,hh17,hh18,hh5,hh8] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge τ 13
                     ·linarith only[f12,f18,f33,hh17,hh18,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 7
                      ·linarith only[f11,hh20,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f3,f30,f34,f4,f6,f9,hh21,hh5,hh8]
                    ·linarith only[bad,f10,f13,f16,f3,f32,f33,f4,f9,hh0,hh16,hh19,hh6]
               ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh8]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
        ·obtain hh8|hh8:=lt_or_ge t 4
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f15,f18,f3,f30,f4,f6,f9,hh10,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f18,f3,f33,f4,hh10,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain f17|f17|f17:=f17
                 ·linarith only[f17,f32,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 5
                  ·linarith only[f11,f17,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f18,f3,f30,f4,f9,hh17,hh6]
                 ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh6]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·linarith only[bad,f10,f13,f16,f18,f3,f33,f34,f6,f9,hh11,hh12,hh6,hh9]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
          ·linarith only[f34,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge τ 5
           ·linarith only[bad,f10,f14,f15,f18,f3,f33,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f18,f3,f30,f4,f6,f9,hh11,hh6,hh8]
          ·linarith only[bad,f10,f15,f16,f30,f33,f4,f6,f9,hh0,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f3,f30,f33,f4,f9,hh0,hh6,hh7]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;> omega)
     ·linarith only[bad,f10,f13,f15,f30,f4,f6,f8,f9,hh0,hh3]
  ·obtain hh2|hh2:=lt_or_ge (a+y+ρ-2*τ) 0
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain hh5|hh5:=lt_or_ge (τ/4) 1
      ·linarith only[f14,f18,f32,f33,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f14,f15,f21,f32,f9,hh0,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f14,f3,f32,f4,hh4,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·linarith only[bad,f10,f16,f18,f21,f3,f33,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f15,f21,f32,f33,f4,f9,hh0,hh4,hh5,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 2
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·linarith only[f14,f32,hh6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f18,f21,f32,f6,hh10,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
            ·obtain hh12|hh12:=lt_or_ge τ 5
             ·linarith only[f18,f33,hh11,hh12,hh4,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f11,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 2
               ·linarith only[f11,f32,hh13,hh14]
               ·linarith only[bad,f10,f14,f16,f21,f32,f4,f9,hh0,hh14,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f33,f35,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge a 6
              ·obtain hh14|hh14:=lt_or_ge H 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[f32,f35,f6,hh0,hh12,hh14,hh15,hh6,hh7]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f18,f6,hh15,hh16]
                 ·linarith only[f6,hh0,hh13,hh14,hh16]
               ·linarith only[bad,f10,f15,f16,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f35,f4,f6,f9,hh0,hh12,hh13,hh4]
        ·obtain hh8|hh8:=lt_or_ge (ρ/2) 1
         ·linarith only[f12,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 3
               ·linarith only[f11,f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                ·obtain hh16|hh16:=lt_or_ge τ 13
                 ·linarith only[f14,f18,f33,f7,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 7
                  ·linarith only[f11,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/4) 4
                   ·linarith only[f11,f32,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ρ 7
                    ·obtain hh20|hh20:=lt_or_ge (ρ/2) 3
                     ·linarith only[bad,f10,f12,f14,f16,f21,f32,f4,f9,hh0,hh18,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (t/2) 1
                      ·linarith only[f13,f14,f18,f32,f34,f6,hh18,hh19,hh21]
                      ·linarith only[bad,f10,f12,f14,f16,f21,f34,f4,f6,f9,hh0,hh20,hh21]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/4) 5
                      ·linarith only[f11,f32,hh20,hh21]
                      ·first | linarith only[bad,f10,f13,f14,f16,f21,f32,f5,f9,hh0,hh21] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f13,f16,f32,f33,f5,f6,f9,hh0,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[bad,f10,f16,f3,f32,f33,f4,f6,f9,hh0,hh14,hh15,hh16,hh17]
                  ·obtain f22|f22|f22:=f22
                   ·linarith only[f22,hh5]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 2
                    ·linarith only[bad,f10,f12,f16,f21,f22,f32,f4,f9,hh0,hh14,hh19]
                    ·obtain hh20|hh20:=lt_or_ge H 2
                     ·obtain hh21|hh21:=lt_or_ge t 2
                      ·obtain hh22|hh22:=lt_or_ge (t/2) 1
                       ·linarith only[f34,hh16,hh22]
                       ·linarith only[f34,hh21,hh22]
                      ·obtain hh22|hh22:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                       ·obtain hh23|hh23:=lt_or_ge τ 13
                        ·linarith only[f12,f33,f6,hh19,hh20,hh21,hh22,hh23]
                        ·linarith only[bad,f10,f16,f21,f33,f4,f6,f9,hh0,hh15,hh21,hh23]
                       ·linarith only[bad,f10,f12,f13,f16,f32,f33,f4,f9,hh0,hh14,hh19,hh22]
                     ·linarith only[bad,f10,f12,f16,f22,f3,f33,f9,hh0,hh15,hh17,hh19,hh20]
                   ·first | linarith only[bad,f10,f16,f21,f22,f3,f32,f4,f9,hh0,hh14,hh17] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
             ·linarith only[bad,f10,f13,f14,f17,f4,f5,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge a 1
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh6,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[f13,f18,f34,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[bad,f10,f15,f32,f34,f4,f6,f9,hh0,hh10,hh11,hh12,hh7]
             ·linarith only[bad,f10,f13,f16,f32,f35,f4,f6,f9,hh0,hh12,hh7,hh9]
    ·linarith only[f33,hh2,hh3]
   ·obtain f22|f22|f22:=f22
    ·linarith only[bad,f10,f13,f14,f15,f21,f22,f5,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f22,f5,f9,hh0,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f34,f4,f6,f9,hh0,hh2,hh6]
    ·linarith only[bad,f10,f13,f15,f21,f22,f5,f9,hh0,hh2]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f34,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f14,f15,f18,f19,f30,f34,f4,f6,f9,hh2]
     ·linarith only[f19,hh0]
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge a 3
      ·linarith only[f12,f14,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f13,f15,f30,f33,f4,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[bad,f10,f13,f15,f18,f33,f34,f4,f6,f8,f9,hh6,hh7]
        ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by omega
            have hr:ρ<0:=by omega
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol <;> omega)
         | (obtain hρ|hρ:=lt_or_ge ρ (-2) <;> omega)
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1∨t/2=2 by omega) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3 ∨ ρ = -2 ∨ ρ = -1 by omega) with x|x|x <;> omega))))))
     ·linarith only[bad,f10,f12,f13,f15,f18,f30,f34,f4,f6,f9,hh2,hh4]
    ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by omega
            have hr:ρ<0:=by omega
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol <;> omega)
         | (obtain hρ|hρ:=lt_or_ge ρ (-2) <;> omega)
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1∨t/2=2 by omega) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3 ∨ ρ = -2 ∨ ρ = -1 by omega) with x|x|x <;> omega))))))

theorem cert076 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ ulU4Exceptional76 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJPExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJQExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJRExceptional76 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJSExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJTExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

def ulU4Den76 : Rate:=⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩
private theorem uDJRDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp:=s.umi
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f34 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f37 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f19,f36,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f14,f25,f34,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·linarith only[f12,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a+y+ρ-2*τ) (-5)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[bad,f10,f15,f18,f25,f36,f5,f6,f9,hh5,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f34,hh11]
             ·linarith only[bad,f10,f14,f16,f17,f18,f25,f36,f5,f6,f9,hh5]
             ·linarith only[bad,f10,f11,f13,f14,f17,f18,f25,f4,f9,hh10]
         ·linarith only[bad,f10,f16,f18,f25,f36,f5,f6,f9,hh5,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f18,f25,f6,hh2]
   ·obtain f21|f21:=f21
    ·linarith only[f19,f21]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f18,f19,f21,f26,f36,f4,f6,f9,hh4,hh5]
      ·try (have := hp (by omega)); unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f14,f19,f35,hh5,hh6,hh7]
        ·linarith only[bad,f10,f14,f16,f18,f20,f26,f4,f9,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,f19,f25,f35,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f34,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f34,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 5
             ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f4,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f36,f6,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 7
               ·linarith only[bad,f10,f11,f16,f18,f25,f26,f36,f4,f6,f9,hh12,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 4
                ·linarith only[f11,f34,hh14,hh15]
                ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f36,f4,f6,f9,hh13,hh15]
          ·linarith only[bad,f10,f13,f14,f17,f18,f25,f26,f4,f9,hh6]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f14,f15,f18,f20,f26,f34,f4,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[f12,f19,f20,f34,f6,hh4,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·linarith only[f36,hh8,hh9]
          ·linarith only[bad,f10,f16,f18,f20,f26,f35,f36,f4,f6,f9,hh5,hh7,hh9]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f25,f36,f6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
         ·linarith only[f35,f36,f37,hh5,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f15,f16,f18,f26,f37,f4,f6,f9,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]

private theorem uDJSDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f23 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f24 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f26 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f18,f21,f6,hh0]
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f14,f15,f19,f21,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f19,hh2]
   ·obtain hh3|hh3:=lt_or_ge (τ/4) 1
    ·linarith only[f11,f23,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f25,hh0,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 3
       ·linarith only[f14,f19,f21,f25,f26,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f19,f21,f25,f26,hh4,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f23,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f23,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f23,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a%2) 1
             ·linarith only[bad,f10,f14,f16,f18,f21,f23,f25,f6,f9,hh11,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
              ·obtain hh14|hh14:=lt_or_ge ρ 6
               ·linarith only[f14,f21,f23,hh11,hh14]
               ·linarith only[bad,f10,f14,f16,f18,f21,f25,f4,f6,f9,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f18,f21,f23,f24,f4,f9,hh11,hh13]
          ·linarith only[bad,f10,f13,f14,f17,f18,f21,f4,f9,hh6]
      ·linarith only[bad,f10,f14,f15,f18,f21,f23,f26,f4,f6,f9,hh3,hh5]

private theorem uDJTDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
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
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ H-a := by clear * - pos d;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f32 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f98 : 0 ≤ (ucQ76 4 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f21|f21:=f21
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[f32,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ 2
         ·linarith only[f14,f32,hh2,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh11,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f32,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f32,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·linarith only[f11,f17,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 3
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                 ·obtain hh17|hh17:=lt_or_ge τ 13
                  ·linarith only[f14,f18,f33,f7,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 7
                   ·linarith only[f11,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (τ/4) 4
                    ·linarith only[f11,f32,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ 7
                     ·linarith only[f14,f32,hh19,hh2,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 9
                      ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh20,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 5
                       ·linarith only[f11,f32,hh21,hh22]
                       ·first | linarith only[bad,f10,f13,f14,f16,f32,f5,f9,hh0,hh2,hh22] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                 ·linarith only[bad,f10,f13,f16,f32,f33,f4,f9,hh0,hh15,hh16,hh2]
              ·linarith only[bad,f10,f11,f13,f14,f17,f5,f9,hh0,hh11,hh2]
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh2,hh7,hh8]
     ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh4]
    ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh3]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f18,f6,hh2,hh3]
    ·obtain f30|f30|f30:=f30
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[bad,f10,f14,f15,f3,f32,f34,f4,f6,f9,hh0,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,f14,f3,f32,f4,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[bad,f10,f11,f12,f15,f34,f4,f6,f9,hh0,hh10,hh2,hh5,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·linarith only[bad,f10,f11,f16,f21,f3,f34,f4,f6,f9,hh0,hh13,hh5,hh8]
             ·linarith only[bad,f10,f12,f13,f14,f17,f4,f6,f9,hh0,hh3,hh9]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·linarith only[f21,hh0,hh2,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 2
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f18,f21,f30,f34,f35,f6,hh10,hh12,hh5]
             ·linarith only[bad,f10,f14,f15,f3,f32,f35,f4,f6,f9,hh0,hh12,hh6,hh7]
            ·linarith only[f12,hh10,hh11]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·linarith only[f12,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 6
             ·linarith only[bad,f10,f16,f3,f34,f4,f6,f9,hh0,hh10,hh12,hh5,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f32,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f32,hh13]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f11,f17,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 3
                 ·linarith only[f11,f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 2
                  ·linarith only[f12,f14,f3,f32,f4,hh16,hh17,hh6]
                  ·obtain hh18|hh18:=lt_or_ge a 3
                   ·first | linarith only[bad,f10,f12,f14,f16,f3,f34,f6,f9,hh0,hh17,hh18,hh5,hh8] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge τ 13
                     ·linarith only[f12,f18,f33,hh17,hh18,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 7
                      ·linarith only[f11,hh20,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f3,f30,f34,f4,f6,f9,hh21,hh5,hh8]
                    ·linarith only[bad,f10,f13,f16,f3,f32,f33,f4,f9,hh0,hh16,hh19,hh6]
               ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh8]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
        ·obtain hh8|hh8:=lt_or_ge t 4
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f15,f18,f3,f30,f4,f6,f9,hh10,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f18,f3,f33,f4,hh10,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain f17|f17|f17:=f17
                 ·linarith only[f17,f32,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 5
                  ·linarith only[f11,f17,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f18,f3,f30,f4,f9,hh17,hh6]
                 ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh6]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·linarith only[bad,f10,f13,f16,f18,f3,f33,f34,f6,f9,hh11,hh12,hh6,hh9]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
          ·linarith only[f34,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge τ 5
           ·linarith only[bad,f10,f14,f15,f18,f3,f33,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f18,f3,f30,f4,f6,f9,hh11,hh6,hh8]
          ·linarith only[bad,f10,f15,f16,f30,f33,f4,f6,f9,hh0,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f3,f30,f33,f4,f9,hh0,hh6,hh7]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;> omega)
     ·linarith only[bad,f10,f13,f15,f30,f4,f6,f8,f9,hh0,hh3]
  ·obtain hh2|hh2:=lt_or_ge (a+y+ρ-2*τ) 0
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain hh5|hh5:=lt_or_ge (τ/4) 1
      ·linarith only[f14,f18,f32,f33,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f14,f15,f21,f32,f9,hh0,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f14,f3,f32,f4,hh4,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·linarith only[bad,f10,f16,f18,f21,f3,f33,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f15,f21,f32,f33,f4,f9,hh0,hh4,hh5,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 2
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·linarith only[f14,f32,hh6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f18,f21,f32,f6,hh10,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
            ·obtain hh12|hh12:=lt_or_ge τ 5
             ·linarith only[f18,f33,hh11,hh12,hh4,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f11,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 2
               ·linarith only[f11,f32,hh13,hh14]
               ·linarith only[bad,f10,f14,f16,f21,f32,f4,f9,hh0,hh14,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f33,f35,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge a 6
              ·obtain hh14|hh14:=lt_or_ge H 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[f32,f35,f6,hh0,hh12,hh14,hh15,hh6,hh7]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f18,f6,hh15,hh16]
                 ·linarith only[f6,hh0,hh13,hh14,hh16]
               ·linarith only[bad,f10,f15,f16,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f35,f4,f6,f9,hh0,hh12,hh13,hh4]
        ·obtain hh8|hh8:=lt_or_ge (ρ/2) 1
         ·linarith only[f12,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 3
               ·linarith only[f11,f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                ·obtain hh16|hh16:=lt_or_ge τ 13
                 ·linarith only[f14,f18,f33,f7,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 7
                  ·linarith only[f11,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/4) 4
                   ·linarith only[f11,f32,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ρ 7
                    ·obtain hh20|hh20:=lt_or_ge (ρ/2) 3
                     ·linarith only[bad,f10,f12,f14,f16,f21,f32,f4,f9,hh0,hh18,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (t/2) 1
                      ·linarith only[f13,f14,f18,f32,f34,f6,hh18,hh19,hh21]
                      ·linarith only[bad,f10,f12,f14,f16,f21,f34,f4,f6,f9,hh0,hh20,hh21]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/4) 5
                      ·linarith only[f11,f32,hh20,hh21]
                      ·first | linarith only[bad,f10,f13,f14,f16,f21,f32,f5,f9,hh0,hh21] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f13,f16,f32,f33,f5,f6,f9,hh0,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[bad,f10,f16,f3,f32,f33,f4,f6,f9,hh0,hh14,hh15,hh16,hh17]
                  ·obtain f22|f22|f22:=f22
                   ·linarith only[f22,hh5]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 2
                    ·linarith only[bad,f10,f12,f16,f21,f22,f32,f4,f9,hh0,hh14,hh19]
                    ·obtain hh20|hh20:=lt_or_ge H 2
                     ·obtain hh21|hh21:=lt_or_ge t 2
                      ·obtain hh22|hh22:=lt_or_ge (t/2) 1
                       ·linarith only[f34,hh16,hh22]
                       ·linarith only[f34,hh21,hh22]
                      ·obtain hh22|hh22:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                       ·obtain hh23|hh23:=lt_or_ge τ 13
                        ·linarith only[f12,f33,f6,hh19,hh20,hh21,hh22,hh23]
                        ·linarith only[bad,f10,f16,f21,f33,f4,f6,f9,hh0,hh15,hh21,hh23]
                       ·linarith only[bad,f10,f12,f13,f16,f32,f33,f4,f9,hh0,hh14,hh19,hh22]
                     ·linarith only[bad,f10,f12,f16,f22,f3,f33,f9,hh0,hh15,hh17,hh19,hh20]
                   ·first | linarith only[bad,f10,f16,f21,f22,f3,f32,f4,f9,hh0,hh14,hh17] | (unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> omega)
             ·linarith only[bad,f10,f13,f14,f17,f4,f5,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge a 1
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh6,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[f13,f18,f34,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[bad,f10,f15,f32,f34,f4,f6,f9,hh0,hh10,hh11,hh12,hh7]
             ·linarith only[bad,f10,f13,f16,f32,f35,f4,f6,f9,hh0,hh12,hh7,hh9]
    ·linarith only[f33,hh2,hh3]
   ·obtain f22|f22|f22:=f22
    ·linarith only[bad,f10,f13,f14,f15,f21,f22,f5,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f22,f5,f9,hh0,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f34,f4,f6,f9,hh0,hh2,hh6]
    ·linarith only[bad,f10,f13,f15,f21,f22,f5,f9,hh0,hh2]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f34,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f14,f15,f18,f19,f30,f34,f4,f6,f9,hh2]
     ·linarith only[f19,hh0]
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge a 3
      ·linarith only[f12,f14,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f13,f15,f30,f33,f4,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[bad,f10,f13,f15,f18,f33,f34,f4,f6,f8,f9,hh6,hh7]
        ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by omega
            have hr:ρ<0:=by omega
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol <;> omega)
         | (obtain hρ|hρ:=lt_or_ge ρ (-2) <;> omega)
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1∨t/2=2 by omega) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3 ∨ ρ = -2 ∨ ρ = -1 by omega) with x|x|x <;> omega))))))
     ·linarith only[bad,f10,f12,f13,f15,f18,f30,f34,f4,f6,f9,hh2,hh4]
    ·unfold ucQ76 ucQ at bad64; split_ifs at bad64 <;> (rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by omega
            have hr:ρ<0:=by omega
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol <;> omega)
         | (obtain hρ|hρ:=lt_or_ge ρ (-2) <;> omega)
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1∨t/2=2 by omega) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3 ∨ ρ = -2 ∨ ρ = -1 by omega) with x|x|x <;> omega))))))

theorem certDen76 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ ulU4Den76 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJPExceptional76 s dv jl
  have parity:a%2≤1:=by omega
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=uDJQExceptional76 s dv jl
  have parity:a%2≤1:=by omega
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=uDJRDen76 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJSDen76 s dv jl
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJTDen76 s dv jl
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

end ProximityPrize.SubmissionBinaryLower.ufn.J60
