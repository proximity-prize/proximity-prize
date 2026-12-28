import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJb {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= (τ)-2*(τ/2) /\ 0 <= 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 <= (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f98 : 0 <= (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f102 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·obtain hh1|hh1:=lt_or_ge ρ 0
  ·obtain f22|f22|f22:=f22
   ·linarith only[f19,f22]
   ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh1]
   ·linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1]
  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f7,f9,hh1]
private theorem uDJc {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f11 : 0 <= (τ)-2*(τ/2) /\ 0 <= 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 <= (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;omega
 have f26 : 0 <= (8*a+20*ρ-8*τ)-(-3) \/ 0 <= (-5)-(8*a+20*ρ-8*τ) \/ 0 <= τ-(1) \/ 0 <= (-1)-τ \/ 0 <= a-(8) \/ 0 <= (6)-a \/ 0 <= H-5 := by clear * - first;omega
 have f98 : 0 <= (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f102 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge H 0
   ·obtain hh3|hh3:=lt_or_ge t 0
    ·linarith only[f13,f18,f6,f7,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·linarith only[f25,f3,f4,f8,hh4,hh5]
      ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f3,f4,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain hh8|hh8:=lt_or_ge ρ (-1)
         ·linarith only[f25,f3,f4,f8,hh6,hh8]
         ·linarith only[bad,f10,f13,f15,f19,f3,f4,f9,hh4,hh8]
        ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge t 2
        ·linarith only[f13,f18,f3,f4,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain hh10|hh10:=lt_or_ge ρ (-2)
           ·linarith only[f25,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f15,f19,f3,f6,f9,hh10,hh2,hh6,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh9]
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·linarith only[f13,f18,f3,f4,f6,hh8,hh9]
          ·obtain f21|f21:=f21
           ·linarith only[f19,f21]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
             ·linarith only[f26,hh11]
             ·linarith only[f19,f21,f26,f6,hh2,hh9]
             ·linarith only[f19,f26]
             ·linarith only[f26,f8]
             ·linarith only[f21,f26,hh11]
             ·linarith only[f19,f26,f6,hh2,hh9]
             ·linarith only[f26,hh2]
            ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh11]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[bad,f10,f15,f18,f19,f25,f5,f6,f9,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·linarith only[bad,f10,f15,f19,f25,f3,f4,f6,f9,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ (-1)
      ·obtain f21|f21:=f21
       ·linarith only[f19,f21]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f25,f3,f4,f8,hh5,hh7]
        ·linarith only[bad,f10,f15,f19,f21,f3,f4,f9,hh2,hh7]
      ·linarith only[bad,f10,f15,f19,f3,f4,f9,hh2,hh4,hh5]
  ·linarith only[f19,f25]
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f13,f19,f25,f6,hh2,hh4]
     ·linarith only[bad,f10,f13,f16,f18,f25,f5,f7,f9,hh4]
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f15,f17,f19,f5,f6,f9,hh2,hh3,hh4]
      ·linarith only[bad,f10,f13,f16,f17,f18,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f17,f18,f19,f4,f9,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain f22|f22|f22:=f22
       ·linarith only[f19,f22]
       ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh5]
       ·linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5]
      ·linarith only[bad,f10,f16,f18,f4,f5,f6,f9,hh2,hh4,hh5]
  ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]
private theorem uDJd {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 <= (8*a+20*ρ-8*τ)-a+0 \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 <= -a /\ 0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0) \/ 0 <= a-1 /\ 0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1 /\ 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f98 : 0 <= (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f102 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·linarith only[f14,f19,f25,hh3]
    ·linarith only[bad,f10,f13,f14,f16,f18,f25,f5,f7,f9,hh3]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain f23|f23:=f23
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f111,f13,f18,f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[f111,f112,f13,f14,f18,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·linarith only[bad,f10,f111,f14,f15,f19,f26,f3,f4,f9,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f23,f26,f3,f4,f9,hh6]
     ·linarith only[bad,f10,f13,f15,f19,f25,f26,f4,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f23,f25,f26,f4,f9]
  ·obtain f23|f23:=f23
   ·obtain f20|f20|f20|f20:=f20
    ·linarith only[f19,f20]
    ·obtain hh4|hh4:=lt_or_ge H 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f13,f15,f16,f18,f20,f25,f26,f9,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[f111,f13,f19,f23,hh5,hh7]
        ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh7]
      ·linarith only[bad,f10,f111,f15,f16,f18,f20,f26,f4,f9,hh4,hh5]
     ·linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh4]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
    ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·obtain hh3|hh3:=lt_or_ge H 2
    ·obtain hh4|hh4:=lt_or_ge t 2
     ·obtain hh5|hh5:=lt_or_ge (a%2) 1
      ·linarith only[bad,f10,f13,f15,f16,f18,f23,f25,f26,f9,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f15,f18,f19,f23,f26,f4,f9,hh3,hh6]
       ·linarith only[bad,f10,f13,f14,f16,f18,f25,f26,f4,f9,hh6]
     ·linarith only[bad,f10,f111,f15,f16,f18,f23,f26,f4,f9,hh3,hh4]
    ·linarith only[bad,f10,f14,f15,f16,f18,f26,f4,f9,hh3]
private theorem uDJe {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 <= (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= a-1 /\ 0 <= -(a-1) := by clear * - sim;omega
 have f98 : 0 <= (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f117 : 0 <= -τ \/ 0 <= τ-2 \/ 0 <= -ρ \/ 0 <= ρ-2 \/ 0 <= H-1 := by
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
 have f102 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 obtain f19|f19:=f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·obtain f117|f117|f117|f117|f117:=f117
  ·linarith only[f117,f19]
  ·obtain f17|f17|f17:=f17
   ·linarith only[f117,f17]
   ·linarith only[bad,f10,f13,f14,f16,f17,f18,f4,f9]
   ·linarith only[bad,f10,f117,f13,f14,f17,f18,f4,f9]
  ·linarith only[f117,f14,f19,f21]
  ·linarith only[bad,f10,f117,f13,f14,f16,f18,f21,f4,f9]
  ·obtain hh2|hh2:=lt_or_ge t 2
   ·linarith only[f111,f117,f19,f21,hh2]
   ·linarith only[bad,f10,f111,f14,f15,f16,f18,f21,f4,f9,hh2]
private theorem uDJf {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= (τ)-2*(τ/2) /\ 0 <= 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 1 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 1 τ)-τ+1 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= y /\ 0 <= 1-y := by clear * - yl yh;omega
 have f19 : 0 <= -τ \/ 0 <= -y := by clear * - yu;omega
 have f20 : 0 <= τ-1 \/ 0 <= -(a%2) \/ 0 <= (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 <= (8*a+20*ρ-8*τ)-a+3*y \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -(a%2) \/ 0 <= -ρ-2 /\ 0 <= 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f98 : 0 <= (ucQ 1 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f102 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= (ucQ 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-195726*(y)-1468734*(τ)+2779415*((ucQ 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain hh2|hh2:=lt_or_ge τ 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f5,f9,hh1,hh2]
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f21|f21:=f21
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f18,f21,hh1,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f17,f4,f9,hh0]
      ·linarith only[bad,f10,f13,f14,f17,f4,f9,hh0,hh2]
     ·obtain f23|f23|f23|f23:=f23
      ·linarith only[f23,hh2]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f17,f18,f23,hh1,hh3]
       ·linarith only[bad,f10,f13,f16,f17,f23,f4,f9,hh0]
       ·linarith only[bad,f10,f13,f17,f23,f4,f9,hh0,hh2]
      ·linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f18,f23,f4,f9,hh1]
    ·linarith only[bad,f10,f13,f14,f16,f5,f7,f9,hh0,hh3]
  ·obtain f21|f21:=f21
   ·obtain f20|f20|f20:=f20
    ·obtain f30|f30|f30:=f30
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
    ·obtain f29|f29|f29:=f29
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f14,f15,f20,f29,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f15,f21,f30,f4,f6,f9,hh0,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f20,f3,f4,f6,f9,hh0,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f112,f12,f13,f18,f20,f6,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f21,f4,f6,f9,hh0,hh10,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,f112,f13,f15,f30,f4,f6,f9,hh0,hh5]
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
   ·obtain f20|f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f21,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f13,f14,f15,f20,f21,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·linarith only[bad,f10,f15,f20,f21,f4,f6,f9,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f4,f9,hh0,hh1,hh6]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain f19|f19:=f19
   ·obtain f20|f20|f20:=f20
    ·linarith only[f19,f20]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f14,f15,f18,f19,f20,f29,f6,f9,hh1]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·linarith only[bad,f10,f15,f19,f20,f5,f6,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 3
        ·linarith only[f112,f20,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f20,hh8]
         ·linarith only[bad,f10,f13,f15,f18,f19,f4,f9,hh8]
       ·linarith only[f12,hh5,hh6]
      ·linarith only[bad,f10,f15,f18,f19,f4,f6,f7,f9,hh1,hh5]
   ·linarith only[f19,hh0]
theorem uBYh {j:ℕ} (lev:True) :
 uAC6 ⟨315536,1475712,0,-195726,-1468734,2779415,0⟩ ulU 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJb s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJc s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJd s div info lev
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJe s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJf s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeOne70
section ProofsBetaTapeLater70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJV {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 <= j) :
 0  <=  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f11 : 0 <= τ-2*(τ/2) /\ 0 <= -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 <= (ρ)-2*(ρ/2) /\ 0 <= 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f27 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f28 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f29 : 0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f32 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f33 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f34 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= ((a+y+ρ-2*τ+t)/2) \/ 0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 obtain f20|f20:=f20
 ·linarith only[bad,f10,f13,f14,f15,f20,f4,f9]
 ·obtain hh1|hh1:=lt_or_ge (τ/2) 1
  ·linarith only[f11,f20,hh1]
  ·obtain hh2|hh2:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f17|f17|f17:=f17
     ·linarith only[f113,f14,f17,f20,hh2,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f16,f17,f19,f23,f4,f9,hh3]
     ·linarith only[bad,f10,f11,f13,f14,f17,f19,f4,f9,hh1]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 2
     ·linarith only[bad,f10,f11,f13,f15,f19,f5,f7,f9,hh3,hh4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f11,f17,hh4]
      ·obtain hh6|hh6:=lt_or_ge (τ/2) 3
       ·linarith only[f11,f17,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·obtain f23|f23|f23:=f23
         ·linarith only[f20,f23]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
         ·linarith only[bad,f10,f11,f12,f13,f16,f19,f23,f4,f9,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-4)
         ·obtain hh9|hh9:=lt_or_ge τ 7
          ·linarith only[bad,f10,f12,f13,f16,f19,f5,f7,f9,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 4
           ·linarith only[f11,hh10,hh9]
           ·obtain f23|f23|f23:=f23
            ·linarith only[f20,f23]
            ·linarith only[bad,f10,f11,f13,f16,f19,f23,f4,f5,f9,hh10]
            ·linarith only[bad,f10,f11,f13,f16,f19,f23,f4,f5,f9,hh10]
         ·linarith only[bad,f10,f113,f12,f13,f16,f19,f5,f7,f9,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f17,f19,f4,f5,f9,hh3]
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
    ·obtain f36|f36|f36|f36|f36|f36|f36|f36:=f36
     ·linarith only[f20,f36]
     ·linarith only[f13,f20,f36,f6,f7]
     ·linarith only[f11,f113,f19,f36,hh1,hh2]
     ·linarith only[f11,f113,f19,f36,hh1,hh2]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f36,f5,f6,f9,hh1,hh2]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f36,f5,f6,f9,hh1,hh2]
     ·linarith only[f27,f29,f36,hh3]
     ·linarith only[bad,f10,f11,f113,f13,f15,f19,f29,f36,f5,f6,f9,hh1,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain f21|f21|f21|f21:=f21
       ·linarith only[f20,f21]
       ·linarith only[bad,f10,f13,f15,f16,f19,f21,f4,f9,hh4]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh4]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f9,hh1,hh4]
      ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f9,hh4]
     ·obtain hh5|hh5:=lt_or_ge a 2
      ·linarith only[bad,f10,f11,f13,f15,f19,f27,f29,f4,f6,f9,hh1,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f114,f13,f20,f6,hh5,hh6]
       ·linarith only[bad,f10,f114,f13,f16,f19,f27,f29,f4,f6,f9,hh3,hh4,hh6]
private theorem uDJW {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 <= j) :
 0  <=  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f13 : 0 <= H+1 := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;omega
 have f31 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f34 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f35 : 0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f38 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f39 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f40 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f42 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= ((a+y+ρ-2*τ+t)/2) \/ 0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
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
private theorem uDJX {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 <= j) :
 0  <=  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) /\ 0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 <= (a%2)-a+2*(a/2) /\ 0 <= -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 <= a := by clear * - ha;omega
 have f9 : 0 <= i := by clear * - hn;omega
 have f10 : 0 <= m := by clear * - mn;omega
 have f13 : 0 <= H := by clear * - mh;omega
 have f14 : 0 <= (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f17 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4) \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 <= -a /\ 0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0) \/ 0 <= a-1 /\ 0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1 /\ 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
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
private theorem uDJY {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 <= j) :
 0  <=  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 <= (a%2) /\ 0 <= 1-(a%2) := by omega
 have f5 : 0 <= a-(a%2) := by clear * - ha;omega
 have f6 : 0 <= 2*t-a-H-y /\ 0 <= -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 <= τ := by clear * - ht;omega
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
 have f25 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge t 1
 ·linarith only[f13,f19,f22,f6,hh0]
 ·obtain f20|f20:=f20
  ·linarith only[bad,f10,f14,f15,f20,f22,f4,f6,f9,hh0]
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f20,hh2]
   ·obtain hh3|hh3:=lt_or_ge (t/2) 1
    ·linarith only[f25,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·linarith only[f11,f14,f22,hh2,hh5]
      ·obtain f104|f104|f104:=f104
       ·linarith only[bad,f10,f104,f16,f19,f22,f25,f4,f6,f9,hh3,hh5]
       ·linarith only[bad,f10,f104,f14,f16,f19,f22,f25,f4,f6,f9,hh3]
       ·linarith only[bad,f10,f104,f13,f14,f19,f22,f4,f9,hh5]
     ·linarith only[bad,f10,f11,f113,f15,f19,f22,f25,f4,f6,f9,hh2,hh3,hh4]
private theorem uDJZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 <= j) :
 0  <=  217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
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
 have f17 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f18 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - yl yh;omega
 have f20 : 0 <= -τ \/ 0 <= -y := by clear * - yu;omega
 have f22 : 0 <= (8*a+20*ρ-8*τ)-a+3*y \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= -(a%2) \/ 0 <= -ρ-2 /\ 0 <= 3*a-8*τ := by clear * - pos d;omega
 have f31 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 <= t-2*(t/2) /\ 0 <= -(t-2*(t/2)) := by clear * - te;omega
 have f35 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f37 : 0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f40 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f44 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= ((a+y+ρ-2*τ+t)/2) \/ 0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0 <= 1-τ \/ 0 <= τ-3 \/ 0 <= 1-t \/ 0 <= t-3 \/ 0 <= 3-a-y \/ 0 <= a+y-5 \/ 0 <= ρ-1 \/ 0 <= -ρ-1 \/ 0 <= -y-1 \/ 0 <= y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f113 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) /\ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 <= t-2*(t/2) /\ 0 <= 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(217232*((8*a+20*ρ-8*τ))+2262144*(H)-274996*(y)-2255169*(τ)+2904316*((ucQ 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f22|f22:=f22
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 2
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[f19,f33,f7,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge ρ 3
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               ·linarith only[bad,f10,f13,f16,f5,f6,f7,f9,hh0,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh16]
                 ·obtain f18|f18|f18:=f18
                  ·linarith only[f11,f18,hh16]
                  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                  ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh16]
                ·linarith only[bad,f10,f13,f16,f5,f6,f9,hh0,hh14,hh15,hh2]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,f33,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (2*a+5*ρ-2*τ) 1
      ·linarith only[bad,f10,f15,f16,f22,f34,f4,f6,f9,hh0,hh4,hh5]
      ·obtain f31|f31|f31:=f31
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f31,f34,f4,f6,f9,f97,hh0,hh4]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,f97,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f11,f17,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f17,hh10]
           ·linarith only[bad,f10,f11,f13,f16,f31,f34,f4,f6,f9,hh0,hh10,hh4]
          ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh8]
        ·linarith only[f34,f97,hh4]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 2
         ·linarith only[f34,f97,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f31,f34,f4,f6,f9,hh0,hh8]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[bad,f10,f14,f15,f16,f3,f34,f4,f6,f9,hh0,hh4,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge a 3
            ·linarith only[bad,f10,f14,f15,f16,f3,f34,f6,f9,hh0,hh11,hh4,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f19,f22,f34,f35,hh11,hh12,hh4]
              ·linarith only[bad,f10,f16,f17,f31,f34,f4,f6,f9,f97,hh0,hh4]
              ·linarith only[bad,f10,f13,f14,f17,f34,f35,f4,f6,f9,hh0,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              ·linarith only[f19,f31,f6,hh10,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·linarith only[f19,f31,f6,hh10,hh11,hh14,hh8]
               ·linarith only[bad,f10,f13,f16,f34,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
            ·linarith only[f33,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
             ·linarith only[f33,f34,f35,hh11,hh12,hh4]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 8
              ·linarith only[bad,f10,f15,f31,f34,f4,f6,f9,f97,hh0,hh13,hh4]
              ·linarith only[bad,f10,f15,f33,f34,f4,f6,f9,f97,hh0,hh11,hh13,hh4]
         ·linarith only[bad,f10,f15,f16,f31,f4,f6,f9,f97,hh0,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 2
         ·linarith only[f13,f34,f6,f97,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f31,f34,f4,f6,f9,hh0,hh8]
        ·obtain f17|f17|f17:=f17
         ·linarith only[bad,f10,f13,f16,f17,f34,f4,f6,f9,f97,hh0,hh4]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 3
          ·linarith only[f11,f17,hh9]
          ·linarith only[bad,f10,f11,f13,f16,f31,f34,f4,f6,f9,hh0,hh4,hh9]
         ·linarith only[bad,f10,f13,f14,f17,f4,f6,f9,f97,hh0,hh3]
        ·linarith only[bad,f10,f13,f15,f16,f19,f31,f4,f9,f97]
        ·linarith only[f19,f97]
        ·linarith only[f19,f97]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[bad,f10,f15,f3,f31,f34,f4,f6,f8,f9,hh0,hh4,hh7]
        ·linarith only[bad,f10,f13,f15,f22,f3,f31,f4,f9,hh0,hh7]
       ·linarith only[bad,f10,f13,f15,f31,f34,f4,f6,f8,f9,hh0,hh4]
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f10,f13,f14,f15,f5,f6,f9,hh0,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh6]
       ·obtain hh7|hh7:=lt_or_ge τ 2
        ·linarith only[bad,f10,f13,f15,f5,f7,f9,hh0,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·obtain hh9|hh9:=lt_or_ge τ 3
          ·linarith only[f19,f33,f7,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,hh10,hh9]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·obtain hh13|hh13:=lt_or_ge ρ 3
              ·linarith only[f11,f14,hh12,hh13,hh2]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 27
               ·linarith only[bad,f10,f13,f16,f5,f6,f7,f9,hh0,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) 2
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 4
                 ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh13,hh16]
                 ·obtain f18|f18|f18:=f18
                  ·linarith only[f11,f18,hh16]
                  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f9,hh0,hh2]
                  ·linarith only[bad,f10,f11,f13,f14,f18,f4,f9,hh0,hh16]
                ·linarith only[bad,f10,f13,f16,f5,f6,f9,hh0,hh14,hh15,hh2]
            ·linarith only[bad,f10,f11,f13,f14,f17,f4,f9,hh0,hh10]
         ·linarith only[bad,f10,f13,f15,f33,f5,f9,hh0,hh2,hh7,hh8]
      ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh5]
     ·linarith only[bad,f10,f13,f15,f5,f6,f9,hh0,hh2,hh3,hh4]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f19,f6,hh2,hh3]
    ·obtain f24|f24|f24|f24:=f24
     ·linarith only[bad,f10,f13,f15,f22,f24,f4,f6,f9,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge a 2
       ·linarith only[bad,f10,f15,f16,f24,f34,f4,f6,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f24,hh8]
         ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
          ·linarith only[bad,f10,f13,f15,f22,f34,f4,f6,f9,f97,hh0,hh5]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 2
           ·linarith only[f11,f97,hh10]
           ·obtain f17|f17|f17:=f17
            ·linarith only[f11,f17,hh10]
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f17,hh12]
             ·linarith only[bad,f10,f11,f13,f16,f22,f34,f4,f6,f9,hh0,hh12,hh5]
            ·linarith only[bad,f10,f11,f13,f17,f24,f4,f9,hh0,hh10]
          ·linarith only[f34,f97,hh5]
          ·obtain hh10|hh10:=lt_or_ge (a/2) 3
           ·linarith only[bad,f10,f15,f16,f22,f3,f4,f6,f9,f97,hh0,hh10]
           ·linarith only[bad,f10,f13,f15,f16,f22,f3,f4,f9,hh0,hh10]
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) (-1)
           ·obtain hh11|hh11:=lt_or_ge a 3
            ·linarith only[bad,f10,f15,f16,f24,f3,f34,f6,f9,hh0,hh11,hh5,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 0
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f19,f24,f34,f35,hh11,hh12,hh5]
              ·linarith only[bad,f10,f16,f17,f22,f34,f4,f6,f9,f97,hh0,hh5]
              ·linarith only[bad,f10,f13,f17,f24,f34,f35,f4,f6,f9,hh0,hh12,hh5]
             ·obtain hh13|hh13:=lt_or_ge (t+4*τ-y) 13
              ·linarith only[f19,f22,f6,hh10,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·linarith only[bad,f10,f16,f19,f22,f4,f9,hh10,hh11,hh14]
               ·linarith only[bad,f10,f13,f16,f34,f35,f4,f6,f9,hh0,hh12,hh14,hh5]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
             ·linarith only[f33,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
              ·linarith only[f33,f34,f35,hh12,hh13,hh5]
              ·obtain hh14|hh14:=lt_or_ge (t+4*τ-y) 8
               ·linarith only[bad,f10,f15,f22,f3,f34,f4,f6,f9,hh0,hh11,hh14,hh5]
               ·linarith only[bad,f10,f15,f3,f33,f34,f4,f6,f9,hh0,hh11,hh12,hh14,hh5]
            ·linarith only[f19,f3,f4,f97,hh11]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[f13,f6,f97,hh10]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 2
            ·linarith only[f34,hh10,hh11]
            ·linarith only[bad,f10,f13,f15,f16,f22,f34,f4,f6,f9,hh0,hh11]
          ·obtain f17|f17|f17:=f17
           ·linarith only[bad,f10,f13,f16,f17,f3,f34,f6,f9,f97,hh0,hh5,hh7]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f17,hh11]
            ·linarith only[bad,f10,f11,f13,f16,f22,f34,f4,f6,f9,hh0,hh11,hh5]
           ·linarith only[bad,f10,f13,f17,f24,f3,f4,f9,f97,hh0,hh7]
          ·linarith only[bad,f10,f13,f15,f16,f22,f4,f9,f97,hh0]
          ·linarith only[f19,f97]
          ·linarith only[f19,f97]
     ·obtain hh5|hh5:=lt_or_ge (a/2) 1
      ·linarith only[f24,f3,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh3,hh6]
       ·obtain f97|f97|f97|f97|f97|f97|f97|f97|f97|f97:=f97
        ·linarith only[bad,f10,f13,f15,f22,f24,f34,f6,f9,f97,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 2
         ·linarith only[f11,f97,hh8]
         ·linarith only[bad,f10,f11,f13,f16,f22,f24,f34,f6,f9,hh0,hh6,hh8]
        ·linarith only[f34,f97,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f6,f9,f97,hh0]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[bad,f10,f15,f16,f22,f24,f34,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge a 3
          ·linarith only[bad,f10,f14,f15,f16,f24,f34,f6,f9,hh0,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[f24,f3,hh10,hh9]
           ·linarith only[f19,f3,f4,f97,hh10]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·linarith only[f24,f3,f97,hh0,hh8]
         ·linarith only[bad,f10,f13,f15,f16,f22,f24,f3,f9,hh0,hh8]
        ·linarith only[bad,f10,f13,f16,f22,f24,f34,f6,f9,f97,hh0,hh6]
        ·linarith only[bad,f10,f13,f15,f16,f22,f24,f9,f97,hh0]
        ·linarith only[f19,f97]
        ·linarith only[f19,f97]
     ·linarith only[bad,f10,f13,f15,f16,f22,f24,f4,f9,hh0]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain f20|f20:=f20
   ·obtain hh3|hh3:=lt_or_ge (t/2) 1
    ·linarith only[f34,hh1,hh3]
    ·obtain f31|f31|f31:=f31
     ·linarith only[bad,f10,f13,f15,f19,f20,f31,f34,f4,f6,f9,hh3]
     ·obtain hh5|hh5:=lt_or_ge (a/2) 2
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       ·linarith only[bad,f10,f14,f15,f20,f34,f35,f37,f4,f6,f9,hh0,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 0
        ·obtain hh8|hh8:=lt_or_ge a 3
         ·linarith only[f12,f14,f8,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
          ·linarith only[f14,f20,f33,hh0,hh8,hh9]
          ·linarith only[bad,f10,f13,f15,f19,f3,f33,f4,f8,f9,hh5,hh9]
        ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh7]
      ·obtain hh6|hh6:=lt_or_ge t 3
       ·linarith only[f13,f3,f4,f6,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[f34,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ (-2)
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge (a/2) 4
           ·linarith only[f14,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f13,f15,f19,f3,f31,f4,f8,f9,hh10]
          ·linarith only[f12,hh8,hh9]
         ·linarith only[bad,f10,f13,f15,f19,f20,f3,f34,f6,f9,hh5,hh7,hh8]
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[f12,f14,f20,f33,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f19,f31,f33,f4,f8,f9,hh6]
      ·linarith only[bad,f10,f12,f13,f15,f19,f20,f5,f6,f9,hh1,hh5]
   ·linarith only[f20,hh0]
theorem uBYg {j:ℕ} (lev:2<=j) :
 uAC6 ⟨217232,2262144,0,-274996,-2255169,2904316,0⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJV s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJW s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJX s div info lev
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJY s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJZ s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeLater70
section ProofsBetaTapeFirst70
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem uDJK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  <=  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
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
 have f0 : 0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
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
 have f14 : 0 <= (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 <= (ucQ 2 τ) := by unfold ucQ;split_ifs <;> omega
 have f16 : 0 <= (ucQ 2 τ)-τ+2 := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 <= τ-1 \/ 0 <= (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f25 : 0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) /\ 0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f27 : 0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f28 : 0 <= φ+1 := by clear * - floor0;omega
 have f34 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f37 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= φ+(a+y+ρ-2*τ)+1 \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243) := by clear * - bad64;omega
 obtain hh0|hh0:=lt_or_ge (ρ/2) 0
 ·obtain hh1|hh1:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
  ·obtain f20|f20:=f20
   ·linarith only[f14,f19,f20,f25,f7,hh1]
   ·obtain f23|f23|f23:=f23
    ·linarith only[f20,f23]
    ·linarith only[bad,f10,f12,f13,f16,f20,f23,f25,f28,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f12,f14,f15,f20,f23,f25,f28,f4,f9,hh0,hh1]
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
private theorem uDJL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  <=  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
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
 have f17 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by unfold ucQ;split_ifs <;> omega
 have f19 : 0 <= y /\ 0 <= 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 <= -τ /\ 0 <= -y \/ 0 <= τ-1 /\ 0 <= y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12 \/ 0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 \/ 0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 <= -τ \/ 0 <= (8*a+20*ρ-8*τ)-a \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 <= (8*a+20*ρ-8*τ)-a+11 \/ 0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 <= (8*a+20*ρ-8*τ)+7 \/ 0 <= H-a-1 /\ 0 <= τ-1 := by clear * - d pos;omega
 have f27 : 0 <= (8*a+20*ρ-8*τ)-(-3) \/ 0 <= (-5)-(8*a+20*ρ-8*τ) \/ 0 <= τ-(1) \/ 0 <= (-1)-τ \/ 0 <= a-(8) \/ 0 <= (6)-a \/ 0 <= H-5 := by clear * - first;omega
 have f31 : 0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) /\ 0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f32 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f33 : 0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f34 : 0 <= φ+1 := by clear * - floor0;omega
 have f35 : 0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) /\ 0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) /\ 0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f38 : 0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) /\ 0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f39 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f43 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ)+t \/ 0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= φ+(a+y+ρ-2*τ) \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= φ+(a+y+ρ-2*τ)+1 \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3002490) := by clear * - bad64;omega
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
                 ·linarith only[bad,f10,f15,f19,f24,f26,f34,f4,f8,f9,hh15]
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
       ·linarith only[bad,f10,f15,f20,f23,f26,f34,f4,f9,hh0]
   ·linarith only[f12,hh0,hh2]
  ·linarith only[bad,f10,f14,f15,f19,f26,f34,f4,f9,hh0]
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
private theorem uDJM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  <=  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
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
 have f35 : 0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) /\ 0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f37 : 0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f38 : 0 <= φ+1 := by clear * - floor0;omega
 have f43 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= φ+(a+y+ρ-2*τ) \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= φ+(a+y+ρ-2*τ)+1 \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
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
          ·linarith only[bad,f10,f16,f19,f26,f5,f6,f9,hh6,hh8,hh9]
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
              ·linarith only[bad,f10,f104,f14,f19,f26,f4,f6,f9,hh6,hh8]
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
private theorem uDJN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  <=  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f25 : 0 <= (t)-2*(t/2) /\ 0 <= 1-(t)+2*(t/2) := by omega
 have f26 : 0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f27 : 0 <= φ+1 := by clear * - floor0;omega
 have f32 : 0 <= (3*a+1)-(3*a+1) /\ 0 <= -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= φ+(a+y+ρ-2*τ) \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 \/ 0 <= 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) \/ 0 <= 2*φ+2*(a+y+ρ-2*τ)+2-t \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f118 : 0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by omega
 have f115 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;omega
  unfold uiu ufA at eq;omega
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928) := by clear * - bad64;omega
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
private theorem uDJO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  <=  319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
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
 have f30 : 0 <= (8*a+20*ρ-8*τ)-1 \/ 0 <= τ-1 \/ 0 <= -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y \/ 0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H \/ 0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 <= ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) /\ 0 <= 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f35 : 0 <= φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f36 : 0 <= φ+1 := by clear * - floor0;omega
 have f42 : 0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) /\ 0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 <= (t+4*τ-y)-(t+4*τ-y) /\ 0 <= -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) /\ 0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48 : 0 <= -τ \/ 0 <= -t-1 \/ 0 <= 1-a-ρ-6*τ \/ 0 <= -(4*a+3*y+4*ρ+1)-1 \/ 0 <= -(t+4*τ-y)-1 \/ 0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1 \/ 0 <= (a+y+ρ-2*τ) \/ 0 <= φ+(a+y+ρ-2*τ)+1 \/ 0 <= 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98 : 0 <= (ucQ 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f110 : 0 <= τ-2*(τ/2) /\ 0 <= 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 <= 2*t-a-H-y /\ 0 <= a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 <= τ := by exact s.ht
 have f104 : 0 <= 3-τ \/ 0 <= τ-5 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 have f108 : 0 <= 7-τ \/ 0 <= τ-9 \/ 0 <= (ucQ 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ;split_ifs <;> omega
 by_contra! bad64
 have bad : 0 <= -1-(319071*((8*a+20*ρ-8*τ))+1447432*(H)+138968*(y)-1440824*(τ)+1440824*((ucQ 2 τ))+411664*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0) := by clear * - bad64;omega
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
        ·linarith only[bad,f10,f13,f15,f19,f35,f4,f8,f9,hh0,hh5,hh7]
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
              ·linarith only[bad,f10,f13,f15,f19,f20,f22,f36,f4,f9,hh12]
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
               ·linarith only[bad,f10,f104,f13,f19,f30,f4,f9,hh9]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh11,hh3,hh7,hh9]
           ·linarith only[bad,f10,f13,f16,f19,f5,f9,hh10,hh3,hh9]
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
                    ·linarith only[bad,f10,f108,f13,f19,f30,f5,f9,hh12,hh3]
                 ·linarith only[bad,f10,f104,f13,f19,f30,f5,f9,hh12,hh3]
              ·linarith only[bad,f10,f13,f15,f20,f33,f5,f9,hh12,hh13,hh3,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·linarith only[bad,f10,f13,f16,f19,f5,f9,hh11,hh13,hh3]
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
            ·linarith only[bad,f10,f104,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh9]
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
              ·linarith only[bad,f10,f104,f3,f30,f4,f6,f9,hh0,hh4,hh5,hh9]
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
            ·linarith only[bad,f10,f13,f16,f19,f3,f31,f9,hh10,hh11,hh5]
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
               ·linarith only[bad,f10,f104,f13,f14,f19,f30,f5,f9,hh9]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f10,f13,f15,f19,f20,f4,f7,f9,hh7,hh9]
             ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh11,hh7,hh9]
           ·linarith only[bad,f10,f13,f16,f19,f30,f5,f9,hh10,hh9]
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
                    ·linarith only[bad,f10,f108,f13,f14,f19,f30,f5,f9,hh12]
                 ·linarith only[bad,f10,f104,f13,f14,f19,f30,f5,f9,hh12]
              ·linarith only[bad,f10,f13,f15,f20,f30,f33,f5,f9,hh12,hh13,hh7]
            ·obtain hh12|hh12:=lt_or_ge (a+y+ρ-2*τ) (-2)
             ·obtain hh13|hh13:=lt_or_ge φ 1
              ·linarith only[f13,f19,f48,f6,f7,hh12,hh13]
              ·linarith only[bad,f10,f13,f16,f19,f30,f5,f9,hh11,hh13]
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
         ·linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[f14,f19,f3,f4,f45,hh4,hh6,hh8]
         ·linarith only[bad,f10,f15,f16,f19,f22,f3,f4,f9,hh0,hh6,hh8]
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
              ·linarith only[bad,f10,f104,f13,f14,f19,f22,f5,f9,hh8]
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
                   ·linarith only[bad,f10,f108,f13,f19,f22,f5,f7,f9,hh11]
                ·linarith only[bad,f10,f104,f13,f14,f19,f22,f5,f9,hh11]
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
               ·linarith only[bad,f10,f104,f13,f14,f19,f22,f5,f9,hh12]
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
theorem uBYX {j:ℕ} (lev:j=0) :
 uAC6 ⟨319071,1447432,0,138968,-1440824,1440824,411664⟩ ulU 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJK s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJL s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJM s div info lev
  by_cases ap : (1:ℤ) <= a <;> norm_num [ulU,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJN s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO s div info lev
  norm_num [ulU,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end ProofsBetaTapeFirst70
