import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowSecond68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+6401612:=by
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+6401612) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·linarith only[f20,f22]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f22,hh2]
   ·rcases lt_or_ge (t/2) (0) with hh3|hh3
    ·linarith only[f13,f20,f26,f6,f7,hh3]
    ·rcases f23 with f23|f23|f23
     ·linarith only[f22,f23]
     ·linarith only[bad,f10,f13,f15,f16,f19,f23,f27,f28,f4,f6,f9,hh3]
     ·rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39
      ·linarith only[f22,f39]
      ·linarith only[f13,f20,f39,f6,f7]
      ·linarith only[f0,f14,f22,f39,f7]
      ·linarith only[f0,f11,f14,f20,f34,f39,f7,hh2]
      ·linarith only[f11,f13,f19,f35,f39,f6,f7,hh2]
      ·linarith only[f0,f1,f11,f13,f14,f20,f36,f39,f6,f7,hh2]
      ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f28,f39,f4,f9,hh2]
      ·rcases lt_or_ge (ρ) (1) with ht0|ht0
       ·rcases lt_or_ge (a%2) (1) with g0|g0
        ·linarith only[bad,f10,f11,f14,f15,f19,f23,f39,f6,f9,g0,hh2,ht0]
        ·linarith only[bad,f10,f11,f14,f15,f19,f23,f39,f5,f6,f9,g0,hh2]
       ·linarith only[bad,f10,f13,f14,f16,f19,f39,f5,f6,f7,f9,ht0]
      ·linarith only[bad,f10,f11,f14,f15,f20,f23,f39,f4,f5,f6,f9,hh2]
      ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f35,f39,f4,f5,f9,hh2]
      ·linarith only[bad,f10,f11,f13,f14,f15,f19,f23,f36,f39,f5,f9,hh2]
      ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f39,f4,f5,f9,hh2]
 ·rcases lt_or_ge (t/2) (0) with hh1|hh1
  ·linarith only[f13,f19,f26,f6,f7,hh1]
  ·rcases lt_or_ge (t+4*τ-y) (0) with hh2|hh2
   ·linarith only[bad,f10,f13,f14,f15,f19,f27,f35,f5,f6,f8,f9,hh1,hh2]
   ·rcases f20 with f20|f20
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-2) with hh4|hh4
     ·linarith only[bad,f10,f13,f15,f2,f20,f22,f27,f4,f6,f9,hh1,hh4]
     ·linarith only[bad,f10,f13,f15,f19,f2,f20,f22,f28,f4,f9,hh4]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f20,hh4]
     ·rcases f23 with f23|f23|f23
      ·linarith only[f11,f23,hh4]
      ·linarith only[bad,f10,f13,f15,f16,f19,f23,f27,f28,f4,f6,f9,hh1]
      ·rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39
       ·linarith only[f11,f39,hh4]
       ·linarith only[f13,f20,f39,f6,f7]
       ·linarith only[f0,f14,f20,f39,f7]
       ·linarith only[f0,f11,f14,f20,f34,f39,f7,hh4]
       ·linarith only[f39,hh2]
       ·linarith only[f0,f1,f11,f13,f14,f20,f36,f39,f6,f7,hh4]
       ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f28,f39,f4,f9,hh4]
       ·rcases lt_or_ge (ρ) (1) with ht0|ht0
        ·rcases lt_or_ge (a%2) (1) with g0|g0
         ·linarith only[bad,f10,f11,f14,f15,f19,f23,f39,f6,f9,g0,hh4,ht0]
         ·linarith only[bad,f10,f11,f14,f15,f19,f23,f39,f5,f6,f9,g0,hh4]
        ·linarith only[bad,f10,f13,f14,f16,f19,f39,f5,f6,f7,f9,ht0]
       ·linarith only[bad,f10,f11,f14,f15,f20,f23,f39,f4,f5,f6,f9,hh4]
       ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f35,f39,f4,f5,f9,hh4]
       ·linarith only[bad,f10,f11,f13,f14,f15,f19,f23,f36,f39,f5,f9,hh4]
       ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f39,f4,f5,f9,hh4]

private theorem rowSecond68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+3075233:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+3075233) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·rcases lt_or_ge (t/2) (0) with hh1|hh1
  ·linarith only[f32,hh0,hh1]
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (a/2) (2) with hh3|hh3
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh5|hh5
      ·linarith only[f2,f26,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh6|hh6
       ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f31,f33,f5,f6,f9,hh0,hh1,hh5,hh6]
       ·linarith only[bad,f0,f1,f10,f13,f15,f20,f3,f31,f34,f4,f8,f9,hh3,hh6]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases f21 with f21|f21|f21|f21
       ·linarith only[f20,f21]
       ·rcases lt_or_ge (ρ/2) (0) with hh7|hh7
        ·linarith only[f0,f11,f12,f26,f3,f4,hh3,hh5,hh7]
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (9) with hh8|hh8
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·linarith only[f0,f11,f20,f26,f40,hh5,hh8,hh9]
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·linarith only[f20,f45]
           ·linarith only[f45,hh0]
           ·linarith only[f20,f45,f7,hh9]
           ·linarith only[f20,f40,f45,f7,hh9]
           ·linarith only[f19,f20,f41,f45,hh0]
           ·linarith only[f1,f11,f42,f45,f7,hh0,hh5,hh9]
           ·linarith only[bad,f0,f1,f10,f13,f15,f19,f33,f40,f45,f5,f6,f9,hh1,hh8,hh9]
           ·linarith only[bad,f0,f1,f10,f13,f16,f19,f26,f39,f45,f5,f6,f7,f9,hh9]
           ·linarith only[bad,f0,f1,f10,f13,f16,f26,f40,f45,f5,f6,f7,f9,hh0,hh9]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f41,f45,f5,f7,f9,hh5,hh9]
           ·linarith only[bad,f0,f10,f13,f15,f19,f26,f42,f45,f5,f7,f9,hh9]
           ·linarith only[bad,f10,f13,f16,f19,f26,f4,f45,f5,f9,hh9]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·linarith only[f20,f45]
           ·linarith only[f45,hh0]
           ·linarith only[f19,f20,f40,f45,hh8]
           ·linarith only[f45,hh8]
           ·linarith only[bad,f0,f10,f13,f15,f19,f20,f33,f40,f41,f45,f5,f6,f9,hh1,hh8]
           ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f33,f40,f42,f45,f5,f6,f9,hh1,hh8]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f3,f34,f4,f45,f9,hh5,hh9]
           ·rcases lt_or_ge ρ (1) with hh11|hh11
            ·linarith only[f19,f3,f4,f40,hh11,hh8,hh9]
            ·linarith only[bad,f0,f1,f10,f13,f16,f19,f21,f39,f40,f45,f5,f6,f9,hh11,hh8]
           ·linarith only[bad,f0,f1,f10,f15,f19,f21,f26,f3,f4,f40,f45,f6,f9,hh8,hh9]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f4,f41,f45,f5,f9,hh5]
           ·linarith only[bad,f0,f10,f11,f13,f15,f19,f21,f4,f40,f42,f45,f9,hh5,hh8]
           ·rcases lt_or_ge ρ (1) with hh11|hh11
            ·linarith only[f19,f3,f4,f40,hh11,hh8,hh9]
            ·linarith only[bad,f0,f1,f10,f13,f16,f19,f21,f40,f45,f5,f9,hh11,hh8]
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·linarith only[f20,f45]
           ·linarith only[f45,hh0]
           ·linarith only[f19,f20,f40,f45,hh8]
           ·linarith only[f45,hh8]
           ·linarith only[bad,f0,f10,f13,f15,f19,f20,f3,f33,f40,f41,f45,f6,f9,hh1,hh8,hh9]
           ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f3,f33,f40,f42,f45,f6,f9,hh1,hh8,hh9]
           ·rcases lt_or_ge (t+4*τ-y) (9) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f3,f34,f41,f45,f6,f9,hh11,hh5,hh9]
            ·linarith only[bad,f0,f1,f10,f13,f16,f19,f3,f34,f4,f41,f45,f6,f9,hh11,hh3]
           ·linarith only[bad,f0,f1,f10,f12,f15,f16,f19,f21,f3,f39,f4,f45,f6,f9,hh7,hh9]
           ·linarith only[bad,f0,f1,f10,f11,f12,f15,f21,f26,f3,f40,f45,f6,f9,hh5,hh7,hh8,hh9]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f3,f4,f41,f45,f9,hh5,hh9]
           ·linarith only[bad,f0,f10,f11,f13,f15,f19,f21,f3,f40,f42,f45,f9,hh5,hh8,hh9]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f13,f16,f20,f21,f3,f31,f4,f45,f9,hh11,hh9]
            ·linarith only[bad,f0,f1,f10,f12,f13,f15,f16,f19,f3,f31,f45,f9,hh11,hh7,hh9]
       ·linarith only[bad,f10,f11,f13,f15,f19,f21,f33,f34,f4,f6,f9,hh1,hh5]
       ·linarith only[bad,f10,f11,f13,f15,f20,f21,f33,f34,f5,f6,f9,hh1,hh5]
    ·rcases f24 with f24|f24
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·linarith only[f13,f19,f3,f4,f6,hh3,hh5]
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·linarith only[f32,hh5,hh6]
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh7|hh7
        ·linarith only[f2,f26,hh7]
        ·rcases lt_or_ge (a/2) (4) with hh8|hh8
         ·rcases f20 with f20|f20
          ·rcases lt_or_ge (a%2) (1) with hh11|hh11
           ·rcases lt_or_ge (ρ) (-2) with ht0|ht0
            ·linarith only[f3,f8,hh11,hh7,hh8,ht0]
            ·linarith only[bad,f10,f15,f20,f33,f6,f9,hh11,hh5,hh6,hh7,ht0]
           ·rcases lt_or_ge ρ (-2) with hh12|hh12
            ·rcases f27 with f27|f27|f27|f27|f27|f27|f27
             ·linarith only[f0,f27,f3,f4,f8,hh12,hh8]
             ·linarith only[f2,f27,hh7]
             ·linarith only[f20,f27]
             ·linarith only[f27,f8]
             ·linarith only[f27,f3,f4,hh8]
             ·linarith only[f0,f2,f27,f8,hh12,hh7]
             ·linarith only[bad,f0,f10,f15,f19,f20,f24,f27,f34,f4,f9,hh12]
            ·linarith only[bad,f0,f10,f15,f20,f3,f33,f6,f9,hh11,hh12,hh3,hh5,hh6]
          ·rcases f21 with f21|f21|f21|f21
           ·linarith only[f20,f21]
           ·linarith only[bad,f10,f15,f16,f20,f21,f3,f33,f34,f4,f6,f9,hh3,hh6]
           ·linarith only[bad,f10,f13,f15,f19,f20,f21,f33,f34,f4,f6,f9,hh6]
           ·linarith only[bad,f10,f13,f15,f20,f21,f3,f33,f34,f4,f6,f9,hh3,hh6]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh9|hh9
          ·linarith only[f2,f24,f3,f4,hh8,hh9]
          ·rcases lt_or_ge (t/2) (2) with hh10|hh10
           ·linarith only[f13,f19,f3,f32,f4,f6,hh10,hh8]
           ·rcases lt_or_ge ρ (-4) with hh11|hh11
            ·rcases f21 with f21|f21|f21|f21
             ·linarith only[bad,f0,f10,f13,f15,f19,f21,f24,f34,f4,f9,hh11]
             ·linarith only[bad,f0,f10,f15,f16,f19,f21,f24,f34,f4,f9,hh11]
             ·linarith only[bad,f0,f10,f13,f15,f19,f21,f24,f34,f4,f9,hh11]
             ·linarith only[bad,f0,f10,f13,f15,f19,f21,f34,f4,f8,f9,hh11]
            ·rcases f23 with f23|f23|f23
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (4) with g0|g0
              ·linarith only[bad,f10,f13,f15,f19,f23,f31,f33,f4,f6,f9,g0,hh10,hh9]
              ·linarith only[bad,f10,f13,f15,f19,f31,f34,f4,f8,f9,g0,hh11]
             ·linarith only[bad,f10,f13,f15,f16,f19,f23,f33,f34,f4,f6,f9,hh10]
             ·linarith only[bad,f10,f15,f16,f19,f23,f3,f33,f34,f4,f6,f9,hh10,hh8]
     ·linarith only[bad,f10,f13,f15,f16,f19,f24,f3,f34,f4,f9,hh3]
   ·rcases f20 with f20|f20
    ·linarith only[f20,f26]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f26,hh4]
     ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
      ·linarith only[f11,f45,hh4]
      ·linarith only[f20,f26,f45,f6,f7]
      ·linarith only[f0,f14,f26,f45,f7]
      ·linarith only[f0,f14,f20,f26,f40,f45,f7]
      ·linarith only[f19,f26,f41,f45,f6,f7]
      ·linarith only[f0,f1,f11,f14,f20,f26,f42,f45,f6,f7,hh4]
      ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f26,f34,f4,f45,f9,hh4]
      ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (6) with hh6|hh6
       ·linarith only[f0,f1,f11,f14,f20,f26,f42,f6,f7,hh4,hh6]
       ·rcases lt_or_ge φ (1) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f39,f42,f45,f5,f6,f9,hh4,hh6,hh7]
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh8|hh8
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·linarith only[bad,f0,f1,f10,f14,f16,f20,f26,f39,f4,f45,f6,f9,hh8,hh9]
          ·linarith only[bad,f0,f1,f10,f14,f16,f19,f26,f39,f45,f5,f6,f7,f9,hh9]
         ·linarith only[bad,f0,f1,f10,f14,f15,f16,f19,f26,f5,f9,hh7,hh8]
      ·linarith only[bad,f10,f11,f14,f15,f20,f26,f4,f45,f5,f6,f9,hh4]
      ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f26,f4,f41,f45,f5,f9,hh4]
      ·linarith only[bad,f10,f11,f14,f15,f19,f26,f42,f45,f5,f7,f9,hh4]
      ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f26,f4,f45,f5,f9,hh4]

private theorem rowSecond68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))-248618*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))-248618*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases lt_or_ge (t/2) (0) with hh0|hh0
 ·linarith only[f13,f19,f36,f6,f7,hh0]
 ·rcases f22 with f22|f22
  ·rcases f20 with f20|f20
   ·linarith only[f20,f22]
   ·rcases f21 with f21|f21|f21|f21
    ·linarith only[f21,f22]
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·linarith only[f11,f22,hh4]
     ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
      ·linarith only[f11,f48,hh4]
      ·linarith only[f13,f20,f48,f6,f7]
      ·linarith only[f0,f14,f22,f48,f7]
      ·linarith only[f0,f14,f20,f22,f44,f48,f7]
      ·linarith only[f13,f19,f22,f45,f48,f6,f7]
      ·linarith only[f0,f1,f13,f20,f21,f22,f46,f48,f6,f7]
      ·rcases lt_or_ge (3*a+1) (5) with hh8|hh8
       ·rcases f26 with f26|f26
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f26,f38,f48,f5,f6,f9,hh4]
        ·rcases lt_or_ge ρ (1) with hh11|hh11
         ·linarith only[f0,f11,f14,f43,hh11,hh4,hh8]
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·linarith only[f11,f49,hh4]
          ·linarith only[f13,f20,f26,f49,f6]
          ·linarith only[f22,f26,f49,hh11]
          ·linarith only[f20,f26,f44,f49,hh11]
          ·linarith only[f13,f19,f22,f26,f45,f49,f6]
          ·linarith only[f1,f13,f22,f26,f46,f48,f49,f6,hh11]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f38,f4,f43,f49,f9,hh4,hh8]
          ·linarith only[bad,f0,f1,f10,f13,f16,f19,f26,f27,f43,f48,f49,f5,f6,f9,hh11]
          ·linarith only[bad,f0,f1,f10,f15,f16,f21,f26,f27,f44,f48,f49,f5,f6,f9,hh11]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f26,f27,f45,f49,f5,f9,hh11,hh4]
          ·linarith only[bad,f0,f10,f13,f15,f19,f21,f26,f27,f46,f49,f5,f9,hh11]
          ·linarith only[bad,f0,f1,f10,f13,f16,f19,f26,f27,f48,f49,f5,f6,f9,hh11]
       ·rcases lt_or_ge a (2) with hh9|hh9
        ·linarith only[f43,hh8,hh9]
        ·rcases lt_or_ge (a/2) (1) with hh12|hh12
         ·linarith only[f3,f4,hh12,hh9]
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·linarith only[f11,f49,hh4]
          ·linarith only[f13,f20,f49,f6,hh9]
          ·linarith only[f0,f14,f22,f49,hh9]
          ·linarith only[f0,f14,f20,f22,f44,f49,hh9]
          ·linarith only[f13,f19,f22,f45,f49,f6,hh9]
          ·linarith only[f0,f1,f13,f20,f21,f22,f46,f49,f6,hh9]
          ·linarith only[bad,f0,f1,f10,f13,f15,f16,f19,f21,f27,f3,f38,f49,f9,hh12]
          ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f21,f27,f3,f43,f49,f6,f9,hh12,hh4,hh9]
          ·linarith only[bad,f10,f11,f14,f15,f20,f21,f27,f3,f4,f49,f6,f9,hh12,hh4]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f27,f3,f4,f45,f49,f9,hh12,hh4]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f27,f3,f46,f49,f9,hh12,hh4,hh9]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f21,f27,f3,f38,f4,f49,f9,hh12]
      ·rcases lt_or_ge (a/2) (1) with hh6|hh6
       ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (8) with hh7|hh7
        ·linarith only[f0,f11,f14,f20,f44,f7,hh4,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·linarith only[f1,f20,f35,f44,f49,hh7,hh8]
          ·linarith only[f13,f20,f49,f6,f7]
          ·linarith only[f1,f35,f44,f49,hh7,hh8]
          ·linarith only[f49,hh7]
          ·linarith only[f1,f13,f35,f44,f45,f49,f6,f7,hh7,hh8]
          ·linarith only[f1,f13,f35,f44,f46,f49,f6,f7,hh7,hh8]
          ·linarith only[f35,f49,hh8]
          ·rcases lt_or_ge t (1) with hh10|hh10
           ·linarith only[f13,f20,f6,f7,hh10]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·linarith only[f0,f1,f14,f20,f3,f35,f4,hh12,hh6,hh8]
             ·rcases f26 with f26|f26
              ·rcases lt_or_ge τ (3) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh15|hh15
                ·linarith only[f1,f20,f44,f48,hh10,hh14,hh15,hh7]
                ·linarith only[bad,f0,f1,f10,f15,f19,f26,f35,f39,f43,f49,f5,f6,f9,hh12,hh15,hh8]
               ·linarith only[bad,f0,f1,f10,f14,f16,f19,f21,f26,f43,f49,f5,f6,f7,f9,hh14]
              ·linarith only[bad,f0,f1,f10,f16,f19,f2,f21,f26,f27,f43,f49,f5,f6,f9,hh11,hh12]
            ·rcases lt_or_ge (τ) (3) with ht0|ht0
             ·linarith only[bad,f10,f16,f20,f27,f35,f49,f5,f6,f9,hh10,hh11,hh8,ht0]
             ·linarith only[bad,f10,f13,f16,f19,f21,f27,f49,f5,f6,f9,hh11,ht0]
          ·linarith only[bad,f0,f1,f10,f14,f15,f20,f21,f27,f35,f44,f49,f5,f6,f9,hh7,hh8]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f21,f27,f35,f44,f45,f49,f5,f9,hh7,hh8]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f21,f27,f35,f44,f46,f49,f5,f9,hh7,hh8]
          ·linarith only[bad,f0,f1,f10,f13,f15,f16,f19,f21,f27,f35,f49,f5,f9,hh8]
         ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f3,f35,f38,f4,f9,hh4,hh6,hh8]
       ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
        ·linarith only[f11,f49,hh4]
        ·linarith only[f13,f20,f3,f4,f49,f6,hh6]
        ·linarith only[f0,f14,f22,f3,f4,f49,hh6]
        ·linarith only[f0,f14,f20,f22,f44,f49,f7]
        ·linarith only[f13,f19,f22,f3,f4,f45,f49,f6,hh6]
        ·linarith only[f0,f1,f13,f20,f21,f22,f3,f4,f46,f49,f6,hh6]
        ·linarith only[bad,f0,f1,f10,f13,f15,f16,f19,f21,f27,f3,f38,f49,f9,hh6]
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f21,f27,f3,f4,f43,f49,f6,f9,hh4,hh6]
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f20,f21,f27,f3,f4,f44,f49,f6,f9,hh4,hh6]
        ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f27,f3,f4,f45,f49,f9,hh4,hh6]
        ·linarith only[bad,f10,f11,f13,f15,f19,f21,f27,f3,f4,f46,f49,f9,hh4,hh6]
        ·linarith only[bad,f0,f1,f10,f13,f15,f19,f21,f27,f3,f38,f4,f49,f9,hh6]
    ·linarith only[bad,f10,f13,f15,f20,f21,f22,f27,f38,f4,f5,f9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f22,f27,f37,f38,f5,f6,f9,hh0]
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh2|hh2
   ·rcases f26 with f26|f26
    ·rcases f20 with f20|f20
     ·linarith only[bad,f10,f13,f15,f20,f22,f26,f37,f5,f6,f9,hh0]
     ·rcases f28 with f28|f28|f28
      ·linarith only[f2,f28,hh2]
      ·linarith only[f20,f28]
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·linarith only[f11,f20,hh6]
       ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
        ·linarith only[f20,f49]
        ·linarith only[f20,f28,f49,f6,f7]
        ·linarith only[f0,f14,f20,f49,f7]
        ·linarith only[f0,f14,f20,f44,f49,f7]
        ·linarith only[f19,f20,f28,f45,f49,f6,f7]
        ·linarith only[f0,f1,f14,f20,f28,f46,f49,f6,f7]
        ·linarith only[f0,f1,f11,f19,f2,f26,f49,hh2,hh6]
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh9|hh9
         ·rcases lt_or_ge τ (3) with hh10|hh10
          ·linarith only[f0,f1,f14,f20,f7,hh10,hh9]
          ·linarith only[bad,f0,f1,f10,f14,f16,f19,f26,f28,f43,f49,f5,f6,f7,f9,hh10]
         ·linarith only[f0,f1,f11,f19,f2,f26,hh2,hh6,hh9]
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f20,f26,f28,f44,f49,f5,f6,f7,f9,hh6]
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f22,f26,f28,f45,f49,f5,f9,hh6]
        ·linarith only[bad,f10,f11,f14,f15,f19,f26,f28,f46,f49,f5,f7,f9,hh6]
        ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f22,f26,f28,f49,f5,f9,hh6]
    ·linarith only[f2,f22,f26,hh2]
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (7) with hh3|hh3
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·linarith only[f0,f19,f2,f44,f8,hh2,hh3,hh5]
      ·linarith only[bad,f0,f10,f13,f15,f2,f20,f27,f37,f5,f6,f9,hh0,hh2,hh5]
     ·linarith only[f0,f2,f20,f44,f7,hh2,hh3]
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge (a+y+ρ-2*τ) (2) with hh5|hh5
      ·linarith only[f1,f19,f20,f44,hh3,hh5]
      ·rcases lt_or_ge t (2) with hh6|hh6
       ·linarith only[bad,f0,f1,f10,f13,f15,f20,f27,f38,f4,f6,f8,f9,hh5,hh6]
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·linarith only[f36,hh6,hh7]
        ·rcases lt_or_ge t (3) with hh8|hh8
         ·linarith only[bad,f10,f13,f15,f20,f22,f27,f37,f4,f6,f9,hh7,hh8]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh9|hh9
          ·linarith only[bad,f10,f15,f2,f20,f22,f27,f38,f4,f6,f9,hh8,hh9]
          ·linarith only[bad,f10,f13,f15,f19,f2,f20,f22,f27,f38,f4,f9,hh9]
     ·rcases f21 with f21|f21|f21|f21
      ·linarith only[f20,f21]
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·linarith only[f11,f20,hh6]
       ·rcases f26 with f26|f26
        ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
         ·linarith only[f20,f48]
         ·linarith only[f13,f20,f48,f6,f7]
         ·linarith only[f19,f20,f44,f48,hh3]
         ·linarith only[f48,hh3]
         ·linarith only[f13,f19,f20,f45,f48,f6,f7]
         ·linarith only[f1,f13,f19,f20,f44,f46,f48,f6,f7,hh3]
         ·linarith only[bad,f0,f1,f10,f11,f15,f19,f2,f26,f38,f48,f5,f6,f9,hh2,hh6]
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·linarith only[f20,f49]
          ·linarith only[f13,f20,f49,f6,f7]
          ·linarith only[f19,f20,f44,f49,hh3]
          ·linarith only[f49,hh3]
          ·linarith only[f13,f19,f20,f45,f49,f6,f7]
          ·linarith only[f1,f13,f19,f20,f44,f46,f49,f6,f7,hh3]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f26,f38,f49,f5,f9,hh6]
          ·rcases lt_or_ge t (1) with hh10|hh10
           ·linarith only[f13,f20,f6,f7,hh10]
           ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh11|hh11
            ·linarith only[bad,f0,f1,f10,f16,f19,f2,f26,f43,f48,f49,f5,f6,f9,hh10,hh11,hh2]
            ·linarith only[bad,f0,f1,f10,f11,f15,f19,f2,f26,f39,f43,f49,f5,f6,f9,hh11,hh2,hh6]
          ·linarith only[bad,f0,f1,f10,f11,f15,f2,f21,f26,f44,f49,f5,f6,f9,hh2,hh3,hh6]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f26,f45,f49,f5,f9,hh6]
          ·linarith only[bad,f10,f11,f13,f15,f19,f21,f26,f46,f49,f5,f7,f9,hh6]
          ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f26,f49,f5,f9,hh6]
        ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
         ·linarith only[f11,f48,hh6]
         ·linarith only[f13,f20,f26,f48,f6]
         ·linarith only[f0,f2,f20,f26,f48,hh2]
         ·linarith only[f48,hh3]
         ·linarith only[f13,f19,f20,f26,f45,f48,f6]
         ·linarith only[f0,f1,f13,f20,f21,f26,f44,f46,f48,f6,hh3]
         ·rcases lt_or_ge (3*a+1) (5) with hh12|hh12
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh13|hh13
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·linarith only[f1,f20,f35,f44,f49,hh13,hh3]
            ·linarith only[f13,f20,f26,f49,f6]
            ·linarith only[f0,f2,f20,f26,f49,hh2]
            ·linarith only[f49,hh3]
            ·linarith only[f0,f1,f13,f20,f21,f26,f35,f45,f49,f6,hh13]
            ·linarith only[f0,f1,f13,f20,f21,f26,f44,f46,f49,f6,hh3]
            ·linarith only[f35,f49,hh13]
            ·linarith only[bad,f0,f1,f10,f16,f19,f2,f27,f35,f4,f43,f48,f49,f5,f6,f9,hh13,hh2]
            ·linarith only[bad,f0,f1,f10,f15,f2,f20,f21,f26,f27,f35,f44,f49,f5,f6,f9,hh13,hh2]
            ·linarith only[bad,f0,f1,f10,f15,f2,f21,f26,f27,f35,f44,f45,f49,f5,f9,hh13,hh2,hh3]
            ·linarith only[bad,f0,f1,f10,f15,f2,f21,f26,f27,f35,f44,f46,f49,f5,f9,hh13,hh2,hh3]
            ·linarith only[bad,f0,f1,f10,f16,f19,f2,f21,f27,f35,f4,f48,f49,f6,f9,hh13,hh2]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f35,f38,f4,f43,f9,hh12,hh13,hh6]
          ·rcases lt_or_ge a (2) with hh13|hh13
           ·linarith only[f43,hh12,hh13]
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·linarith only[f20,f49]
            ·linarith only[f13,f20,f49,f6,hh13]
            ·linarith only[f0,f20,f22,f49,hh13]
            ·linarith only[f49,hh3]
            ·linarith only[f13,f19,f20,f45,f49,f6,hh13]
            ·linarith only[f0,f1,f13,f20,f21,f46,f49,f6,hh13]
            ·rcases lt_or_ge a (3) with hh15|hh15
             ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f38,f4,f49,f9,hh15,hh6]
             ·linarith only[bad,f10,f13,f15,f16,f20,f21,f27,f38,f4,f9,hh15]
            ·linarith only[bad,f0,f1,f10,f11,f15,f19,f2,f21,f27,f4,f43,f49,f6,f9,hh13,hh2,hh6]
            ·linarith only[bad,f0,f1,f10,f11,f15,f2,f20,f21,f27,f4,f44,f49,f6,f9,hh13,hh2,hh6]
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f27,f4,f45,f49,f9,hh13,hh6]
            ·linarith only[bad,f10,f11,f13,f15,f19,f21,f27,f4,f46,f49,f9,hh13,hh6]
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f27,f4,f49,f9,hh13,hh6]
         ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (1) with hh9|hh9
          ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (12) with hh10|hh10
           ·linarith only[f0,f1,f11,f20,f21,f26,f40,f42,f44,f48,f6,hh10,hh6,hh9]
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·linarith only[f20,f49]
            ·linarith only[f13,f20,f26,f49,f6]
            ·linarith only[f19,f20,f44,f49,hh10]
            ·linarith only[f49,hh10]
            ·linarith only[bad,f0,f10,f13,f15,f19,f20,f27,f38,f44,f45,f49,f5,f6,f9,hh10]
            ·linarith only[f1,f13,f19,f20,f26,f44,f46,f49,f6,hh10]
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f38,f4,f40,f42,f48,f49,f6,f9,hh6,hh9]
            ·rcases lt_or_ge (t/2) (1) with hh12|hh12
             ·rcases lt_or_ge (τ) (3) with ht0|ht0
              ·linarith only[bad,f10,f13,f16,f19,f27,f4,f42,f48,f49,f6,f9,hh10,hh9,ht0]
              ·linarith only[bad,f10,f16,f19,f21,f26,f27,f36,f49,f5,f6,f9,hh12,ht0]
             ·linarith only[bad,f0,f10,f16,f19,f2,f27,f36,f4,f40,f42,f43,f44,f48,f49,f5,f6,f9,hh10,hh12,hh2,hh9]
            ·linarith only[bad,f0,f1,f10,f15,f16,f19,f21,f27,f4,f40,f42,f48,f49,f5,f6,f9,hh10,hh9]
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f21,f27,f4,f44,f45,f49,f9,hh10,hh6]
            ·linarith only[bad,f0,f10,f11,f13,f15,f19,f21,f27,f4,f44,f46,f49,f9,hh10,hh6]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with g0|g0
             ·linarith only[bad,f10,f13,f16,f20,f21,f26,f27,f4,f48,f49,f6,f9,g0]
             ·linarith only[bad,f10,f11,f13,f15,f19,f27,f39,f4,f42,f49,f6,f9,g0,hh6,hh9]
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f27,f38,f39,f4,f40,f42,f6,f9,hh10,hh6,hh9]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[f36,hh10,hh11]
            ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
             ·linarith only[f11,f49,hh6]
             ·linarith only[f49,hh10]
             ·linarith only[f0,f2,f20,f26,f49,hh2]
             ·linarith only[f49,hh3]
             ·linarith only[f19,f20,f45,f49,hh10]
             ·linarith only[f0,f1,f2,f20,f26,f46,f49,hh10,hh2]
             ·linarith only[bad,f0,f1,f10,f11,f15,f19,f21,f27,f37,f38,f4,f49,f6,f9,hh11,hh6]
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh13|hh13
              ·linarith only[bad,f0,f1,f10,f16,f19,f2,f27,f35,f4,f43,f49,f5,f6,f9,hh10,hh13,hh2]
              ·linarith only[bad,f0,f1,f10,f11,f15,f19,f21,f27,f35,f4,f43,f49,f6,f9,hh10,hh13,hh6]
             ·linarith only[bad,f0,f1,f10,f11,f15,f2,f21,f27,f4,f44,f49,f5,f6,f9,hh10,hh2,hh6]
             ·linarith only[bad,f0,f1,f10,f11,f15,f19,f21,f27,f4,f45,f49,f5,f6,f9,hh10,hh6]
             ·linarith only[bad,f10,f11,f15,f19,f2,f21,f27,f46,f49,f5,f6,f9,hh10,hh2,hh6]
             ·linarith only[bad,f0,f1,f10,f11,f15,f19,f2,f21,f27,f4,f49,f6,f9,hh10,hh2,hh6]
      ·linarith only[bad,f10,f13,f15,f20,f21,f27,f38,f4,f5,f9]
      ·linarith only[bad,f0,f10,f13,f15,f20,f21,f27,f38,f44,f5,f9,hh3]

private theorem rowSecond68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))-3568487:=by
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))-3568487) := by clear * - bad64;omega
 rcases lt_or_ge t (1) with hh0|hh0
 ·linarith only[f13,f19,f22,f6,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f14,f15,f20,f22,f27,f4,f6,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (8) with hh3|hh3
    ·linarith only[f0,f1,f11,f14,f22,f35,hh0,hh2,hh3]
    ·rcases lt_or_ge ρ (2) with hh4|hh4
     ·linarith only[f0,f11,f14,f22,hh2,hh4]
     ·rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38
      ·linarith only[bad,f0,f1,f10,f13,f15,f19,f27,f35,f38,f4,f6,f9,hh3,hh4]
      ·linarith only[f38,hh0]
      ·linarith only[bad,f0,f1,f10,f15,f19,f27,f35,f38,f4,f5,f6,f9,hh3,hh4]
      ·linarith only[bad,f0,f1,f10,f14,f15,f20,f22,f27,f33,f35,f38,f5,f6,f9,hh3]
      ·linarith only[bad,f0,f1,f10,f13,f15,f19,f27,f34,f35,f38,f4,f6,f9,hh3,hh4]
      ·linarith only[f38,hh3]
      ·linarith only[bad,f0,f1,f10,f13,f16,f19,f22,f27,f38,f5,f9,hh4]
      ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f22,f32,f38,f5,f6,f9,hh4]
      ·linarith only[bad,f0,f1,f10,f13,f14,f16,f20,f22,f33,f38,f5,f6,f9,hh4]
      ·linarith only[bad,f0,f1,f10,f13,f15,f19,f34,f35,f38,f4,f5,f6,f9,hh3,hh4]
      ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f35,f38,f5,f6,f9,hh3,hh4]
      ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f22,f38,f5,f9,hh4]

private theorem rowSecond68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+33273*(i)+104175*(m)-977736*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge (t/2) (0) with hh0|hh0
 ·linarith only[f13,f19,f34,f6,f7,hh0]
 ·rcases f22 with f22|f22
  ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh2|hh2
   ·linarith only[bad,f0,f10,f13,f15,f19,f22,f35,f42,f5,f6,f7,f9,hh0,hh2]
   ·rcases lt_or_ge a (2) with hh3|hh3
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·linarith only[f0,f12,f14,f8,hh3,hh5]
      ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (1) with hh6|hh6
       ·linarith only[f0,f1,f13,f14,f42,f44,f6,f7,f8,hh2,hh6]
       ·rcases f20 with f20|f20
        ·linarith only[bad,f0,f1,f10,f12,f13,f15,f19,f20,f35,f44,f5,f6,f9,hh0,hh5,hh6]
        ·rcases lt_or_ge (a%2) (1) with hh8|hh8
         ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh10|hh10
           ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
            ·linarith only[f1,f19,f33,f42,f47,hh10,hh2]
            ·linarith only[f13,f19,f47,f6,f7]
            ·linarith only[f1,f33,f42,f47,hh10,hh2]
            ·linarith only[f47,hh2]
            ·linarith only[f43,f44,f47,hh6,hh9]
            ·linarith only[f47,hh6]
            ·linarith only[f33,f47,hh10]
            ·rcases lt_or_ge (τ/2) (1) with hh12|hh12
             ·linarith only[f1,f11,f19,f33,f42,hh10,hh12,hh2]
             ·rcases lt_or_ge φ (2) with hh14|hh14
              ·linarith only[bad,f0,f1,f10,f11,f14,f15,f20,f41,f47,f5,f6,f7,f9,hh12,hh14]
              ·rcases lt_or_ge t (1) with hh15|hh15
               ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh16|hh16
                ·linarith only[f0,f11,f19,f22,f42,f7,hh12,hh16]
                ·rcases lt_or_ge τ (3) with hh17|hh17
                 ·linarith only[bad,f0,f1,f10,f13,f16,f20,f41,f42,f47,f6,f9,hh15,hh16,hh17,hh8]
                 ·linarith only[bad,f0,f1,f10,f13,f14,f16,f20,f41,f47,f5,f6,f9,hh17,hh8]
               ·linarith only[bad,f10,f15,f16,f20,f22,f3,f6,f9,hh14,hh15,hh4,hh8]
            ·linarith only[bad,f0,f1,f10,f13,f14,f15,f22,f33,f42,f47,f5,f6,f9,hh10,hh8]
            ·linarith only[bad,f0,f1,f10,f13,f14,f15,f22,f33,f42,f43,f47,f5,f9,hh10,hh2]
            ·linarith only[bad,f0,f1,f10,f13,f14,f15,f22,f33,f42,f44,f47,f5,f9,hh10,hh2]
            ·linarith only[bad,f0,f1,f10,f13,f15,f20,f22,f3,f33,f47,f9,hh10,hh4,hh8]
           ·linarith only[f33,hh10,hh9]
          ·linarith only[bad,f0,f1,f10,f15,f20,f3,f35,f42,f44,f6,f9,hh0,hh2,hh4,hh6,hh8,hh9]
         ·rcases lt_or_ge t (1) with hh9|hh9
          ·linarith only[f13,f19,f5,f6,hh8,hh9]
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh10|hh10
           ·linarith only[f2,f20,f22,f5,hh10,hh8]
           ·rcases lt_or_ge τ (1) with hh11|hh11
            ·linarith only[bad,f0,f10,f12,f15,f2,f20,f36,f4,f6,f9,hh10,hh11,hh5,hh9]
            ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
             ·linarith only[f47,hh11]
             ·linarith only[f47,hh9]
             ·linarith only[f0,f2,f47,f5,hh10,hh11,hh8]
             ·linarith only[f47,hh2]
             ·linarith only[f20,f43,f47,hh11,hh9]
             ·linarith only[f47,hh6]
             ·linarith only[bad,f0,f1,f10,f15,f20,f36,f4,f47,f6,f9,hh11,hh3,hh9]
             ·linarith only[bad,f0,f1,f10,f15,f2,f20,f4,f41,f47,f6,f9,hh10,hh11,hh3,hh9]
             ·linarith only[bad,f0,f1,f10,f15,f2,f20,f4,f42,f47,f6,f9,hh10,hh11,hh3,hh9]
             ·linarith only[bad,f0,f1,f10,f15,f2,f20,f4,f43,f47,f6,f9,hh10,hh11,hh3,hh9]
             ·linarith only[bad,f10,f15,f2,f20,f4,f44,f47,f6,f9,hh10,hh11,hh3,hh9]
             ·linarith only[bad,f0,f1,f10,f15,f2,f20,f4,f47,f6,f9,hh10,hh11,hh3,hh9]
     ·linarith only[f3,f4,hh3,hh4]
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·linarith only[f3,f4,hh3,hh4]
     ·rcases lt_or_ge (t+4*τ-y) (1) with hh5|hh5
      ·linarith only[f13,f19,f43,f6,f8,hh3,hh5]
      ·rcases f30 with f30|f30|f30
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
        ·linarith only[f2,f30,hh7]
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (8) with hh8|hh8
         ·rcases f28 with f28|f28|f28|f28|f28
          ·linarith only[f0,f19,f2,f28,f42,hh3,hh7,hh8]
          ·linarith only[bad,f0,f10,f13,f15,f19,f2,f28,f3,f36,f42,f9,hh4,hh7,hh8]
          ·linarith only[bad,f0,f10,f13,f15,f19,f28,f3,f36,f42,f9,hh3,hh4,hh8]
          ·linarith only[f2,f28,hh7]
          ·linarith only[bad,f0,f10,f15,f19,f2,f28,f3,f36,f42,f9,hh3,hh4,hh7,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (2) with hh9|hh9
          ·rcases lt_or_ge (t+4*τ-y) (2) with hh11|hh11
           ·linarith only[bad,f0,f1,f10,f13,f15,f2,f3,f36,f37,f42,f43,f6,f9,hh11,hh4,hh7,hh8,hh9]
           ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (4) with hh12|hh12
            ·linarith only[f1,f13,f42,f43,f44,f6,hh11,hh12,hh3,hh8]
            ·rcases f31 with f31|f31|f31
             ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
              ·linarith only[bad,f0,f1,f10,f15,f19,f3,f31,f36,f42,f44,f47,f6,f9,hh12,hh4,hh8]
              ·linarith only[f13,f19,f47,f6,hh3]
              ·linarith only[bad,f0,f1,f10,f15,f3,f31,f36,f4,f42,f44,f47,f6,f9,hh12,hh4,hh8]
              ·linarith only[f47,hh8]
              ·linarith only[f47,hh11]
              ·linarith only[f47,hh12]
              ·rcases lt_or_ge (ρ/2) (0) with hh15|hh15
               ·linarith only[bad,f0,f1,f10,f12,f15,f19,f22,f31,f36,f4,f47,f9,hh15]
               ·rcases lt_or_ge (8*a+20*ρ-8*τ) (10) with hh16|hh16
                ·linarith only[bad,f0,f1,f10,f12,f15,f19,f3,f31,f36,f47,f9,hh15,hh16,hh4]
                ·rcases f20 with f20|f20
                 ·linarith only[bad,f10,f13,f15,f19,f20,f3,f31,f36,f9,hh16,hh4]
                 ·rcases lt_or_ge (τ/2) (1) with hh18|hh18
                  ·linarith only[bad,f10,f11,f13,f15,f19,f3,f31,f36,f9,hh16,hh18,hh4]
                  ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f31,f36,f4,f47,f9,hh18]
              ·linarith only[bad,f0,f1,f10,f15,f19,f2,f3,f31,f36,f41,f47,f6,f9,hh3,hh4,hh7]
              ·linarith only[bad,f0,f1,f10,f15,f2,f3,f31,f36,f4,f42,f47,f6,f9,hh4,hh7,hh8]
              ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f31,f36,f43,f44,f47,f6,f9,hh12,hh4]
              ·linarith only[bad,f0,f1,f10,f15,f3,f31,f36,f4,f42,f44,f47,f6,f9,hh12,hh4,hh8]
              ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f31,f36,f4,f47,f9,hh4]
             ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f31,f36,f37,f44,f6,f9,hh12,hh4,hh9]
             ·linarith only[bad,f0,f1,f10,f13,f15,f3,f31,f36,f37,f4,f43,f6,f9,hh11,hh4,hh9]
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·linarith only[bad,f0,f1,f10,f13,f15,f3,f36,f37,f4,f43,f6,f9,hh10,hh4,hh5,hh9]
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·linarith only[f34,hh10,hh11]
            ·rcases f31 with f31|f31|f31
             ·linarith only[bad,f0,f1,f10,f15,f16,f19,f2,f31,f36,f37,f4,f6,f9,hh7,hh9]
             ·rcases lt_or_ge y (1) with hh13|hh13
              ·linarith only[bad,f10,f13,f15,f22,f31,f35,f36,f4,f6,f9,hh11,hh13]
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (4) with hh15|hh15
               ·rcases lt_or_ge ρ (-1) with hh16|hh16
                ·linarith only[f0,f1,f13,f2,f31,f37,f6,hh13,hh15,hh16,hh7]
                ·linarith only[bad,f0,f10,f13,f15,f19,f2,f31,f35,f4,f6,f9,hh11,hh16,hh7]
               ·rcases lt_or_ge t (4) with hh16|hh16
                ·linarith only[bad,f0,f1,f10,f13,f15,f19,f36,f37,f4,f6,f8,f9,hh15,hh16]
                ·rcases lt_or_ge (t/2) (2) with hh17|hh17
                 ·linarith only[f34,hh16,hh17]
                 ·linarith only[bad,f10,f13,f15,f19,f22,f31,f35,f36,f4,f6,f9,hh17]
             ·linarith only[bad,f10,f13,f15,f19,f2,f31,f35,f4,f6,f8,f9,hh11,hh7]
       ·rcases f20 with f20|f20
        ·linarith only[f20,f30]
        ·rcases f31 with f31|f31|f31
         ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
          ·linarith only[f30,f47]
          ·linarith only[f13,f19,f47,f6,hh3]
          ·linarith only[f0,f14,f30,f47,hh3]
          ·linarith only[f47,hh2]
          ·linarith only[f47,hh5]
          ·linarith only[f0,f1,f13,f19,f30,f31,f44,f47,f6,hh3]
          ·rcases lt_or_ge (τ/2) (1) with hh10|hh10
           ·linarith only[f11,f30,hh10]
           ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f31,f36,f4,f47,f9,hh10]
          ·linarith only[bad,f0,f1,f10,f15,f20,f22,f3,f30,f31,f41,f47,f6,f9,hh3,hh4]
          ·linarith only[bad,f0,f1,f10,f15,f19,f22,f3,f30,f31,f42,f47,f6,f9,hh3,hh4]
          ·linarith only[bad,f0,f1,f10,f13,f15,f20,f3,f30,f31,f4,f43,f47,f9,hh4]
          ·linarith only[bad,f10,f13,f15,f19,f3,f30,f31,f44,f47,f9,hh3,hh4]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f30,f31,f4,f47,f9,hh4]
         ·linarith only[bad,f10,f13,f15,f20,f3,f30,f31,f36,f4,f9,hh4]
         ·linarith only[bad,f10,f13,f15,f20,f3,f30,f31,f36,f9,hh3,hh4]
       ·linarith only[f30,hh3]
  ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2
   ·linarith only[bad,f0,f10,f12,f14,f15,f16,f19,f22,f36,f4,f9,hh2]
   ·rcases lt_or_ge (t+4*τ-y) (0) with hh3|hh3
    ·linarith only[f13,f19,f43,f6,f7,f8,hh3]
    ·rcases f20 with f20|f20
     ·linarith only[bad,f0,f10,f12,f14,f15,f20,f22,f35,f43,f5,f6,f9,hh0,hh2,hh3]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[bad,f0,f10,f11,f12,f14,f15,f20,f22,f35,f5,f6,f9,hh0,hh2,hh5]
      ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
       ·linarith only[f11,f47,hh5]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f0,f11,f14,f47,f7,hh5]
       ·linarith only[f0,f11,f14,f19,f42,f47,f7,hh5]
       ·linarith only[f11,f13,f20,f43,f47,f6,f7,hh5]
       ·linarith only[f0,f1,f11,f13,f14,f19,f44,f47,f6,f7,hh5]
       ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f22,f36,f4,f47,f9,hh5]
       ·rcases lt_or_ge (excess65 2 τ) (1) with hh8|hh8
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9
         ·linarith only[f0,f1,f14,f16,f19,f33,f7,hh8,hh9]
         ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f22,f33,f4,f41,f47,f6,f9,hh5,hh9]
        ·linarith only[bad,f0,f1,f10,f11,f13,f14,f20,f22,f41,f47,f5,f6,f9,hh5,hh8]
       ·linarith only[bad,f10,f11,f14,f15,f19,f22,f4,f47,f5,f6,f9,hh5]
       ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f22,f4,f43,f47,f5,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f14,f15,f20,f22,f44,f47,f5,f9,hh5]
       ·rcases f24 with f24|f24|f24|f24
        ·linarith only[f11,f24,hh5]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·linarith only[bad,f0,f1,f10,f13,f16,f19,f22,f24,f33,f47,f5,f9,hh8]
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·linarith only[bad,f0,f1,f10,f11,f15,f20,f22,f24,f4,f47,f9,hh5,hh9]
          ·linarith only[bad,f0,f1,f10,f13,f15,f16,f20,f33,f47,f5,f9,hh8,hh9]
        ·linarith only[bad,f0,f1,f10,f11,f13,f15,f20,f22,f24,f47,f5,f9,hh5]
        ·linarith only[bad,f0,f1,f10,f14,f15,f16,f22,f24,f36,f4,f47,f9]

theorem certSecond68 {j:ℕ} (lev:j=1) :
 CheckTape68 ⟨332813,1337572,-76,139656,-1544967,1545027,970909⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowSecond68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowSecond68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowSecond68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowSecond68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowSecond68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
