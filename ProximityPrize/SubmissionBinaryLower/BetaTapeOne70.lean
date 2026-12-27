import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowOne68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+6401612:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+6401612) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases f19 with f19|f19
  ·linarith only[f19,f21]
  ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
   ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh4|hh4
    ·linarith only[f0,f1,f11,f14,f19,f7,hh3,hh4]
    ·rcases f22 with f22|f22|f22
     ·linarith only[f21,f22]
     ·linarith only[bad,f10,f13,f15,f16,f19,f22,f4,f5,f9]
     ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
      ·linarith only[bad,f0,f10,f12,f14,f15,f16,f19,f22,f4,f9,hh6]
      ·linarith only[bad,f0,f1,f10,f12,f13,f15,f16,f18,f5,f9,hh4,hh6]
   ·rcases f20 with f20|f20|f20|f20
    ·linarith only[f20,f21]
    ·linarith only[bad,f10,f11,f13,f16,f19,f20,f5,f7,f9,hh3]
    ·linarith only[bad,f10,f11,f13,f15,f19,f20,f4,f5,f9,hh3]
    ·linarith only[bad,f10,f11,f13,f16,f19,f20,f4,f5,f9,hh3]
 ·rcases f19 with f19|f19
  ·linarith only[bad,f10,f13,f15,f18,f19,f21,f4,f5,f9]
  ·rcases f22 with f22|f22|f22
   ·linarith only[f19,f22]
   ·linarith only[bad,f10,f13,f15,f16,f19,f22,f4,f5,f9]
   ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
    ·linarith only[bad,f0,f10,f12,f15,f19,f21,f22,f4,f9,hh4]
    ·rcases lt_or_ge (τ) (2) with ht0|ht0
     ·linarith only[bad,f10,f12,f13,f16,f19,f5,f7,f9,hh4,ht0]
     ·linarith only[bad,f10,f13,f14,f16,f19,f22,f5,f9,ht0]

private theorem rowOne68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+3075233:=by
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
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+3075233) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
  ·linarith only[f2,f25,hh2]
  ·rcases f21 with f21|f21
   ·rcases f19 with f19|f19
    ·linarith only[f19,f21]
    ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
     ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh6|hh6
      ·linarith only[f0,f1,f11,f19,f2,f7,hh2,hh5,hh6]
      ·rcases f20 with f20|f20|f20|f20
       ·linarith only[f20,f21]
       ·rcases lt_or_ge (a/2) (1) with hh8|hh8
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·linarith only[bad,f0,f1,f10,f13,f15,f18,f21,f5,f6,f9,hh6,hh9]
         ·linarith only[bad,f0,f1,f10,f15,f18,f21,f3,f4,f6,f9,hh6,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f16,f19,f20,f3,f4,f9,hh8]
       ·linarith only[bad,f10,f13,f15,f19,f20,f21,f4,f5,f9]
       ·linarith only[bad,f10,f13,f15,f19,f20,f21,f4,f5,f9]
     ·rcases f17 with f17|f17|f17
      ·linarith only[f11,f17,hh5]
      ·rcases f22 with f22|f22|f22
       ·linarith only[f17,f22]
       ·linarith only[bad,f10,f13,f16,f17,f19,f22,f4,f5,f9]
       ·rcases lt_or_ge (a/2) (1) with hh8|hh8
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·linarith only[bad,f10,f13,f16,f17,f19,f2,f5,f6,f9,hh2,hh9]
         ·linarith only[bad,f10,f16,f17,f18,f2,f3,f4,f6,f9,hh2,hh8,hh9]
        ·linarith only[bad,f10,f13,f16,f17,f19,f22,f3,f4,f9,hh8]
      ·rcases f20 with f20|f20|f20|f20
       ·linarith only[f20,f21]
       ·linarith only[bad,f10,f11,f13,f17,f19,f2,f20,f5,f9,hh2,hh5]
       ·linarith only[bad,f10,f11,f13,f17,f19,f20,f4,f5,f9,hh5]
       ·linarith only[bad,f10,f11,f13,f17,f19,f20,f4,f9,hh2,hh5]
   ·rcases lt_or_ge (a/2) (4) with hh4|hh4
    ·rcases f26 with f26|f26|f26|f26|f26|f26|f26
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh6|hh6
      ·linarith only[f2,f26,hh6]
      ·rcases f19 with f19|f19
       ·linarith only[bad,f10,f13,f15,f18,f19,f2,f3,f4,f9,hh4,hh6]
       ·rcases lt_or_ge t (1) with hh8|hh8
        ·linarith only[bad,f10,f13,f15,f16,f19,f2,f5,f6,f9,hh6,hh8]
        ·rcases f22 with f22|f22|f22
         ·linarith only[f19,f22]
         ·rcases lt_or_ge (ρ) (0) with ht0|ht0
          ·linarith only[bad,f10,f13,f15,f16,f19,f22,f4,f9,ht0]
          ·linarith only[bad,f10,f13,f16,f18,f22,f4,f6,f9,hh8,ht0]
         ·rcases lt_or_ge (a/2) (1) with hh10|hh10
          ·linarith only[bad,f10,f15,f16,f18,f2,f3,f4,f6,f9,hh10,hh6,hh8]
          ·linarith only[bad,f10,f13,f15,f16,f2,f22,f3,f6,f9,hh10,hh6,hh8]
     ·linarith only[f2,f26,hh2]
     ·rcases f19 with f19|f19
      ·linarith only[f19,f26]
      ·rcases lt_or_ge t (1) with hh7|hh7
       ·rcases lt_or_ge ρ (1) with hh8|hh8
        ·linarith only[f0,f13,f19,f2,f26,f6,hh2,hh7,hh8]
        ·linarith only[bad,f0,f10,f13,f16,f19,f2,f5,f6,f9,hh2,hh7,hh8]
       ·rcases f22 with f22|f22|f22
        ·linarith only[f22,f26]
        ·rcases lt_or_ge (ρ) (0) with ht0|ht0
         ·linarith only[bad,f10,f13,f15,f16,f19,f22,f4,f9,ht0]
         ·linarith only[bad,f10,f13,f16,f18,f22,f4,f6,f9,hh7,ht0]
        ·rcases lt_or_ge ρ (0) with hh9|hh9
         ·linarith only[bad,f0,f10,f15,f16,f19,f2,f22,f4,f9,hh2,hh9]
         ·rcases f17 with f17|f17|f17
          ·linarith only[bad,f0,f10,f16,f17,f18,f2,f5,f6,f9,hh2,hh7,hh9]
          ·rcases lt_or_ge a (2) with hh11|hh11
           ·linarith only[bad,f10,f16,f17,f18,f2,f4,f6,f9,hh11,hh2,hh7]
           ·linarith only[bad,f10,f16,f17,f18,f22,f4,f6,f9,hh11,hh7]
          ·linarith only[bad,f0,f10,f17,f18,f2,f22,f4,f6,f9,hh2,hh7,hh9]
     ·linarith only[f26,f8]
     ·linarith only[f26,f3,f4,hh4]
     ·rcases lt_or_ge ρ (-2) with hh6|hh6
      ·linarith only[f0,f2,f26,f8,hh2,hh6]
      ·rcases lt_or_ge a (5) with hh8|hh8
       ·rcases lt_or_ge ρ (-1) with hh9|hh9
        ·linarith only[f0,f2,f8,hh2,hh8,hh9]
        ·rcases lt_or_ge t (1) with hh10|hh10
         ·rcases lt_or_ge ρ (0) with hh11|hh11
          ·linarith only[f0,f13,f18,f2,f6,f8,hh10,hh11,hh2]
          ·rcases f19 with f19|f19
           ·linarith only[bad,f0,f10,f13,f15,f18,f19,f5,f7,f9,hh11]
           ·rcases lt_or_ge ρ (1) with hh13|hh13
            ·linarith only[f0,f13,f19,f2,f6,hh10,hh13,hh2]
            ·linarith only[bad,f0,f10,f13,f16,f19,f2,f5,f6,f9,hh10,hh13,hh2]
         ·rcases f19 with f19|f19
          ·linarith only[bad,f0,f10,f15,f19,f2,f4,f6,f9,hh10,hh2,hh9]
          ·rcases f22 with f22|f22|f22
           ·linarith only[f19,f22]
           ·rcases lt_or_ge (ρ) (0) with ht0|ht0
            ·linarith only[bad,f10,f13,f15,f16,f19,f22,f4,f9,ht0]
            ·linarith only[bad,f10,f13,f16,f18,f22,f4,f6,f9,hh10,ht0]
           ·rcases lt_or_ge ρ (0) with hh13|hh13
            ·linarith only[bad,f0,f10,f15,f16,f19,f2,f22,f4,f9,hh13,hh2]
            ·rcases f17 with f17|f17|f17
             ·linarith only[bad,f0,f10,f16,f17,f18,f2,f5,f6,f9,hh10,hh13,hh2]
             ·rcases lt_or_ge a (2) with hh15|hh15
              ·linarith only[bad,f10,f16,f17,f18,f2,f4,f6,f9,hh10,hh15,hh2]
              ·linarith only[bad,f10,f13,f16,f17,f19,f22,f4,f9,hh15]
             ·linarith only[bad,f0,f10,f17,f18,f2,f22,f4,f6,f9,hh10,hh13,hh2]
       ·rcases f22 with f22|f22|f22
        ·linarith only[bad,f0,f10,f13,f15,f18,f22,f4,f9,hh6,hh8]
        ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh8]
        ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh8]
     ·linarith only[bad,f10,f15,f16,f18,f21,f25,f26,f4,f9]
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh5|hh5
     ·linarith only[f2,f21,f3,f4,hh4,hh5]
     ·rcases f22 with f22|f22|f22
      ·linarith only[bad,f10,f13,f15,f18,f2,f21,f22,f4,f9,hh5]
      ·linarith only[bad,f10,f13,f15,f16,f18,f22,f3,f4,f9,hh4]
      ·linarith only[bad,f10,f13,f15,f16,f18,f22,f3,f4,f9,hh4]
 ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]

private theorem rowOne68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))-248618*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))-248618*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19
  ·linarith only[bad,f10,f13,f14,f15,f18,f19,f25,f5,f9]
  ·rcases f20 with f20|f20|f20|f20
   ·linarith only[f19,f20]
   ·rcases lt_or_ge ρ (1) with hh4|hh4
    ·linarith only[f0,f14,f19,f25,hh4]
    ·linarith only[bad,f0,f10,f13,f16,f19,f20,f25,f5,f7,f9,hh4]
   ·linarith only[bad,f10,f13,f15,f19,f20,f25,f5,f9]
   ·linarith only[bad,f10,f13,f15,f19,f20,f25,f5,f7,f9]
 ·rcases f23 with f23|f23
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh3|hh3
   ·linarith only[f2,f23,f25,hh3]
   ·rcases f19 with f19|f19
    ·rcases lt_or_ge (a/2) (2) with hh6|hh6
     ·linarith only[bad,f10,f13,f15,f18,f19,f2,f26,f3,f4,f9,hh3,hh6]
     ·linarith only[bad,f10,f13,f15,f18,f19,f23,f26,f3,f4,f9,hh6]
    ·rcases f20 with f20|f20|f20|f20
     ·linarith only[f19,f20]
     ·linarith only[bad,f10,f13,f15,f16,f19,f20,f25,f26,f5,f9]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,f4,f5,f9]
     ·linarith only[bad,f10,f13,f15,f19,f20,f25,f26,f4,f9]
  ·rcases lt_or_ge (ρ) (1) with g0|g0
   ·linarith only[bad,f10,f14,f15,f16,f18,f23,f26,f4,f9,g0]
   ·linarith only[bad,f10,f13,f16,f18,f23,f25,f26,f4,f9,g0]

private theorem rowOne68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))-3568487:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))-3568487) := by clear * - bad64;omega
 rcases f19 with f19|f19
 ·linarith only[bad,f10,f13,f14,f15,f18,f19,f21,f4,f9]
 ·rcases lt_or_ge ρ (1) with hh1|hh1
  ·linarith only[f0,f14,f19,f21,hh1]
  ·rcases f17 with f17|f17|f17
   ·linarith only[bad,f0,f10,f13,f16,f17,f19,f21,f5,f9,hh1]
   ·rcases lt_or_ge ρ (2) with hh3|hh3
    ·linarith only[f0,f14,f17,f21,hh3]
    ·linarith only[bad,f0,f10,f13,f14,f16,f19,f4,f5,f9,hh3]
   ·linarith only[bad,f0,f10,f13,f14,f17,f19,f4,f5,f9,hh1]

private theorem rowOne68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(334282*((8*a+20*ρ-8*τ))+1362668*(H)-36924*(a)+22076*(y)-1426136*(τ)+1961892*((excess65 1 τ))+33273*(i)+104175*(m)-977736*((a%2))+0) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases lt_or_ge a (1) with hh2|hh2
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
   ·rcases lt_or_ge τ (1) with hh5|hh5
    ·linarith only[f0,f1,f18,f21,f7,hh4,hh5]
    ·rcases lt_or_ge ρ (1) with hh6|hh6
     ·linarith only[f0,f14,hh2,hh5,hh6]
     ·rcases f17 with f17|f17|f17
      ·linarith only[bad,f0,f10,f13,f16,f17,f18,f5,f7,f9,hh6]
      ·rcases lt_or_ge (ρ/2) (1) with hh9|hh9
       ·linarith only[f0,f12,f14,f17,hh2,hh9]
       ·linarith only[bad,f0,f10,f12,f13,f14,f16,f21,f5,f9,hh2,hh9]
      ·linarith only[bad,f0,f10,f13,f14,f17,f21,f5,f9,hh2,hh6]
   ·rcases f19 with f19|f19
    ·linarith only[bad,f10,f13,f14,f15,f19,f21,f5,f9,hh2]
    ·linarith only[bad,f0,f1,f10,f13,f14,f15,f19,f5,f9,hh2,hh4]
  ·rcases lt_or_ge t (1) with hh3|hh3
   ·linarith only[f13,f18,f6,hh2,hh3]
   ·rcases f29 with f29|f29|f29
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh5|hh5
     ·linarith only[f2,f29,hh5]
     ·rcases f19 with f19|f19
      ·linarith only[bad,f10,f13,f15,f18,f19,f2,f21,f4,f9,hh5]
      ·rcases f30 with f30|f30|f30
       ·rcases lt_or_ge a (2) with hh8|hh8
        ·linarith only[bad,f10,f15,f16,f19,f2,f4,f6,f9,hh3,hh5,hh8]
        ·linarith only[bad,f10,f15,f16,f18,f30,f4,f6,f9,hh3,hh8]
       ·linarith only[bad,f10,f13,f15,f19,f2,f30,f4,f6,f9,hh3,hh5]
       ·linarith only[bad,f10,f13,f15,f19,f2,f30,f4,f6,f9,hh3,hh5]
    ·rcases f19 with f19|f19
     ·linarith only[f19,f29]
     ·rcases f30 with f30|f30|f30
      ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
       ·linarith only[f19,f2,f21,hh2,hh7]
       ·rcases lt_or_ge a (2) with hh8|hh8
        ·linarith only[bad,f10,f15,f16,f19,f2,f4,f6,f9,hh3,hh7,hh8]
        ·linarith only[bad,f10,f15,f16,f18,f30,f4,f6,f9,hh3,hh8]
      ·linarith only[bad,f10,f13,f15,f19,f29,f30,f4,f6,f9,hh3]
      ·linarith only[bad,f10,f13,f15,f19,f29,f30,f4,f6,f9,hh3]
    ·linarith only[f29,hh2]
 ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2
  ·linarith only[bad,f0,f10,f12,f14,f15,f16,f18,f21,f4,f9,hh2]
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh3|hh3
   ·rcases lt_or_ge τ (1) with hh4|hh4
    ·linarith only[f0,f1,f14,f18,f7,hh3,hh4]
    ·rcases lt_or_ge (ρ/2) (1) with hh5|hh5
     ·rcases f19 with f19|f19
      ·linarith only[f19,hh4]
      ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
       ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh8|hh8
        ·linarith only[f0,f1,f11,f14,f18,f7,hh7,hh8]
        ·rcases lt_or_ge (a/2) (1) with hh9|hh9
         ·rcases f23 with f23|f23|f23|f23
          ·linarith only[f23,hh4]
          ·rcases lt_or_ge ρ (1) with hh11|hh11
           ·linarith only[f0,f1,f18,f23,f3,f4,hh11,hh3,hh9]
           ·linarith only[bad,f0,f1,f10,f13,f16,f19,f5,f7,f9,hh11,hh8]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f23,f3,f9,hh4,hh8,hh9]
          ·linarith only[bad,f0,f10,f14,f15,f16,f18,f21,f23,f4,f9]
         ·linarith only[bad,f10,f13,f15,f16,f18,f21,f3,f4,f9,hh9]
       ·rcases f17 with f17|f17|f17
        ·linarith only[f11,f17,hh7]
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·linarith only[f0,f12,f17,f18,f21,f6,hh5,hh9]
         ·rcases lt_or_ge (ρ) (1) with g0|g0
          ·linarith only[bad,f10,f14,f16,f17,f18,f21,f4,f9,g0]
          ·linarith only[bad,f10,f14,f16,f19,f21,f5,f6,f9,g0,hh9]
        ·linarith only[bad,f10,f11,f13,f14,f17,f18,f21,f5,f9,hh7]
     ·linarith only[bad,f0,f10,f12,f13,f16,f18,f21,f5,f7,f9,hh5]
   ·rcases f19 with f19|f19
    ·linarith only[bad,f0,f1,f10,f13,f14,f15,f19,f21,f5,f9,hh3]
    ·rcases f20 with f20|f20|f20
     ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f21,f4,f9,hh3]
     ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f21,f5,f9,hh3]
     ·rcases lt_or_ge t (1) with hh6|hh6
      ·linarith only[bad,f0,f1,f10,f13,f15,f18,f20,f5,f6,f9,hh3,hh6]
      ·linarith only[bad,f0,f1,f10,f12,f15,f19,f21,f4,f6,f9,hh2,hh3,hh6]

theorem certOne68 {j:ℕ} (lev:True) :
 CheckTape68 ⟨334282,1362668,-36924,22076,-1426136,1961892,0⟩ corrected65 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowOne68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowOne68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
