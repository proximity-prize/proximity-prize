import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option linter.all false
set_option Elab.async false
section ProofsBetaTapeOne70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowOne68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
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
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377) := by clear * - bad64;omega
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
    ·linarith only[bad,f10,f11,f14,f16,f19,f20,f5,f7,f9,hh3]
    ·linarith only[bad,f10,f11,f13,f15,f19,f20,f4,f5,f9,hh3]
    ·linarith only[bad,f10,f13,f15,f19,f20,f21,f4,f5,f9]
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
 0  ≤  338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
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
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416) := by clear * - bad64;omega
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
        ·linarith only[bad,f10,f15,f16,f19,f20,f3,f4,f9,hh2,hh8]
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
        ·linarith only[bad,f10,f16,f17,f19,f22,f3,f4,f9,hh2,hh8]
      ·rcases f20 with f20|f20|f20|f20
       ·linarith only[f20,f21]
       ·linarith only[bad,f10,f11,f13,f17,f19,f2,f20,f5,f9,hh2,hh5]
       ·linarith only[bad,f10,f11,f13,f17,f19,f20,f4,f5,f9,hh5]
       ·linarith only[bad,f10,f13,f17,f19,f20,f21,f4,f5,f9]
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
           ·linarith only[bad,f10,f16,f17,f19,f22,f4,f9,hh11,hh2]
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
              ·linarith only[bad,f10,f16,f17,f19,f22,f4,f9,hh15,hh2]
             ·linarith only[bad,f0,f10,f17,f18,f2,f22,f4,f6,f9,hh10,hh13,hh2]
       ·rcases f22 with f22|f22|f22
        ·linarith only[bad,f0,f10,f13,f15,f18,f22,f4,f9,hh6,hh8]
        ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh8]
        ·linarith only[bad,f10,f15,f16,f18,f22,f4,f9,hh2,hh8]
     ·linarith only[bad,f10,f15,f16,f18,f21,f25,f26,f4,f9]
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh5|hh5
     ·linarith only[f2,f21,f3,f4,hh4,hh5]
     ·rcases f22 with f22|f22|f22
      ·linarith only[bad,f10,f13,f15,f18,f2,f21,f22,f4,f9,hh5]
      ·linarith only[bad,f10,f13,f15,f16,f18,f22,f3,f4,f9,hh4]
      ·linarith only[bad,f10,f15,f16,f18,f22,f3,f4,f9,hh4,hh5]
 ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]

private theorem rowOne68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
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
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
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
     ·linarith only[bad,f10,f15,f16,f19,f20,f25,f26,f5,f9,hh3]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,f4,f5,f9]
     ·linarith only[bad,f10,f13,f15,f19,f20,f26,f4,f5,f9]
  ·clear * - dv ha hy f0 f2 f3 f4 f5 f7 f9 f10 f13 f14 f15 f16 f18 f19 f20 f26 bad f25 f23; unfold excess65 at *; omega

private theorem rowOne68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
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
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081) := by clear * - bad64;omega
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
 0  ≤  338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+0:=by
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
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+0) := by clear * - bad64;omega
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
        ·linarith only[bad,f10,f15,f16,f18,f30,f4,f9,hh5,hh8]
       ·linarith only[bad,f10,f13,f15,f19,f2,f30,f4,f6,f9,hh3,hh5]
       ·linarith only[bad,f10,f13,f15,f19,f2,f30,f4,f6,f9,hh3,hh5]
    ·rcases f19 with f19|f19
     ·linarith only[f19,f29]
     ·rcases f30 with f30|f30|f30
      ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
       ·linarith only[f19,f2,f21,hh2,hh7]
       ·rcases lt_or_ge a (2) with hh8|hh8
        ·linarith only[bad,f10,f15,f16,f19,f2,f4,f6,f9,hh3,hh7,hh8]
        ·linarith only[bad,f10,f15,f16,f18,f30,f4,f9,hh7,hh8]
      ·linarith only[bad,f10,f13,f15,f19,f29,f30,f4,f6,f9,hh3]
      ·linarith only[bad,f10,f13,f15,f19,f29,f30,f4,f5,f9]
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
         ·linarith only[bad,f10,f14,f15,f16,f18,f21,f3,f4,f9,hh9]
       ·rcases f17 with f17|f17|f17
        ·linarith only[f11,f17,hh7]
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·linarith only[f0,f12,f17,f18,f21,f6,hh5,hh9]
         ·rcases lt_or_ge (ρ) (1) with split73x0|split73x0
          ·linarith only[bad,f10,f14,f16,f17,f18,f21,f4,f9,split73x0]
          ·linarith only[bad,f10,f14,f16,f19,f21,f4,f6,f9,hh9,split73x0]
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
 CheckTape68 ⟨338289,1331770,-38082,17048,-1411608,1954081,0⟩ corrected65 1 5 j:=by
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
end ProofsBetaTapeOne70

section ProofsBetaTapeLater70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowLater68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f27 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f28 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f29 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f32 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f33 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f34 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·linarith only[f20,f22]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f22,hh2]
   ·rcases lt_or_ge (ρ/2) (0) with hh3|hh3
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f21,f22]
     ·linarith only[bad,f0,f10,f11,f12,f14,f15,f19,f21,f4,f9,hh2,hh3]
     ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f5,f9,hh2]
     ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f5,f9,hh2]
    ·rcases f23 with f23|f23|f23
     ·linarith only[f11,f23,hh2]
     ·rcases lt_or_ge (ρ) (1) with ht0|ht0
      ·rcases lt_or_ge (a) (3) with split73x0|split73x0
       ·linarith only[f11,f23,hh2,ht0,split73x0]
       ·linarith only[bad,f10,f12,f13,f16,f19,f23,f4,f9,hh3,split73x0]
      ·linarith only[bad,f10,f13,f16,f19,f23,f4,f5,f9,ht0]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh5|hh5
      ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
       ·linarith only[f11,f37,hh2]
       ·linarith only[f13,f20,f37,f6,f7]
       ·linarith only[f0,f14,f22,f37,f7]
       ·linarith only[f0,f11,f14,f20,f32,f37,f7,hh2]
       ·linarith only[f11,f13,f19,f33,f37,f6,f7,hh2]
       ·linarith only[f0,f1,f11,f13,f14,f20,f34,f37,f6,f7,hh2]
       ·linarith only[f29,f37,hh5]
       ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
        ·linarith only[f11,f36,hh2]
        ·linarith only[f13,f20,f36,f6,f7]
        ·linarith only[f0,f14,f22,f36,f7]
        ·linarith only[f0,f11,f14,f20,f32,f36,f7,hh2]
        ·linarith only[f11,f13,f19,f33,f36,f6,f7,hh2]
        ·linarith only[f0,f1,f11,f13,f14,f20,f34,f36,f6,f7,hh2]
        ·linarith only[f27,f28,f36,f37,hh5]
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·linarith only[f0,f1,f14,f20,f23,f28,f36,f37,f6,hh5,hh8]
         ·rcases f17 with f17|f17|f17
          ·rcases lt_or_ge (τ/2) (2) with split73x0|split73x0
           ·linarith only[f11,f13,f20,f36,f37,f6,f7,hh5,hh8,split73x0]
           ·linarith only[f11,f17,split73x0]
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·linarith only[f11,f17,hh10]
           ·rcases lt_or_ge ρ (2) with hh11|hh11
            ·linarith only[bad,f0,f10,f11,f14,f16,f19,f23,f4,f9,hh10,hh11]
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh12|hh12
             ·linarith only[bad,f0,f1,f10,f13,f14,f16,f20,f23,f28,f36,f37,f5,f6,f9,hh12]
             ·linarith only[bad,f0,f1,f10,f13,f16,f19,f27,f28,f29,f4,f5,f6,f9,hh11,hh12]
          ·linarith only[bad,f0,f10,f13,f14,f17,f19,f23,f5,f9,hh8]
      ·have parity71 : 0 ≤ a - 2 * (a / 2) - a % 2 ∧ 0 ≤ -(a - 2 * (a / 2) - a % 2) := by omega
       rcases lt_or_ge (a/2) (1) with ht0|ht0
       ·linarith only[bad,f10,f11,f12,f15,f19,f27,f29,f4,f6,f9,hh2,hh3,hh5,ht0,parity71]
       ·linarith only[bad,f10,f12,f13,f16,f19,f27,f29,f4,f6,f9,hh3,hh5,ht0,parity71]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f13,f15,f20,f22,f4,f5,f9]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f11,f23,hh2]
    ·rcases lt_or_ge (ρ) (1) with ht0|ht0
     ·rcases lt_or_ge (a) (3) with split73x0|split73x0
      ·linarith only[f11,f23,hh2,ht0,split73x0]
      ·linarith only[bad,f10,f13,f15,f16,f19,f23,f4,f9,split73x0]
     ·linarith only[bad,f10,f13,f16,f19,f23,f4,f5,f9,ht0]
    ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh4|hh4
     ·linarith only[f0,f1,f11,f13,f14,f20,f34,f6,f7,hh2,hh4]
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·linarith only[bad,f0,f10,f11,f12,f15,f19,f22,f23,f4,f9,hh2,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh6|hh6
       ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
        ·linarith only[f11,f37,hh2]
        ·linarith only[f13,f20,f37,f6,f7]
        ·linarith only[bad,f0,f1,f10,f15,f19,f20,f22,f34,f37,f4,f6,f9,hh4]
        ·linarith only[bad,f0,f1,f10,f14,f15,f20,f32,f34,f37,f5,f6,f7,f9,hh4]
        ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f33,f34,f37,f4,f6,f9,hh4]
        ·linarith only[f37,hh4]
        ·linarith only[f29,f37,hh6]
        ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
         ·linarith only[f20,f27,f28,f34,f36,f37,hh4,hh6]
         ·linarith only[f13,f20,f36,f6,f7]
         ·linarith only[bad,f0,f1,f10,f15,f20,f22,f27,f28,f34,f36,f37,f4,f6,f9,hh4,hh6]
         ·linarith only[bad,f0,f1,f10,f14,f15,f20,f32,f34,f36,f5,f6,f7,f9,hh4]
         ·clear * - bad f0 f1 f10 f13 f15 f19 f27 f28 f33 f34 f36 f37 f4 f6 f9 hh4 hh6;omega
         ·linarith only[f36,hh4]
         ·linarith only[f27,f28,f36,f37,hh6]
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·linarith only[f20,f28,f34,f36,f37,hh4,hh6,hh9]
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f11,hh10,hh9]
           ·rcases f17 with f17|f17|f17
            ·linarith only[f11,f17,hh10]
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·linarith only[f11,f17,hh12]
             ·rcases lt_or_ge ρ (2) with hh13|hh13
              ·linarith only[bad,f0,f10,f11,f16,f19,f22,f23,f4,f9,hh12,hh13]
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh14|hh14
               ·linarith only[bad,f0,f1,f10,f13,f14,f16,f20,f23,f28,f36,f37,f5,f6,f9,hh14]
               ·linarith only[bad,f0,f1,f10,f13,f16,f19,f27,f28,f29,f4,f5,f6,f9,hh13,hh14]
            ·linarith only[bad,f10,f13,f17,f19,f23,f4,f5,f9,hh9]
       ·have parity71 : 0 ≤ a - 2 * (a / 2) - a % 2 ∧ 0 ≤ -(a - 2 * (a / 2) - a % 2) := by omega
        rcases lt_or_ge (a/2) (1) with ht0|ht0
        ·linarith only[bad,f10,f11,f12,f15,f19,f27,f29,f4,f6,f9,hh2,hh5,hh6,ht0,parity71]
        ·linarith only[bad,f10,f12,f13,f16,f19,f27,f29,f4,f6,f9,hh5,hh6,ht0,parity71]

private theorem rowLater68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh1|hh1
 ·linarith only[f13,f19,f6,f7,hh1]
 ·rcases f20 with f20|f20
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh5|hh5
    ·linarith only[f2,f26,hh5]
    ·rcases lt_or_ge ρ (0) with hh6|hh6
     ·rcases lt_or_ge (a/2) (1) with hh7|hh7
      ·linarith only[f0,f2,f3,f4,f8,hh5,hh6,hh7]
      ·rcases lt_or_ge t (1) with hh8|hh8
       ·linarith only[f13,f19,f3,f4,f6,hh7,hh8]
       ·rcases lt_or_ge (t/2) (1) with hh9|hh9
        ·linarith only[f32,hh8,hh9]
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh10|hh10
         ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f31,f32,f4,f6,f9,hh10,hh5,hh9]
         ·rcases lt_or_ge (t/2) (2) with hh11|hh11
          ·linarith only[bad,f0,f1,f10,f13,f15,f20,f31,f32,f4,f6,f8,f9,hh10,hh11]
          ·rcases f22 with f22|f22
           ·linarith only[f20,f22]
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh13|hh13
            ·linarith only[bad,f10,f15,f2,f20,f22,f32,f4,f6,f9,hh11,hh13]
            ·rcases lt_or_ge ρ (-3) with hh14|hh14
             ·rcases lt_or_ge (a/2) (5) with hh15|hh15
              ·linarith only[f0,f2,f3,f4,f8,hh13,hh14,hh15]
              ·rcases lt_or_ge t (5) with hh16|hh16
               ·linarith only[f13,f19,f3,f4,f6,hh15,hh16]
               ·rcases lt_or_ge (t/2) (3) with hh17|hh17
                ·linarith only[f32,hh16,hh17]
                ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh19|hh19
                 ·linarith only[bad,f10,f15,f2,f20,f22,f32,f4,f6,f9,hh17,hh19]
                 ·rcases lt_or_ge (t/2) (4) with hh20|hh20
                  ·linarith only[bad,f10,f13,f15,f19,f2,f20,f32,f4,f6,f9,hh19,hh20]
                  ·linarith only[bad,f10,f13,f15,f20,f22,f32,f4,f6,f9,hh20]
             ·linarith only[bad,f0,f10,f15,f2,f20,f32,f4,f6,f9,hh11,hh13,hh14]
     ·linarith only[bad,f0,f10,f13,f15,f20,f5,f6,f9,hh1,hh6]
   ·linarith only[f20,f26]
  ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
   ·linarith only[f11,f20,hh4]
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (6) with hh5|hh5
    ·linarith only[f0,f11,f14,f20,f38,f7,hh4,hh5]
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f11,f21,hh4]
     ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh7|hh7
      ·linarith only[f1,f11,f13,f19,f38,f40,f6,f7,hh4,hh5,hh7]
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
       ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
        ·linarith only[f11,f43,hh4]
        ·linarith only[f43,hh1]
        ·linarith only[bad,f0,f1,f10,f14,f15,f19,f20,f40,f43,f5,f6,f9,hh7]
        ·linarith only[f43,hh5]
        ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f39,f4,f40,f43,f6,f9,hh7]
        ·linarith only[f43,hh7]
        ·linarith only[f35,f43,hh8]
        ·rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42
         ·linarith only[f20,f33,f34,f40,f42,f43,hh7,hh8]
         ·linarith only[f42,hh1]
         ·linarith only[bad,f0,f1,f10,f14,f15,f20,f33,f34,f40,f42,f43,f5,f6,f9,hh7,hh8]
         ·linarith only[f42,hh5]
         ·clear * - bad f0 f1 f10 f13 f15 f19 f33 f34 f39 f4 f40 f42 f43 f6 f9 hh7 hh8;omega
         ·linarith only[f42,hh7]
         ·linarith only[f33,f34,f42,f43,hh8]
         ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
          ·linarith only[f1,f11,f20,f34,f38,f42,f43,hh1,hh11,hh5,hh8]
          ·rcases f17 with f17|f17|f17
           ·linarith only[f11,f17,hh11]
           ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
            ·linarith only[f11,f17,hh13]
            ·rcases lt_or_ge ρ (2) with hh15|hh15
             ·linarith only[bad,f0,f10,f11,f14,f16,f19,f21,f4,f9,hh13,hh15]
             ·rcases f26 with f26|f26
              ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh18|hh18
               ·linarith only[f2,f26,hh18]
               ·rcases lt_or_ge a (1) with hh19|hh19
                ·rcases lt_or_ge ρ (3) with hh20|hh20
                 ·linarith only[f0,f11,f2,hh13,hh18,hh19,hh20]
                 ·rcases f18 with f18|f18|f18
                  ·linarith only[bad,f0,f10,f13,f16,f18,f19,f5,f7,f9,hh20]
                  ·rcases lt_or_ge (τ/2) (5) with hh22|hh22
                   ·linarith only[f11,f18,hh22]
                   ·rcases lt_or_ge (ρ) (4) with ht0|ht0
                    ·linarith only[f11,hh18,hh19,hh22,ht0]
                    ·linarith only[bad,f10,f13,f16,f19,f5,f9,hh18,hh19,ht0]
                  ·linarith only[bad,f0,f10,f13,f18,f19,f2,f21,f5,f9,hh18,hh20]
                ·rcases lt_or_ge t (1) with hh20|hh20
                 ·linarith only[f13,f20,f6,hh19,hh20]
                 ·rcases lt_or_ge (t/2) (1) with hh21|hh21
                  ·linarith only[f32,hh20,hh21]
                  ·linarith only[bad,f0,f10,f16,f19,f2,f21,f32,f4,f6,f9,hh15,hh18,hh21]
              ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f7,f9,hh13]
           ·linarith only[bad,f10,f11,f13,f17,f19,f21,f4,f5,f9,hh11]
       ·rcases lt_or_ge ρ (1) with hh9|hh9
        ·rcases f26 with f26|f26
         ·rcases lt_or_ge (a/2) (1) with hh11|hh11
          ·linarith only[f0,f11,f26,f3,f4,hh11,hh4,hh9]
          ·rcases lt_or_ge (t/2) (1) with hh12|hh12
           ·linarith only[f13,f20,f3,f32,f4,f6,hh11,hh12]
           ·rcases lt_or_ge ρ (0) with hh13|hh13
            ·linarith only[bad,f0,f10,f11,f15,f19,f21,f26,f4,f9,hh13,hh4]
            ·rcases lt_or_ge (τ/2) (2) with hh14|hh14
             ·linarith only[bad,f0,f10,f11,f16,f19,f3,f32,f4,f6,f9,hh11,hh12,hh13,hh14]
             ·linarith only[bad,f0,f1,f10,f11,f16,f19,f21,f33,f34,f35,f4,f6,f9,hh14,hh8,hh9]
         ·linarith only[bad,f0,f10,f14,f15,f16,f19,f26,f5,f9,hh9]
        ·rcases lt_or_ge (a) (2) with split73x0|split73x0
         ·linarith only[bad,f10,f11,f15,f19,f33,f35,f4,f6,f9,hh4,hh8,hh9,split73x0]
         ·linarith only[bad,f10,f13,f16,f19,f33,f35,f4,f6,f9,hh8,hh9,split73x0]
     ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f5,f9,hh4]
     ·linarith only[bad,f10,f11,f13,f15,f19,f21,f4,f5,f9,hh4]

private theorem rowLater68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases f20 with f20|f20
  ·linarith only[bad,f10,f13,f14,f15,f20,f26,f5,f9]
  ·rcases lt_or_ge (t/2) (1) with hh4|hh4
   ·linarith only[f13,f20,f36,f6,f7,hh4]
   ·linarith only[bad,f10,f14,f15,f16,f19,f26,f36,f5,f6,f9,hh4]
 ·rcases lt_or_ge (t/2) (1) with hh1|hh1
  ·linarith only[f13,f19,f26,f36,f6,hh1]
  ·rcases f20 with f20|f20
   ·rcases f22 with f22|f22
    ·linarith only[f20,f22]
    ·rcases lt_or_ge (a/2) (2) with hh4|hh4
     ·linarith only[bad,f10,f15,f20,f22,f27,f3,f36,f4,f6,f9,hh1,hh4]
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh5|hh5
      ·linarith only[bad,f10,f13,f15,f2,f20,f22,f27,f3,f9,hh4,hh5]
      ·linarith only[bad,f10,f13,f15,f2,f20,f22,f27,f4,f9,hh5]
   ·rcases f21 with f21|f21|f21|f21
    ·linarith only[f20,f21]
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·linarith only[bad,f0,f10,f14,f15,f19,f21,f27,f4,f5,f9,hh4]
     ·rcases f17 with f17|f17|f17
      ·linarith only[bad,f0,f10,f16,f17,f19,f27,f36,f4,f5,f6,f9,hh1,hh4]
      ·linarith only[bad,f10,f16,f17,f19,f21,f27,f36,f4,f5,f6,f9,hh1]
      ·linarith only[bad,f0,f10,f13,f17,f19,f21,f26,f27,f5,f9,hh4]
    ·linarith only[bad,f10,f13,f15,f19,f20,f21,f27,f36,f4,f6,f9,hh1]
    ·linarith only[bad,f10,f13,f15,f19,f20,f21,f27,f4,f5,f9]

private theorem rowLater68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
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
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081) := by clear * - bad64;omega
 rcases lt_or_ge ρ (1) with hh0|hh0
 ·linarith only[f0,f14,f22,f8,hh0]
 ·rcases f20 with f20|f20
  ·linarith only[bad,f0,f10,f13,f15,f20,f22,f5,f9,hh0]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f20,hh2]
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·linarith only[f13,f20,f22,f25,f6,hh3]
    ·rcases lt_or_ge ρ (2) with hh4|hh4
     ·linarith only[f0,f11,f14,f22,hh2,hh4]
     ·clear * - bad sim te tt0 hy d mh ht mn hn hh4 dv hh3 f20;unfold excess65 at *;omega

private theorem rowLater68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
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
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f37 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh0|hh0
 ·linarith only[bad,f0,f10,f13,f14,f15,f19,f40,f5,f7,f9,hh0]
 ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (1) with hh1|hh1
  ·linarith only[f0,f1,f13,f14,f40,f42,f6,f7,f8,hh0,hh1]
  ·rcases f22 with f22|f22
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (4) with hh3|hh3
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·linarith only[f0,f12,f19,f22,f40,f8,hh3,hh4]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f0,f1,f10,f12,f15,f19,f20,f40,f42,f5,f6,f9,hh1,hh3,hh4]
      ·rcases lt_or_ge a (1) with hh7|hh7
       ·rcases lt_or_ge ρ (1) with hh9|hh9
        ·linarith only[f20,f40,hh0,hh7,hh9]
        ·linarith only[f19,f40,f7,hh3,hh9]
       ·linarith only[f12,f19,f40,hh3,hh4,hh7]
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[bad,f0,f10,f11,f13,f15,f19,f40,f5,f6,f9,hh3,hh4,hh5]
      ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh6|hh6
       ·linarith only[f0,f11,f19,f22,f40,f7,hh5,hh6]
       ·rcases lt_or_ge τ (3) with hh7|hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·linarith only[f1,f19,f33,f40,hh6,hh7,hh8]
         ·linarith only[bad,f0,f1,f10,f11,f13,f15,f33,f5,f6,f7,f9,hh4,hh5,hh8]
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·linarith only[f11,hh7,hh8]
         ·rcases f17 with f17|f17|f17
          ·linarith only[f11,f17,hh8]
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·linarith only[f11,f17,hh10]
           ·rcases lt_or_ge ρ (3) with hh12|hh12
            ·linarith only[f0,f11,f13,f19,f22,f6,hh10,hh12,hh4]
            ·rcases lt_or_ge (τ/2) (4) with hh13|hh13
             ·linarith only[bad,f0,f10,f11,f13,f16,f5,f6,f7,f9,hh12,hh13,hh4]
             ·rcases lt_or_ge ρ (4) with hh14|hh14
              ·linarith only[f0,f11,f13,f19,f22,f6,hh13,hh14,hh4]
              ·linarith only[bad,f0,f10,f13,f14,f16,f22,f5,f6,f9,hh14,hh4]
          ·linarith only[bad,f10,f11,f13,f14,f17,f22,f5,f6,f9,hh4,hh8]
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·linarith only[f34,hh4,hh5]
      ·rcases lt_or_ge (8*a+20*ρ-8*τ) (2) with hh6|hh6
       ·rcases lt_or_ge ρ (-1) with hh7|hh7
        ·linarith only[f0,f19,f22,f8,hh6,hh7]
        ·rcases f20 with f20|f20
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·linarith only[bad,f10,f14,f15,f19,f20,f34,f4,f6,f9,hh5,hh9]
          ·linarith only[f0,f20,hh6,hh7,hh9]
         ·linarith only[bad,f10,f15,f16,f20,f22,f34,f4,f6,f9,hh5,hh6]
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
        ·linarith only[f2,hh6,hh7]
        ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh8|hh8
         ·rcases f20 with f20|f20
          ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f34,f4,f6,f9,hh5,hh7,hh8]
          ·rcases f31 with f31|f31|f31
           ·rcases lt_or_ge H (2) with hh11|hh11
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (13) with hh13|hh13
              ·linarith only[bad,f0,f10,f15,f19,f31,f34,f4,f40,f6,f9,hh11,hh13,hh5]
              ·rcases lt_or_ge (ρ/2) (0) with hh14|hh14
               ·linarith only[bad,f0,f10,f12,f15,f19,f31,f4,f40,f9,hh11,hh13,hh14]
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh15|hh15
                ·rcases lt_or_ge (τ/2) (2) with hh16|hh16
                 ·linarith only[f1,f11,f19,f33,f40,hh13,hh15,hh16]
                 ·linarith only[bad,f10,f11,f16,f20,f31,f34,f4,f6,f9,hh11,hh16,hh5]
                ·linarith only[bad,f0,f1,f10,f12,f15,f20,f3,f33,f34,f4,f6,f9,hh12,hh14,hh15,hh5]
             ·linarith only[bad,f10,f13,f15,f16,f19,f3,f31,f4,f9,hh12]
            ·rcases lt_or_ge (t) (3) with split73x0|split73x0
             ·linarith only[bad,f10,f15,f16,f20,f4,f6,f9,hh11,hh7,split73x0]
             ·linarith only[bad,f10,f15,f16,f20,f31,f4,f6,f9,hh7,split73x0]
           ·linarith only[bad,f0,f1,f10,f13,f15,f20,f31,f34,f4,f6,f9,hh5,hh8]
           ·linarith only[bad,f0,f1,f10,f15,f20,f31,f34,f4,f6,f8,f9,hh5,hh8]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (6) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (3) with hh10|hh10
           ·rcases f20 with f20|f20
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12
             ·linarith only[f33,hh12,hh8]
             ·rcases lt_or_ge (t/2) (2) with hh13|hh13
              ·linarith only[bad,f0,f1,f10,f13,f15,f19,f33,f34,f4,f6,f8,f9,hh12,hh13]
              ·linarith only[bad,f0,f1,f10,f15,f2,f20,f22,f33,f34,f4,f6,f9,hh10,hh13,hh7]
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12
             ·linarith only[f33,hh12,hh8]
             ·rcases f31 with f31|f31|f31
              ·linarith only[bad,f0,f1,f10,f13,f15,f20,f31,f33,f4,f8,f9,hh12]
              ·linarith only[bad,f0,f1,f10,f13,f15,f20,f22,f31,f33,f4,f9,hh12]
              ·linarith only[bad,f0,f1,f10,f13,f15,f20,f31,f33,f4,f8,f9,hh12]
           ·linarith only[f33,hh10,hh9]
          ·rcases lt_or_ge t (5) with hh10|hh10
           ·linarith only[bad,f0,f1,f10,f13,f15,f19,f4,f6,f8,f9,hh10,hh9]
           ·rcases lt_or_ge (t/2) (3) with hh11|hh11
            ·linarith only[f34,hh10,hh11]
            ·rcases f31 with f31|f31|f31
             ·linarith only[bad,f0,f1,f10,f15,f16,f19,f31,f4,f6,f9,hh10,hh9]
             ·linarith only[bad,f10,f13,f15,f19,f22,f31,f34,f4,f6,f9,hh11]
             ·linarith only[bad,f10,f13,f15,f19,f31,f34,f4,f6,f8,f9,hh11]
   ·rcases f20 with f20|f20
    ·rcases lt_or_ge (a) (1) with ht0|ht0
     ·linarith only[bad,f10,f14,f15,f19,f20,f5,f6,f9,hh1,ht0]
     ·rcases lt_or_ge (ρ) (0) with ht0|ht0
      ·linarith only[bad,f10,f14,f15,f19,f22,f4,f5,f9,ht0]
      ·linarith only[bad,f10,f13,f15,f19,f20,f5,f6,f9,hh1,ht0]
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·linarith only[bad,f0,f10,f12,f14,f15,f20,f22,f4,f5,f9,hh4]
     ·rcases lt_or_ge τ (1) with hh5|hh5
      ·linarith only[bad,f0,f1,f10,f12,f13,f15,f20,f42,f5,f6,f9,hh1,hh4,hh5]
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·linarith only[f11,hh5,hh6]
       ·rcases lt_or_ge (excess65 2 τ) (2) with hh7|hh7
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh8|hh8
         ·linarith only[f0,f11,f14,f19,f40,f7,hh6,hh8]
         ·rcases lt_or_ge (ρ/2) (1) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·linarith only[f1,f11,f19,f33,f40,hh10,hh11,hh8]
            ·linarith only[f11,f16,hh11,hh7]
           ·rcases lt_or_ge t (1) with hh11|hh11
            ·linarith only[f1,f11,f12,f13,f33,f6,hh10,hh11,hh6,hh9]
            ·rcases lt_or_ge (t/2) (1) with hh12|hh12
             ·linarith only[f34,hh11,hh12]
             ·rcases f24 with f24|f24|f24|f24
              ·linarith only[f24,hh5]
              ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh14|hh14
               ·linarith only[f2,f24,hh14]
               ·rcases lt_or_ge a (3) with hh15|hh15
                ·linarith only[bad,f10,f15,f16,f2,f20,f34,f4,f6,f9,hh12,hh14,hh15]
                ·rcases lt_or_ge (a/2) (2) with hh16|hh16
                 ·rcases lt_or_ge (τ/2) (2) with hh17|hh17
                  ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh18|hh18
                   ·linarith only[f0,f1,f11,f19,f2,f33,hh14,hh15,hh17,hh18]
                   ·linarith only[bad,f0,f1,f10,f11,f15,f20,f3,f33,f34,f4,f6,f9,hh12,hh16,hh18,hh6]
                  ·linarith only[f11,f16,hh17,hh7]
                 ·linarith only[bad,f10,f13,f15,f16,f20,f22,f3,f4,f9,hh16]
              ·linarith only[bad,f10,f14,f15,f16,f20,f22,f24,f34,f6,f9,hh12]
              ·linarith only[bad,f0,f10,f14,f15,f20,f22,f24,f4,f9,hh5]
          ·linarith only[bad,f0,f10,f12,f13,f16,f20,f5,f7,f9,hh7,hh9]
        ·rcases lt_or_ge τ (3) with hh8|hh8
         ·linarith only[bad,f10,f13,f20,f22,f4,f5,f9,hh7,hh8]
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·linarith only[f11,hh8,hh9]
          ·rcases f17 with f17|f17|f17
           ·linarith only[f11,f17,hh9]
           ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
            ·linarith only[f11,f17,hh11]
            ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (11) with hh12|hh12
             ·linarith only[f0,f11,f14,f19,f40,f7,hh11,hh12]
             ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (15) with hh13|hh13
              ·linarith only[f1,f11,f13,f20,f40,f42,f6,f7,hh11,hh12,hh13]
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (-4) with hh14|hh14
               ·rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44
                ·linarith only[f17,f44]
                ·linarith only[f13,f19,f44,f6,f7]
                ·linarith only[f17,f35,f40,f42,f44,hh12,hh13,hh14]
                ·linarith only[f44,hh12]
                ·clear * - bad f0 f1 f10 f13 f35 f4 f41 f42 f44 f5 f6 f9 hh13 hh14 hh7;omega
                ·linarith only[f44,hh13]
                ·linarith only[f35,f44,hh14]
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh16|hh16
                 ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45
                  ·linarith only[f17,f45]
                  ·linarith only[f13,f19,f45,f6,f7]
                  ·linarith only[f17,f40,f42,f44,f45,hh12,hh13,hh14]
                  ·linarith only[f45,hh12]
                  ·clear * - bad f0 f1 f10 f13 f4 f41 f42 f44 f45 f5 f6 f9 hh13 hh14 hh7;omega
                  ·linarith only[f45,hh13]
                  ·linarith only[f36,f45,hh14]
                  ·rcases f18 with f18|f18|f18
                   ·linarith only[f0,f1,f13,f18,f19,f22,f36,f44,f45,f6,f7,hh16]
                   ·rcases lt_or_ge (τ/2) (5) with hh19|hh19
                    ·linarith only[f11,f18,hh19]
                    ·rcases lt_or_ge (ρ) (4) with ht0|ht0
                     ·linarith only[bad,f10,f11,f14,f16,f20,f22,f4,f9,hh19,ht0]
                     ·linarith only[bad,f10,f11,f13,f16,f20,f22,f5,f9,hh19,ht0]
                   ·linarith only[bad,f10,f13,f18,f22,f4,f44,f5,f6,f9,hh13,hh14]
                 ·linarith only[f36,f37,hh14,hh16]
               ·rcases lt_or_ge (a/2) (1) with hh15|hh15
                ·rcases lt_or_ge (t/2) (1) with hh16|hh16
                 ·linarith only[bad,f0,f1,f10,f11,f13,f16,f20,f34,f35,f5,f6,f9,hh11,hh14,hh16]
                 ·linarith only[bad,f10,f11,f14,f16,f20,f3,f34,f4,f6,f9,hh11,hh15,hh16]
                ·linarith only[bad,f10,f11,f13,f16,f20,f22,f3,f4,f9,hh11,hh15]
           ·linarith only[bad,f10,f11,f13,f17,f20,f22,f4,f5,f9,hh9]

theorem certLater68 {j:ℕ} (lev:2≤j) :
 CheckTape68 ⟨262802,1987511,-89927,-92988,-1897525,2371907,0⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowLater68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowLater68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaTapeLater70

section ProofsBetaTapeFirst70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowFirst68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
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
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f25 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f27 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f40 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+6401377) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·linarith only[f20,f22]
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·linarith only[f11,f22,hh2]
   ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
    ·linarith only[f22,f37]
    ·linarith only[f13,f20,f37,f6,f7]
    ·linarith only[f0,f14,f22,f37,f7]
    ·linarith only[f0,f11,f14,f20,f34,f37,f7,hh2]
    ·linarith only[f11,f13,f19,f35,f37,f6,f7,hh2]
    ·linarith only[f0,f1,f11,f13,f14,f20,f36,f37,f6,f7,hh2]
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f21,f22]
     ·linarith only[bad,f10,f11,f15,f19,f21,f25,f27,f37,f4,f7,f9,hh2]
     ·linarith only[bad,f10,f11,f13,f15,f20,f21,f28,f4,f5,f9,hh2]
     ·linarith only[bad,f10,f13,f15,f20,f21,f22,f28,f5,f7,f9]
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·rcases f21 with f21|f21|f21|f21
      ·linarith only[f11,f21,hh2]
      ·linarith only[bad,f0,f10,f12,f14,f15,f16,f20,f21,f27,f37,f4,f9,hh4]
      ·linarith only[bad,f10,f11,f13,f15,f20,f21,f27,f37,f4,f5,f9,hh2]
      ·linarith only[bad,f10,f13,f15,f20,f21,f22,f27,f37,f5,f7,f9]
     ·rcases f23 with f23|f23|f23
      ·linarith only[f11,f23,hh2]
      ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f19 f21 f25 f27 f28 f34 f35 f36 f40 bad f22 f20 hh2 f37 hh4 f23; unfold excess65 at *; omega
      ·rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40
       ·linarith only[f22,f40]
       ·linarith only[f13,f20,f40,f6,f7]
       ·linarith only[f0,f14,f22,f40,f7]
       ·linarith only[f0,f11,f14,f20,f34,f40,f7,hh2]
       ·linarith only[f11,f13,f19,f35,f40,f6,f7,hh2]
       ·linarith only[f0,f1,f11,f13,f14,f20,f36,f40,f6,f7,hh2]
       ·linarith only[bad,f10,f11,f12,f13,f15,f19,f27,f37,f4,f40,f9,hh2,hh4]
       ·linarith only[bad,f0,f1,f10,f12,f14,f15,f16,f19,f23,f40,f5,f9,hh4]
       ·rcases lt_or_ge φ (1) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f23,f4,f40,f6,f9,hh2,hh7]
        ·rcases lt_or_ge (ρ) (1) with ht0|ht0
         ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
          ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,ht0,ht1]
          ·rcases lt_or_ge (ρ) (1) with ht0|ht0
           ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
            ·linarith only[bad,f10,f14,f16,f20,f23,f37,f4,f40,f6,f9,ht0,ht1]
            ·linarith only[bad,f10,f12,f15,f16,f19,f23,f25,f5,f9,hh4,hh7,ht1]
           ·linarith only[bad,f10,f13,f14,f16,f20,f23,f40,f5,f6,f9,ht0]
         ·linarith only[bad,f10,f13,f14,f16,f20,f23,f40,f5,f6,f9,ht0]
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh1|hh1
  ·rcases f20 with f20|f20
   ·linarith only[bad,f0,f1,f10,f13,f14,f15,f19,f20,f25,f28,f5,f9,hh1]
   ·rcases f23 with f23|f23|f23
    ·linarith only[f20,f23]
    ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f19 f21 f25 f27 f28 f34 f35 f36 f37 f40 bad f22 hh1 f20 f23; unfold excess65 at *; omega
    ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
     ·linarith only[f20,f37]
     ·linarith only[f13,f20,f37,f6,f7]
     ·linarith only[f0,f14,f20,f37,f7]
     ·linarith only[f0,f14,f20,f34,f37,f7]
     ·linarith only[f13,f19,f20,f35,f37,f6,f7]
     ·linarith only[f0,f1,f13,f14,f20,f36,f37,f6,f7]
     ·linarith only[f25,f37,hh1]
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·linarith only[f11,f20,hh5]
      ·rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40
       ·linarith only[f20,f40]
       ·linarith only[f13,f20,f40,f6,f7]
       ·linarith only[f0,f14,f20,f40,f7]
       ·linarith only[f0,f11,f14,f20,f34,f40,f7,hh5]
       ·linarith only[f11,f13,f19,f35,f40,f6,f7,hh5]
       ·linarith only[f0,f1,f11,f13,f14,f20,f36,f40,f6,f7,hh5]
       ·linarith only[f37,f40,hh1]
       ·rcases lt_or_ge (ρ) (0) with split73x0|split73x0
        ·linarith only[bad,f10,f16,f20,f22,f23,f28,f37,f4,f9,hh1,split73x0]
        ·linarith only[bad,f10,f15,f16,f19,f23,f4,f40,f5,f9,split73x0]
       ·rcases lt_or_ge φ (1) with hh8|hh8
        ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f37,f40,f5,f6,f9,hh1,hh5,hh8]
        ·rcases lt_or_ge (ρ) (1) with ht0|ht0
         ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
          ·linarith only[bad,f10,f16,f20,f22,f23,f37,f4,f40,f6,f9,ht0,ht1]
          ·linarith only[bad,f10,f11,f13,f15,f19,f23,f25,f4,f9,hh5,hh8,ht1]
         ·rcases lt_or_ge (ρ) (1) with ht0|ht0
          ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
           ·linarith only[bad,f10,f16,f20,f22,f23,f37,f4,f40,f6,f9,ht0,ht1]
           ·linarith only[bad,f10,f11,f13,f15,f19,f23,f25,f4,f9,hh5,hh8,ht1]
          ·linarith only[bad,f10,f13,f16,f20,f23,f40,f5,f6,f7,f9,ht0]
  ·rcases lt_or_ge (a%2) (1) with hh2|hh2
   ·rcases lt_or_ge (a) (6) with split73x0|split73x0
    ·linarith only[bad,f10,f13,f15,f16,f19,f22,f27,f9,hh1,hh2,split73x0]
    ·linarith only[bad,f10,f13,f15,f16,f22,f25,f27,f9,hh1,hh2,split73x0]
   ·rcases lt_or_ge (t+4*τ-y) (0) with hh3|hh3
    ·linarith only[f13,f19,f35,f5,f6,f8,hh2,hh3]
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·linarith only[bad,f10,f13,f14,f15,f25,f27,f4,f5,f6,f9,hh1,hh4]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f10,f13,f15,f20,f22,f28,f4,f6,f9,hh4]
      ·rcases f21 with f21|f21|f21|f21
       ·linarith only[f20,f21]
       ·linarith only[bad,f10,f15,f19,f20,f21,f25,f27,f4,f6,f9,hh1,hh4]
       ·linarith only[bad,f10,f13,f15,f20,f21,f28,f4,f5,f6,f9,hh4]
       ·linarith only[bad,f10,f13,f15,f20,f21,f28,f4,f5,f6,f9,hh4]

private theorem rowFirst68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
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
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f38 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f46 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+3077416) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·rcases f26 with f26|f26
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
   ·linarith only[f2,f26,hh2]
   ·rcases lt_or_ge (a/2) (1) with hh3|hh3
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·linarith only[f0,f2,f3,f4,f8,hh2,hh3,hh4]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f0,f10,f15,f20,f34,f5,f6,f7,f9,hh0,hh4]
      ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
       ·linarith only[f20,f43]
       ·linarith only[f43,hh0]
       ·linarith only[f0,f2,f20,f43,f7,hh2]
       ·linarith only[f0,f2,f20,f40,f43,f7,hh2]
       ·linarith only[f19,f20,f41,f43,hh0]
       ·linarith only[f0,f1,f2,f20,f42,f43,f7,hh0,hh2]
       ·rcases lt_or_ge t (1) with hh7|hh7
        ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f34,f43,f5,f6,f9,hh7]
        ·linarith only[bad,f10,f15,f19,f3,f34,f4,f43,f6,f9,hh3,hh4,hh7]
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·linarith only[f11,f20,hh7]
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh9|hh9
         ·rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44
          ·linarith only[f20,f44]
          ·linarith only[f44,hh0]
          ·linarith only[f0,f2,f20,f44,f7,hh2]
          ·linarith only[f0,f2,f20,f40,f44,f7,hh2]
          ·linarith only[f11,f19,f41,f44,hh0,hh7]
          ·linarith only[f0,f1,f11,f2,f42,f44,f7,hh0,hh2,hh7]
          ·linarith only[f35,f44,hh9]
          ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (7) with hh12|hh12
           ·linarith only[f0,f11,f2,f20,f40,f7,hh12,hh2,hh7]
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13
            ·rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46
             ·linarith only[f1,f20,f40,f43,f46,hh12,hh13]
             ·linarith only[f46,hh0]
             ·linarith only[f1,f40,f43,f46,hh12,hh13]
             ·linarith only[f46,hh12]
             ·linarith only[f1,f19,f40,f41,f43,f46,hh0,hh12,hh13]
             ·linarith only[f1,f19,f40,f42,f43,f46,hh0,hh12,hh13]
             ·linarith only[f43,f46,hh13]
             ·rcases lt_or_ge (ρ) (1) with ht0|ht0
              ·linarith only[f20,f3,f4,f43,hh13,hh2,hh3,ht0]
              ·rcases lt_or_ge (t) (1) with split73x0|split73x0
               ·linarith only[bad,f10,f13,f16,f19,f46,f5,f6,f9,hh2,ht0,split73x0]
               ·linarith only[bad,f10,f16,f19,f26,f3,f4,f46,f6,f9,hh3,ht0,split73x0]
             ·rcases lt_or_ge (τ/2) (2) with hh15|hh15
              ·linarith only[f1,f11,f20,f40,f43,hh12,hh13,hh15]
              ·rcases f17 with f17|f17|f17
               ·linarith only[f11,f17,hh15]
               ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                ·linarith only[f11,f17,hh17]
                ·rcases lt_or_ge (ρ) (2) with ht0|ht0
                 ·linarith only[f11,f3,f4,hh17,hh2,hh3,ht0]
                 ·rcases lt_or_ge (t) (1) with split73x0|split73x0
                  ·linarith only[bad,f10,f11,f13,f16,f20,f46,f5,f6,f9,hh17,hh2,split73x0]
                  ·linarith only[bad,f10,f16,f19,f3,f4,f46,f6,f9,hh2,hh3,ht0,split73x0]
               ·linarith only[bad,f0,f1,f10,f11,f13,f17,f2,f20,f3,f4,f46,f6,f9,hh15,hh2,hh3]
            ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f31,f33,f44,f5,f6,f9,hh13,hh7,hh9]
         ·linarith only[bad,f0,f1,f10,f11,f15,f19,f2,f3,f33,f35,f4,f43,f6,f9,hh2,hh3,hh7,hh9]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·linarith only[f13,f19,f3,f4,f6,hh3,hh5]
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9
       ·rcases f20 with f20|f20
        ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f3,f31,f34,f6,f9,hh2,hh3,hh5,hh9]
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f43 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh9 f20 f23; unfold excess65 at *; omega
         ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
          ·linarith only[f20,f43]
          ·linarith only[f43,hh5]
          ·linarith only[f0,f2,f20,f3,f4,f43,hh2,hh3]
          ·linarith only[f0,f2,f20,f3,f4,f40,f43,hh2,hh3]
          ·linarith only[f19,f20,f41,f43,hh5]
          ·linarith only[f0,f1,f2,f20,f3,f4,f42,f43,hh2,hh3,hh5]
          ·rcases lt_or_ge (τ) (2) with split73x0|split73x0
           ·linarith only[bad,f10,f15,f20,f23,f3,f32,f34,f4,f6,f9,hh3,hh4,split73x0]
           ·linarith only[bad,f10,f13,f15,f19,f3,f32,f34,f43,f6,f9,hh3,hh4,split73x0]
          ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh9 f20 f23 f43; unfold excess65 at *; omega
       ·linarith only[bad,f0,f1,f10,f13,f15,f2,f3,f31,f32,f33,f6,f8,f9,hh2,hh3,hh4,hh9]
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (3) with hh5|hh5
      ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (2) with hh6|hh6
       ·rcases f20 with f20|f20
        ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f32,f34,f35,f36,f38,f4,f6,f9,hh2,hh4,hh6]
        ·rcases f23 with f23|f23|f23
         ·linarith only[f20,f23]
         ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f43 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh6 f20 f23; unfold excess65 at *; omega
         ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
          ·linarith only[f20,f45]
          ·linarith only[f32,f45,hh4]
          ·linarith only[f0,f2,f20,f3,f4,f45,hh2,hh3]
          ·linarith only[f0,f2,f20,f3,f4,f40,f45,hh2,hh3]
          ·linarith only[f19,f20,f32,f41,f45,hh4]
          ·linarith only[f0,f1,f2,f20,f3,f32,f4,f42,f45,hh2,hh3,hh4]
          ·linarith only[bad,f10,f15,f16,f19,f23,f3,f4,f45,f9,hh2,hh3]
          ·linarith only[bad,f10,f15,f16,f19,f23,f3,f32,f45,f6,f9,hh2,hh3,hh4]
          ·linarith only[bad,f1,f10,f15,f2,f20,f23,f3,f4,f40,f45,f9,hh2,hh3]
          ·linarith only[bad,f10,f15,f19,f23,f32,f35,f38,f4,f45,f6,f9,hh2,hh4,hh6]
          ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f23,f3,f32,f42,f45,f6,f9,hh2,hh3,hh4]
          ·linarith only[bad,f10,f15,f16,f19,f23,f3,f32,f45,f6,f9,hh2,hh3,hh4]
          ·rcases lt_or_ge (a%2) (1) with split73x0|split73x0
           ·linarith only[bad,f10,f15,f16,f19,f23,f32,f45,f6,f9,hh2,hh4,split73x0]
           ·linarith only[bad,f10,f15,f16,f20,f23,f26,f3,f45,f6,f9,hh3,split73x0]
       ·rcases lt_or_ge (a/2) (3) with hh7|hh7
        ·rcases lt_or_ge (ρ/2) (-1) with hh8|hh8
         ·linarith only[f0,f12,f2,f3,f4,f8,hh2,hh7,hh8]
         ·rcases f20 with f20|f20
          ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10
           ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f32,f34,f4,f6,f9,hh10,hh2,hh4]
           ·linarith only[bad,f0,f1,f10,f12,f13,f15,f20,f34,f4,f8,f9,hh10,hh8]
          ·rcases f23 with f23|f23|f23
           ·linarith only[f20,f23]
           ·rcases lt_or_ge (t) (3) with split73x0|split73x0
            ·linarith only[bad,f10,f13,f15,f19,f20,f34,f35,f38,f4,f6,f9,hh6,split73x0]
            ·linarith only[bad,f10,f16,f19,f23,f3,f34,f35,f38,f4,f6,f9,hh6,hh7,split73x0]
           ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
            ·linarith only[f20,f45]
            ·linarith only[f32,f45,hh4]
            ·linarith only[f0,f2,f20,f3,f4,f45,hh2,hh3]
            ·linarith only[bad,f0,f1,f10,f15,f2,f20,f3,f34,f35,f36,f38,f40,f45,f6,f9,hh2,hh3,hh6]
            ·linarith only[f19,f20,f32,f41,f45,hh4]
            ·linarith only[f0,f1,f19,f2,f20,f3,f35,f36,f38,f4,f42,f45,hh2,hh3,hh6]
            ·linarith only[bad,f10,f15,f16,f19,f23,f3,f4,f45,f9,hh2,hh3]
            ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f23,f3,f35,f36,f38,f39,f45,f6,f9,hh2,hh3,hh6]
            ·linarith only[bad,f1,f10,f15,f2,f20,f23,f3,f4,f40,f45,f9,hh2,hh3]
            ·linarith only[bad,f10,f15,f19,f23,f3,f34,f35,f38,f45,f6,f9,hh2,hh3,hh6]
            ·linarith only[bad,f0,f1,f10,f15,f19,f2,f20,f23,f3,f35,f36,f38,f42,f45,f6,f9,hh2,hh3,hh6]
            ·linarith only[bad,f10,f15,f19,f23,f3,f34,f35,f38,f45,f6,f9,hh2,hh3,hh6]
            ·linarith only[bad,f10,f15,f19,f23,f3,f35,f38,f4,f45,f6,f9,hh2,hh6,hh7]
        ·rcases f21 with f21|f21|f21|f21
         ·linarith only[f0,f1,f13,f19,f2,f21,f3,f35,f4,f6,hh2,hh5,hh7]
         ·linarith only[bad,f10,f16,f19,f21,f3,f34,f35,f38,f4,f6,f9,hh2,hh6,hh7]
         ·linarith only[bad,f0,f1,f10,f13,f15,f19,f21,f3,f34,f35,f4,f6,f9,hh5,hh7]
         ·linarith only[bad,f10,f13,f15,f19,f21,f3,f34,f4,f8,f9,hh7]
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·linarith only[bad,f0,f1,f10,f13,f15,f19,f34,f35,f4,f6,f8,f9,hh5,hh6]
       ·rcases lt_or_ge (a/2) (4) with hh7|hh7
        ·rcases f20 with f20|f20
         ·rcases lt_or_ge (a%2) (1) with hh9|hh9
          ·linarith only[bad,f10,f15,f2,f20,f3,f34,f6,f9,hh2,hh6,hh7,hh9]
          ·rcases lt_or_ge (a/2) (3) with hh11|hh11
           ·linarith only[bad,f10,f15,f2,f20,f3,f34,f4,f6,f9,hh11,hh2,hh6]
           ·rcases f27 with f27|f27|f27|f27|f27|f27|f27
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh13|hh13
             ·linarith only[f0,f1,f19,f20,f27,f3,f31,hh11,hh13,hh9]
             ·rcases lt_or_ge (ρ) (-2) with ht0|ht0
              ·linarith only[f27,f3,f4,f8,hh7,ht0]
              ·linarith only[bad,f10,f15,f20,f3,f33,f6,f9,hh11,hh13,hh6,hh9,ht0]
            ·linarith only[f2,f27,hh2]
            ·linarith only[f20,f27]
            ·linarith only[f27,f8]
            ·linarith only[f27,f3,f4,hh7]
            ·linarith only[f27,f3,hh11,hh9]
            ·linarith only[bad,f10,f15,f19,f2,f20,f27,f3,f34,f4,f9,hh2,hh7]
         ·rcases f21 with f21|f21|f21|f21
          ·linarith only[f20,f21]
          ·linarith only[bad,f10,f15,f19,f20,f21,f34,f35,f4,f6,f9,hh2,hh5]
          ·linarith only[bad,f10,f13,f15,f19,f20,f21,f34,f4,f6,f9,hh6]
          ·linarith only[bad,f10,f15,f19,f20,f21,f3,f34,f35,f4,f6,f9,hh5,hh7]
        ·rcases f24 with f24|f24
         ·rcases f23 with f23|f23|f23
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh10|hh10
           ·linarith only[f2,f24,f3,f4,hh10,hh7]
           ·linarith only[bad,f10,f13,f15,f19,f2,f23,f24,f34,f4,f9,hh10]
          ·linarith only[bad,f10,f13,f16,f19,f23,f3,f34,f35,f4,f6,f9,hh5,hh7]
          ·linarith only[bad,f0,f1,f10,f15,f16,f19,f23,f24,f3,f34,f35,f6,f9,hh5,hh7]
         ·linarith only[bad,f10,f15,f16,f19,f24,f3,f34,f35,f6,f9,hh2,hh5,hh7]
  ·rcases f20 with f20|f20
   ·linarith only[f20,f26]
   ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
    ·linarith only[f26,f43]
    ·linarith only[f20,f26,f43,f6,f7]
    ·linarith only[f0,f14,f26,f43,f7]
    ·linarith only[f0,f14,f20,f26,f40,f43,f7]
    ·linarith only[f19,f26,f41,f43,f6,f7]
    ·linarith only[f0,f1,f14,f20,f26,f42,f43,f6,f7]
    ·linarith only[bad,f0,f1,f10,f14,f15,f19,f26,f34,f4,f43,f9]
    ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
     ·linarith only[f26,f45]
     ·linarith only[f20,f26,f45,f6,f7]
     ·linarith only[f0,f14,f26,f45,f7]
     ·linarith only[f0,f14,f20,f26,f40,f45,f7]
     ·linarith only[f19,f26,f41,f45,f6,f7]
     ·linarith only[f0,f1,f14,f20,f26,f42,f45,f6,f7]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f4,f45,f5,f9]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f45,f5,f7,f9]
     ·linarith only[bad,f1,f10,f14,f15,f20,f26,f4,f40,f45,f5,f9]
     ·linarith only[bad,f0,f1,f10,f14,f15,f19,f26,f4,f41,f45,f5,f6,f9]
     ·linarith only[bad,f0,f1,f10,f14,f15,f19,f26,f42,f45,f5,f6,f7,f9]
     ·linarith only[bad,f10,f14,f15,f16,f19,f26,f45,f5,f6,f7,f9]
     ·rcases lt_or_ge φ (1) with hh5|hh5
      ·linarith only[bad,f0,f1,f10,f14,f15,f19,f26,f45,f5,f6,f7,f9,hh5]
      ·rcases lt_or_ge (ρ) (1) with split73x0|split73x0
       ·linarith only[bad,f10,f14,f15,f20,f26,f4,f5,f9,hh5,split73x0]
       ·linarith only[bad,f10,f14,f16,f20,f26,f45,f5,f6,f7,f9,split73x0]

private theorem rowFirst68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f35 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f37 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f50 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3
  ·rcases f20 with f20|f20
   ·linarith only[f0,f1,f14,f19,f20,f35,f7,hh3]
   ·rcases f21 with f21|f21|f21|f21
    ·linarith only[f20,f21]
    ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47
     ·linarith only[f20,f47]
     ·linarith only[f13,f20,f47,f6,f7]
     ·linarith only[f0,f14,f20,f47,f7]
     ·linarith only[f0,f14,f20,f44,f47,f7]
     ·linarith only[f13,f19,f20,f45,f47,f6,f7]
     ·linarith only[f0,f1,f13,f20,f21,f46,f47,f6,f7]
     ·linarith only[f35,f47,hh3]
     ·rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50
      ·linarith only[f20,f50]
      ·linarith only[f13,f20,f50,f6,f7]
      ·linarith only[f0,f14,f20,f50,f7]
      ·linarith only[f0,f14,f20,f44,f50,f7]
      ·linarith only[f0,f1,f13,f20,f21,f45,f47,f50,f6,f7,hh3]
      ·linarith only[f0,f1,f13,f20,f21,f46,f50,f6,f7]
      ·linarith only[f47,f50,hh3]
      ·rcases lt_or_ge (ρ) (1) with split73x0|split73x0
       ·linarith only[f14,f20,f26,split73x0]
       ·linarith only[bad,f10,f13,f16,f19,f21,f26,f5,f50,f7,f9,split73x0]
      ·rcases lt_or_ge t (1) with hh9|hh9
       ·linarith only[f13,f20,f6,f7,hh9]
       ·rcases lt_or_ge φ (1) with hh10|hh10
        ·linarith only[f47,f50,hh10,hh3,hh9]
        ·rcases lt_or_ge ρ (1) with hh11|hh11
         ·linarith only[f0,f1,f14,f20,f26,f47,hh11,hh3]
         ·rcases lt_or_ge τ (3) with hh12|hh12
          ·linarith only[bad,f0,f10,f16,f19,f26,f5,f6,f7,f9,hh10,hh11,hh12,hh9]
          ·rcases lt_or_ge (τ/2) (2) with split73x0|split73x0
           ·linarith only[f11,hh12,split73x0]
           ·linarith only[bad,f10,f11,f14,f16,f19,f26,f5,f50,f6,f9,hh9,split73x0]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f38,f5,f9]
    ·linarith only[bad,f10,f13,f15,f20,f21,f26,f38,f5,f7,f9]
  ·rcases f20 with f20|f20
   ·linarith only[bad,f0,f1,f10,f13,f14,f15,f20,f26,f37,f5,f8,f9,hh3]
   ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f26,f35,f37,f5,f9,hh3]
 ·rcases lt_or_ge t (1) with hh2|hh2
  ·linarith only[f13,f19,f26,f6,hh2]
  ·rcases f22 with f22|f22
   ·rcases f20 with f20|f20
    ·linarith only[f20,f22]
    ·rcases f21 with f21|f21|f21|f21
     ·linarith only[f21,f22]
     ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
      ·linarith only[f11,f22,hh6]
      ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
       ·linarith only[f11,f49,hh6]
       ·linarith only[f49,hh2]
       ·linarith only[f0,f14,f22,f26,f49]
       ·linarith only[f0,f14,f20,f22,f26,f44,f49]
       ·linarith only[f19,f22,f45,f49,hh2]
       ·linarith only[f0,f1,f20,f21,f22,f26,f46,f49,f6,hh2]
       ·linarith only[bad,f10,f14,f15,f16,f19,f21,f26,f27,f4,f49,f9]
       ·rcases lt_or_ge (ρ) (1) with ht0|ht0
        ·linarith only[bad,f10,f11,f14,f15,f19,f21,f27,f4,f49,f9,hh6,ht0]
        ·linarith only[bad,f10,f13,f16,f19,f21,f26,f27,f49,f5,f9,ht0]
       ·linarith only[bad,f1,f10,f11,f14,f15,f20,f21,f27,f4,f44,f49,f5,f9,hh6]
       ·linarith only[bad,f10,f11,f15,f19,f21,f26,f27,f4,f49,f6,f9,hh2,hh6]
       ·linarith only[bad,f0,f1,f10,f11,f14,f15,f19,f21,f26,f27,f46,f49,f5,f6,f9,hh6]
       ·linarith only[bad,f10,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh2]
       ·rcases lt_or_ge t (2) with hh9|hh9
        ·rcases lt_or_ge (ρ) (1) with ht0|ht0
         ·linarith only[f11,f20,f21,f6,hh6,hh9,ht0]
         ·rcases lt_or_ge (τ) (3) with split73x0|split73x0
          ·linarith only[bad,f10,f13,f15,f20,f26,f27,f38,f4,f9,ht0,split73x0]
          ·linarith only[bad,f10,f16,f20,f21,f26,f27,f4,f49,f6,f9,hh9,split73x0]
        ·rcases lt_or_ge ρ (1) with hh10|hh10
         ·linarith only[bad,f0,f1,f10,f11,f14,f15,f20,f21,f27,f4,f49,f6,f9,hh10,hh6]
         ·linarith only[bad,f0,f1,f10,f14,f16,f19,f21,f26,f27,f49,f5,f9,hh10,hh9]
     ·linarith only[bad,f10,f13,f15,f20,f21,f22,f27,f38,f4,f5,f9]
     ·linarith only[bad,f10,f13,f15,f20,f21,f22,f27,f38,f5,f6,f9,hh2]
   ·rcases lt_or_ge (a/2) (1) with hh4|hh4
    ·rcases lt_or_ge ρ (0) with hh5|hh5
     ·linarith only[f0,f22,f3,f4,f8,hh4,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f0,f10,f15,f20,f26,f27,f38,f5,f6,f9,hh2,hh5]
      ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
       ·linarith only[f11,f20,hh7]
       ·rcases f21 with f21|f21|f21|f21
        ·linarith only[f11,f21,hh7]
        ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
         ·linarith only[f20,f49]
         ·linarith only[f49,hh2]
         ·linarith only[f0,f20,f22,f26,f49]
         ·linarith only[f0,f20,f22,f26,f44,f49]
         ·linarith only[f19,f20,f45,f49,hh2]
         ·linarith only[f0,f1,f20,f21,f26,f46,f49,f6,hh2]
         ·linarith only[bad,f10,f15,f16,f19,f21,f22,f26,f27,f4,f49,f9]
         ·rcases lt_or_ge (t) (2) with split73x0|split73x0
          ·linarith only[bad,f10,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9,split73x0]
          ·linarith only[bad,f10,f15,f16,f19,f22,f27,f3,f4,f49,f6,f9,hh4,split73x0]
         ·linarith only[bad,f1,f10,f11,f15,f20,f21,f22,f26,f27,f44,f49,f5,f9,hh7]
         ·linarith only[bad,f10,f11,f15,f19,f21,f26,f27,f4,f49,f6,f9,hh2,hh7]
         ·linarith only[bad,f0,f1,f10,f11,f15,f19,f21,f22,f26,f27,f46,f49,f5,f6,f9,hh7]
         ·linarith only[bad,f10,f15,f16,f19,f21,f26,f27,f4,f49,f6,f9,hh2]
         ·rcases lt_or_ge ρ (1) with hh11|hh11
          ·linarith only[f0,f11,f22,f3,f4,hh11,hh4,hh7]
          ·rcases lt_or_ge (τ) (3) with split73x0|split73x0
           ·linarith only[bad,f10,f13,f15,f20,f26,f27,f38,f4,f9,hh11,split73x0]
           ·linarith only[bad,f10,f16,f20,f21,f26,f27,f4,f49,f6,f9,hh11,split73x0]
        ·linarith only[bad,f10,f11,f13,f15,f20,f21,f27,f38,f4,f5,f9,hh7]
        ·linarith only[bad,f10,f13,f15,f20,f21,f27,f38,f5,f6,f9,hh2]
    ·rcases lt_or_ge t (2) with hh5|hh5
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh6|hh6
      ·linarith only[f2,f22,f3,f4,hh4,hh6]
      ·rcases f20 with f20|f20
       ·linarith only[bad,f10,f13,f15,f19,f2,f20,f27,f3,f38,f6,f9,hh4,hh5,hh6]
       ·linarith only[f13,f20,f3,f4,f6,hh4,hh5]
     ·rcases lt_or_ge (a/2) (2) with hh7|hh7
      ·rcases f20 with f20|f20
       ·linarith only[bad,f10,f15,f20,f22,f27,f3,f38,f4,f6,f9,hh5,hh7]
       ·rcases f21 with f21|f21|f21|f21
        ·linarith only[f20,f21]
        ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14 f15 f16 f19 f27 f35 f37 f38 f43 f44 f45 f46 f47 f49 f50 bad f26 hh2 f22 hh4 hh5 hh7 f20 f21; unfold excess65 at *; omega
        ·linarith only[bad,f10,f13,f15,f20,f21,f27,f3,f38,f4,f6,f9,hh4,hh5]
        ·linarith only[bad,f10,f13,f15,f20,f21,f27,f3,f38,f4,f6,f9,hh4,hh5]
      ·rcases f20 with f20|f20
       ·rcases lt_or_ge t (3) with hh10|hh10
        ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f3,f38,f6,f9,hh10,hh7]
        ·linarith only[bad,f10,f13,f15,f20,f22,f27,f38,f4,f6,f9,hh10]
       ·rcases f21 with f21|f21|f21|f21
        ·linarith only[f20,f21]
        ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14 f15 f16 f19 f27 f35 f37 f38 f43 f44 f45 f46 f47 f49 f50 bad f26 hh2 f22 hh4 hh5 hh7 f20 f21; unfold excess65 at *; omega
        ·linarith only[bad,f10,f13,f15,f20,f21,f27,f3,f38,f4,f9,hh7]
        ·linarith only[bad,f10,f13,f15,f20,f21,f27,f3,f38,f6,f9,hh5,hh7]

private theorem rowFirst68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f25 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f26 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-4361081) := by clear * - bad64;omega
 rcases f20 with f20|f20
 ·rcases lt_or_ge (ρ) (1) with ht0|ht0
  ·linarith only[bad,f10,f13,f14,f15,f19,f22,f27,f4,f9,ht0]
  ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f5,f9,ht0]
 ·rcases lt_or_ge (τ/2) (1) with hh1|hh1
  ·linarith only[f11,f20,hh1]
  ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
   ·linarith only[f11,f36,hh1]
   ·linarith only[f13,f20,f22,f36,f6]
   ·linarith only[f0,f14,f20,f22,f36]
   ·linarith only[f0,f14,f20,f22,f33,f36]
   ·linarith only[f13,f19,f20,f22,f34,f36,f6]
   ·linarith only[f0,f1,f13,f14,f20,f22,f35,f36,f6]
   ·linarith only[bad,f0,f1,f10,f11,f13,f15,f19,f22,f27,f36,f4,f9,hh1]
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (8) with hh3|hh3
    ·linarith only[f0,f1,f11,f13,f14,f20,f22,f35,f6,hh1,hh3]
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge ρ (2) with hh5|hh5
      ·linarith only[f0,f1,f14,f22,f25,f35,hh3,hh4,hh5]
      ·rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38
       ·linarith only[bad,f10,f15,f19,f22,f26,f36,f38,f4,f6,f9,hh3,hh5]
       ·linarith only[f13,f20,f22,f38,f6]
       ·linarith only[bad,f10,f13,f16,f20,f22,f26,f36,f38,f4,f9,hh5]
       ·linarith only[bad,f0,f1,f10,f14,f15,f20,f22,f27,f33,f35,f38,f5,f6,f9,hh3]
       ·linarith only[bad,f0,f1,f10,f13,f15,f19,f27,f34,f35,f38,f4,f6,f9,hh3,hh5]
       ·linarith only[f38,hh3]
       ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f38,f4,f5,f9,hh5]
       ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f22,f32,f38,f5,f9,hh5]
       ·linarith only[bad,f0,f1,f10,f13,f14,f16,f20,f22,f33,f38,f5,f9,hh5]
       ·linarith only[bad,f10,f13,f14,f16,f19,f38,f5,f6,f9,hh3,hh5]
       ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f35,f38,f5,f6,f9,hh3,hh5]
       ·linarith only[bad,f0,f1,f10,f13,f14,f16,f19,f22,f38,f5,f6,f9,hh5]
       ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f9 f10 f11 f13 f14 f15 f16 f19 f22 f25 f26 f27 f32 f33 f34 f35 bad f20 hh1 f36 hh3 hh4 hh5 f38; unfold excess65 at *; omega
     ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f9 f10 f11 f13 f14 f15 f16 f19 f22 f25 f26 f27 f32 f33 f34 f35 f38 bad f20 hh1 f36 hh3 hh4; unfold excess65 at *; omega

private theorem rowFirst68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f35 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh0|hh0
 ·rcases f31 with f31|f31|f31
  ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45
   ·linarith only[f0,f1,f14,f19,f33,f45,f7,hh0]
   ·linarith only[f13,f19,f45,f6,f7]
   ·linarith only[f0,f1,f14,f19,f33,f45,f7,hh0]
   ·linarith only[f0,f1,f14,f19,f33,f42,f45,f7,hh0]
   ·linarith only[f0,f1,f13,f14,f19,f33,f43,f45,f6,f7,hh0]
   ·linarith only[f0,f1,f13,f14,f19,f33,f44,f45,f6,f7,hh0]
   ·linarith only[f33,f45,hh0]
   ·rcases lt_or_ge τ (2) with hh3|hh3
    ·linarith only[f0,f1,f14,f19,f45,f7,hh0,hh3]
    ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48
     ·linarith only[f48,hh3]
     ·linarith only[f13,f19,f48,f6,f7]
     ·linarith only[f0,f14,f48,f7,hh3]
     ·linarith only[f0,f14,f19,f42,f48,f7,hh3]
     ·linarith only[f13,f19,f43,f48,f6,f7,hh3]
     ·linarith only[f0,f1,f13,f14,f19,f44,f48,f6,f7,hh3]
     ·linarith only[f45,f48,hh0]
     ·rcases lt_or_ge φ (3) with hh5|hh5
      ·rcases f20 with f20|f20
       ·linarith only[f20,hh3]
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh7|hh7
        ·linarith only[f45,f48,hh5,hh7]
        ·rcases lt_or_ge H (1) with hh8|hh8
         ·rcases lt_or_ge (a) (2) with ht0|ht0
          ·linarith only[bad,f10,f13,f15,f20,f33,f4,f48,f9,hh3,hh7,ht0]
          ·linarith only[bad,f10,f16,f19,f31,f4,f45,f48,f9,hh0,hh8,ht0]
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·linarith only[bad,f0,f1,f10,f15,f20,f3,f33,f4,f48,f9,hh3,hh7,hh8,hh9]
          ·linarith only[bad,f0,f1,f10,f14,f16,f19,f3,f31,f4,f45,f48,f9,hh0,hh9]
      ·rcases lt_or_ge (τ) (3) with ht0|ht0
       ·rcases lt_or_ge (ρ) (1) with split73x0|split73x0
        ·linarith only[bad,f10,f14,f15,f19,f31,f4,f9,hh3,hh5,split73x0]
        ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh5,ht0,split73x0]
       ·rcases lt_or_ge (τ/2) (2) with split73x0|split73x0
        ·linarith only[f11,ht0,split73x0]
        ·linarith only[bad,f10,f11,f13,f14,f16,f31,f4,f48,f5,f9,split73x0]
     ·rcases lt_or_ge (a/2) (1) with hh5|hh5
      ·rcases lt_or_ge φ (3) with hh6|hh6
       ·rcases f20 with f20|f20
        ·linarith only[f20,hh3]
        ·rcases lt_or_ge φ (1) with hh8|hh8
         ·linarith only[bad,f0,f1,f10,f13,f15,f20,f4,f45,f48,f6,f9,hh0,hh3,hh8]
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·linarith only[f0,f1,f11,f14,f19,f45,f7,hh10,hh9]
           ·rcases lt_or_ge (t) (1) with split73x0|split73x0
            ·linarith only[bad,f10,f11,f13,f16,f20,f48,f5,f6,f9,hh10,hh6,split73x0]
            ·linarith only[bad,f10,f11,f16,f20,f3,f4,f48,f6,f9,hh10,hh5,hh6,split73x0]
          ·linarith only[bad,f0,f1,f10,f13,f15,f20,f3,f33,f4,f9,hh3,hh5,hh8,hh9]
       ·rcases lt_or_ge (ρ) (1) with ht0|ht0
        ·linarith only[bad,f10,f14,f15,f19,f31,f4,f9,hh3,hh6,ht0]
        ·rcases lt_or_ge (τ) (3) with ht1|ht1
         ·linarith only[bad,f10,f13,f16,f19,f5,f7,f9,hh6,ht0,ht1]
         ·rcases lt_or_ge (τ/2) (2) with ht2|ht2
          ·linarith only[f11,ht1,ht2]
          ·rcases lt_or_ge (ρ) (2) with ht3|ht3
           ·linarith only[f11,f14,f3,f4,hh5,ht2,ht3]
           ·rcases lt_or_ge (τ/2) (3) with ht4|ht4
            ·linarith only[bad,f10,f11,f13,f16,f19,f5,f7,f9,hh6,ht3,ht4]
            ·rcases lt_or_ge (ρ) (3) with split73x0|split73x0
             ·linarith only[bad,f10,f11,f14,f16,f19,f31,f4,f48,f6,f9,ht4,split73x0]
             ·linarith only[bad,f10,f13,f14,f16,f19,f31,f48,f5,f6,f9,split73x0]
      ·linarith only[bad,f0,f1,f10,f14,f15,f16,f19,f3,f31,f4,f48,f6,f9,hh5]
  ·linarith only[bad,f0,f1,f10,f13,f15,f19,f31,f33,f36,f5,f7,f9,hh0]
  ·linarith only[f0,f1,f19,f31,f33,f7,hh0]
 ·rcases f22 with f22|f22
  ·rcases lt_or_ge (a/2) (1) with hh3|hh3
   ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
    ·linarith only[f0,f12,f14,f3,f4,f8,hh3,hh4]
    ·rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5
     ·linarith only[f13,f19,f43,f6,f7,f8,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f0,f1,f10,f12,f13,f14,f15,f20,f35,f43,f5,f6,f9,hh0,hh4,hh5]
      ·rcases lt_or_ge (τ) (1) with ht0|ht0
       ·linarith only[bad,f10,f12,f13,f15,f20,f22,f35,f5,f9,hh0,hh4,ht0]
       ·linarith only[bad,f10,f13,f15,f20,f3,f33,f35,f4,f9,hh0,hh3,ht0]
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (3) with hh4|hh4
    ·linarith only[f0,f1,f13,f19,f22,f3,f4,f44,f6,f8,hh3,hh4]
    ·rcases f20 with f20|f20
     ·rcases f30 with f30|f30|f30
      ·rcases lt_or_ge t (2) with hh7|hh7
       ·linarith only[bad,f0,f1,f10,f13,f15,f19,f20,f3,f36,f44,f6,f9,hh3,hh4,hh7]
       ·rcases lt_or_ge (a/2) (2) with hh8|hh8
        ·rcases f31 with f31|f31|f31
         ·linarith only[bad,f10,f15,f19,f20,f22,f3,f31,f36,f6,f9,hh3,hh7]
         ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10
          ·linarith only[bad,f0,f1,f10,f15,f3,f31,f36,f4,f6,f8,f9,hh10,hh3,hh7]
          ·linarith only[bad,f0,f1,f10,f13,f15,f19,f3,f36,f4,f8,f9,hh10,hh8]
         ·linarith only[bad,f10,f13,f15,f19,f3,f31,f36,f6,f8,f9,hh3,hh7]
        ·rcases lt_or_ge y (1) with hh10|hh10
         ·linarith only[bad,f10,f13,f15,f20,f22,f3,f36,f4,f9,hh10,hh8]
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11
          ·linarith only[f2,f30,hh11]
          ·linarith only[bad,f10,f13,f15,f2,f20,f22,f36,f4,f9,hh10,hh11]
      ·linarith only[f20,f30]
      ·linarith only[f3,f30,f4,hh3]
     ·rcases f31 with f31|f31|f31
      ·linarith only[bad,f10,f14,f15,f19,f3,f31,f33,f36,f4,f9,hh0,hh3]
      ·rcases lt_or_ge a (3) with hh8|hh8
       ·linarith only[bad,f0,f1,f10,f13,f15,f20,f3,f31,f36,f44,f6,f9,hh3,hh4,hh8]
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9
        ·linarith only[bad,f0,f1,f10,f13,f15,f19,f31,f33,f36,f4,f9,hh8,hh9]
        ·rcases lt_or_ge (a) (5) with ht0|ht0
         ·linarith only[bad,f10,f13,f15,f20,f22,f33,f35,f4,f9,hh9,ht0]
         ·linarith only[bad,f10,f13,f15,f20,f22,f31,f36,f4,f9,ht0]
      ·linarith only[bad,f0,f1,f10,f13,f15,f20,f3,f31,f36,f44,f6,f8,f9,hh3,hh4]
  ·rcases lt_or_ge (ρ/2) (0) with hh3|hh3
   ·linarith only[bad,f10,f12,f14,f15,f19,f22,f36,f4,f8,f9,hh3]
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh4|hh4
    ·linarith only[bad,f10,f14,f15,f22,f35,f5,f7,f8,f9,hh0,hh4]
    ·rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5
     ·linarith only[f13,f19,f43,f6,f7,f8,hh5]
     ·rcases f20 with f20|f20
      ·linarith only[bad,f0,f1,f10,f12,f13,f15,f20,f35,f42,f43,f5,f6,f9,hh0,hh3,hh4,hh5]
      ·rcases lt_or_ge (τ) (1) with ht0|ht0
       ·linarith only[bad,f10,f12,f13,f15,f20,f35,f5,f9,hh0,hh3,hh4,ht0]
       ·linarith only[bad,f10,f12,f13,f15,f20,f33,f36,f4,f9,hh0,hh3,ht0]

theorem certFirst68 {j:ℕ} (lev:j=0) :
 CheckTape68 ⟨357330,1141360,-0,232237,-1141301,1000744,689489⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowFirst68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowFirst68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaTapeFirst70
