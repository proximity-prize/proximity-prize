import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPONE79 {
def byHone0 (H a i m x0 x1 xC y ρ τ:ℤ) : Prop :=
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ 2*x1-xC ∧ 0 ≤ -2*x1+xC))
theorem byFone0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  byHone0 H a i m (a%2) (τ/2) (ucQ76 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gC : (ucQ76 1 τ) = 2*(τ/2) := by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 unfold byHone0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f7; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f22; omega
 ·clear * - f102; omega
 ·clear * - gC; omega
def byHone1 (H a i m t x0 x1 x2 xC y ρ τ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+8)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+1)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+11)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+3) ∨ (0 ≤ -8*a-20*ρ+8*τ-5) ∨ (0 ≤ τ-1) ∨ (0 ≤ -τ-1) ∨ (0 ≤ a-8) ∨ (0 ≤ -a+6) ∨ (0 ≤ H-5)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ 2*x2-xC ∧ 0 ≤ -2*x2+xC)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1))
theorem byFone1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  byHone1 H a i m t (a%2) (a/2) (τ/2) (ucQ76 1 τ) y ρ τ:=by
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
 have f15 : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 1 τ)-τ+1 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have gC : (ucQ76 1 τ) = 2*(τ/2) := by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold byHone1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f25; omega
 ·clear * - f26; omega
 ·clear * - f111; omega
 ·clear * - gC; omega
 ·clear * - g2; omega
def byHone2 (H a i m t x0 x1 xA xC y ρ τ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+1)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)) ∧
  ((0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)) ∧
  ((0 ≤ -xA+1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1))
theorem byFone2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  byHone2 H a i m t (a%2) (a/2) (if (1:ℤ) ≤ a then (1:ℤ) else 0) (ucQ76 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 1 τ)-τ+1 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f102 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold byHone2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f7; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f23; omega
 ·clear * - f25; omega
 ·clear * - f26; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f102; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
def byHone3 (H a i m x0 x2 xC y ρ τ:ℤ) : Prop :=
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-16)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+1)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ a-x0-2*x2 ∧ 0 ≤ -a+x0+2*x2)) ∧
  ((0 ≤ a-2*x2 ∧ 0 ≤ -a+2*x2+1))
theorem byFone3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  byHone3 H a i m (a%2) (a/2) (ucQ76 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 1 τ)-τ+1 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold byHone3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f18; omega
 ·clear * - g1; omega
 ·clear * - g3; omega
def byHone4 (H a i m t x0 x1 x2 x3 xC y ρ τ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -y)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ -x0) ∨ (0 ≤ 8*a+20*ρ-8*τ-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ -x0) ∨ (0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ τ-1) ∨ (0 ≤ -a)) ∧
  ((0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-xC ∧ 0 ≤ -2*x2+xC)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1))
theorem byFone4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  byHone4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) (ucQ76 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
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
 have f15 : 0 ≤ (ucQ76 1 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (ucQ76 1 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have gC : (ucQ76 1 τ) = 2*(τ/2) := by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold byHone4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f23; omega
 ·clear * - f29; omega
 ·clear * - f30; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - gC; omega
 ·clear * - g2; omega
def bxRone2 : Rate:=⟨11839362,2946117,393693,1157192,107903,38338,426875⟩
theorem bxLone2k0 (H a i m x0 x1 xC y ρ τ:ℤ) (hh:byHone0 H a i m x0 x1 xC y ρ τ) :
 0 ≤ 1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*xC-96681*y+6269400*ρ-4200001*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*xC+96681*y-6269400*ρ+4200001*τ-11839363 := by clear * - bad0;omega
 linarith only[bad,f10,f11_1,f13,f14,f15,f18_1,f4_1,f9,gC_1]
theorem bxSone2k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(ucQ76 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+11839362:=by
 have hL:=bxLone2k0 _ _ _ _ _ _ _ _ _ _ (byFone0 s dv info lev)
 linarith only[hL]
theorem bxLone2k1 (H a i m t x0 x1 x2 xC y ρ τ:ℤ) (hh:byHone1 H a i m t x0 x1 x2 xC y ρ τ) :
 0 ≤ 1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*xC-96681*y+6269400*ρ-4200001*τ+2946117:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨_,f11_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f21,f22,f25,f26,⟨_,f111_1⟩,⟨gC,gC_1⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*xC+96681*y-6269400*ρ+4200001*τ-2946118 := by clear * - bad0;omega
 obtain f25|⟨f25,f25_1⟩:=f25
 ·obtain f22|f22|f22:=f22
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain f21|f21:=f21
    ·linarith only[f21,f22]
    ·obtain h1|h1:=lt_or_ge ρ 0
     ·obtain h2|h2:=lt_or_ge a 2
      ·linarith only[f25,f8,h1,h2]
      ·obtain h3|h3:=lt_or_ge x1 1
       ·linarith only[g2_1,h2,h3]
       ·obtain h4|h4:=lt_or_ge ρ (-1)
        ·obtain h5|h5:=lt_or_ge x1 2
         ·linarith only[f25,f8,g2_1,h4,h5]
         ·obtain h6|h6:=lt_or_ge ρ (-2)
          ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
           ·obtain h7|h7:=lt_or_ge a 8
            ·linarith only[f26,f8,h6,h7]
            ·obtain h8|h8:=lt_or_ge x1 4
             ·linarith only[g2_1,h7,h8]
             ·obtain h9|h9:=lt_or_ge ρ (-3)
              ·obtain h10|h10:=lt_or_ge x1 5
               ·linarith only[f21,f8,g2_1,h10,h9]
               ·linarith only[bad,f10,f13,f15,f19_1,f21,f22,f3_1,f4_1,f9,h10]
              ·linarith only[bad,f10,f13,f15,f19_1,f22,f3_1,f9,h7,h8,h9]
           ·linarith only[f21,f26,f8,h6]
           ·linarith only[f22,f26]
           ·linarith only[f26,f8]
           ·obtain h11|h11:=lt_or_ge x1 4
            ·linarith only[f26,g2_1,h11]
            ·obtain h12|h12:=lt_or_ge ρ (-3)
             ·obtain h13|h13:=lt_or_ge x1 5
              ·linarith only[f21,f8,g2_1,h12,h13]
              ·linarith only[bad,f10,f13,f15,f19_1,f21,f22,f3_1,f4_1,f9,h13]
             ·linarith only[bad,f10,f13,f15,f19_1,f22,f26,f3_1,f9,h11,h12]
           ·linarith only[f21,f26,f8,h6]
           ·linarith only[bad,f10,f15,f19_1,f21,f22,f26,f4_1,f9,h6]
          ·obtain h14|h14:=lt_or_ge t 2
           ·linarith only[f13,f18,f6,g2,h14,h5]
           ·linarith only[bad,f10,f13,f15,f19_1,f22,f3_1,f6_1,f9,h14,h5,h6]
        ·linarith only[bad,f10,f13,f15,f19_1,f22,f3_1,f9,h2,h3,h4]
     ·linarith only[bad,f10,f13,f15,f19_1,f22,f5,f7,f9,h1]
   ·linarith only[f19,f22]
  ·obtain h15|h15:=lt_or_ge t 1
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[bad,f10,f13,f15,f18,f19,f22,f5,f6,f9,h15]
    ·obtain h16|h16:=lt_or_ge ρ 1
     ·linarith only[f13,f19,f19_1,f22,f6,h15,h16]
     ·linarith only[bad,f10,f11_1,f13,f19_1,f22,f5,f6,f9,gC_1,h15,h16]
   ·obtain h17|h17:=lt_or_ge x1 1
    ·linarith only[bad,f10,f11_1,f15,f18_1,f22,f4_1,f6_1,f9,g2_1,gC_1,h15,h17]
    ·obtain f20|f20|f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f18_1,f20,f22,f3_1,f4_1,f9,h17]
     ·obtain h18|h18:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f11_1,f15,f18_1,f20,f22,f4_1,f9,gC_1,h18]
      ·linarith only[bad,f10,f11_1,f13,f18_1,f20,f22,f3_1,f9,gC_1,h17,h18]
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f22,f3_1,f4_1,f9,h17]
      ·linarith only[bad,f10,f11_1,f13,f18_1,f19,f20,f3_1,f4_1,f9,gC_1,h17]
     ·linarith only[bad,f10,f13,f15,f18_1,f20,f22,f3_1,f4_1,f9,h17]
  ·obtain h19|h19:=lt_or_ge x0 1
   ·obtain h20|h20:=lt_or_ge ρ 1
    ·obtain h21|h21:=lt_or_ge a 1
     ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·obtain h22|h22:=lt_or_ge t 0
       ·linarith only[f13,f18,f6,f7,h22]
       ·linarith only[bad,f10,f111_1,f15,f19,f19_1,f25,f9,h19,h21,h22]
      ·linarith only[f19,f25,h20,h21]
     ·obtain h23|h23:=lt_or_ge x1 1
      ·linarith only[f3,h19,h21,h23]
      ·obtain h24|h24:=lt_or_ge ρ 0
       ·linarith only[bad,f10,f11_1,f15,f18_1,f22,f25,f9,gC_1,h19,h24]
       ·linarith only[bad,f10,f11_1,f13,f18_1,f22,f3_1,f4,f9,gC_1,h23,h24]
    ·obtain h25|h25:=lt_or_ge xC 3
     ·linarith only[bad,f10,f13,f16,f18_1,f7,f9,h19,h20,h25]
     ·obtain h26|h26:=lt_or_ge x2 2
      ·linarith only[gC,h25,h26]
      ·linarith only[bad,f10,f11_1,f13,f18_1,f25,f9,gC_1,h19,h26]
   ·obtain h27|h27:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain h28|h28:=lt_or_ge ρ 0
      ·linarith only[f18,f22,f6,f8,h27,h28]
      ·linarith only[bad,f10,f13,f15,f19,f19_1,f5,f9,h19,h28]
     ·linarith only[f13,f19_1,f5,f6,h19,h27]
    ·obtain h29|h29:=lt_or_ge ρ 0
     ·obtain h30|h30:=lt_or_ge t 3
      ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[bad,f10,f15,f19,f19_1,f22,f25,f4_1,f6_1,f9,h27]
       ·linarith only[f19,f19_1,f22,f6,h29,h30]
      ·linarith only[bad,f10,f11_1,f15,f18_1,f22,f25,f4_1,f6_1,f9,gC_1,h30]
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f15,f17,f18_1,f4_1,f5,f6_1,f9,h27,h29]
      ·obtain h31|h31:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f11_1,f17,f18_1,f22,f25,f4_1,f9,gC_1,h31]
       ·linarith only[bad,f10,f11_1,f18_1,f22,f25,f4_1,f6_1,f9,gC_1,h27,h31]
      ·linarith only[bad,f10,f17,f18_1,f22,f25,f4_1,f6_1,f9,h27,h29]
 ·linarith only[bad,f10,f11_1,f14,f18_1,f25,f25_1,f5,f7,f9,gC_1]
theorem bxSone2k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(ucQ76 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+2946117:=by
 have hL:=bxLone2k1 _ _ _ _ _ _ _ _ _ _ _ _ (byFone1 s dv info lev)
 linarith only[hL]
theorem bxLone2k2 (H a i m t x0 x1 xA xC y ρ τ:ℤ) (hh:byHone2 H a i m t x0 x1 xA xC y ρ τ) :
 0 ≤ 1492240*H+2507760*a+107903*i+426875*m-1157192*x0-38338*xA+2486719*xC-96681*y+6269400*ρ-4200001*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,_,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1492240*H-2507760*a-107903*i-426875*m+1157192*x0+38338*xA-2486719*xC+96681*y-6269400*ρ+4200001*τ-1 := by clear * - bad0;omega
 obtain f23|f23:=f23
 ·obtain f20|f20|f20|f20:=f20
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h1]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f15,f19_1,f20,f23,f26,f4_1,f9,g2_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f18,f20,f23,f26,f9,g1,h2,h3]
      ·linarith only[bad,f10,f111_1,f13,f15,f19_1,f20,f23,f26,f4_1,f9,h3]
   ·linarith only[f19,f20]
  ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·obtain h4|h4:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f25_1,f5,f7,f9]
     ·linarith only[f111,f13,f19_1,f7,h4]
    ·obtain h5|h5:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f20,f25,f25_1,f5,f9,h5]
     ·linarith only[bad,f10,f111_1,f16,f18_1,f20,f25,f25_1,f5,f9,h4,h5]
   ·obtain h6|h6:=lt_or_ge ρ 1
    ·linarith only[bad,f10,f15,f16,f18_1,f20,f23,f26,f4_1,f9,h6]
    ·linarith only[bad,f10,f13,f16,f18_1,f20,f25,f26,f4_1,f9,h6]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h7|h7:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h7]
    ·obtain h8|h8:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f112,f15,f19_1,f20,f26,f3,f4_1,f9,h7,h8]
     ·obtain h9|h9:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f18,f19,f23,f26,f9,g1,h8,h9]
      ·linarith only[bad,f10,f111_1,f13,f15,f19,f19_1,f23,f26,f4_1,f9,h9]
   ·linarith only[bad,f10,f13,f16,f18_1,f19,f20,f26,f4_1,f5,f9]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h10|h10:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h10]
    ·obtain h11|h11:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f15,f19,f19_1,f23,f26,f3,f4_1,f9,h10,h11]
     ·linarith only[bad,f10,f112,f13,f15,f19_1,f20,f26,f3_1,f4_1,f9,h11]
   ·linarith only[bad,f10,f13,f16,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
  ·obtain h12|h12:=lt_or_ge t 1
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25_1,f5,f7,f9]
    ·linarith only[f111,f13,f19_1,f7,h12]
   ·obtain h13|h13:=lt_or_ge ρ 1
    ·linarith only[bad,f10,f14,f15,f18_1,f23,f25,f25_1,f5,f9,h13]
    ·linarith only[bad,f10,f111_1,f16,f18_1,f23,f25,f25_1,f5,f9,h12,h13]
  ·obtain h14|h14:=lt_or_ge ρ 1
   ·linarith only[bad,f10,f15,f16,f18_1,f23,f25,f26,f4_1,f9,h14]
   ·linarith only[bad,f10,f13,f16,f18_1,f23,f25,f26,f4_1,f9,h14]
theorem bxSone2k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(ucQ76 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bxLone2k2 _ _ _ _ _ _ _ _ _ _ _ _ (byFone2 s dv info lev)
 linarith only[hL]
theorem bxLone2k3 (H a i m x0 x2 xC y ρ τ:ℤ) (hh:byHone3 H a i m x0 x2 xC y ρ τ) :
 0 ≤ 1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*xC-96681*y+6269400*ρ-4200001*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*xC+96681*y-6269400*ρ+4200001*τ+393692 := by clear * - bad0;omega
 linarith only[bad,f10,f13,f14,f15,f16,f18_1,f9,g1,g3_1]
theorem bxSone2k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(ucQ76 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))-393693:=by
 have hL:=bxLone2k3 _ _ _ _ _ _ _ _ _ _ (byFone3 s dv info lev)
 linarith only[hL]
theorem bxLone2k4 (H a i m t x0 x1 x2 x3 xC y ρ τ:ℤ) (hh:byHone4 H a i m t x0 x1 x2 x3 xC y ρ τ) :
 0 ≤ 1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*xC-96681*y+6269400*ρ-4200001*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,f111_1⟩,f112,⟨gC,gC_1⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*xC+96681*y-6269400*ρ+4200001*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge ρ 1
  ·obtain f23|f23|f23|⟨f23,f23_1⟩:=f23
   ·linarith only[bad,f10,f13,f15,f18,f23,f30,f5,f7,f9]
   ·obtain h2|h2:=lt_or_ge H 1
    ·obtain h3|h3:=lt_or_ge t 1
     ·linarith only[f112,f13,f18,f23,f6,h1,h3]
     ·obtain h4|h4:=lt_or_ge x1 1
      ·linarith only[bad,f10,f111_1,f15,f30,f4_1,f9,g2_1,h1,h2,h3,h4]
      ·linarith only[bad,f10,f11_1,f13,f15,f18,f30,f3_1,f9,gC_1,h1,h4]
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f15,f19,f23,f30,f4_1,f5,f9,h2]
     ·obtain h5|h5:=lt_or_ge a 2
      ·obtain h6|h6:=lt_or_ge τ 1
       ·linarith only[bad,f10,f15,f19,f23,f5,f9,h2,h5,h6]
       ·linarith only[f23,h1,h5,h6]
      ·obtain h7|h7:=lt_or_ge x1 1
       ·linarith only[g2_1,h5,h7]
       ·linarith only[bad,f10,f11_1,f15,f18,f30,f3_1,f9,gC_1,h2,h5,h7]
   ·obtain h8|h8:=lt_or_ge x1 1
    ·linarith only[bad,f10,f13,f14,f15,f23,f3,f30,f9,h1,h8]
    ·linarith only[bad,f10,f11_1,f15,f18,f23,f30,f3_1,f9,gC_1,h1,h8]
   ·linarith only[bad,f10,f11_1,f14,f15,f18,f23,f30,f4_1,f9,gC_1]
  ·obtain f17|f17|f17:=f17
   ·linarith only[bad,f10,f13,f15,f17,f18_1,f5,f7,f9,h1]
   ·obtain h9|h9:=lt_or_ge x3 1
    ·obtain h10|h10:=lt_or_ge t 1
     ·linarith only[f12_1,f17,f18,f30,f6,h10,h9]
     ·linarith only[bad,f10,f11_1,f18,f30,f4_1,f5,f6_1,f9,gC_1,h1,h10]
    ·linarith only[bad,f10,f11_1,f12,f13,f18,f30,f5,f7,f9,gC_1,h9]
   ·linarith only[bad,f10,f13,f17,f18,f30,f5,f7,f9,h1]
 ·obtain f20|f20|f20:=f20
  ·linarith only[bad,f10,f11_1,f13,f18_1,f20,f30,f4_1,f5,f9,gC_1]
  ·obtain f19|f19:=f19
   ·obtain h11|h11:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f6,f7,f9,h11]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f20,f29,f6_1,f9,h11]
   ·linarith only[bad,f10,f112,f13,f15,f19,f20,f30,f7,f9]
  ·obtain f19|f19:=f19
   ·obtain h12|h12:=lt_or_ge ρ 0
    ·obtain h13|h13:=lt_or_ge x3 0
     ·obtain h14|h14:=lt_or_ge a 3
      ·linarith only[f112,f20,h12,h14]
      ·obtain h15|h15:=lt_or_ge ρ (-1)
       ·obtain h16|h16:=lt_or_ge a 6
        ·linarith only[f112,f13,f18_1,f30,h15,h16]
        ·obtain h17|h17:=lt_or_ge x1 3
         ·linarith only[g2_1,h16,h17]
         ·linarith only[bad,f10,f112,f13,f15,f18_1,f30,f3_1,f4_1,f9,h17]
       ·linarith only[bad,f10,f13,f15,f18_1,f19,f4_1,f9,h14,h15]
     ·linarith only[f12,h12,h13]
    ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f5,f9,h12]
   ·obtain h18|h18:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f15,f18,f20,f30,f5,f6,f9,h18]
    ·obtain h19|h19:=lt_or_ge x1 1
     ·linarith only[bad,f10,f112,f15,f19,f3,f30,f4_1,f6_1,f9,h18,h19]
     ·obtain h20|h20:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f112,f13,f15,f19,f30,f3_1,f9,h19,h20]
      ·linarith only[bad,f10,f11,f13,f15,f19,f30,f4_1,f6_1,f9,gC,h20]
 ·obtain f20|f20|f20:=f20
  ·linarith only[bad,f10,f11_1,f13,f18_1,f20,f30,f4_1,f5,f9,gC_1]
  ·obtain f19|f19:=f19
   ·obtain h21|h21:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f6,f7,f9,h21]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f111_1,f14,f15,f18_1,f19,f20,f29,f9,h21]
   ·linarith only[bad,f10,f112,f13,f15,f19,f20,f30,f7,f9]
  ·obtain f19|f19:=f19
   ·obtain h22|h22:=lt_or_ge ρ 0
    ·linarith only[bad,f10,f112,f13,f15,f18_1,f30,f4_1,f9,h22]
    ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f5,f9,h22]
   ·obtain h23|h23:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f15,f18,f20,f30,f5,f6,f9,h23]
    ·linarith only[bad,f10,f112,f13,f15,f19,f30,f4_1,f6_1,f9,h23]
theorem bxSone2k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(ucQ76 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+0:=by
 have hL:=bxLone2k4 _ _ _ _ _ _ _ _ _ _ _ _ _ (byFone4 s dv info lev)
 linarith only[hL]
theorem bxCone2 {j:ℕ} (lev:True) :
 uAC676 ⟨313470,1492240,0,-96681,-1692241,2486719,0⟩ bxRone2 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bxSone2k0 s div info lev
  norm_num [bxRone2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone2k1 s div info lev
  norm_num [bxRone2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone2k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bxRone2,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bxSone2k3 s div info lev
  norm_num [bxRone2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone2k4 s div info lev
  norm_num [bxRone2,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEone2 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bxRone2.total
  ((⟨313470,1492240,0,-96681,-1692241,2486719,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRone2
   4200001 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRone2,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bxRone3 : Rate:=⟨6100009,5727531,393693,999995,107903,499970,426875⟩
theorem bxLone3k0 (H a i m x0 x1 xC y ρ τ:ℤ) (hh:byHone0 H a i m x0 x1 xC y ρ τ) :
 0 ≤ 1800000*H+2200000*a+107903*i+426875*m-999995*x0+2499998*xC-100001*y+5500000*ρ-4199997*τ+6100009:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f22,f102,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1800000*H-2200000*a-107903*i-426875*m+999995*x0-2499998*xC+100001*y-5500000*ρ+4199997*τ-6100010 := by clear * - bad0;omega
 obtain f22|f22|f22:=f22
 ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19_1,f22,f4_1,f9]
  ·linarith only[f19,f22]
 ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f22,f4_1,f5,f9,gC_1]
 ·obtain h1|h1:=lt_or_ge ρ 0
  ·linarith only[bad,f10,f11_1,f14,f15,f18_1,f22,f4_1,f9,gC_1,h1]
  ·obtain f102|f102|f102:=f102
   ·linarith only[bad,f10,f102,f13,f15,f18_1,f5,f7,f9,h1]
   ·obtain h2|h2:=lt_or_ge ρ 1
    ·linarith only[bad,f10,f102,f11_1,f14,f18_1,f22,f4_1,f9,gC_1,h2]
    ·linarith only[bad,f10,f11_1,f13,f18_1,f22,f5,f7,f9,gC_1,h2]
   ·linarith only[bad,f10,f102,f13,f18_1,f22,f5,f7,f9,h1]
theorem bxSone3k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  275000*((8*a+20*ρ-8*τ))+1800000*(H)-100001*(y)-1999997*(τ)+2499998*(ucQ76 1 τ)+107903*(i)+426875*(m)-999995*((a%2))+6100009:=by
 have hL:=bxLone3k0 _ _ _ _ _ _ _ _ _ _ (byFone0 s dv info lev)
 linarith only[hL]
theorem bxLone3k1 (H a i m t x0 x1 x2 xC y ρ τ:ℤ) (hh:byHone1 H a i m t x0 x1 x2 xC y ρ τ) :
 0 ≤ 1800000*H+2200000*a+107903*i+426875*m-999995*x0+2499998*xC-100001*y+5500000*ρ-4199997*τ+5727531:=by
 obtain ⟨_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,_,_,⟨_,f18_1⟩,f19,_,_,f22,f25,_,_,⟨_,gC_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1800000*H-2200000*a-107903*i-426875*m+999995*x0-2499998*xC+100001*y-5500000*ρ+4199997*τ-5727532 := by clear * - bad0;omega
 obtain f25|⟨f25,f25_1⟩:=f25
 ·obtain f22|f22|f22:=f22
  ·linarith only[bad,f10,f13,f15,f18_1,f22,f25,f4_1,f9]
  ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f22,f4_1,f5,f9,gC_1]
  ·obtain h1|h1:=lt_or_ge x0 1
   ·obtain h2|h2:=lt_or_ge ρ 1
    ·obtain h3|h3:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f18_1,f25,f9,h1,h2,h3]
     ·linarith only[bad,f10,f11_1,f13,f15,f18_1,f22,f9,gC_1,h1,h3]
    ·linarith only[bad,f10,f11_1,f13,f18_1,f25,f7,f9,gC_1,h1,h2]
   ·obtain h4|h4:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f22,f5,f9,h1]
     ·linarith only[f13,f19_1,f5,f6,h1,h4]
    ·linarith only[bad,f10,f11_1,f15,f18_1,f22,f25,f4_1,f6_1,f9,gC_1,h4]
 ·linarith only[bad,f10,f11_1,f14,f18_1,f25,f25_1,f5,f7,f9,gC_1]
theorem bxSone3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  275000*((8*a+20*ρ-8*τ))+1800000*(H)-100001*(y)-1999997*(τ)+2499998*(ucQ76 1 τ)+107903*(i)+426875*(m)-999995*((a%2))+5727531:=by
 have hL:=bxLone3k1 _ _ _ _ _ _ _ _ _ _ _ _ (byFone1 s dv info lev)
 linarith only[hL]
theorem bxLone3k2 (H a i m t x0 x1 xA xC y ρ τ:ℤ) (hh:byHone2 H a i m t x0 x1 xA xC y ρ τ) :
 0 ≤ 1800000*H+2200000*a+107903*i+426875*m-999995*x0-499970*xA+2499998*xC-100001*y+5500000*ρ-4199997*τ:=by
 obtain ⟨⟨f3,_⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,f102,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1800000*H-2200000*a-107903*i-426875*m+999995*x0+499970*xA-2499998*xC+100001*y-5500000*ρ+4199997*τ-1 := by clear * - bad0;omega
 obtain f23|f23:=f23
 ·obtain f20|f20|f20|f20:=f20
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h1|h1:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19_1,f20,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h1]
    ·obtain h2|h2:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f15,f19_1,f20,f23,f26,f4_1,f9,g2_1,h1,h2]
     ·obtain h3|h3:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f18,f20,f23,f26,f9,g1,h2,h3]
      ·obtain h4|h4:=lt_or_ge x1 2
       ·linarith only[bad,f10,f111_1,f15,f19_1,f20,f23,f26,f3,f4_1,f9,h3,h4]
       ·obtain h5|h5:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f18,f20,f23,f26,f9,g1,h4,h5]
        ·linarith only[bad,f10,f111_1,f13,f15,f19_1,f20,f23,f26,f4_1,f9,h5]
   ·linarith only[f19,f20]
  ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·obtain h6|h6:=lt_or_ge t 1
    ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f20,f25_1,f5,f7,f9]
     ·linarith only[f111,f13,f19_1,f7,h6]
    ·obtain h7|h7:=lt_or_ge ρ 1
     ·linarith only[bad,f10,f14,f15,f18_1,f20,f25,f25_1,f5,f9,h7]
     ·linarith only[bad,f10,f111_1,f16,f18_1,f20,f25,f25_1,f5,f9,h6,h7]
   ·obtain h8|h8:=lt_or_ge ρ 1
    ·linarith only[bad,f10,f15,f16,f18_1,f20,f23,f26,f4_1,f9,h8]
    ·obtain f102|f102|f102:=f102
     ·linarith only[bad,f10,f102,f13,f15,f18_1,f25,f26,f4_1,f9,h8]
     ·obtain h9|h9:=lt_or_ge ρ 2
      ·linarith only[bad,f10,f102,f16,f18_1,f20,f25,f26,f4_1,f9,h9]
      ·linarith only[bad,f10,f13,f16,f18_1,f20,f25,f26,f4_1,f9,h9]
     ·linarith only[bad,f10,f102,f13,f18_1,f20,f25,f26,f4_1,f9,h8]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h10|h10:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h10]
    ·obtain h11|h11:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f112,f15,f19_1,f20,f26,f3,f4_1,f9,h10,h11]
     ·obtain h12|h12:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f18,f19,f23,f26,f9,g1,h11,h12]
      ·obtain h13|h13:=lt_or_ge x1 2
       ·linarith only[bad,f10,f111_1,f15,f19,f19_1,f23,f26,f3,f4_1,f9,h12,h13]
       ·obtain h14|h14:=lt_or_ge t 3
        ·linarith only[bad,f10,f111,f13,f15,f18,f19,f23,f26,f9,g1,h13,h14]
        ·linarith only[bad,f10,f111_1,f13,f15,f19,f19_1,f23,f26,f4_1,f9,h14]
   ·linarith only[bad,f10,f13,f16,f18_1,f19,f20,f26,f4_1,f5,f9]
  ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain h15|h15:=lt_or_ge t 1
    ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,f18,f25,h15]
    ·obtain h16|h16:=lt_or_ge x1 1
     ·linarith only[bad,f10,f111_1,f15,f19,f19_1,f23,f26,f3,f4_1,f9,h15,h16]
     ·obtain h17|h17:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f13,f15,f18,f19,f23,f26,f9,g1,h16,h17]
      ·linarith only[bad,f10,f111_1,f112,f13,f15,f19_1,f20,f26,f4_1,f9,h17]
   ·linarith only[bad,f10,f13,f16,f18_1,f19,f20,f26,f4_1,f5,f9]
 ·obtain ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
  ·obtain h18|h18:=lt_or_ge t 1
   ·obtain ⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[bad,f10,f13,f15,f19,f19_1,f23,f25_1,f5,f7,f9]
    ·linarith only[f111,f13,f19_1,f7,h18]
   ·obtain h19|h19:=lt_or_ge ρ 1
    ·linarith only[bad,f10,f14,f15,f18_1,f23,f25,f25_1,f5,f9,h19]
    ·linarith only[bad,f10,f111_1,f16,f18_1,f23,f25,f25_1,f5,f9,h18,h19]
  ·obtain h20|h20:=lt_or_ge ρ 1
   ·linarith only[bad,f10,f15,f16,f18_1,f23,f25,f26,f4_1,f9,h20]
   ·obtain f102|f102|f102:=f102
    ·linarith only[bad,f10,f102,f13,f15,f18_1,f25,f26,f4_1,f9,h20]
    ·obtain h21|h21:=lt_or_ge ρ 2
     ·linarith only[bad,f10,f102,f16,f18_1,f23,f25,f26,f4_1,f9,h21]
     ·linarith only[bad,f10,f13,f16,f18_1,f23,f25,f26,f4_1,f9,h21]
    ·linarith only[bad,f10,f102,f13,f18_1,f23,f25,f26,f4_1,f9,h20]
theorem bxSone3k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  275000*((8*a+20*ρ-8*τ))+1800000*(H)-100001*(y)-1999997*(τ)+2499998*(ucQ76 1 τ)+107903*(i)+426875*(m)-999995*((a%2))-499970*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bxLone3k2 _ _ _ _ _ _ _ _ _ _ _ _ (byFone2 s dv info lev)
 linarith only[hL]
theorem bxLone3k3 (H a i m x0 x2 xC y ρ τ:ℤ) (hh:byHone3 H a i m x0 x2 xC y ρ τ) :
 0 ≤ 1800000*H+2200000*a+107903*i+426875*m-999995*x0+2499998*xC-100001*y+5500000*ρ-4199997*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1800000*H-2200000*a-107903*i-426875*m+999995*x0-2499998*xC+100001*y-5500000*ρ+4199997*τ+393692 := by clear * - bad0;omega
 linarith only[bad,f10,f13,f14,f15,f16,f18_1,f9,g1,g3_1]
theorem bxSone3k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  275000*((8*a+20*ρ-8*τ))+1800000*(H)-100001*(y)-1999997*(τ)+2499998*(ucQ76 1 τ)+107903*(i)+426875*(m)-999995*((a%2))-393693:=by
 have hL:=bxLone3k3 _ _ _ _ _ _ _ _ _ _ (byFone3 s dv info lev)
 linarith only[hL]
theorem bxLone3k4 (H a i m t x0 x1 x2 x3 xC y ρ τ:ℤ) (hh:byHone4 H a i m t x0 x1 x2 x3 xC y ρ τ) :
 0 ≤ 1800000*H+2200000*a+107903*i+426875*m-999995*x0+2499998*xC-100001*y+5500000*ρ-4199997*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,f111_1⟩,f112,⟨gC,gC_1⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1800000*H-2200000*a-107903*i-426875*m+999995*x0-2499998*xC+100001*y-5500000*ρ+4199997*τ-1 := by clear * - bad0;omega
 obtain f30|f30|f30:=f30
 ·obtain h1|h1:=lt_or_ge ρ 1
  ·obtain f23|f23|f23|⟨f23,f23_1⟩:=f23
   ·linarith only[bad,f10,f13,f15,f18,f23,f30,f5,f7,f9]
   ·obtain h2|h2:=lt_or_ge H 1
    ·obtain h3|h3:=lt_or_ge t 1
     ·linarith only[f112,f13,f18,f23,f6,h1,h3]
     ·obtain h4|h4:=lt_or_ge x1 1
      ·linarith only[bad,f10,f111_1,f15,f30,f4_1,f9,g2_1,h1,h2,h3,h4]
      ·linarith only[bad,f10,f11_1,f13,f15,f18,f30,f3_1,f9,gC_1,h1,h4]
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f15,f19,f23,f30,f4_1,f5,f9,h2]
     ·obtain h5|h5:=lt_or_ge a 2
      ·obtain h6|h6:=lt_or_ge τ 1
       ·linarith only[bad,f10,f15,f19,f23,f5,f9,h2,h5,h6]
       ·linarith only[f23,h1,h5,h6]
      ·obtain h7|h7:=lt_or_ge x1 1
       ·linarith only[g2_1,h5,h7]
       ·linarith only[bad,f10,f11_1,f15,f18,f30,f3_1,f9,gC_1,h2,h5,h7]
   ·obtain h8|h8:=lt_or_ge x1 1
    ·linarith only[bad,f10,f13,f14,f15,f23,f3,f30,f9,h1,h8]
    ·linarith only[bad,f10,f11_1,f15,f18,f23,f30,f3_1,f9,gC_1,h1,h8]
   ·linarith only[bad,f10,f11_1,f14,f15,f18,f23,f30,f4_1,f9,gC_1]
  ·obtain f17|f17|f17:=f17
   ·linarith only[bad,f10,f13,f15,f17,f18_1,f5,f7,f9,h1]
   ·obtain h9|h9:=lt_or_ge x3 1
    ·obtain h10|h10:=lt_or_ge t 1
     ·linarith only[f12_1,f17,f18,f30,f6,h10,h9]
     ·obtain f19|f19:=f19
      ·linarith only[f17,f19]
      ·linarith only[bad,f10,f11_1,f14,f19,f30,f4_1,f6_1,f9,gC_1,h1,h10]
    ·linarith only[bad,f10,f11_1,f12,f13,f18,f30,f5,f7,f9,gC_1,h9]
   ·linarith only[bad,f10,f13,f17,f18,f30,f5,f7,f9,h1]
 ·obtain f20|f20|f20:=f20
  ·linarith only[bad,f10,f11_1,f13,f18_1,f20,f30,f4_1,f5,f9,gC_1]
  ·obtain f19|f19:=f19
   ·obtain h11|h11:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f6,f7,f9,h11]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f14,f15,f18_1,f19,f20,f29,f6_1,f9,h11]
   ·linarith only[bad,f10,f112,f13,f15,f19,f20,f30,f7,f9]
  ·obtain f19|f19:=f19
   ·obtain h12|h12:=lt_or_ge ρ 0
    ·obtain h13|h13:=lt_or_ge x3 0
     ·obtain h14|h14:=lt_or_ge a 3
      ·linarith only[f112,f20,h12,h14]
      ·obtain h15|h15:=lt_or_ge ρ (-1)
       ·obtain h16|h16:=lt_or_ge a 6
        ·linarith only[f112,f13,f18_1,f30,h15,h16]
        ·obtain h17|h17:=lt_or_ge x1 3
         ·linarith only[g2_1,h16,h17]
         ·linarith only[bad,f10,f112,f13,f15,f18_1,f30,f3_1,f4_1,f9,h17]
       ·linarith only[bad,f10,f13,f15,f18_1,f19,f4_1,f9,h14,h15]
     ·linarith only[f12,h12,h13]
    ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f5,f9,h12]
   ·obtain h18|h18:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f15,f18,f20,f30,f5,f6,f9,h18]
    ·obtain h19|h19:=lt_or_ge x1 1
     ·linarith only[bad,f10,f112,f15,f19,f3,f30,f4_1,f6_1,f9,h18,h19]
     ·obtain h20|h20:=lt_or_ge t 2
      ·linarith only[bad,f10,f111,f112,f13,f15,f19,f30,f3_1,f9,h19,h20]
      ·linarith only[bad,f10,f11,f13,f15,f19,f30,f4_1,f6_1,f9,gC,h20]
 ·obtain f20|f20|f20:=f20
  ·linarith only[bad,f10,f11_1,f13,f18_1,f20,f30,f4_1,f5,f9,gC_1]
  ·obtain f19|f19:=f19
   ·obtain h21|h21:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f14,f15,f19,f20,f6,f7,f9,h21]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f111_1,f14,f15,f18_1,f19,f20,f29,f9,h21]
   ·linarith only[bad,f10,f112,f13,f15,f19,f20,f30,f7,f9]
  ·obtain f19|f19:=f19
   ·obtain h22|h22:=lt_or_ge ρ 0
    ·linarith only[bad,f10,f112,f13,f15,f18_1,f30,f4_1,f9,h22]
    ·linarith only[bad,f10,f13,f15,f18_1,f19,f20,f5,f9,h22]
   ·obtain h23|h23:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f15,f18,f20,f30,f5,f6,f9,h23]
    ·linarith only[bad,f10,f112,f13,f15,f19,f30,f4_1,f6_1,f9,h23]
theorem bxSone3k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  275000*((8*a+20*ρ-8*τ))+1800000*(H)-100001*(y)-1999997*(τ)+2499998*(ucQ76 1 τ)+107903*(i)+426875*(m)-999995*((a%2))+0:=by
 have hL:=bxLone3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ (byFone4 s dv info lev)
 linarith only[hL]
theorem bxCone3 {j:ℕ} (lev:True) :
 uAC676 ⟨275000,1800000,0,-100001,-1999997,2499998,0⟩ bxRone3 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bxSone3k0 s div info lev
  norm_num [bxRone3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone3k1 s div info lev
  norm_num [bxRone3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone3k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bxRone3,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bxSone3k3 s div info lev
  norm_num [bxRone3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSone3k4 s div info lev
  norm_num [bxRone3,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEone3 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bxRone3.total
  ((⟨275000,1800000,0,-100001,-1999997,2499998,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRone3
   4199996 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRone3,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPONE79 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
