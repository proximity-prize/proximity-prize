import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 12500000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
def ucQ76 (h τ:ℤ):ℤ:=if τ%(2*h)=0 ∧ 0≤τ then τ else ucQ h τ

theorem uBlE76 {D:ubN} {S:ubh D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (s:Finset L) :
  8*(∑ x∈s,ucQ76 F.order (tauOrder data x)) ≤
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have nz (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have md:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[←Polynomial.map_mul,derivative_map]
 have b:=uAd5 (F.d0.map jK) (F.e0.map jK)
   (nz _ F.d_nonzero) (nz _ F.e_nonzero) (by rw[md];exact nz _ F.derivative_nonzero) s
 rw[md,natDegree_map_eq_of_injective (jK).injective] at b
 have pos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
 have bound (x:L) (_:x∈s) :
   ucQ76 F.order (tauOrder data x) ≤
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.root_order]
  generalize (F.d0.map jK).rootMultiplicity x = n
  unfold ucQ76
  split_ifs with parity
  ·obtain ⟨c,hc⟩:=Int.dvd_of_emod_eq_zero parity.1
   have hnc:(n:ℤ)=2*c:=mul_left_cancel₀ pos.ne' (by linarith only[hc])
   have hm:(n:ℤ)%2=0:=by omega
   simp [hm]
  unfold ucQ
  split_ifs with e v
  · have en:(n:ℤ)=2:=mul_left_cancel₀ pos.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  · have en:(n:ℤ)=4:=by
      obtain ⟨h₂,h₈⟩:=v
      rw[h₂] at h₈
      omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg pos.le (by omega)) ?_
  rw[← mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by omega) pos.le
 have a:=Finset.sum_le_sum bound
 rw[←Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b pos.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap
 have ha:8*F.order=2^(F.j+3):=by unfold NativeRootLevel.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))≤data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree≤8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,← Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have g':8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree≤8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only [u,g']


def uik76 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def uAC676 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a ρ τ → EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def boostedPaid76 (r:Rate) (price loss W n0 n1 v den E i m:ℤ):Prop:=
  4*(price*262144+10000000+r.den*den)≤
   (16000000+loss)*W+(4*r.z+loss)*n0+(4*r.o+loss)*n1-
   4*r.v*v+4*r.i*i+4*r.m*m-4*r.e*E

end ProximityPrize.SubmissionBinaryLower.ufn.J60

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpHfour0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -x0 ∧ 0 ≤ x0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x1 ∧ 0 ≤ -x1+1)) ∧
  ((0 ≤ a-x1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+4)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+13) ∨ (0 ≤ 5*a+20*ρ-40*τ+20)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+13)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6)) ∧
  ((0 ≤ a+t-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x7-y-ρ+2*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 4*x4-τ ∧ 0 ≤ -4*x4+τ)) ∧
  ((0 ≤ 8*x8-xC ∧ 0 ≤ -8*x8+xC)) ∧
  ((0 ≤ a+t-x0-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+x0+4*x7-y-ρ+2*τ)) ∧
  ((0 ≤ a-x1-2*x9 ∧ 0 ≤ -a+x1+2*x9)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6+1)) ∧
  ((0 ≤ a+t-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x7-y-ρ+2*τ+3)) ∧
  ((0 ≤ -8*x8+τ ∧ 0 ≤ 8*x8-τ+7)) ∧
  ((0 ≤ a-2*x9 ∧ 0 ≤ -a+2*x9+1))
theorem bpFfour0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
  bpHfour0 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (ucQ76 4 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 4*(τ/4) := by clear * - dv; omega
 have gC : (ucQ76 4 τ) = 8*(τ/8) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : ((a+y+ρ-2*τ+t)%4) = (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) := by clear * -; omega
 have g2 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g6 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g7 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g8 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g9 : 0 ≤ τ-8*(τ/8) ∧ 0 ≤ 7-(τ-8*(τ/8)) := by clear * -; omega
 have g10 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHfour0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - hrz; omega
 ·clear * - f0; omega
 ·clear * - f1; omega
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
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f24; omega
 ·clear * - f25; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
 ·clear * - g10; omega
def bpHfour1 (H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -x0 ∧ 0 ≤ x0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x1+2*x2 ∧ 0 ≤ a-x1-2*x2)) ∧
  ((0 ≤ x1 ∧ 0 ≤ -x1+1)) ∧
  ((0 ≤ a-x1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ)) ∧
  ((0 ≤ -2*x4+ρ ∧ 0 ≤ 2*x4-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+8)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+4)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+11)) ∧
  ((0 ≤ -a+1) ∨ (0 ≤ -H) ∨ (0 ≤ -τ+3) ∨ (0 ≤ i-1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ)) ∧
  ((0 ≤ a-2*x6+y+ρ-2*τ ∧ 0 ≤ -a+2*x6-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x7 ∧ 0 ≤ -t+2*x7)) ∧
  ((0 ≤ a+t-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x8-y-ρ+2*τ)) ∧
  ((0 ≤ -a-t+2*x9-y-ρ+2*τ ∧ 0 ≤ a+t-2*x9+y+ρ-2*τ)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ -τ+7) ∨ (0 ≤ t+x9) ∨ (0 ≤ t-4*x10+x9 ∧ 0 ≤ -t+4*x10-x9)) ∧
  ((0 ≤ τ-5) ∨ (0 ≤ -τ+3) ∨ (0 ≤ a-4) ∨ (0 ≤ -a+2) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ H-5) ∨ (0 ≤ -H+3) ∨ (0 ≤ m-1)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 4*x5-τ ∧ 0 ≤ -4*x5+τ)) ∧
  ((0 ≤ 8*x11-xC ∧ 0 ≤ -8*x11+xC)) ∧
  ((0 ≤ a+t-x0-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+x0+4*x8-y-ρ+2*τ)) ∧
  ((0 ≤ a-x1-2*x2 ∧ 0 ≤ -a+x1+2*x2)) ∧
  ((0 ≤ a-2*x2 ∧ 0 ≤ -a+2*x2+1)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ+1)) ∧
  ((0 ≤ -2*x4+ρ ∧ 0 ≤ 2*x4-ρ+1)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ+3)) ∧
  ((0 ≤ a-2*x6+y+ρ-2*τ ∧ 0 ≤ -a+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x7 ∧ 0 ≤ -t+2*x7+1)) ∧
  ((0 ≤ a+t-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x8-y-ρ+2*τ+3)) ∧
  ((0 ≤ a+t-2*x9+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x9-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-4*x10+x9 ∧ 0 ≤ -t+4*x10-x9+3)) ∧
  ((0 ≤ -8*x11+τ ∧ 0 ≤ 8*x11-τ+7))
theorem bpFfour1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
  bpHfour1 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) ((t+(a+y+ρ-2*τ+t)/2)/4) (τ/8) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ+t)/2) (ucQ76 4 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 4*(τ/4) := by clear * - dv; omega
 have gC : (ucQ76 4 τ) = 8*(τ/8) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : ((a+y+ρ-2*τ+t)%4) = (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) := by clear * -; omega
 have g2 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g5 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g6 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g8 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g9 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g10 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g11 : 0 ≤ (t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) ∧ 0 ≤ 3-((t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)) := by clear * -; omega
 have g12 : 0 ≤ τ-8*(τ/8) ∧ 0 ≤ 7-(τ-8*(τ/8)) := by clear * -; omega
 unfold bpHfour1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - hrz; omega
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f24; omega
 ·clear * - f25; omega
 ·clear * - f30; omega
 ·clear * - f31; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
 ·clear * - g10; omega
 ·clear * - g11; omega
 ·clear * - g12; omega
def bpHfour2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -x0 ∧ 0 ≤ x0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x1 ∧ 0 ≤ -x1+1)) ∧
  ((0 ≤ a-x1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+4)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)) ∧
  ((0 ≤ -xA+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6)) ∧
  ((0 ≤ a+t-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x7-y-ρ+2*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 4*x4-τ ∧ 0 ≤ -4*x4+τ)) ∧
  ((0 ≤ 8*x8-xC ∧ 0 ≤ -8*x8+xC)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA ∧ 0 ≤ xA) ∨ (0 ≤ a-1 ∧ 0 ≤ -xA+1 ∧ 0 ≤ xA-1)) ∧
  ((0 ≤ a+t-x0-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+x0+4*x7-y-ρ+2*τ)) ∧
  ((0 ≤ a-x1-2*x9 ∧ 0 ≤ -a+x1+2*x9)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6+1)) ∧
  ((0 ≤ a+t-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x7-y-ρ+2*τ+3)) ∧
  ((0 ≤ -8*x8+τ ∧ 0 ≤ 8*x8-τ+7)) ∧
  ((0 ≤ a-2*x9 ∧ 0 ≤ -a+2*x9+1))
theorem bpFfour2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
  bpHfour2 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (if (1:ℤ) ≤ a then (1:ℤ) else 0) (ucQ76 4 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 4*(τ/4) := by clear * - dv; omega
 have gC : (ucQ76 4 τ) = 8*(τ/8) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have gA : a ≤ 0 ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 0 ∨ 1 ≤ a ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 1 := by clear * -; split_ifs <;> omega
 have g1 : ((a+y+ρ-2*τ+t)%4) = (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) := by clear * -; omega
 have g2 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g6 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g7 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g8 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g9 : 0 ≤ τ-8*(τ/8) ∧ 0 ≤ 7-(τ-8*(τ/8)) := by clear * -; omega
 have g10 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHfour2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - hrz; omega
 ·clear * - f0; omega
 ·clear * - f1; omega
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
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f25; omega
 ·clear * - f26; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f37; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - gA; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
 ·clear * - g10; omega
def bpHfour3 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -x0 ∧ 0 ≤ x0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x1 ∧ 0 ≤ -x1+1)) ∧
  ((0 ≤ a-x1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-16)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+4)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ a-1 ∧ 0 ≤ -a+1)) ∧
  ((0 ≤ -4*x3+τ ∧ 0 ≤ 4*x3-τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5)) ∧
  ((0 ≤ a+t-4*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x6-y-ρ+2*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 4*x3-τ ∧ 0 ≤ -4*x3+τ)) ∧
  ((0 ≤ 8*x7-xC ∧ 0 ≤ -8*x7+xC)) ∧
  ((0 ≤ a+t-x0-4*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+x0+4*x6-y-ρ+2*τ)) ∧
  ((0 ≤ a-x1-2*x8 ∧ 0 ≤ -a+x1+2*x8)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -4*x3+τ ∧ 0 ≤ 4*x3-τ+3)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ a+t-4*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x6-y-ρ+2*τ+3)) ∧
  ((0 ≤ -8*x7+τ ∧ 0 ≤ 8*x7-τ+7)) ∧
  ((0 ≤ a-2*x8 ∧ 0 ≤ -a+2*x8+1))
theorem bpFfour3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
  bpHfour3 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (ucQ76 4 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 4*(τ/4) := by clear * - dv; omega
 have gC : (ucQ76 4 τ) = 8*(τ/8) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : ((a+y+ρ-2*τ+t)%4) = (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) := by clear * -; omega
 have g2 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g8 : 0 ≤ τ-8*(τ/8) ∧ 0 ≤ 7-(τ-8*(τ/8)) := by clear * -; omega
 have g9 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHfour3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - hrz; omega
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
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
 ·clear * - f21; omega
 ·clear * - f23; omega
 ·clear * - f24; omega
 ·clear * - f25; omega
 ·clear * - f26; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
def bpHfour4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -x0 ∧ 0 ≤ x0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x1+2*x2 ∧ 0 ≤ a-x1-2*x2)) ∧
  ((0 ≤ x1 ∧ 0 ≤ -x1+1)) ∧
  ((0 ≤ a-x1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ)) ∧
  ((0 ≤ -2*x4+ρ ∧ 0 ≤ 2*x4-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+4)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -y)) ∧
  ((0 ≤ 7*a+3*y+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ H-a)) ∧
  ((0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ)) ∧
  ((0 ≤ a-2*x6+y+ρ-2*τ ∧ 0 ≤ -a+2*x6-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x7 ∧ 0 ≤ -t+2*x7)) ∧
  ((0 ≤ a+t-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x8-y-ρ+2*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 4*x5-τ ∧ 0 ≤ -4*x5+τ)) ∧
  ((0 ≤ 8*x9-xC ∧ 0 ≤ -8*x9+xC)) ∧
  ((0 ≤ a+t-x0-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+x0+4*x8-y-ρ+2*τ)) ∧
  ((0 ≤ a-x1-2*x2 ∧ 0 ≤ -a+x1+2*x2)) ∧
  ((0 ≤ a-2*x2 ∧ 0 ≤ -a+2*x2+1)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ+1)) ∧
  ((0 ≤ -2*x4+ρ ∧ 0 ≤ 2*x4-ρ+1)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ+3)) ∧
  ((0 ≤ a-2*x6+y+ρ-2*τ ∧ 0 ≤ -a+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x7 ∧ 0 ≤ -t+2*x7+1)) ∧
  ((0 ≤ a+t-4*x8+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x8-y-ρ+2*τ+3)) ∧
  ((0 ≤ -8*x9+τ ∧ 0 ≤ 8*x9-τ+7))
theorem bpFfour4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
  bpHfour4 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (ucQ76 4 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 4*(τ/4) := by clear * - dv; omega
 have gC : (ucQ76 4 τ) = 8*(τ/8) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : ((a+y+ρ-2*τ+t)%4) = (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) := by clear * -; omega
 have g2 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g3 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g5 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g6 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g8 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g9 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g10 : 0 ≤ τ-8*(τ/8) ∧ 0 ≤ 7-(τ-8*(τ/8)) := by clear * -; omega
 unfold bpHfour4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - hrz; omega
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f30; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
 ·clear * - g10; omega
def bpHzero0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -2*x2+ρ ∧ 0 ≤ 2*x2-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+13)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ a+y+ρ-2*τ+φ+1) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x4-xC ∧ 0 ≤ -4*x4+xC)) ∧
  ((0 ≤ a-x0-2*x5 ∧ 0 ≤ -a+x0+2*x5)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ -2*x2+ρ ∧ 0 ≤ 2*x2-ρ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3)) ∧
  ((0 ≤ a-2*x5 ∧ 0 ≤ -a+2*x5+1))
theorem bpFzero0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bpHzero0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g6 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHzero0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f23; omega
 ·clear * - f25; omega
 ·clear * - f27; omega
 ·clear * - f28; omega
 ·clear * - f37; omega
 ·clear * - f40; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
def bpHzero1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+8)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ 7*a+20*ρ-8*τ+11) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+3) ∨ (0 ≤ -8*a-20*ρ+8*τ-5) ∨ (0 ≤ τ-1) ∨ (0 ≤ -τ-1) ∨ (0 ≤ a-8) ∨ (0 ≤ -a+6) ∨ (0 ≤ H-5)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ t+x6-2*x7 ∧ 0 ≤ -t-x6+2*x7+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x6-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ+φ) ∨ (0 ≤ a+4*y+4*ρ-8*τ+4*φ+4) ∨ (0 ≤ y-8*τ+4*φ+4) ∨ (0 ≤ 2*a-t+3*y+2*ρ-8*τ+2*φ+2) ∨ (0 ≤ a-t+2*y+ρ-6*τ+2*φ+2) ∨ (0 ≤ 2*a-t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ a+y+ρ-2*τ+φ+1) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x8-xC ∧ 0 ≤ -4*x8+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ t+x6-2*x7 ∧ 0 ≤ -t-x6+2*x7+1)) ∧
  ((0 ≤ -4*x8+τ ∧ 0 ≤ 4*x8-τ+3))
theorem bpFzero1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bpHzero1 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g8 : 0 ≤ ((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)) := by clear * -; omega
 have g9 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHzero1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f23; omega
 ·clear * - f24; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f31; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f38; omega
 ·clear * - f43; omega
 ·clear * - f44; omega
 ·clear * - f45; omega
 ·clear * - f46; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
def bpHzero2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)) ∧
  ((0 ≤ -xA+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ+φ) ∨ (0 ≤ a+4*y+4*ρ-8*τ+4*φ+4) ∨ (0 ≤ y-8*τ+4*φ+4) ∨ (0 ≤ 2*a-t+3*y+2*ρ-8*τ+2*φ+2) ∨ (0 ≤ a-t+2*y+ρ-6*τ+2*φ+2) ∨ (0 ≤ 2*a-t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ a+y+ρ-2*τ+φ+1) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x4-xC ∧ 0 ≤ -4*x4+xC)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA ∧ 0 ≤ xA) ∨ (0 ≤ a-1 ∧ 0 ≤ -xA+1 ∧ 0 ≤ xA-1)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3))
theorem bpFzero2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bpHzero2 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ) ≤ a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have gA : a ≤ 0 ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 0 ∨ 1 ≤ a ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 1 := by clear * -; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHzero2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f35; omega
 ·clear * - f37; omega
 ·clear * - f38; omega
 ·clear * - f47; omega
 ·clear * - f49; omega
 ·clear * - f50; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - gA; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
def bpHzero3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-16)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ a-1 ∧ 0 ≤ -a+1)) ∧
  ((0 ≤ a-2*x2+y+ρ-2*τ+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x2-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ+φ) ∨ (0 ≤ a+4*y+4*ρ-8*τ+4*φ+4) ∨ (0 ≤ y-8*τ+4*φ+4) ∨ (0 ≤ 2*a-t+3*y+2*ρ-8*τ+2*φ+2) ∨ (0 ≤ a-t+2*y+ρ-6*τ+2*φ+2) ∨ (0 ≤ 2*a-t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x2+y+ρ-2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x2-y-ρ+2*τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x3-xC ∧ 0 ≤ -4*x3+xC)) ∧
  ((0 ≤ a-x0-2*x4 ∧ 0 ≤ -a+x0+2*x4)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ a-2*x2+y+ρ-2*τ ∧ 0 ≤ -a+2*x2-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x3+τ ∧ 0 ≤ 4*x3-τ+3)) ∧
  ((0 ≤ a-2*x4 ∧ 0 ≤ -a+2*x4+1))
theorem bpFzero3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bpHzero3 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g5 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHzero3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f4; omega
 ·clear * - f6; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f36; omega
 ·clear * - f38; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f118; omega
 ·clear * - f115; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
def bpHzero4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -y)) ∧
  ((0 ≤ 7*a+3*y+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ τ-1) ∨ (0 ≤ -a)) ∧
  ((0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ a+y+ρ-2*τ+φ+1) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x5-xC ∧ 0 ≤ -4*x5+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ+3))
theorem bpFzero4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bpHzero4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHzero4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f30; omega
 ·clear * - f31; omega
 ·clear * - f33; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f45; omega
 ·clear * - f48; omega
 ·clear * - f98; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
def bpHj10 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+13)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2+1)) ∧
  ((0 ≤ t-2*x2+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ -2*a+2*t-y-2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a+2*y+ρ-6*τ+φ+1) ∨ (0 ≤ y-4*τ+φ+1) ∨ (0 ≤ a+y+ρ-2*τ+φ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+13) ∨ (0 ≤ 5*a+20*ρ-40*τ+20)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x4-xC ∧ 0 ≤ -4*x4+xC)) ∧
  ((0 ≤ a-x0-2*x5 ∧ 0 ≤ -a+x0+2*x5)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3)) ∧
  ((0 ≤ a-2*x5 ∧ 0 ≤ -a+2*x5+1))
theorem bpFj10 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bpHj10 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g6 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHj10
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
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
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f23; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f28; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f39; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f116; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
def bpHj11 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+8)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ 7*a+20*ρ-8*τ+11) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+3) ∨ (0 ≤ -8*a-20*ρ+8*τ-5) ∨ (0 ≤ τ-1) ∨ (0 ≤ -τ-1) ∨ (0 ≤ a-8) ∨ (0 ≤ -a+6) ∨ (0 ≤ H-5)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ t-2*x5+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ -2*a+2*t-y-2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a+2*y+ρ-6*τ+φ+1) ∨ (0 ≤ y-4*τ+φ+1) ∨ (0 ≤ a+y+ρ-2*τ+φ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x6-xC ∧ 0 ≤ -4*x6+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ -4*x6+τ ∧ 0 ≤ 4*x6-τ+3))
theorem bpFj11 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bpHj11 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g7 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHj11
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f23; omega
 ·clear * - f24; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f31; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f39; omega
 ·clear * - f40; omega
 ·clear * - f41; omega
 ·clear * - f42; omega
 ·clear * - f45; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
def bpHj12 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)) ∧
  ((0 ≤ -xA+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ -τ) ∨ (0 ≤ H-a-1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x4 ∧ 0 ≤ -t+2*x4+1)) ∧
  ((0 ≤ t-2*x4+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ a+t-2*x5+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ t+x5-2*x6 ∧ 0 ≤ -t-x5+2*x6+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x5-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ -2*a+2*t-y-2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a+2*y+ρ-6*τ+φ+1) ∨ (0 ≤ y-4*τ+φ+1) ∨ (0 ≤ a+y+ρ-2*τ+φ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x7-xC ∧ 0 ≤ -4*x7+xC)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA ∧ 0 ≤ xA) ∨ (0 ≤ a-1 ∧ 0 ≤ -xA+1 ∧ 0 ≤ xA-1)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x4 ∧ 0 ≤ -t+2*x4+1)) ∧
  ((0 ≤ a+t-2*x5+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ t+x5-2*x6 ∧ 0 ≤ -t-x5+2*x6+1)) ∧
  ((0 ≤ -4*x7+τ ∧ 0 ≤ 4*x7-τ+3))
theorem bpFj12 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bpHj12 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ) ≤ a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have gA : a ≤ 0 ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 0 ∨ 1 ≤ a ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 1 := by clear * -; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g6 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g7 : 0 ≤ ((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)) := by clear * -; omega
 have g8 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHj12
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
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
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f28; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f37; omega
 ·clear * - f38; omega
 ·clear * - f39; omega
 ·clear * - f40; omega
 ·clear * - f42; omega
 ·clear * - f43; omega
 ·clear * - f44; omega
 ·clear * - f45; omega
 ·clear * - f46; omega
 ·clear * - f48; omega
 ·clear * - f49; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - gA; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
def bpHj13 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-16)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ a-1 ∧ 0 ≤ -a+1)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ -2*a+2*t-y-2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a+2*y+ρ-6*τ+φ+1) ∨ (0 ≤ y-4*τ+φ+1) ∨ (0 ≤ a+y+ρ-2*τ+φ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x2+y+ρ-2*τ ∧ 0 ≤ -a+2*x2-y-ρ+2*τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x3-xC ∧ 0 ≤ -4*x3+xC)) ∧
  ((0 ≤ a-x0-2*x4 ∧ 0 ≤ -a+x0+2*x4)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ a-2*x2+y+ρ-2*τ ∧ 0 ≤ -a+2*x2-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x3+τ ∧ 0 ≤ 4*x3-τ+3)) ∧
  ((0 ≤ a-2*x4 ∧ 0 ≤ -a+2*x4+1))
theorem bpFj13 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bpHj13 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g5 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHj13
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f27; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f38; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
def bpHj14 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -y)) ∧
  ((0 ≤ 7*a+3*y+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ -x0) ∨ (0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ)) ∧
  ((0 ≤ τ-2) ∨ (0 ≤ -τ) ∨ (0 ≤ 8*a+20*ρ-8*τ-5) ∨ (0 ≤ -8*a-20*ρ+8*τ+3) ∨ (0 ≤ H-1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ τ-1) ∨ (0 ≤ -a)) ∧
  ((0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ t-2*x5+φ)) ∧
  ((0 ≤ φ+1)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ -2*a+2*t-y-2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a+2*y+ρ-6*τ+φ+1) ∨ (0 ≤ y-4*τ+φ+1) ∨ (0 ≤ a+y+ρ-2*τ+φ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x7-xC ∧ 0 ≤ -4*x7+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x7+τ ∧ 0 ≤ 4*x7-τ+3))
theorem bpFj14 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bpHj14 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g8 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHj14
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f24; omega
 ·clear * - f28; omega
 ·clear * - f30; omega
 ·clear * - f31; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f37; omega
 ·clear * - f41; omega
 ·clear * - f42; omega
 ·clear * - f43; omega
 ·clear * - f44; omega
 ·clear * - f47; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
def bpHdeep0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -2*x2+ρ ∧ 0 ≤ 2*x2-ρ+1)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+12)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+13) ∨ (0 ≤ 5*a+20*ρ-40*τ+20)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+13)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16)) ∧
  ((0 ≤ a+t-2*x3+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x3-2*x4 ∧ 0 ≤ -x3+2*x4+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ x3) ∨ (0 ≤ -x3+2*x4)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ -t+1) ∨ (0 ≤ t-3) ∨ (0 ≤ -a-y+3) ∨ (0 ≤ a+y-5) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ -y-1) ∨ (0 ≤ y-2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x7-xC ∧ 0 ≤ -4*x7+xC)) ∧
  ((0 ≤ a-x0-2*x8 ∧ 0 ≤ -a+x0+2*x8)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ -2*x2+ρ ∧ 0 ≤ 2*x2-ρ+1)) ∧
  ((0 ≤ a+t-2*x3+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ a+t-4*x4+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x4-y-ρ+2*τ+3)) ∧
  ((0 ≤ a-2*x5+y+ρ-2*τ ∧ 0 ≤ -a+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x6 ∧ 0 ≤ -t+2*x6+1)) ∧
  ((0 ≤ -4*x7+τ ∧ 0 ≤ 4*x7-τ+3)) ∧
  ((0 ≤ a-2*x8 ∧ 0 ≤ -a+2*x8+1))
theorem bpFdeep0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
  bpHdeep0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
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
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g6 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g7 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g8 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g9 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHdeep0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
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
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f23; omega
 ·clear * - f27; omega
 ·clear * - f28; omega
 ·clear * - f29; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f36; omega
 ·clear * - f37; omega
 ·clear * - f97; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f114; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
def bpHdeep1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ H+1)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+8)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+11)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x4 ∧ 0 ≤ -t+2*x4)) ∧
  ((0 ≤ a+t-2*x5+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x5-2*x6 ∧ 0 ≤ -x5+2*x6+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x5-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ x5) ∨ (0 ≤ -x5+2*x6)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ -t+1) ∨ (0 ≤ t-3) ∨ (0 ≤ -a-y+3) ∨ (0 ≤ a+y-5) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ -y-1) ∨ (0 ≤ y-2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x4 ∧ 0 ≤ -t+2*x4)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x7-xC ∧ 0 ≤ -4*x7+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x4 ∧ 0 ≤ -t+2*x4+1)) ∧
  ((0 ≤ a+t-2*x5+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x5-y-ρ+2*τ+1)) ∧
  ((0 ≤ a+t-4*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x6-y-ρ+2*τ+3)) ∧
  ((0 ≤ -4*x7+τ ∧ 0 ≤ 4*x7-τ+3))
theorem bpFdeep1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
  bpHdeep1 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g6 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g8 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHdeep1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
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
 ·clear * - f26; omega
 ·clear * - f31; omega
 ·clear * - f32; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f38; omega
 ·clear * - f39; omega
 ·clear * - f40; omega
 ·clear * - f42; omega
 ·clear * - f43; omega
 ·clear * - f97; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f114; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
def bpHdeep2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)) ∧
  ((0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)) ∧
  ((0 ≤ -xA+1)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ -t+1) ∨ (0 ≤ t-3) ∨ (0 ≤ -a-y+3) ∨ (0 ≤ a+y-5) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ -y-1) ∨ (0 ≤ y-2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x3-τ ∧ 0 ≤ -2*x3+τ)) ∧
  ((0 ≤ 4*x5-xC ∧ 0 ≤ -4*x5+xC)) ∧
  ((0 ≤ -a ∧ 0 ≤ -xA ∧ 0 ≤ xA) ∨ (0 ≤ a-1 ∧ 0 ≤ -xA+1 ∧ 0 ≤ xA-1)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2+1)) ∧
  ((0 ≤ -2*x3+τ ∧ 0 ≤ 2*x3-τ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x5+τ ∧ 0 ≤ 4*x5-τ+3))
theorem bpFdeep2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
  bpHdeep2 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ) ≤ a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have gA : a ≤ 0 ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 0 ∨ 1 ≤ a ∧ (if (1:ℤ) ≤ a then (1:ℤ) else 0) = 1 := by clear * -; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g4 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHdeep2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f21; omega
 ·clear * - f22; omega
 ·clear * - f26; omega
 ·clear * - f27; omega
 ·clear * - f36; omega
 ·clear * - f97; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f114; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - gA; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
def bpHdeep3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ-16)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)) ∧
  ((0 ≤ a-1 ∧ 0 ≤ -a+1)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ -t+1) ∨ (0 ≤ t-3) ∨ (0 ≤ -a-y+3) ∨ (0 ≤ a+y-5) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ -y-1) ∨ (0 ≤ y-2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x1-τ ∧ 0 ≤ -2*x1+τ)) ∧
  ((0 ≤ 4*x4-xC ∧ 0 ≤ -4*x4+xC)) ∧
  ((0 ≤ a-x0-2*x5 ∧ 0 ≤ -a+x0+2*x5)) ∧
  ((0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ+1)) ∧
  ((0 ≤ t-2*x2 ∧ 0 ≤ -t+2*x2+1)) ∧
  ((0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1)) ∧
  ((0 ≤ -4*x4+τ ∧ 0 ≤ 4*x4-τ+3)) ∧
  ((0 ≤ a-2*x5 ∧ 0 ≤ -a+2*x5+1))
theorem bpFdeep3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
  bpHdeep3 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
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
 have f15 : 0 ≤ (ucQ76 2 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 2 τ)-τ+2 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f97 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ 1-t ∨ 0 ≤ t-3 ∨ 0 ≤ 3-a-y ∨ 0 ≤ a+y-5 ∨ 0 ≤ ρ-1 ∨ 0 ≤ -ρ-1 ∨ 0 ≤ -y-1 ∨ 0 ≤ y-2 := by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f98 : 0 ≤ (ucQ76 2 τ) := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f110 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 2*(τ/2)-τ := by clear * - dv; omega
 have f111 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ a+H+y-2*t := by have xx:=s.intt;clear * - xx; omega
 have f112 : 0 ≤ τ := by exact s.ht
 have f113 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 2*(t/2)-t := by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have f104 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g3 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g4 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g5 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 have g6 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 unfold bpHdeep3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f25; omega
 ·clear * - f97; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f114; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
def bpHdeep4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop :=
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1)) ∧
  ((0 ≤ x0 ∧ 0 ≤ -x0+1)) ∧
  ((0 ≤ a-x0)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ a)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ i)) ∧
  ((0 ≤ m)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ H)) ∧
  ((0 ≤ 8*a+20*ρ-8*τ)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ xC-τ+2)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ y ∧ 0 ≤ -y+1)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -y)) ∧
  ((0 ≤ 7*a+3*y+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ -x0) ∨ (0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ)) ∧
  ((0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ x6-2*x7 ∧ 0 ≤ -x6+2*x7+1)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ 0 ∧ 0 ≤ 0)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x6-y-ρ+2*τ)) ∧
  ((0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ x6) ∨ (0 ≤ -x6+2*x7)) ∧
  ((0 ≤ -τ+1) ∨ (0 ≤ τ-3) ∨ (0 ≤ -t+1) ∨ (0 ≤ t-3) ∨ (0 ≤ -a-y+3) ∨ (0 ≤ a+y-5) ∨ (0 ≤ ρ-1) ∨ (0 ≤ -ρ-1) ∨ (0 ≤ -y-1) ∨ (0 ≤ y-2)) ∧
  ((0 ≤ xC)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ)) ∧
  ((0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5)) ∧
  ((0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)) ∧
  ((0 ≤ τ)) ∧
  ((0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ)) ∧
  ((0 ≤ 4*x8-xC ∧ 0 ≤ -4*x8+xC)) ∧
  ((0 ≤ a-x0-2*x1 ∧ 0 ≤ -a+x0+2*x1)) ∧
  ((0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1)) ∧
  ((0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1)) ∧
  ((0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1)) ∧
  ((0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1)) ∧
  ((0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1)) ∧
  ((0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1)) ∧
  ((0 ≤ a+t-4*x7+y+ρ-2*τ ∧ 0 ≤ -a-t+4*x7-y-ρ+2*τ+3)) ∧
  ((0 ≤ -4*x8+τ ∧ 0 ≤ 4*x8-τ+3))
theorem bpFdeep4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
  bpHdeep4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 2 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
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
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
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
 have gt0 : 0 ≤ τ := by exact s.ht
 have gdv : τ = 2*(τ/2) := by clear * - dv; omega
 have gC : (ucQ76 2 τ) = 4*(τ/4) := by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2) := by clear * -; omega
 have g2 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1-(a-2*(a/2)) := by clear * -; omega
 have g3 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ 1-(τ-2*(τ/2)) := by clear * -; omega
 have g4 : 0 ≤ ρ-2*(ρ/2) ∧ 0 ≤ 1-(ρ-2*(ρ/2)) := by clear * -; omega
 have g5 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * -; omega
 have g6 : 0 ≤ t-2*(t/2) ∧ 0 ≤ 1-(t-2*(t/2)) := by clear * -; omega
 have g7 : 0 ≤ (a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)) := by clear * -; omega
 have g8 : 0 ≤ (a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)) := by clear * -; omega
 have g9 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ 3-(τ-4*(τ/4)) := by clear * -; omega
 unfold bpHdeep4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f0; omega
 ·clear * - f1; omega
 ·clear * - f2; omega
 ·clear * - f3; omega
 ·clear * - f4; omega
 ·clear * - f5; omega
 ·clear * - f6; omega
 ·clear * - f7; omega
 ·clear * - f8; omega
 ·clear * - f9; omega
 ·clear * - f10; omega
 ·clear * - f11; omega
 ·clear * - f12; omega
 ·clear * - f13; omega
 ·clear * - f14; omega
 ·clear * - f15; omega
 ·clear * - f16; omega
 ·clear * - f17; omega
 ·clear * - f18; omega
 ·clear * - f19; omega
 ·clear * - f20; omega
 ·clear * - f22; omega
 ·clear * - f24; omega
 ·clear * - f31; omega
 ·clear * - f33; omega
 ·clear * - f34; omega
 ·clear * - f35; omega
 ·clear * - f36; omega
 ·clear * - f37; omega
 ·clear * - f40; omega
 ·clear * - f41; omega
 ·clear * - f42; omega
 ·clear * - f44; omega
 ·clear * - f45; omega
 ·clear * - f97; omega
 ·clear * - f98; omega
 ·clear * - f110; omega
 ·clear * - f111; omega
 ·clear * - f112; omega
 ·clear * - f113; omega
 ·clear * - f114; omega
 ·clear * - f104; omega
 ·clear * - f108; omega
 ·clear * - gt0; omega
 ·clear * - gdv; omega
 ·clear * - gC; omega
 ·clear * - g1; omega
 ·clear * - g2; omega
 ·clear * - g3; omega
 ·clear * - g4; omega
 ·clear * - g5; omega
 ·clear * - g6; omega
 ·clear * - g7; omega
 ·clear * - g8; omega
 ·clear * - g9; omega
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
