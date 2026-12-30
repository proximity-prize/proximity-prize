import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option Elab.async false
set_option linter.all false
section UnitBetaEven65
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open Polynomial ubY ubQ BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L
def W5 (h u:ℤ):=if u=2*h then u else if h=2/\ u=8 then u else max 0 (u-h)
theorem RtX {D:Mt} {S:Ra D} {p q r:Fld[X]}
  {data:A0x S p q r} (F:BJm data) (s:Finset L):
  8*(∑ x∈s,W5 F.order (AlO data x))<=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have nz (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have md:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=HC7 (F.d0.map jK) (F.e0.map jK)
   (nz _ F.Ic5) (nz _ F.GTY) (by rw[md];exact nz _ F.LEC) s
 rw[md,natDegree_map_eq_of_injective (jK).injective] at b
 have pos:(0:ℤ)<F.order:=by exact_mod_cast F.EqC
 have bound (x:L) (_:x∈s):
   W5 F.order (AlO data x)<=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.IcO]
  generalize (F.d0.map jK).rootMultiplicity x=n
  unfold W5
  split_ifs with e v
  . have en:(n:ℤ)=2:=mul_left_cancel₀ pos.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  . have en:(n:ℤ)=4:=by
      obtain ⟨AM1,GqC⟩:=v
      rw[AM1] at GqC
      omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg pos.le (by omega)) ?_
  rw[<-mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by omega) pos.le
 have a:=Finset.sum_le_sum bound
 rw[<-Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b pos.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.IZ8
 have ha:8*F.order=2^(F.j+3):=by unfold BJm.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.Px,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,<-Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have g':8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only [u,g']
def uik (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (W5 h τ) φ+r.node k+(r.i*i+r.m*m)
def ulU:SK:=⟨6291243,3002490,3936928,1003588,56791,283376,224671⟩
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaEven65
section UnitBetaOrders66
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ
set_option maxHeartbeats 1200000
theorem YC.uuO {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:YC 4 l a H ρ τ y t φ i m):
    4*a<=8*a+20*ρ-8*τ+4*H-4*y \/
    a+16*τ+3*H<=8*a+20*ρ-8*τ+3*y \/
    3*a+32*τ<=8*a+20*ρ-8*τ+5*y:=by
  obtain ⟨θ,γ,u,B⟩:=(s.FJ1 rfl).1
  have wr:=B.CWK
  have eq:=B.Bow
  rcases B.EGA with c|c|c
  . left;omega
  . right;left;omega
  . right;right;omega
theorem YC.uAeF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:YC 4 l a H ρ τ y t φ i m):
    τ=4 ->8*a+20*ρ-8*τ=4 ->a=2 ->H=2 ->False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.FJ1 rfl).1
  have hy:=B.Dyt (by omega)
  have wr:=B.CWK
  have eq:=B.Bow
  have al:=B.EGA
  have hp:=B.FDA (by omega)
  omega
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaOrders66
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def EX9 (a ρ τ:ℤ):Prop:=20*(-ρ)<=7*a+16*τ+20
theorem Oyh {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (jl:3<=l/\l<=4) (Qm:32<=τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0<=y) (y1:y<=1)
 (OJ:a<=D\/4*a<=D+4*H+16)
 (Qw:EX9 a ρ τ):
 (a<=D \/4*a<=D+12*y \/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ/\ a<=D+24*τ+20) \/(492<=D/\2*a<=5*D+100)):=by
 by_cases sm:a<=D
 .exact Or.inl sm
 by_cases h:4*a<=D+12*y
 .exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.ADk
 have c:=(s.A9G (by omega) (by omega)).Kw (by omega)
   (by clear * - hu sm h Qm de y1;omega)
   (by clear * - OJ sm hu h Qm de y1;omega) (by omega)
 unfold ufA at c
 unfold EX9 at Qw
 clear * - Qw c de tt y0 y1 Qm hu
 omega
theorem F9f {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:4∣τ)
 (eq:8*a+20*ρ-8*τ=12):
 (τ=0/\ y=0/\ a<=12) \/(4<=τ/\ y=1/\ a<=H+2):=by
 have hy:=s.node (by decide)
 have ht:=s.ht
 by_cases hz:τ=0
 .left
  have h:=(s.d rfl).2.1
  exact ⟨hz,hy.trans (if_neg (by omega)),by clear * - eq h hz;omega⟩
 right
 have lo:4<=τ:=by clear * - ht dv hz;omega
 have h:=s.umi (by omega)
 have ha:=s.ha
 have mh:=s.mid (by decide)
 refine ⟨lo,hy.trans (if_pos (by omega)),?_⟩
 clear * - ha mh h lo eq
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaHigh65
