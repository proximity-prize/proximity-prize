import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.sub (.add (.add (.sub (.add (.add (.mul 4000000 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.v 7)) (.add (.add (.mul 4277413 (.k 262144)) (.k 10000000)) (.v 0))
private noncomputable def fz1:FQC.R:=.le (.v 8) (.sub (.v 1) (.k 2))
private noncomputable def fz2:FQC.R:=.le (.sub (.add (.add (.mul 8 (.v 9)) (.mul 20 (.v 10))) (.v 11)) (.mul 8 (.v 12))) (.sub (.mul 8 (.v 1)) (.k 24))
private noncomputable def fz3:FQC.R:=.le (.v 13) (.v 11)
private noncomputable def fz4:FQC.R:=.le (.mul 8 (.v 12)) (.v 11)
private noncomputable def fz5:FQC.R:=.le (.mul 8 (.v 14)) (.add (.mul 8 (.v 12)) (.v 11))
private noncomputable def fz6:FQC.R:=.le (.k 0) (.v 12)
private noncomputable def fz7:FQC.R:=.le (.v 15) (.k 0)
private noncomputable def fz8:FQC.R:=.le (.add (.v 0) (.v 7)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul 430000 (.sub (.add (.mul 8 (.v 9)) (.mul 20 (.v 10))) (.mul 8 (.add (.k 262144) (.v 12))))) (.mul 790000 (.v 8))) (.mul (-230000) (.v 9))) (.mul 210000 (.v 13))) (.mul (-840000) (.add (.k 262144) (.v 12)))) (.mul 1120000 (.v 14))) (.mul 560000 (.v 15))) (.sub (.add (.v 2) (.v 3)) (.v 4))) (.add (.v 5) (.v 6)))
private noncomputable def fz9:FQC.R:=.le (.add (.v 9) (.mul 4 (.v 10))) (.sub (.v 1) (.k 4))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4,fz5,fz6,fz7,fz8,fz9],[3,2370000,1060000,630000,10000,420000,1080000,1680000,3,1150000]⟩]
private theorem fzk0:FQC.allOk 16 fzc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

section UnitBetaEven65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6407Table4Common B6407NativePlace BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "jK" => algebraMap Fld L

/- At a double root or a fourth-order root (when the root level has order two) of the reduced numerator the derivative
   retains the full multiplicity in characteristic two. -/
def excess65 (h u : ℤ) := if u = 2*h then u else if h = 2 ∧ u = 8 then u else max 0 (u-h)

theorem derivative_excess65 {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r} (F:NativeRootLevel data) (s:Finset L) :
  8*(∑ x∈s,excess65 F.order (tauOrder data x)) ≤
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have nz (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have md:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[←Polynomial.map_mul,derivative_map]
 have b:=even_root_mass_le_derivative (F.d0.map jK) (F.e0.map jK)
   (nz _ F.d_nonzero) (nz _ F.e_nonzero) (by rw[md];exact nz _ F.derivative_nonzero) s
 rw[md,natDegree_map_eq_of_injective (jK).injective] at b
 have pos:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
 have bound (x:L) (_:x∈s) :
   excess65 F.order (tauOrder data x) ≤
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.root_order]
  generalize (F.d0.map jK).rootMultiplicity x = n
  unfold excess65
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

def Check65 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

def corrected65:Rate:=⟨6588854,3197426,4158918,931430,4656,191483,12037⟩

def Total65 (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaEven65

section UnitBetaOrders66
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxHeartbeats 1200000

/-- At an exterior place, keep the numerator order in the last two
alternatives. The first two bounds follow by eliminating the plane pole
against the Wronskian order. The third comes directly from contact. -/
theorem Site.exterior66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    4*a≤8*a+20*ρ-8*τ+4*H-4*y ∨
    a+16*τ+3*H≤8*a+20*ρ-8*τ+3*y ∨
    3*a+32*τ≤8*a+20*ρ-8*τ+5*y:=by
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  rcases B.minimum_alternative with c|c|c
  · left; omega
  · right; left; omega
  · right; right; omega

/-- At numerator order two the only possible exterior pole in this
configuration is four, contrary to the parity of the leading term. -/
theorem Site.exteriorTwo66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    τ=2 → 8*a+20*ρ-8*τ=8 → a=3 → H=1 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have hy:=B.source_unit_at_denominator_root (by omega)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have al:=B.minimum_alternative
  have hp:=B.leading_parity (by omega)
  omega

/-- At an order-two node the Wronskian restricts the pole to at most two.
The value two violates middle parity. Below two the last term attains a
strict minimum below the contact order. -/
theorem Site.nodeTwo66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 2 l a H ρ τ y t φ i m) :
    τ=2 → 8*a+20*ρ-8*τ=12 → a=1 → H=0 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have hy:y=1:=(s.node (by decide)).trans (if_pos (by omega))
  have wr:=B.middle_wronskian_contact
  norm_num [betaWronskianConstant] at wr
  have eq:=B.wronskian_order
  have hu:u≤1:=by
    by_contra! big
    have hp:=B.middle_parity (by omega)
    omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [betaContactConstant] at ct
  omega

/-- The contact minimum forces a pole of order at least seven, and
the Wronskian allows at most seven. The leading order is even. -/
theorem Site.exteriorFour66 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
    (s:Site 4 l a H ρ τ y t φ i m) :
    τ=4 → 8*a+20*ρ-8*τ=4 → a=2 → H=2 → False:=by
  intro ht hd ha hh
  obtain ⟨θ,γ,u,B⟩:=(s.ext62 rfl).1
  have hy:=B.source_unit_at_denominator_root (by omega)
  have wr:=B.middle_wronskian_contact
  have eq:=B.wronskian_order
  have al:=B.minimum_alternative
  have hp:=B.leading_parity (by omega)
  omega

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaOrders66

section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

/- The extended pole estimate keeps a controlled even when the third
   entry of the jet budget is minimal and the numerator vanishes. -/
def Pole65 (a ρ τ:ℤ):Prop:=20*(-ρ)≤7*a+16*τ+20
def CheckCut65 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a ρ τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)
def TotalCut65 (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

private theorem clip65 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:l=4) (big:64≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole65 a ρ τ) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+24*τ+20) ∨ (1004≤D∧2*a≤5*D+100)):=by
 by_cases sm:a≤D
 ·exact Or.inl sm
 by_cases h:4*a≤D+12*y
 ·exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.intt
 have c:=(s.law64 (by omega) (by omega)).cap (by omega)
   (by clear * - hu sm h big de y1;omega)
   (by clear * - pol sm hu h big de y1;omega) (by omega)
 unfold levelBudget64 at c
 unfold Pole65 at pole
 clear * - pole c de tt y0 y1 big hu
 omega

theorem clip68 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:3≤l∧l≤4) (big:32≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole65 a ρ τ) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+24*τ+20) ∨ (492≤D∧2*a≤5*D+100)):=by
 by_cases sm:a≤D
 ·exact Or.inl sm
 by_cases h:4*a≤D+12*y
 ·exact Or.inr (Or.inl h)
 have hu:=s.ha
 have tt:=s.intt
 have c:=(s.law64 (by omega) (by omega)).cap (by omega)
   (by clear * - hu sm h big de y1;omega)
   (by clear * - pol sm hu h big de y1;omega) (by omega)
 unfold levelBudget64 at c
 unfold Pole65 at pole
 clear * - pole c de tt y0 y1 big hu
 omega

private theorem ample65 {a H τ y D:ℤ}
 (big:64≤τ) (y1:y≤1) (lo:4≤D) (pol:a≤D∨4*a≤D+4*H+16) (mh:-1≤H)
 (cc:a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+24*τ+20) ∨ (1004≤D∧2*a≤5*D+100)):
 892915≤506094*D+104424*H-153176*a+2883*τ:=by
 omega
theorem uniform65_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤506094*(8*a+20*ρ-8*τ)+104424*H-153176*a+2883*τ+7150963+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   clear * - ha tt hn mn mh d pol hrz az sz hru
   omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh d cc hy pol' ha hn mn good
 omega
theorem uniform65_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤506094*(8*a+20*ρ-8*τ)+104424*H-153176*a+2883*τ+3537954+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have ex:8*a+20*ρ-8*0≠ -8:=by intro hh;have:=(pos hh).1;omega
   have first0:8*a+20*ρ-8*0= -4→a=7→5≤H:=fun eq=> (first eq).1 rfl
   have dk:8*a+20*ρ-8*0= -4 ∨ 0≤8*a+20*ρ-8*0:=by clear * - ex d;omega
   clear * - ha hn mn mh pol dk first0
   rcases dk with dk|dk
   · have alt:a≤2 ∨ a=7:=by clear * - ha pol dk;omega
     rcases alt with alt|rfl <;> omega
   ·omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ= -8
 · have hH:=(pos de).2
   have pay:2≤a→1≤ i:=fun aa=>s.one rfl aa (by omega) (by omega)
   have steps:=s.law64 (by omega) (by omega)
   have stop:2≤a→3≤t→t+(a+y+ρ-2*τ+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop3 (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have stopB:2≤a→3≤t→t+((a+y+ρ-2*τ+t)/2+t)/2≤2:=by
    intro aa th
    by_contra! n
    apply steps.stop (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega)
      (by clear * - de aa hy;omega) (by clear * - de hy;omega) _ th n
    unfold levelBudget64
    clear * - de aa th big hy
    omega
   have cp:2≤a→4*(levelBudget64 a ρ τ y t-1-t)≤4:=by
    intro aa
    have b:=steps.cap (by omega) (by clear * - de aa big hy;omega) (by clear * - de aa big hy mh pol;omega) (by clear * - de aa hy;omega)
    rw[de,hy] at b
    rw[hy];clear * - b;omega
   have tip:2≤a→3*a≤2*t+4:=by
    intro aa
    have b:=cp aa
    unfold levelBudget64 at b
    have st:=stop aa (by clear * - aa hH tt hy;omega)
    clear * - de aa b big hy st tt hH
    omega
   have hard:=s.hard (by omega) (by omega) (Or.inl ⟨rfl,de⟩)
   have odd:=hard.odd (by omega)
   simp only [root1] at odd
   have more:=hard.more (by omega)
   simp only [root2,root1] at more
   have small:2*a≤τ:=by clear * - de ha hH big tt hy stop;omega
   have residue:(τ-a-1)%10=0:=by clear * - de az hy dv;omega
   have compact64:4*a≤τ+4:=by clear * - ha hH mh big de hy tt stopB;omega
   have pattern64:(τ-a-1)%10=0:=by clear * - az hy de dv;omega
   clear * - ha hn mn tt mh de dv big hy hH hru stopB tip more pay compact64 pattern64
   by_contra! no
   have top:τ≤511:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay
    by_cases high:2≤a
    ·have hi:=pay high
     have ta:=tip high
     clear * - hi ta mn de big hy hH no tt
     omega
    ·omega
   have small67:a≤26:=by
    clear * - ha hn mn mh de big hy hH no tip tt pay compact64 dv
    by_contra! high
    have h128:128≤τ:=by clear * - high dv compact64;omega
    have px:=pay (by omega)
    have tx:=tip (by omega)
    clear * - high px tx tt hy de no mn h128
    omega
   have branches:τ=64∨τ=128∨τ=192∨τ=256∨τ=320∨τ=384∨τ=448:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · have pick:a=3∨a=13∨a=23:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
   · have pick:a=7∨a=17:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl <;> omega
   · have pick:a=1∨a=11∨a=21:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
   · have pick:a=5∨a=15∨a=25:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
   · have pick:a=9∨a=19:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl <;> omega
   · have pick:a=3∨a=13∨a=23:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
   · have pick:a=7∨a=17:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl <;> omega

 have ge12:-4≤8*a+20*ρ-8*τ:=by clear * - d de;omega
 by_cases good:4≤8*a+20*ρ-8*τ
 · have h:=ample65 big (by omega) good pol' (by omega) cc
   clear * - h hn mn;omega
 clear * - big mh ge12 cc hy pol ha hn mn good
 omega
theorem uniform65_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)+(if 1≤a then 72680 else 0)≤506094*(8*a+20*ρ-8*τ)+104424*H-153176*a+2883*τ+148118*i+912788*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,pol,pos,mi,tr,n4⟩:=s.d rfl
 have hy:=s.node (by decide)
 by_cases zero:τ=0
 · subst τ
   simp at hy pol ⊢;subst y
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>(pos e).2 rfl
   clear * - ha tt hn mn mh d pol hrz az sz hru z0
   omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 rw[ite_eq_left (by omega:0<τ)] at hy
 rcases pol with ⟨z,_⟩|⟨_,pol⟩
 · omega
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ=0
 · have hH:=(pos de).1 (by omega)
   have pay:1≤a→1≤ i:=fun aa=>s.two rfl aa (by omega) (by omega)
   have hard68:=s.hard (by omega) (by omega) (Or.inr ⟨rfl,de⟩)
   have tiny68:2*a≤τ:=by
    by_contra! large
    have biga:2≤a:=by clear * - big large;omega
    have high:3≤t:=by clear * - hH tt hy biga;omega
    have q:3≤t+root1 (a+y+ρ-2*τ) t:=by
     unfold root1
     clear * - large big de hy hH tt
     omega
    rcases hard68.plus (by omega) biga high q with lo|⟨k,_⟩ <;> omega
   have hill:2*a≤H+9:=by
    clear * - cc hH de hy tiny68 big
    rcases cc with c|c|c|c|c <;> omega
   have odd68:a%2=1:=by clear * - az de hy dv;omega
   have pos68:=pay (by clear * - odd68 ha;omega)
   have more68:=hard68.more (by omega)
   unfold root2 root1 at more68
   have tip68:=hard68.tip (by omega)
   have avoid68:5≤a → 3*a≥2*t+3 → a+y+ρ-2*τ≤ -5 → False:=by
    intro hh1 hh2 hh3
    rcases tip68 hh1 hh2 hh3 with q|⟨q,_⟩ <;> clear * - q hh1 <;> omega
   have pattern64:(τ-a-5)%10=0:=by clear * - az de hy dv;omega
   clear * - ha hn mn tt de dv big hy hH hru az sz hill odd68 pos68 pattern64 more68 avoid68
   by_contra! no
   have top:τ≤383:=by
    clear * - no mn hH hill odd68 pos68 de
    by_cases a9:a≤9 <;> omega
   have small67:a≤25:=by
    clear * - no mn big hill pos68 odd68 de
    omega
   have branches:τ=64∨τ=128∨τ=192∨τ=256∨τ=320:=by clear * - big dv top;omega
   rcases branches with rfl|rfl|rfl|rfl|rfl
   · have pick:a=9∨a=19:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl <;> omega
   · have pick:a=3∨a=13∨a=23:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
   · have pick:a=7∨a=17:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl <;> omega
   · have pick:a=1∨a=11∨a=21:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl
     ·omega
     ·have tip':=avoid68 (by decide)
      apply tip'
      ·clear * - no pos68 mn tt de hy
       omega
      ·clear * - de hy
       omega
     ·omega
   · have pick:a=5∨a=15∨a=25:=by clear * - ha small67 pattern64;omega
     rcases pick with rfl|rfl|rfl <;> omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h hn mn;omega
theorem uniform65_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤506094*(8*a+20*ρ-8*τ)+104424*H-153176*a+2883*τ-3881740:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 clear * - ha ht tt mh d sim hy
 omega
theorem uniform65_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:64∣τ) (jl:l=4) (pole:Pole65 a ρ τ):
 820235*(a%2)≤506094*(8*a+20*ρ-8*τ)+104424*H-153176*a+2883*τ:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have uz:=f.uz (by omega)
 have hru:(a+y+ρ-2*τ+3*t)%8=0:=by clear * - az sz rz uz;omega
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨_,_,ext0,ext1,ext2,_⟩:=s.extra rfl
 by_cases zero:τ=0
 · subst τ
   have z0:8*a+20*ρ-8*0=0→a=0:=fun e=>ext0 e rfl
   unfold Pole65 at pole
   have bound68:a≤8*a+20*ρ+20:=by clear * - pole;omega
   clear * - ha tt mh yl yh d pol z0 bound68 sz
   by_cases enough:8≤8*a+20*ρ
   ·clear * - ha mh yl yh pol bound68 enough
    omega
   have cases68:8*a+20*ρ=0∨8*a+20*ρ=4:=by clear * - d enough;omega
   rcases cases68 with hz|hz
   ·have aa:a=0:=z0 (by omega)
    omega
   ·have small:a≤21∨a=23:=by clear * - hz bound68;omega
    rcases small with sm|sm
    ·clear * - ha hz sm pol yl yh mh
     omega
    ·subst a
     clear * - hz tt sz pol yl yh
     omega
 have big:64≤τ:=by clear * - dv ht zero;omega
 have hy:=yu (by omega)
 have pol':a≤8*a+20*ρ-8*τ∨4*a≤8*a+20*ρ-8*τ+4*H+16:=by clear * - pol hy;omega
 have cc:=clip65 s jl big rfl (by omega) (by omega) pol' pole
 by_cases de:8*a+20*ρ-8*τ=0
 · obtain ⟨hH,ho⟩:=pos (by omega) de
   have tiny68:2*a≤τ:=by
    by_contra! large
    have steps:=s.law64 (by omega) (by omega)
    have aa:3≤a:=by clear * - big large;omega
    have th:3≤t:=by clear * - hH tt hy aa;omega
    apply steps.stop3 (by omega) (by clear * - aa de big hy;omega)
      (by clear * - hH de big hy ha;omega) (by omega) (by omega) _ th _
    ·unfold levelBudget64
     clear * - de aa th big hy
     omega
    ·unfold root1
     clear * - de tt hH big large hy
     omega
   clear * - de hH ho cc hy big ha tiny68
   by_cases odd:a%2=1 <;> omega
 have good:4≤8*a+20*ρ-8*τ:=by clear * - de d;omega
 have h:=ample65 big (by omega) good pol' (by omega) cc
 clear * - h;omega
theorem certUniform65 {h:ℤ} {l:ℕ} (level:64∣h) (jl:l=4):
 CheckCut65 ⟨506094,104424,-153176,0,2883,0,0⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv pole
 have hi:=row.nn;have hm:=row.mn;have cap:=row.kind
 have dw:=level.trans dv
 interval_cases k
 ·have c:=uniform65_0 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_1 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_2 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_3 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
 ·have c:=uniform65_4 row dw jl pole;simp [tall,Rate.pen,Rate.node,Mix.eval];omega
theorem payUniform65 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:64∣h) (jl:l=4):
 Rate.paid tall 4045636 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certUniform65 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65

section UnitBetaLocal9aStep63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem c9a_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 44*(a%2)≤43*(8*a+20*ρ-8*τ)+79*H-23*a+21*y-84*τ+112*max 0 (τ-4)+56*φ+913:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have fa:=f.a j
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de0:8*a+20*ρ-8*τ= -12
 · rw[de0];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de0;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-4:=by clear * - de0;omega
   subst a;grind -ring
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a;grind -ring
 have big:-4≤8*a+20*ρ-8*τ:=by clear * - d de0 de1;omega
 clear * - big ha ht mh hy pol pl;omega
theorem c9a_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 44*(a%2)≤43*(8*a+20*ρ-8*τ)+79*H-23*a+21*y-84*τ+112*max 0 (τ-4)+56*φ+456:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have f:=s.fl (by omega)
 have fa:=f.a j
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de1:8*a+20*ρ-8*τ= -8
 · rw[de1]
   obtain ⟨hpos,hh⟩:=pos de1
   by_cases small:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
     subst ρ;have ea:a=4-5*z-1:=by clear * - de1;omega
     subst a;clear * - ha tt hpos hh dv pl par hy;omega
   have hi:8≤τ:=by clear * - ht dv hpos small;omega
   have b:=s.hard (by omega) hi (Or.inl ⟨rfl,de1⟩)
   rw[ite_eq_left hpos] at hy;subst y
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de1;omega
   subst ρ;have ea:a=τ-5*z-1:=by clear * - de1;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     by_cases hneg:τ-5*z-1+1+2*z-2*τ<0
     · by_cases htz:1≤τ-5*z-1 ∨ t+(τ-5*z-1+1+2*z-2*τ)<0
       · have bA':=bA hneg htz
         clear * - ha hi tt hh dv fa bA';omega
       · clear * - ha hi tt hh dv fa hneg htz;omega
     clear * - ha hi tt hh dv fa hneg
     by_cases hae:(τ-5*z-1)%2=0 <;> by_cases hze:(τ-5*z-1+1+2*z-2*τ)%2=0 <;> omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hh dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hh dv faz fsz fr bpar b2;omega
 by_cases de2:8*a+20*ρ-8*τ= -4
 · rw[de2];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de2;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-3:=by clear * - de2;omega
   subst a;have f1:=first de2
   have fresh:=s.fresh1 rfl
   have az:=f.a j
   clear * - ha ht tt mh dv pl hy pol f1 de2 fresh az par
   by_cases small:τ=4
   · subst τ;grind -ring
   by_cases eight:τ=8
   · subst τ;grind -ring
   grind -ring
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a;grind -ring
 have big:4≤8*a+20*ρ-8*τ:=by clear * - d de1 de2 de3;omega
 by_cases eq:8*a+20*ρ-8*τ=4
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - eq;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - eq;omega
   subst a;grind -ring
 by_cases eq2:8*a+20*ρ-8*τ=8
 · clear * - eq2 ha ht tt mh hy pol fa dv;grind -ring
 have h12:12≤8*a+20*ρ-8*τ:=by clear * - eq eq2 big;omega
 clear * - h12 ha ht mh hy pol pl;omega
theorem c9a_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 44*(a%2)≤43*(8*a+20*ρ-8*τ)+79*H-23*a+21*y-84*τ+112*max 0 (τ-4)+56*φ:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl;have f:=s.fl (by omega)
 have fa:=f.a j
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   by_cases hτ0:τ=0
   · subst τ;have ea:a=0:=(pos de3).2 rfl;subst a;simp at hy;subst y;omega
   by_cases hτ4:τ=4
   · subst τ;obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
     subst ρ;have ea:a=4-5*z:=by clear * - de3;omega
     subst a;have :=pos de3;have :=no4 de3 rfl;grind -ring
   have hi:8≤τ:=by clear * - ht dv hτ0 hτ4;omega
   have b:=s.hard (by omega) hi (Or.inr ⟨rfl,de3⟩)
   have hgt:0<τ:=by omega
   rw[ite_eq_left hgt] at hy;subst y
   have hpos:a+1≤H:=(pos de3).1 hgt
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ;have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   interval_cases l
   · have fa:=f.a rfl;have bA:=b.A rfl
     clear * - ha hi tt hpos dv fa bA;omega
   · have faz:=f.az (by decide);have fs:=f.s rfl;have bpar:=b.par (by decide);have bsl:=b.slow rfl
     clear * - ha hi tt hpos dv faz fs bpar bsl;omega
   · have faz:=f.az (by decide);have fsz:=f.sz (by decide);have fr:=f.r rfl
     have bpar:=b.par (by decide);have b2:=b.second rfl;unfold root1 at b2
     clear * - ha hi tt hpos dv faz fsz fr bpar b2;omega
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   by_cases hτ0:τ=0
   · subst τ;simp at hy;subst y;omega
   have small:=s.double63 (by omega)
   have bound:τ-5*z-2+1≤H:=by clear * - small ha ht mh dv hτ0 tt hy;omega
   have az:=f.a j
   clear * - bound ht ha dv hτ0 hy pl az par tt
   by_cases h4:τ=4
   · subst τ;grind -ring
   have hi:8≤τ:=by omega
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;have sharp:=s.double63;by_cases hp:τ=0 <;> grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 have sharp:=s.double63
 clear * - big ha ht mh hy pol pl tt dv sharp
 by_cases hp:τ=0 <;> grind -ring
theorem c9a_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 44*(a%2)≤43*(8*a+20*ρ-8*τ)+79*H-23*a+21*y-84*τ+112*max 0 (τ-4)+56*φ-451:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have fa:=f.a j
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 grind -ring
theorem c9a_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:l=0):
 44*(a%2)≤43*(8*a+20*ρ-8*τ)+79*H-23*a+21*y-84*τ+112*(if τ=8 then τ else max 0 (τ-4))+56*φ:=by
 have j:=jl;have jl:l≤2:=by omega
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have exterior:=s.exterior66
 have noFour:=s.exteriorFour66
 have law (hτ:8≤τ) : min 0 ((min (min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (t+4*τ-y-max 0 (-(a+y+ρ-2*τ))))) (t+min (a+y+ρ-2*τ) 0)+1)/2-1)-(a+y+ρ-2*τ)≤φ:=
  (s.law64 (by omega) hτ).zero j
 have four:=s.outsideFour64 rfl j
 have gain:=s.boost rfl;have f:=s.fl (by omega)
 have ep:=s.extra rfl;have bonus:=s.deep rfl;have az:=f.a j
 have fa:=f.a j
 have pl:-1≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 have par:(a+y+ρ-2*τ)%2=0→(a+y+ρ-2*τ+t)%4=0→0≤φ:=by have:=f.a;have hs:=f.s;have hr:=f.r;omega
 by_cases hτ:8≤τ
 · have v:=law hτ
   have y0:=yu (by omega)
   subst y
   rw[max_eq_right (by omega:0≤τ-4)]
   have lo:a≤8*a+20*ρ-8*τ+H:=by clear * - d pol mh;omega
   have easy (neg:a+0+ρ-2*τ≤0) : -(a+0+ρ-2*τ)-2 ≤ 2*φ:=by
    clear * - v neg ha d tt mh hτ
    omega
   clear * - d lo hτ easy pl mh ha dv
   by_cases exact8:τ=8
   · omega
   have next:12≤τ:=by omega
   by_cases neg:a+0+ρ-2*τ≤0
   · have:=easy neg
     by_cases z:H=0 <;> omega
   omega
 by_cases de3:8*a+20*ρ-8*τ= 0
 · rw[de3]
   obtain ⟨z,hz⟩:2∣ρ:=by clear * - de3;omega
   subst ρ
   have ea:a=τ-5*z:=by clear * - de3;omega
   subst a
   grind -ring
 by_cases de4:8*a+20*ρ-8*τ= 4
 · rw[de4]
   obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de4;omega
   have rr:ρ=2*z+1:=by omega
   clear hz
   subst ρ
   have ea:a=τ-5*z-2:=by clear * - de4;omega
   subst a
   grind -ring
 by_cases de5:8*a+20*ρ-8*τ= 8
 · rw[de5];obtain ⟨z,hz⟩:2∣ρ:=by clear * - de5;omega
   subst ρ;have ea:a=τ-5*z+1:=by clear * - de5;omega
   subst a;grind -ring
 by_cases de6:8*a+20*ρ-8*τ= 12
 · rw[de6];obtain ⟨z,hz⟩:2∣ρ-1:=by clear * - de6;omega
   have rr:ρ=2*z+1:=by omega
   clear hz;subst ρ;have ea:a=τ-5*z-1:=by clear * - de6;omega
   subst a;grind -ring
 have big:16≤8*a+20*ρ-8*τ:=by clear * - d de3 de4 de5 de6;omega
 by_cases eq:8*a+20*ρ-8*τ=16
 · rw[eq];obtain ⟨z,hz⟩:2∣ρ:=by clear * - eq;omega
   subst ρ;have ea:a=τ-5*z+2:=by clear * - eq;omega
   subst a;grind -ring
 have h20:20≤8*a+20*ρ-8*τ:=by clear * - big eq;omega
 clear * - h20 ha ht mh yl yh yu pol pl exterior dv;omega
theorem cert9a {h:ℤ} {l:ℕ} (level:h=4) (jl:l=0):
 Check65 ⟨430000,790000,-230000,210000,-840000,1120000,560000⟩ cross h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65:max 0 (τ-4)≤excess65 4 τ:=by unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c9a_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c9a_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[cross,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay9a {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:l=0) (infty:A+4*R≤W-4):
 Rate.paid cross 4277413 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert9a level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 0 ⟨ζ,hm,hu,hy,he,hc,hn,hb,data,infty,trivial⟩
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal9aStep63
