import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48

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

def corrected65:Rate:=⟨6401612,3075233,3568487,977736,33273,248618,104175⟩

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
def Pole65 (a H ρ τ:ℤ):Prop:=20*(-ρ)≤7*a+16*τ+20 ∧
 (3*(-ρ)≤a+2 ∨ 20*(-ρ)+3*H≤7*a+16*τ+20)
def CheckCut65 (p:Mix) (r:Rate) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a H ρ τ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)
def TotalCut65 (h:ℤ) (l:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckCut65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

theorem sitePole72 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (de:D=8*a+20*ρ-8*τ)
 (pol:a≤D∨4*a≤D+4*H+16) (pole:Pole65 a H ρ τ) : a≤D+6*τ+20:=by
 have lo: -12≤D:=by
  have cap:=s.kind
  interval_cases k
  ·have z:=(s.z rfl).1;clear * - z de;omega
  ·have z:=(s.o rfl).1;clear * - z de;omega
  ·have z:=(s.d rfl).1;clear * - z de;omega
  ·have z:=(s.tri rfl).1;clear * - z de;omega
  ·have z:=(s.out rfl).2.2.1;clear * - z de;omega
 have ht:=s.ht
 have h:=pole.2
 clear * - h de ht lo pol
 omega

theorem clip68 {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m) (jl:3≤l∧l≤4) (big:32≤τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0≤y) (y1:y≤1)
 (pol:a≤D∨4*a≤D+4*H+16)
 (pole:Pole65 a H ρ τ) :
 (a≤D ∨ 4*a≤D+12*y ∨ 4*a≤2*H+D+14*y+4 ∨
   (14*a≤10*H+3*D+40*y+20-16*τ ∧ a≤D+6*τ+20) ∨ (492≤D∧2*a≤5*D+100)):=by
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
 have hpole:=sitePole72 s de pol pole
 clear * - hpole c de tt y0 y1 big hu pol
 omega

theorem doubleTwelve70 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ)
 (eq:8*a+20*ρ-8*τ=12) :
 (τ=0 ∧ y=0 ∧ a≤12) ∨ (4≤τ ∧ y=1 ∧ a≤H+2):=by
 have hy:=s.node (by decide)
 have ht:=s.ht
 by_cases hz:τ=0
 ·left
  have h:=(s.d rfl).2.1
  exact ⟨hz,hy.trans (if_neg (by omega)),by clear * - eq h hz;omega⟩
 right
 have lo:4≤τ:=by clear * - ht dv hz;omega
 have h:=s.double63 (by omega)
 have ha:=s.ha
 have mh:=s.mid (by decide)
 refine ⟨lo,hy.trans (if_pos (by omega)),?_⟩
 clear * - ha mh h lo eq
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaHigh65
