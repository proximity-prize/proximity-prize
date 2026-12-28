import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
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
