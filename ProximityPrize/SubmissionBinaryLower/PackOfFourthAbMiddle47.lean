import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.FourthAbTriple49
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Twin
open Cool.Link.Root
variable {S : KerD45Syzygy D} (f : Twin S)
theorem ab_middle47 (flat:f.C0.derivative=0) (unpaid:¬FourthRow47 D)
    (small:abTail48 D) : 2097152+190000≤(D.gj 1).natDegree ∨
    26*(cost D+(D.n0+D.n1))+2*(D.n0+D.n1)+4*2097152 ≤
    4*(D.gj 1).natDegree+3*(denominator (D.gj 2)).natDegree+6284100 := by
  by_cases sm : (D.gj 1).natDegree<2097152+190000
  case neg => exact Or.inl (by omega)
  right
  have tall := f.tall_delta47 unpaid sm
  obtain ⟨p⟩ := f.cool flat
  obtain ⟨v⟩ := p.link
  obtain ⟨s⟩ := v.root
  obtain ⟨b⟩ := v.bridge
  obtain ⟨h⟩ := s.small b
  obtain ⟨y⟩ := b.fuse
  obtain ⟨j⟩ := s.jet
  obtain ⟨r⟩ := j.ready
  obtain ⟨q⟩ := pair r
  have hn := s.chi_nonzero47 y unpaid tall.1
  have nd := natDegree_le_of_dvd (pull_chi h y)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (nod_nz S) f.en) p.nn) hn)
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero (nod_nz S) f.en) p.nn) hn,
      natDegree_mul (mul_ne_zero (nod_nz S) f.en) p.nn,natDegree_mul (nod_nz S) f.en] at nd
  obtain ⟨comb,dcomb⟩ := f.price_sums49 p (chi y) hn (pull_chi h y)
  have g := small_core47 y unpaid
  have n := nod_degree S
  have cd : (chi y).natDegree≤ max (f.E.natDegree+(loc (low D)).natDegree+y.g.natDegree)
      ((loc (off S)).natDegree+b.H.natDegree+y.h.natDegree) := by
    apply (natDegree_add_le _ _).trans
    apply max_le_max
    · rw [natDegree_mul (mul_ne_zero (mul_ne_zero (θn y) f.en) (loc_nonzero _)) y.gn,
        natDegree_mul (mul_ne_zero (θn y) f.en) (loc_nonzero _),
        natDegree_mul (θn y) f.en,natDegree_C,zero_add]
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add_right natDegree_mul_le _
  have md := natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
  rw [f.mm,natDegree_mul ndomN f.m0,locator_degree,natDegree_pow] at md
  have n2 := congrArg natDegree p.m2
  rw [natDegree_pow,natDegree_mul f.m0 f.en] at n2
  have hd := prodD47 (D.gj 2) (p.n*loc (low D))
  rw [←b.HH,natDegree_pow,natDegree_mul p.nn (loc_nonzero _)] at hd
  have hh := q.priceHh48 y unpaid
  obtain ⟨_,_,e,l,_,t,_⟩ := f.guard47 unpaid
  have o := f.off_bound
  have a := (degABC D).1
  have v := f.cap.syz
  have h := f.cap.high
  have sh := f.cap.short
  have se := f.slack
  have g2 := congrArg natDegree y.gs
  rw [natDegree_pow] at g2
  have gc := deggcd47 _ D.g2_ne_zero
  have cost_eq : (cost D:ℤ)=(D.W_F:ℤ)-5242874 := by
    have low := D.hWF_lo
    change 5242875≤ D.W_F+1 at low
    change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
    omega
  have loc_eq : (loc (low D)).natDegree=D.n0+D.n1 := by rw [loc_deg,low_card]
  unfold FourthRow47 at unpaid
  unfold abTail48 at small
  rcases le_max_iff.mp cd with cd | cd <;> lia
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
