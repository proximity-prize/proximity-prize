import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.FourthBandValues47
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)

namespace Project
variable {a} {l:a.Link} (b:a.Project l)

private theorem compression (κ p E W₀ R:K[X])
    (pn:p≠0) (dp:p.derivative=0)
    (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (eq:p*(Ndom^3*(p^2*E)+W₀^4)=R)
    (nz:L κ E≠0):
    3*2097152+3*p.natDegree+(L κ E).natDegree≤ R.natDegree:=by
  let V:=Ndom^3*(p^2*E)+W₀^4
  have sm:L κ (p^2*E)=p^2*L κ E:=by
    unfold L
    rw [hasse2_mul,hasse2_square,dp,derivative_mul,derivative_square]
    ring
  have ident:Ndom^4*(p^2*L κ E)=Ndom*L κ V+Ndom.derivative*V.derivative:=by
    rw [←sm,←Span47.cubic_delta κ Ndom _ mh]
    unfold L V
    rw [map_add,hasse2_fourth,derivative_add,derivative_fourth,add_zero,add_zero]
  have vn:V≠0:=by
    intro e
    have lhs:=mul_ne_zero (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz)
    apply lhs
    rw [ident,e]
    simp [L]
  have vl:(L κ V).natDegree≤ V.natDegree:=by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_hasseDeriv_le V 2).trans (Nat.sub_le _ _)
    · have h:=natDegree_mul_le (p:=κ) (q:=V.derivative)
      have:=natDegree_derivative_le V
      omega
  have a:=(natDegree_add_le (Ndom*L κ V) (Ndom.derivative*V.derivative)).trans
    (max_le_max (natDegree_mul_le.trans (Nat.add_le_add (Nat.le_refl _) vl))
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le Ndom)
        (natDegree_derivative_le V))))
  rw [←ident,natDegree_mul (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz),
    natDegree_mul (pow_ne_zero 2 pn) nz,natDegree_pow,natDegree_pow,locator_degree] at a
  change p*V=R at eq
  rw [←eq,natDegree_mul pn vn]
  omega

theorem compressed50 {w:K[X]} (fl: ∀ i,(a.p i).derivative=0)
    (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
    (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
    (u:K[X]) (hl:f.H*u=Ndom)
    (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (c:ℕ) (cc: ∀i j,(a.M i j).natDegree≤ c)
    (nz:L κ ((a.g*a.χ)^2*a.e^3*u*w)≠0):
    3*2097152+3*ht a.p+(L κ ((a.g*a.χ)^2*a.e^3*u*w)).natDegree ≤
    6*a.g.natDegree+3*a.e.natDegree+4*u.natDegree+3*a.χ.natDegree+
      max (2*a.g.natDegree+a.χ.natDegree+c) (f.H.natDegree+ht a.d+ht b.A):=by
  obtain ⟨i,ni,hi⟩:=a.pp.live
  obtain ⟨n,dn⟩:=s i
  have eq:a.p i*(Ndom^3*((a.p i)^2*((a.g*a.χ)^2*a.e^3*u*w))+(a.e*u*n)^4)=
      a.g^6*a.e^3*u^4*a.χ^3*(a.g^2*a.χ*a.M i i+f.H*a.d i*b.A i):=by
    have t:=e i i
    unfold err Δ at t
    rw [←hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,←dn]
    linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
      a.p i*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
  rw [←hi]
  apply (compression _ _ _ _ _ ni (fl i) kd mh eq nz).trans
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · have h:=natDegree_mul_le (p:=a.g^6*a.e^3*u^4) (q:=a.χ^3)
    have h':=natDegree_mul_le (p:=a.g^6*a.e^3) (q:=u^4)
    have h'':=natDegree_mul_le (p:=a.g^6) (q:=a.e^3)
    simp only [natDegree_pow] at h h' h''
    omega
  · apply (natDegree_add_le _ _).trans
    apply max_le_max
    · apply natDegree_mul_le.trans
      apply Nat.add_le_add _ (cc i i)
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
    · exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
        (Nat.add_le_add_left (at_le _ _) _)) (at_le _ _))
end Project
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
