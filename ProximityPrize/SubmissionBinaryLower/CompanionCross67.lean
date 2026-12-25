import ProximityPrize.SubmissionBinaryLower.CpSite60
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem crossNz67 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem crossFactor67 (x:L) (a b:K[X]):
    ext (planeMap a)*ext (planeMap b)=0 ∨
      ord x (ext (planeMap a))≤ord x (ext (planeMap a)*ext (planeMap b)):=by
 by_cases za:ext (planeMap a)=0
 ·left;rw[za,zero_mul]
 by_cases zb:ext (planeMap b)=0
 ·left;rw[zb,mul_zero]
 right
 rw[ord_mul x za zb]
 have nn:0≤ord x (ext (planeMap b)):=by rw[extended_polynomial_order];positivity
 omega

/-- Both terms of the cross locator contain a locator numerator.
A common zero of the two numerators contributes twice to the order of P. -/
theorem commonOrder67 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (x:L) (Pn:A.P≠0):
  ord x (ext B.next)+2*min (ord x (ext (planeMap A.G)))
    (ord x (ext (planeMap (A.secondG B))))≤ord x (ext A.P):=by
 have cross:=A.cross_eq B
 have Wn:ext (planeMap (A.cross B))≠0:=by
  intro z
  have aux:=congrArg ext cross
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
  have h:=congrArg ext cross
  simp only[map_mul,map_pow] at h
  rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
  rfl
 have lc:=congrArg ext (congrArg planeMap (A.cross_locator B))
 simp only[map_add,map_mul] at lc
 have gn:=(_root_.map_ne_zero ext).mpr (crossNz67 _ (C_ne_zero.mpr A.gamma_ne))
 have nz:=mul_ne_zero gn Wn
 rw[lc] at nz
 have bound:=general_ord_add_lower x nz (crossFactor67 x A.G B.den)
   (crossFactor67 x (A.secondG B) A.layer.den)
 rw[←lc,ord_mul x gn Wn,extended_constant_order x A.gamma,zero_add] at bound
 rw[order]
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
