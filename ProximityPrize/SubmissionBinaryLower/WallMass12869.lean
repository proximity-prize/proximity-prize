import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem mass128_69 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den

  let y:ℤ:=U.natDegree
  let m:= Mass (A.secondG B) U sites
  ((2^j:ℕ):ℤ)=128 →
   (256≤y ∧ y≤8192 ∧ 5*m≤2*y+400) ∨ 8448≤y:=by
 intro U y m hh
 have old:=(joint53 A B j J e jn en gd ed num sites).p128 hh
 have hp:j=7:=by
  have e2:(2:ℕ)^j=2^7:=by exact_mod_cast hh
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) e2
 subst j
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→m≤(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases small:y≤1536
 ·unfold y m U at *
  omega
 by_cases hi:y≤8192
 ·left
  unfold y at *
  have c:=bound _ (f.witness (Cancel69.across emb f (by omega) (by omega)))
  omega
 right
 unfold y at *
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
