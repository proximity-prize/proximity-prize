import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section


def Limit48 (y:ℕ):=if y≤2048 then (4100+y)/5 else (500+3*y)/5

structure Caps48 (H z y m:ℤ):Prop extends Caps46 H z y m where
  level128_48:H=128→(y≤2048∧5*m≤4100+y)∨(2304≤ y∧5*m≤500+3*y) ∨
    (3584≤ y∧100*m≤43000+59*y)∨4608≤ y

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq48 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
  have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
  exact Nat.pow_right_injective (by decide:2 > (1:ℕ)) x

theorem caps48 (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
    (num:2^j*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    Caps48 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
      (Mass (A.secondG B) U sites):=by
  intro U

  have cap:=caps46 A B j J e jn en gd ed num sites
  refine ⟨cap,?_⟩
  intro hh
  have h7:j=7:=pow_eq48 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
    (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases big:4608≤ U.natDegree
  · exact .inr (.inr (.inr (by omega)))
  have small:=cap.level128G hh (show (U.natDegree:ℤ)≤6400 by omega)
  change 2*Mass (A.secondG B) U sites≤(U.natDegree:ℤ)+200 at small
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
