import ProximityPrize.SubmissionBinaryLower.MassCancelG69
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial
open scoped Classical BigOperators
noncomputable section
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem charge32x71
  (flat71:∀ {S:Source K} {a:K[X]}, Frame S 128 16384 (linear emb high5) (linear emb low5) a →
    S.e.natDegree=0 → S.U.natDegree=2048 → Cut S 1800 ∨ S.J.derivative.natDegree=0)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  ((2^j:ℕ):ℤ)=32 → (U.natDegree:ℤ)=2048 → (B.den.natDegree:ℤ)=0 →
  Mass (A.secondG B) U sites≤1800 ∨ (∑ x∈sites,terminalDerivativeCharge j J x)≤0:=by
 intro U hj hy hz
 have hp:j=5:=Nat.pow_right_injective (by decide:2>(1:ℕ))
    (show (2:ℕ)^j=2^5 by norm_num;omega)
 subst j
 obtain ⟨S,a,f,ej,_,dy,sep,dz,bound⟩:=prepareExact66 A B 5 J e Jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 degreeCheck67low5.1 degreeCheck67low5.2) split5
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 rcases flat71 f (by omega) (by omega) with cut|deg
 ·left
  exact bound 1800 (f.witness cut)
 right
 rw[ej] at deg
 have he:e.natDegree=0:=by rw[ed,natDegree_pow] at hz;omega
 have dd:(J*e).derivative.natDegree=0:=by
  rw[eq_C_of_natDegree_eq_zero he,derivative_mul,derivative_C,mul_zero,add_zero]
  have h:=natDegree_mul_le (p:=J.derivative) (q:=C (e.coeff 0))
  rw[deg,natDegree_C] at h
  exact Nat.eq_zero_of_le_zero h
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff]; exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hmass:=even_root_mass_le_derivative (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective hjK,dd,Nat.cast_zero] at hmass
 unfold terminalDerivativeCharge
 rw[← Finset.mul_sum]
 exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmass
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
