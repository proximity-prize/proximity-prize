import ProximityPrize.SubmissionBinaryLower.JointEight63

set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
local notation "jK" => (algebraMap K L)
attribute [local irreducible] Ndom

private theorem flatSquare64 {F:Type*} [Field F] [CharP F 2] (q:F[X]) :
    derivative (q^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative q) q]
 exact CharTwo.add_self_eq_zero _

private theorem flat32 (q:K[X]) : derivative (q^32)=0:=by
 rw[show (32:ℕ)=16*2 from rfl,pow_mul,flatSquare64]

private theorem linearDer64 (u:BF64) (us:List BF64) :
    (linear emb (u::us)).derivative.natDegree=0:=by
 rw[linear_cons,derivative_add,derivative_C_mul,derivative_X,derivative_expand,
   CharP.cast_eq_zero K[X] 2,zero_mul,mul_zero,add_zero,mul_one,natDegree_C]

/-- The moving high polynomial has constant derivative. Its large leading
term survives only in the summand where the derivative falls on the locator. -/
private theorem eightDegree64 {S:Source K} {p:K[X]}
   (f:Frame S 32 65536 (linear emb high3) (linear emb low3) p)
   (fresh:S.U.Separable) (hi:S.U.natDegree≤63488):
   let D:=derivative (S.J*S.e*S.U)
   D≠0 ∧ D.natDegree=65536+34*S.e.natDegree:=by
 intro D
 have le:=f.top
 have dn:S.U.derivative≠0:=by
  intro z
  have cp:IsCoprime S.U S.U.derivative:=fresh
  rw[z] at cp
  have:=natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cp)
  omega
 have dd:S.U.derivative.natDegree=32*S.e.natDegree:=by
  have eq:S.U.derivative=(linear emb low3).derivative*S.e^32:=by
   rw[f.eu,f.len,derivative_add,derivative_mul,flat32,flat32,mul_zero,add_zero,add_zero]
  have non:(linear emb low3).derivative≠0:=by intro z;apply dn;rw[eq,z,zero_mul]
  rw[eq,natDegree_mul non (pow_ne_zero _ f.en),natDegree_pow]
  have h:(linear emb low3).derivative.natDegree=0:=linearDer64 _ _
  omega
 have je:S.J*S.e=linear emb high3*S.e^2+p*S.e:=by rw[f.ej];ring
 have small:(S.J*S.e).derivative.natDegree≤S.e.natDegree+S.U.natDegree/32:=by
  rw[je,derivative_add,derivative_mul (f:=linear emb high3),flatSquare64,mul_zero,add_zero]
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·have h:(linear emb high3).derivative.natDegree=0:=linearDer64 _ _
   apply natDegree_mul_le.trans
   rw[natDegree_pow,h]
   omega
  apply (natDegree_derivative_le _).trans
  apply (Nat.sub_le _ _).trans
  apply natDegree_mul_le.trans
  omega
 have big:(S.J*S.e*S.U.derivative).natDegree=65536+34*S.e.natDegree:=by
  rw[natDegree_mul (mul_ne_zero f.jn f.en) dn,natDegree_mul f.jn f.en,f.jd,dd]
  omega
 have low:((S.J*S.e).derivative*S.U).natDegree<(S.J*S.e*S.U.derivative).natDegree:=by
  apply natDegree_mul_le.trans_lt
  omega
 have deg:D.natDegree=65536+34*S.e.natDegree:=by
  unfold D
  rw[derivative_mul,natDegree_add_eq_right_of_natDegree_lt low,big]
 exact ⟨fun z => by rw[z,natDegree_zero] at deg;omega,deg⟩

/-- At a common root the square of the linear factor divides the product.
In characteristic two it still divides its derivative. -/
private theorem doubleWitness64 {S:Source K} {p:K[X]}
   (f:Frame S 32 65536 (linear emb high3) (linear emb low3) p)
   (fresh:S.U.Separable) (hi:S.U.natDegree≤63488):
   Witness S (32768+17*S.e.natDegree):=by
 let D:=derivative (S.J*S.e*S.U)
 obtain ⟨dn,dd⟩:=eightDegree64 f fresh hi
 have non:D.map jK≠0:=map_ne_zero dn
 refine ⟨2,by decide,D.map jK,non,?_,?_⟩
 ·rw[natDegree_map]
  change D.natDegree=65536+34*S.e.natDegree at dd
  omega
 intro x j y
 have dj:Polynomial.X-C x∣S.J.map jK:=dvd_iff_isRoot.mpr j
 have dy:Polynomial.X-C x∣S.U.map jK:=dvd_iff_isRoot.mpr y
 have mul:(Polynomial.X-C x)^2∣(S.J*S.e*S.U).map jK:=by
  rw[pow_two,Polynomial.map_mul,Polynomial.map_mul]
  exact mul_dvd_mul (dvd_mul_of_dvd_left dj _) dy
 obtain ⟨t,ht⟩:=mul
 apply (le_rootMultiplicity_iff non).mpr
 unfold D
 rw[←derivative_map,ht,derivative_mul,flatSquare64,zero_mul,zero_add]
 exact dvd_mul_right _ _

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint8der64 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  63488≤(U.natDegree:ℤ) ∨ 8*Mass (A.secondG B) U sites≤262208+17*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,fresh,dz,bound⟩:=prepareFresh64 A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases h:63488≤U.natDegree
 ·left;omega
 right
 have w:=bound _ (doubleWitness64 f fresh (by omega))
 change B.den.natDegree=8*S.e.natDegree at dz
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
