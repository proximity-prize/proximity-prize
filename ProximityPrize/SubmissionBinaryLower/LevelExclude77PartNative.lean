import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartPrice
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartScale
import ProximityPrize.SubmissionBinaryLower.Line60
import ProximityPrize.SubmissionBinaryLower.G2Ledger77
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {C : Finset I} {M : Finset L} {d : Option L → uc7}
open Ledger
variable {Z₀ : Finset I}
theorem nativeLine (w:Ground M U D P S r t u g) (b:Ledger U D P S r t u g ix Z₀)
 (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D) (tp:uh7 D t)
 (eq:Z₀.card=D.n0) {i:K} (hi:i ∈ U) (l k:ℕ)
 (sd:k+(S i).natDegree=r.natDegree) (hits:1476740<=good D P S t i Z₀+l+ucL D t) :
 Ledger77.Line ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) l k (ukG t) (zbu D t)
  g.natDegree b.l (S i).natDegree (good D P S t i Z₀) (b.funds M) (b.reward M i):=by
 have wf:5242874<=D.W_F:=by
  have sz:=D.hWF_lo
  norm_num [wY] at sz
  omega
 exact Ledger77.toLine wf (b.cost77 w a ct tp eq hi l k sd.le) sd.ge hits
theorem degree {r0 num fac:K[X]} {i:K} (rn:r0 ≠ 0) (na:num=fac*P i)
 (rs:r0=fac*S i) (cop:IsCoprime (P i) (S i)) (same:r.natDegree=r0.natDegree) :
 (EuclideanDomain.gcd r0 num).natDegree+(S i).natDegree=r.natDegree:=
 (Ledger77.gapDegree rn na rs cop).trans same.symm
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
