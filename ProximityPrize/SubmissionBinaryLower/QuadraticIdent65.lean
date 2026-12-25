import ProximityPrize.SubmissionBinaryLower.QuadraticRes65
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
def triple (a b c:K[X]):K[X]:=a+b*l+c*l^2
def link (A0 A1 A2 B0 B1 B2 e v:K[X]):Prop:=
 (A0+linear φ high5*B0)*e^2+(A1+linear φ high5*B1)*e*v+(A2+linear φ high5*B2)*v^2=0
variable {S:Source K} {p:K[X]}
theorem splitLink (f:Frame S 128 16384 (linear φ high5) l p)
 {A0 A1 A2 B0 B1 B2:K[X]} (rel:link A0 A1 A2 B0 B1 B2 (S.e^S.ℓ) S.U)
 {j:ℕ} (hj:j<128):
 (chunk j (triple A0 A1 A2+triple B0 B1 B2*h)+chunk j (triple B0 B1 B2)*H)*S.e^2+
 (chunk j (A1+B1*h)+chunk j B1*H)*(p*S.e)+
 (chunk j (A2+B2*h)+chunk j B2*H)*p^2=0:=by
 have eq:(triple A0 A1 A2+triple B0 B1 B2*h+triple B0 B1 B2*H^128)*(S.e^2)^128+
  (A1+B1*h+B1*H^128)*(p*S.e)^128+(A2+B2*h+B2*H^128)*(p^2)^128=0:=by
  unfold link at rel
  rw[f.eu,f.len,split65,add_pow_char _ _ 2] at rel
  unfold triple
  rw[←rel]
  ring
 have q:=congrArg (chunk j) eq
 simp only [chunk_add hj,chunk_mul hj,chunk_zero hj] at q
 simpa only [chunk_add hj] using q
theorem triple_degree {a b c:K[X]} (da:a.natDegree≤325) (db:b.natDegree≤325) (dc:c.natDegree≤325):
 (triple a b c).natDegree≤453:=by
 have dl:l.natDegree≤64:=linear_degree_le φ low5 6 (by decide)
 unfold triple
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
  (max_le ?_ (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_)) <;>
  (try simp only [natDegree_pow]) <;> omega
theorem plus_degree {a b:K[X]} {n:ℕ} (da:a.natDegree≤n) (db:b.natDegree≤n):
 (a+b*h).natDegree≤n+64:=by
 have dh:h.natDegree≤64:=linear_degree_le φ lower65 6 (by decide)
 exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (Nat.add_le_add db dh)))
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
