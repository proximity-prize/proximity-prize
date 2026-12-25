import ProximityPrize.SubmissionBinaryLower.QuadraticC065
import ProximityPrize.SubmissionBinaryLower.QuadraticC165
import ProximityPrize.SubmissionBinaryLower.QuadraticIdent65
import ProximityPrize.SubmissionBinaryLower.QuadraticBase65
import ProximityPrize.SubmissionBinaryLower.QuadraticStep65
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
variable {S:Source K} {p:K[X]} {M:ℕ}
theorem clearB (f:Frame S 128 16384 (linear φ high5) l p)
 (cc:max S.e.natDegree p.natDegree≤65) (big:1000≤M) (no:¬Witness S M)
 {A0 A1 A2 B0 B1 B2:K[X]}
 (da:A0.natDegree≤325) (db:A1.natDegree≤325) (dc:A2.natDegree≤325)
 (dd:B0.natDegree≤325) (dg:B1.natDegree≤325) (dk:B2.natDegree≤325)
 (rel:link A0 A1 A2 B0 B1 B2 (S.e^S.ℓ) S.U):
 B0=0 ∧ B1=0 ∧ B2=0:=by
 have tz (j:ℕ) (hj:j<128):chunk j B1=0 ∧ chunk j B2=0:=by
  have a:=chunk_bd (n:=4) hj ((plus_degree (triple_degree da db dc) (triple_degree dd dg dk)).trans_lt (by decide))
  have b:=chunk_bd (n:=3) hj ((plus_degree db dg).trans_lt (by decide))
  have c:=chunk_bd (n:=3) hj ((plus_degree dc dk).trans_lt (by decide))
  have d:=chunk_bd (n:=3) hj ((triple_degree dd dg dk).trans_lt (by decide))
  have g:=chunk_bd (n:=2) hj (dg.trans_lt (by decide))
  have k:=chunk_bd (n:=2) hj (dk.trans_lt (by decide))
  have q:=smallStep f cc big no (degreeN a b c) (degreeN (d.trans (by decide)) (g.trans (by decide)) (k.trans (by decide))) (splitLink f rel hj)
  dsimp only[makeN] at q
  have zero:=coeff0 _ _ _ _ _ _ a b c d g k q
  rw[zero,zero_pow (by decide:128≠0),zero_mul,add_zero,zero_mul,add_zero] at q
  exact ⟨coeff1 _ _ _ _ _ a b c d g q,zero⟩
 have b1:=chunk_drop (fun j hj=>(tz j hj).1)
 have b2:=chunk_drop (fun j hj=>(tz j hj).2)
 refine ⟨chunk_drop ?_,b1,b2⟩
 intro j hj
 have r:=splitLink f rel hj
 simp only[b1,b2,chunk_zero hj,show triple B0 0 0=B0 by simp[triple],zero_mul,add_zero] at r
 have a:=chunk_bd (n:=4) hj ((plus_degree (triple_degree da db dc) (dd.trans (by decide))).trans_lt (by decide))
 have b:=chunk_bd (n:=2) hj (db.trans_lt (by decide))
 have c:=chunk_bd (n:=2) hj (dc.trans_lt (by decide))
 have d:=chunk_bd (n:=2) hj (dd.trans_lt (by decide))
 have a':(chunk j (triple A0 A1 A2+B0*h)).natDegree≤3:=by
  apply chunk_bd hj
  apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by exact (triple_degree da db dc).trans_lt (by decide)) ?_)
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add dd degreeH).trans_lt (by decide))
 have q:=smallStep (a0:=chunk j (triple A0 A1 A2+B0*h)) (a1:=chunk j A1) (a2:=chunk j A2)
   (b0:=chunk j B0) (b1:=0) (b2:=0) f cc big no
   (degreeN a (b.trans (by decide)) (c.trans (by decide)))
   (degreeN (d.trans (by decide)) (by simp) (by simp)) (by simpa using r)
 simp only[makeN,zero_pow (by decide:128≠0),zero_mul,add_zero] at q
 exact baseB _ _ _ _ a' b c d q
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
