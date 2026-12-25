import ProximityPrize.SubmissionBinaryLower.QuadraticR365
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
theorem coeff3 (a0 a1 a2 b0:K[X])
 (da0:a0.natDegree≤3) (da1:a1.natDegree≤2) (da2:a2.natDegree≤2) (db0:b0.natDegree≤2)
 (eq:(a0+b0*H)*(b0^128)^2+a1*(h*(b0^128)^2+(a0^128+a1^128*l+a2^128*l^2)*(b0^128))+a2*(h^2*(b0^128)^2+(a0^128+a1^128*l+a2^128*l^2)^2)=0):
 (ψ (elt 4463202342788745110)*b0+ψ (elt 10101250697391976185)*(shiftP b0).coeff 2)*(b0*b0)^128+a2*(a2*a2)^128=0:=by
 have all0:
   a0*(b0*b0)^128+
   b0*H*(b0*b0)^128+
   a1*h*(b0*b0)^128+
   a1*(a0*b0)^128+
   a1*l*(a1*b0)^128+
   a1*l2*(a2*b0)^128+
   a2*h2*(b0*b0)^128+
   a2*(a0*a0)^128+
   a2*l2*(a1*a1)^128+
   a2*l4*(a2*a2)^128=0:=by
  refine Eq.trans ?_ eq
  simp only [sqL,sqLL,sqH,add_pow_char _ _ 2,mul_pow]
  ring
 have test:=congrArg (act U3) all0
 simp only[act_add,act_zero,act_pow U3 bd3,
   a3_000 a0 (by omega),
   a3_100 b0 (by omega),
   a3_010 a1 (by omega),
   a3_000 a1 (by omega),
   a3_001 a1 (by omega),
   a3_002 a1 (by omega),
   a3_020 a2 (by omega),
   a3_000 a2 (by omega),
   a3_002 a2 (by omega),
   a3_004 a2 (by omega),zero_mul,add_zero,zero_add] at test
 exact test
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
