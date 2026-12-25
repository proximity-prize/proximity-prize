import ProximityPrize.SubmissionBinaryLower.QuadraticR065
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
theorem coeff0 (a0 a1 a2 b0 b1 b2:K[X])
 (da0:a0.natDegree≤4) (da1:a1.natDegree≤3) (da2:a2.natDegree≤3) (db0:b0.natDegree≤3) (db1:b1.natDegree≤2) (db2:b2.natDegree≤2)
 (eq:(a0+b0*H)*(b0^128+b1^128*l+b2^128*l^2)^2+(a1+b1*H)*(h*(b0^128+b1^128*l+b2^128*l^2)^2+(a0^128+a1^128*l+a2^128*l^2)*(b0^128+b1^128*l+b2^128*l^2))+(a2+b2*H)*(h^2*(b0^128+b1^128*l+b2^128*l^2)^2+(a0^128+a1^128*l+a2^128*l^2)^2)=0):
 b2=0:=by
 have all0:
   a0*(b0*b0)^128+
   a0*l2*(b1*b1)^128+
   a0*l4*(b2*b2)^128+
   b0*H*(b0*b0)^128+
   b0*H*l2*(b1*b1)^128+
   b0*H*l4*(b2*b2)^128+
   a1*h*(b0*b0)^128+
   a1*h*l2*(b1*b1)^128+
   a1*h*l4*(b2*b2)^128+
   a1*(a0*b0)^128+
   a1*l*(a0*b1)^128+
   a1*l2*(a0*b2)^128+
   a1*l*(a1*b0)^128+
   a1*l2*(a1*b1)^128+
   a1*l*l2*(a1*b2)^128+
   a1*l2*(a2*b0)^128+
   a1*l*l2*(a2*b1)^128+
   a1*l4*(a2*b2)^128+
   b1*H*h*(b0*b0)^128+
   b1*H*h*l2*(b1*b1)^128+
   b1*H*h*l4*(b2*b2)^128+
   b1*H*(a0*b0)^128+
   b1*H*l*(a0*b1)^128+
   b1*H*l2*(a0*b2)^128+
   b1*H*l*(a1*b0)^128+
   b1*H*l2*(a1*b1)^128+
   b1*H*l*l2*(a1*b2)^128+
   b1*H*l2*(a2*b0)^128+
   b1*H*l*l2*(a2*b1)^128+
   b1*H*l4*(a2*b2)^128+
   a2*h2*(b0*b0)^128+
   a2*h2*l2*(b1*b1)^128+
   a2*h2*l4*(b2*b2)^128+
   a2*(a0*a0)^128+
   a2*l2*(a1*a1)^128+
   a2*l4*(a2*a2)^128+
   b2*H*h2*(b0*b0)^128+
   b2*H*h2*l2*(b1*b1)^128+
   b2*H*h2*l4*(b2*b2)^128+
   b2*H*(a0*a0)^128+
   b2*H*l2*(a1*a1)^128+
   b2*H*l4*(a2*a2)^128=0:=by
  refine Eq.trans ?_ eq
  simp only [sqL,sqLL,sqH,add_pow_char _ _ 2,mul_pow]
  ring
 have test:=congrArg (act U0) all0
 simp only[act_add,act_zero,act_pow U0 bd0,
   a0_000 a0 (by omega),
   a0_002 a0 (by omega),
   a0_004 a0 (by omega),
   a0_100 b0 (by omega),
   a0_102 b0 (by omega),
   a0_104 b0 (by omega),
   a0_010 a1 (by omega),
   a0_012 a1 (by omega),
   a0_014 a1 (by omega),
   a0_000 a1 (by omega),
   a0_001 a1 (by omega),
   a0_002 a1 (by omega),
   a0_003 a1 (by omega),
   a0_004 a1 (by omega),
   a0_110 b1 (by omega),
   a0_112 b1 (by omega),
   a0_114 b1 (by omega),
   a0_100 b1 (by omega),
   a0_101 b1 (by omega),
   a0_102 b1 (by omega),
   a0_103 b1 (by omega),
   a0_104 b1 (by omega),
   a0_020 a2 (by omega),
   a0_022 a2 (by omega),
   a0_024 a2 (by omega),
   a0_000 a2 (by omega),
   a0_002 a2 (by omega),
   a0_004 a2 (by omega),
   a0_120 b2 (by omega),
   a0_122 b2 (by omega),
   a0_124 b2 (by omega),
   a0_100 b2 (by omega),
   a0_102 b2 (by omega),
   a0_104 b2 (by omega),zero_mul,add_zero,zero_add] at test
 by_contra hn
 exact mul_ne_zero hn (pow_ne_zero _ (mul_ne_zero hn hn)) test
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
