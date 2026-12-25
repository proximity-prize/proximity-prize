import ProximityPrize.SubmissionBinaryLower.QuadraticC365
import ProximityPrize.SubmissionBinaryLower.QuadraticC265
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
local notation (priority := high) "X" => Polynomial.X
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
theorem shift2 (b:K[X]) (db:b.natDegree≤2):(shiftP b).coeff 2=C (b.coeff 2):=by
 conv_lhs=>rw[as_sum_range_C_mul_X_pow' b (n:=3) (by omega)]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,map_add,map_mul,map_pow]
 have ux:shiftP X=X+C X:=by simp[shiftP]
 have uc (x:K):shiftP (C x)=C (C x):=by simp[shiftP]
 simp only[ux,uc,add_pow_char _ _ 2,pow_zero,pow_one,coeff_add,coeff_C_mul,coeff_one,coeff_X,coeff_C,coeff_X_pow,←map_pow]
 simp
theorem finalB (x y:BF64) (bad:x^257≠y) (a b:K[X]) (db:b.natDegree≤2) (u v:BF64) (un:u≠0)
 (f:(ψ x*b+ψ u*(shiftP b).coeff 2)*(b*b)^128+a*(b*b)^128=0)
 (g:(ψ y*b+ψ v*(shiftP b).coeff 2)*(b*b)^128+a*(a*a)^128=0):b=0:=by
 by_contra bn
 have t:= (mul_right_cancel₀ (pow_ne_zero 128 (mul_ne_zero bn bn)) (CharTwo.add_eq_zero.mp f)).symm
 have s:=(CharTwo.add_eq_zero.mp g).symm
 rw[show a*(a*a)^128=a^257 by ring] at s
 have dv:b∣a^257:=by
  rw[s]
  exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) _
 have c:(shiftP b).coeff 2=0:=by
  by_contra cn
  let z:=ψ u*(shiftP b).coeff 2
  have sub:b∣a-z:=by rw[t,add_sub_cancel_right];exact dvd_mul_left _ _
  have small:b∣z^257:=by
   have r:=sub.trans (sub_dvd_pow_sub_pow a z 257)
   simpa using dvd_sub dv r
  have nz:z≠0:=by
   intro zh
   exact cn ((mul_eq_zero.mp zh).resolve_left (fun e=>un ((φ).injective (C_injective (e.trans (map_zero ψ).symm)))))
  have ge:=natDegree_le_of_dvd small (pow_ne_zero _ nz)
  have dz:z.natDegree=0:=by
   unfold z ψ
   rw[RingHom.comp_apply,shift2 b db,←map_mul,natDegree_C]
  rw[natDegree_pow,dz,mul_zero] at ge
  exact cn (coeff_eq_zero_of_natDegree_lt (by have:=shift_deg b;omega))
 rw[c,mul_zero,add_zero] at t s
 rw[t,mul_pow,show ψ y*b*(b*b)^128=ψ y*b^257 by ring] at s
 have z:=mul_right_cancel₀ (pow_ne_zero 257 bn) s
 rw[←map_pow] at z
 exact bad ((φ).injective (C_injective z))
theorem baseB (a0 a1 a2 b0:K[X])
 (da0:a0.natDegree≤3) (da1:a1.natDegree≤2) (da2:a2.natDegree≤2) (db0:b0.natDegree≤2)
 (eq:(a0+b0*H)*(b0^128)^2+a1*(h*(b0^128)^2+(a0^128+a1^128*l+a2^128*l^2)*(b0^128))+a2*(h^2*(b0^128)^2+(a0^128+a1^128*l+a2^128*l^2)^2)=0):b0=0:=by
 exact finalB (elt 3605702610286385462) (elt 4463202342788745110) (by decide +kernel) a2 b0 db0 (elt 8458979077257505616) (elt 10101250697391976185) (by decide +kernel) (coeff2 _ _ _ _ da0 da1 da2 db0 eq) (coeff3 _ _ _ _ da0 da1 da2 db0 eq)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
