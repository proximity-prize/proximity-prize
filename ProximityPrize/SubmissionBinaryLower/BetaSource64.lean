import ProximityPrize.SubmissionBinaryLower.JMass48
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BetaKernel.NativeTypes
set_option maxHeartbeats 950000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
attribute [local irreducible] Ndom

/- The two possible leading degrees in the locator expansion lie in
   different congruence classes. This is the calculation in JMass48,
   now applied to the numerator and denominator of the beta ratio. -/
private theorem source_at64 (j:ℕ) (M low high a e source:K[X]) (en:e≠0)
  (ld:low.natDegree=2^(j+1)) (split:M=low+high^(2^(j+2)))
  (eq:source=M*e^(2^(j+2))+a^(2^(j+2))) :
  source.natDegree=max (2^(j+1)+2^(j+2)*e.natDegree)
   (2^(j+2)*(a+high*e).natDegree):=by
 let u:=low*e^(2^(j+2))
 let v:=(a+high*e)^(2^(j+2))
 have lt:(2:ℕ)^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by decide) (by omega)
 have pos:0<(2:ℕ)^(j+1):=by positivity
 have ln:low≠0:=fun z => pos.ne (by rw[← ld,z,natDegree_zero])
 have du:u.natDegree=2^(j+1)+2^(j+2)*e.natDegree:=by
  unfold u
  rw[natDegree_mul ln (pow_ne_zero _ en),natDegree_pow,ld]
 have dv:v.natDegree=2^(j+2)*(a+high*e).natDegree:=natDegree_pow _ _
 have form:source=u+v:=by
  rw[eq,split]
  unfold u v
  rw[add_pow_char_pow _ _ 2 (j+2),mul_pow]
  ring
 have diff:u.natDegree≠v.natDegree:=by
  intro h
  have he:=congrArg (fun n:ℕ => n%(2^(j+2))) h
  rw[du,dv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.mul_mod_right] at he
  exact pos.ne' he
 rw[form,← du,← dv]
 rcases lt_or_gt_of_ne diff with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h,max_eq_right h.le]
 ·rw[natDegree_add_eq_left_of_natDegree_lt h,max_eq_left h.le]

theorem beta_source_mass64 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  {data:NativeFlatBetaData s p q r} (F:NativeRootLevel data):
  8*(data.e.natDegree:ℤ)+4*(F.order:ℤ)≤(data.source.natDegree:ℤ):=by
 have hb:=F.level_bound
 obtain ⟨low,high,ld,_,sp⟩:=native_locator_exact_split (F.j+1) (by omega)
 have eq:data.source=Ndom*F.e0^(2^(F.j+1+2))+F.d0^(2^(F.j+1+2)):=by
  rw[data.source_form,F.denominator,F.numerator,← pow_mul,← pow_mul]
  rw[show 2^(F.j+1+2)=2^F.j*8 by rw[show F.j+1+2=F.j+3 by omega,pow_add];rfl]
 have top:=source_at64 _ _ _ _ _ _ _ F.e_nonzero ld sp eq
 have lo:=le_trans (le_max_left _ _) top.ge
 rw[F.denominator,natDegree_pow,NativeRootLevel.order]
 norm_num [pow_add] at lo
 exact_mod_cast (show 8*(2^F.j*F.e0.natDegree)+4*2^F.j≤data.source.natDegree by
    convert lo using 1 <;> ring)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
