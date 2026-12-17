import ProximityPrize.SubmissionBinaryLower.JointBase51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "emb" => (algebraMap BF64 K)
noncomputable section

private theorem two51 {a b c d x y:K} (nz:a*d-b*c≠0)
    (u:x*a+y*b=0) (v:x*c+y*d=0):x=0∧y=0:=by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*x=0 by linear_combination d*u-b*v)).resolve_left nz
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y=0 by linear_combination a*v-c*u)).resolve_left nz

private theorem three51 {a b c d e f g h i x y z:K}
    (nz:a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)≠0)
    (u:x*a+y*b+z*c=0) (v:x*d+y*e+z*f=0) (w:x*g+y*h+z*i=0):x=0∧y=0∧z=0:=by
  have drop (t:K) (eq:(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))*t=0):t=0:=
    (mul_eq_zero.mp eq).resolve_left nz
  refine ⟨drop x ?_,drop y ?_,drop z ?_⟩
  · linear_combination (e*i-f*h)*u+(c*h-b*i)*v+(b*f-c*e)*w
  · linear_combination (f*g-d*i)*u+(a*i-c*g)*v+(c*d-a*f)*w
  · linear_combination (d*h-e*g)*u+(b*g-a*h)*v+(a*e-b*d)*w

variable {j:ℕ} (hj:j=5∨j=6∨j=7) {x y z:K}
include hj

theorem minorHL51
    (h:∀i:ℕ,j≤ i→i≤ j+1→x*(lower51 j).coeff (2^i)+y*(lo51 j).coeff (2^i)=0):
    x=0∧y=0:=by
  refine two51 ?_ (h j le_rfl (by omega)) (h (j+1) (by omega) le_rfl)
  simp only [lower51,lo51,coeff_linear,←map_mul,←map_sub]
  apply (map_ne_zero emb).mpr
  rcases hj with rfl|rfl|rfl <;> decide +kernel

theorem minorLL51
    (h:∀i:ℕ,j≤ i→i≤ j+1→x*(lo51 j).coeff (2^i)+y*((lo51 j)^2).coeff (2^i)=0):
    x=0∧y=0:=by
  refine two51 ?_ (h j le_rfl (by omega)) (h (j+1) (by omega) le_rfl)
  have e:(lo51 j)^2=linear emb (shift 1 (loList51 j)):=linear_shift emb 1 _
  rw [e]
  simp only [lo51,coeff_linear,←map_mul,←map_sub]
  apply (map_ne_zero emb).mpr
  rcases hj with rfl|rfl|rfl <;> decide +kernel

theorem minorHLL51
    (h:∀i:ℕ,j-1≤ i→i≤ j+1→x*(lower51 j).coeff (2^i)+y*(lo51 j).coeff (2^i)+
      z*((lo51 j)^2).coeff (2^i)=0):
    x=0∧y=0∧z=0:=by
  refine three51 ?_ (h (j-1) le_rfl (by omega)) (h j (by omega) (by omega))
    (h (j+1) (by omega) le_rfl)
  have e:(lo51 j)^2=linear emb (shift 1 (loList51 j)):=linear_shift emb 1 _
  rw [e]
  simp only [lower51,lo51,coeff_linear,←map_mul,←map_sub,←map_add]
  apply (map_ne_zero emb).mpr
  rcases hj with rfl|rfl|rfl <;> decide +kernel

omit hj
private def dec51:List BF64:=[elt 15007592781976051835,elt 2681102883090597526,
  elt 15579231096560732239,elt 12071587467373723359,elt 14726127246391036341,elt 12907361385698063342]

theorem minorSix51 (x y z u v w:K)
    (h:∀i:ℕ,1≤ i→i≤6→x*(upper51 5).coeff (2^i)+y*(lower51 5).coeff (2^i)+
      z*((lower51 5)^2).coeff (2^i)+u*(lo51 5).coeff (2^i)+v*((lo51 5)^2).coeff (2^i)+
      w*((lo51 5)^4).coeff (2^i)=0):x=0:=by
  have t:readVec emb 1 dec51 (C x*upper51 5+C y*lower51 5+C z*(lower51 5)^2+
      C u*lo51 5+C v*(lo51 5)^2+C w*(lo51 5)^4)=readVec emb 1 dec51 0:=by
    apply read_agree
    intro i low high
    rw [show dec51.length=6 by decide] at high
    simpa only [coeff_zero,coeff_add,coeff_C_mul] using h i low (by omega)
  let A:=(hiList51 5).take (5+2)
  let B:=loList51 5
  have a:dot 1 dec51 (upperList51 5)=1:=by decide +kernel
  have b:dot 1 dec51 A=0:=by unfold A;decide +kernel
  have c:dot 1 dec51 (shift 1 A)=0:=by unfold A;decide +kernel
  have d:dot 1 dec51 B=0:=by unfold B;decide +kernel
  have e:dot 1 dec51 (shift 1 B)=0:=by unfold B;decide +kernel
  have f:dot 1 dec51 (shift 2 B)=0:=by unfold B;decide +kernel
  rw [show (lower51 5)^2=linear emb (shift 1 A) from linear_shift emb 1 A,
    show (lo51 5)^2=linear emb (shift 1 B) from linear_shift emb 1 B,
    show (lo51 5)^4=linear emb (shift 2 B) from linear_shift emb 2 B,
    show lower51 5=linear emb A by rfl,show lo51 5=linear emb B by rfl] at t
  simpa only [upper51,read_add,read_scale,read_linear,read_zero,a,b,c,d,e,f,
    map_one,map_zero,mul_one,mul_zero,add_zero] using t

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
