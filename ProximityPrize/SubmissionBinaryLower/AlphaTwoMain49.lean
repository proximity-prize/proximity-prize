import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.AlphaTwoBase49
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 4200000
set_option maxRecDepth 6300
theorem two49_main (t:ℤ) (div:16∣t) : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → twoSpec.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ xT) ∨ 17*H≤4*(K-r+w)) →
  (G=H → Main twoSpec H (K-r+w) L xT yT) →
  0≤ two49.localPrice K r w G e c L xT yT z v i b e := by
 intro K r w G e v i a H c L xx yy b z q range b0 bi so src ve hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
 rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
 simp only [Weight.localPrice,two49,zero_mul,add_zero,zero_add,sub_zero]
 have level : H=16 ∨ 32≤H := by
  unfold Range43 at range
  clear * - div range hH
  split_ifs at range <;> omega
 clear range div
 simp only [Main,twoSpec] at hmt ht
 let s := 2*K-w+3*i-4*v-b
 let y := 3*r-2*G
 have hs0 : 0 ≤ s := by unfold s; linarith
 have hy : a-i+4*v ≤ y := by unfold y; linarith
 have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith
 have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
 have hy3 : 3*(a-i)+e ≤ 2*y := by
  clear * - py hy hy' ha hi hv he src
  clear_value y
  by_cases h : i=1
  ·have := src h
   rcases numA4 ha with av|av|av|av|av <;> omega
  have iz : i=0 := by omega
  omega
 have ext : e+b ≤ s+a+i := by
  have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
  clear * - par hs0 ha hi hv he b0 bi
  clear_value s
  omega
 have va : v=1 → a=1 := fun h => (hv1 h).1
 have step4 : 4*H=10*y-18*a-6*s+18*i-24*v-6*b →
   0≤90*s+90*b+42*i+48*v-108*e+6*y+60*a := by
  intro ha4
  clear * - ha4 level ext hs0 ha hi he hv b0 hH
  clear_value y s
  by_cases ease : 1≤s+b
  ·omega
  by_cases az : 1≤a
  ·omega
  rcases level with hs|hs <;> omega
 have step5 : H=10*y-18*a-6*s+18*i-24*v-6*b →
   0≤36*s+36*b+48*i-12*v-54*e+18*y+3*a := by
  intro ha5
  clear * - ha5 hy py hs0 ha hi he hv b0 hH
  clear_value s y
  by_cases iz : i=1
  ·omega
  by_cases vv : v=1 <;> omega
 have step7 : 0≤78*y-105*a+156*i-156*v-54*e := by
  clear * - hy hy' py ha hi he hv src va
  clear_value y
  by_cases vv:v=1
  ·have:=va vv
   omega
  by_cases ii:i=1
  ·have:=src ii
   by_cases small:a≤1
   ·interval_cases a <;> omega
   omega
  by_cases small:a≤2
  ·interval_cases a <;> omega
  omega
 unfold s y at step4 step5 step7
 rcases hmc with h|h|h|h
 ·obtain u|u|u|u|u|u|u|u := ht h
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·have se:=step4 (by linarith)
   linarith
  ·have se:=step5 (by linarith)
   linarith
  ·simp at u
  ·linarith
 all_goals have m:=hmt (by linarith)
 all_goals linarith
theorem validTwo49 (t:ℤ) (dt:16∣t):Valid43 t twoSpec two49 :=
 ⟨two49_zero t,two49_far t,two49_near t,two49_main t dt⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
