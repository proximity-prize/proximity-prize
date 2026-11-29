import ProximityPrize.SubmissionBinaryLower.PrefixProfileEnvelope6407
import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
set_option Elab.async false

-- merged module PrefixProfilePatches6407
section Merged_PrefixProfilePatches6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000


theorem tangent_three_compensation (m r : ℝ)
    (mass : 0≤m ∧ m≤5) (size : 0<r ∧ r≤4) :
    4*t^2≤(p-2*t-t*m)^2/r := by
  apply (le_div_iff₀ size.1).mpr
  have T : 0≤t := by norm_num [t]
  have a : 0≤p-7*t := by norm_num [p,t]
  have b : p-7*t≤p-2*t-t*m := by nlinarith [mul_nonneg T (sub_nonneg.mpr mass.2)]
  have e := pow_le_pow_left₀ a b 2
  have e' := mul_le_mul_of_nonneg_left size.2 (show 0≤4*t^2 by positivity)
  have strict : 4*t^2*4≤(p-7*t)^2 := by norm_num [p,t]
  exact e'.trans (strict.trans e)

theorem tangent_five_compensation (m r : ℝ)
    (mass : 0≤m ∧ m≤9) (size : 0<r ∧ r≤6) :
    8*t^2≤(p-t*m)^2/r := by
  apply (le_div_iff₀ size.1).mpr
  have T : 0≤t := by norm_num [t]
  have a : 0≤p-9*t := by norm_num [p,t]
  have b : p-9*t≤p-t*m := by nlinarith [mul_nonneg T (sub_nonneg.mpr mass.2)]
  have e := pow_le_pow_left₀ a b 2
  have e' := mul_le_mul_of_nonneg_left size.2 (show 0≤8*t^2 by positivity)
  have strict : 8*t^2*6≤(p-9*t)^2 := by norm_num [p,t]
  exact e'.trans (strict.trans e)

theorem wrong_ordinate_compensation (m r : ℝ) (b : Bool)
    (mass : 0≤m ∧ m≤2) (size : 0<r ∧ r≤3) :
    2*t^2+2*multiplier b≤(1-p-t*m)^2/r := by
  apply (le_div_iff₀ size.1).mpr
  have T : 0≤t := by norm_num [t]
  have a : 0≤1-p-2*t := by norm_num [p,t]
  have e : 1-p-2*t≤1-p-t*m := by nlinarith [mul_nonneg T (sub_nonneg.mpr mass.2)]
  have z : 0≤2*t^2+2*multiplier b := by cases b <;> norm_num [t,multiplier]
  have m1 := mul_le_mul_of_nonneg_left size.2 z
  have m2 : (2*t^2+2*multiplier b)*3≤(1-p-2*t)^2 := by
    cases b <;> norm_num [p,t,multiplier]
  exact m1.trans (m2.trans (pow_le_pow_left₀ a e 2))

section Local
open B6407Prefix B6401ContactKerD B6401KerDOrders
variable {K : Type*} [Field K] [CharP K 2]

theorem other_root_mass_le (f : BiPoly K) (y : K) (m : ℕ) (roots : Finset K)
    (mass : K→ℕ) (outside : y∉roots) (fn : residue f≠0)
    (atRoot : OrdinaryOrder (shiftBi 0 y f) m)
    (more : ∀ z∈roots,OrdinaryOrder (shiftBi 0 z f) (mass z)) :
    m+(∑ z∈roots,mass z)≤(residue f).natDegree := by
  classical
  let v (z : K) := if z=y then m else mass z
  have s (z : K) (h : z∈insert y roots) : OrdinaryOrder (shiftBi 0 z f) (v z) := by
    rcases Finset.mem_insert.mp h with rfl | h
    · simpa only [v,if_true] using atRoot
    · have n : z≠y := fun e => outside (e ▸ h)
      simpa only [v,if_neg n] using more z h
  have h := sum_root_weights f fn (insert y roots) v s
  rw [Finset.sum_insert outside] at h
  have e : (∑ z∈roots,v z)=∑ z∈roots,mass z := by
    apply Finset.sum_congr rfl
    intro z hz
    have h : z≠y := fun e => outside (e ▸ hz)
    exact if_neg h
  rw [e,show v y=m by simp [v]] at h
  exact h

end Local

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfilePatches6407

-- merged module PrefixProfileSiteSum6407
section Merged_PrefixProfileSiteSum6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def orderWeight : Fin 4→ℕ := ![0,1,3,5]
def orderDebit : Fin 4→ℕ := ![0,1,11,29]

/-- Contribution of an original site after its resultant budget is charged.
The forced order-three fit is centered at one. -/
noncomputable def siteCenterBudget (j : Fin 4) (b : Bool) : ℝ :=
  (p+t*((orderWeight j:ℝ)-3))^2+multiplier b-
    (t^2+multiplier b)*(orderDebit j:ℝ)-
    (if j=3 then (1-p-2*t)^2 else 0)

theorem center_site_sum (n0 n1 n2 n3 W : ℕ) (mass : n0+n1+n2+n3=2097152)
    (b : Bool) :
    1048575-2*(t*((W:ℝ)-1048575+1)+(p-3*t)*1482349)+
      (t^2+multiplier b)*(9*(W:ℝ)-25*1048575+5)-multiplier b*2359047+
      (siteCenterBudget 0 b)*n0+(siteCenterBudget 1 b)*n1+
      (siteCenterBudget 2 b)*n2+(siteCenterBudget 3 b)*n3 =
      elementary_envelope n0 n1 n3 W b := by
  have m : (n0:ℝ)+n1+n2+n3=2097152 := by exact_mod_cast mass
  cases b <;>
    norm_num [siteCenterBudget,orderWeight,orderDebit,elementary_envelope,p,t,multiplier] <;>
    linarith only [m]


end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileSiteSum6407
