import ProximityPrize.SubmissionBinaryLower.PrefixProfileInputs6407
import ProximityPrize.SubmissionBinaryLower.PrefixProfileCenter6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6407SphericalTensor
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def p : ℝ := 1482269/2097152
noncomputable def t : ℝ := 1/28
noncomputable def multiplier (strong : Bool) : ℝ := if strong then 1/200 else 0

noncomputable def elementary_envelope (n0 n1 n3 W : ℕ) (strong : Bool) : ℝ :=
  let lam := multiplier strong
  let H := (W:ℝ)-1048575+1
  let R := 9*(W:ℝ)-25*1048575+5
  1048575-p^2*2097152-2*t*(H-3*1482269)+t^2*(R-11*2097152)+
    lam*(2097152+R-11*2097152-2359047)+
    (20*t^2-6*p*t+11*lam)*n0+(14*t^2-4*p*t+10*lam)*n1+
    (4*p*t-14*t^2-(1-p-2*t)^2-18*lam)*n3

/-- The archived bank uses a weakly larger coefficient on order one.
Both exact dual checks consequently apply to the elementary raw-tree model. -/
theorem elementary_le_envelope (n0 n1 n3 W : ℕ) (b : Bool) :
    elementary_envelope n0 n1 n3 W b≤(envelope n0 n1 n3 W b:ℝ) := by
  have p1 : (0:ℝ)≤n1 := Nat.cast_nonneg _
  cases b <;> norm_num [elementary_envelope,p,t,multiplier,envelope] <;> linarith only [p1]

theorem certified_center_count {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]
    (raw : U→I→ℝ) (c : I→ℝ) (fits : U→ℕ) (μ : ℝ)
    (v : Counts) (bound : ∀ b : Bool,envelope v.n0 v.n1 v.n3 v.W b≤458)
    (big : 2097152≤Fintype.card I) (dim : Fintype.card I≤100000000)
    (shell : ∀ u,1482269≤fits u ∧ fits u≤1482749)
    (raw01 : ∀ u j,raw u j=0 ∨ raw u j=1) (center : ∀ j,|c j|≤2)
    (distinct : ∀ u,∃ i,raw u i≠c i)
    (base_norm : ∀ u,(fits u:ℝ)≤dot (raw u) (raw u))
    (base_pair : ∀ u v,u≠v → dot (raw u) (raw v)≤1048575)
    (cross : ∀ u,dot (raw u) c=μ+(p-3*t)*((fits u:ℝ)-1482269))
    (receipt : ∀ b : Bool,1048575-2*μ+dot c c+
      multiplier b*((Fintype.card I:ℝ)-2359047)≤
        elementary_envelope v.n0 v.n1 v.n3 v.W b) :
    Fintype.card U≤19248242900000000 := by
  have h (b : Bool) : (envelope v.n0 v.n1 v.n3 v.W b:ℝ)≤458 := by exact_mod_cast bound b
  have price (b : Bool) := (receipt b).trans
    ((elementary_le_envelope v.n0 v.n1 v.n3 v.W b).trans (h b))
  apply count_from_common_center raw c fits μ (p-3*t) big dim (by norm_num [p,t])
    shell raw01 center distinct base_norm base_pair cross
  · simpa [multiplier] using price false
  · have e := price true
    norm_num [multiplier] at e ⊢
    linarith only [e]

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile
