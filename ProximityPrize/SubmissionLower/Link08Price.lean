import ProximityPrize.SubmissionLower.Seal10Price
open Koala6971.Order2.Seal83


/-!
Reprice the direct graph cases at the actual physical degree ceiling.
Every charge is on a subset of the original family, including in the
zero-Jacobian case. The singular term is kept integral.
-/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Koala6971.Order2
open Research6966 Research6969
open Research6966.NonlinearMarkRows (evaluate)
open scoped Differential Classical

def escapeSeed (d : ℕ) : ℕ := if d = 134133 then 1117 else 1117

def fee (d a s:ℕ):ℕ:=
  max (Part36.singularFee (a-1) s + Part36.regularFee (a-1) s)
    ((2*a-1)*((p+1)*s) + ((85+34*(a-1))*s^2 + 2*(escapeSeed d+34*s)*(a-1)*s) * (2*262144*d)^2 / 179506^2)

structure Graph (G:Jet) (a s:ℕ):Prop where
  prime:Prime G
  slope:G.natDegree = 1
  degree:jetDegree G = a
  seeds:seedDegree G ≤ s
  low:2 ≤ a
  high:a ≤ 7
  pos:1 ≤ s
  bound:s ≤ 55

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
  {Γ T:Finset K} {F:P1.FamilyAt 179506 M Γ} {G H:Jet} {a s b t d:ℕ}

def On (F:P1.FamilyAt 179506 M Γ) (G:Jet) (x:K):Prop:=
  jetAt G (M.label x) (F.scalar x) = 0

def FitsDegree (M:P1.ModelAt 34203 u del) (d:ℕ):Prop:=
  131071 + M.overhead.toNat ≤ d ∧ d < 179506 ∧
    (d = 134133 → 2680 ≤ M.overhead.toNat)

theorem direct (g:Graph G a s) (deg:FitsDegree M d)
    (lo:2659 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3062) (sub:T ⊆ Γ)
    (roots: ∀ x ∈ T,On F G x):T.card ≤ fee d a s:=by
  unfold fee
  by_cases zero:jacDet G = 0
  · exact (Part36.incident_count F sub (by omega) g.low g.high g.bound g.prime
      g.slope ((jetDegree_le G a).mp g.degree.le) ((seedDegree_le G s).mp g.seeds)
      (Join04.clear_jacobian g.slope zero) roots).trans (le_max_left ..)
  have projected : ∃ Q : K1_14.Equation, Q ≠ 0 ∧ Q.natDegree ≤ 85 + 34 * (a - 1) ∧
      (∀ i, (Q.coeff i).totalDegree ≤ escapeSeed d + 34 * s) ∧
      ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0 →
        evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) Q = 0 := by
    by_cases final : d = 134133
    · simpa only [escapeSeed, if_pos final] using
        Koala6992.LinkShape.equation_of_family_late F (deg.2.2 final) hi g.low g.slope
          g.degree.le g.seeds zero
    · simpa only [escapeSeed, if_neg final] using
        Koala6992.LinkShape.equation_of_family F lo hi g.low g.slope
          g.degree.le g.seeds zero
  obtain ⟨Q,ne,grade,seed,van⟩ := projected
  have small: (2*a-1)*s < p:=
    (Nat.mul_le_mul (show 2*a-1 ≤ 13 by have:=g.high; omega) g.bound).trans_lt (by decide)
  have bill:=Seal10.projected_at (d:=d) (G:=G) (a:=a) (s:=s)
    F sub deg.1 deg.2.1 g.low g.pos small g.prime g.slope
    g.degree g.seeds roots ne grade seed (fun x hx => van x (sub hx) (roots x hx))
  exact bill.trans (le_max_right ..)

/-- Charge overlaps once by assigning them to G. This also applies to
coincident graphs and to a proper subset of the original family. -/
theorem pair_price (g:Graph G a s) (k:Graph H b t) (deg:FitsDegree M d)
    (lo:2659 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3062) (sub:T ⊆ Γ)
    (cover: ∀ x ∈ T,On F G x ∨ On F H x) :
    T.card ≤ fee d a s + fee d b t:=by
  let U:=T.filter (On F G)
  have us:U ⊆ T:=filter_subset _ _
  have left:=direct (F:=F) g deg lo hi (us.trans sub)
    (show ∀ x ∈ U,On F G x from fun _ h => (mem_filter.mp h).2)
  have right: (T \ U).card ≤ fee d b t:=by
    refine direct (F:=F) k deg lo hi (sdiff_subset.trans sub) ?_
    intro x h
    obtain ⟨m,n⟩:=mem_sdiff.mp h
    exact (cover x m).resolve_left (fun e => n (mem_filter.mpr ⟨m,e⟩))
  have add:=card_sdiff_add_card_eq_card us
  omega

end
end Koala6980.Link08
