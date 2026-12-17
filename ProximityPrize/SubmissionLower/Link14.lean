import ProximityPrize.SubmissionLower.Link14Boundary
import ProximityPrize.SubmissionLower.Link14Whole

/-! Allocation 01. The early proof uses the actual lower product and the
fixed set of early factors. All three estimates are independent of
the deletion table and the later point-factor payments. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open P1 (K I)
open Part19 (Messages6979)
open Join03 (Word Messages Jets Head incident Point GeometricInput Restored)
open Crit01 (earlyOpen LowerBanks EarlyCounts HeadTable DeleteTable PointCounts)
open Solve14 (Three)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical

variable {w:Word} {s:Messages} {Γ seed:Finset K} {r h:Three}
  {H:Head w} {f:Jets} {price:ℕ → ℕ → ℕ}

def pair (banks:LowerBanks Γ seed s r h)
    (htotal:h.totalDegree ≤ smallMax97 regime87.tier)
    (hindex:Proof04.idx h ≤ smallIdx97 regime87.tier):Solve14.Pair Γ seed s:=
  ⟨r,h,banks.res,banks.common,banks.resTotal,banks.resIndex,htotal,
    hindex,by
      have ho:=banks.order
      unfold Crit01.OrderAt at ho
      generalize (contactOrder87:ℕ) = n at ho ⊢
      exact ho⟩

theorem earlyCounts (hm:Messages6979 w Γ s) (banks:LowerBanks Γ seed s r h)
    (htotal:h.totalDegree ≤ smallMax97 regime87.tier)
    (hindex:Proof04.idx h ≤ smallIdx97 regime87.tier)
    (hf:f ∈ H.factors) (hb:2 ≤ (shape4 f).b) :
    EarlyCounts Γ seed s f (Proof04.lowerProduct r h):=by
  refine ⟨?_,singular hm hf,missed (hm.mono sdiff_subset) (H.irr f hf)
    (Crit01.head_box hf) (H.top f hf).1⟩
  intro F rep light _ early
  obtain ⟨⟨b,j,_⟩,marks⟩:=early
  let B:=pair banks htotal hindex
  have geo:= (B.early_geometry hf rep hb (Solve14.index_lower hf)).reindex
    (Solve14.row_deg rep).symm (Solve14.row_idx rep).symm b j
  have sub:earlyOpen Γ seed s f ⊆ Γ \ seed:=
    (filter_subset _ _).trans (filter_subset _ _)
  have inc (a:K) (ha:a ∈ earlyOpen Γ seed s f):Solve14.Through s F B.u a:=
    (B.through_iff (sub ha)).mpr ⟨(marks a ha).1,(marks a ha).2.1⟩
  have pay:=regular (hm.mono (sub.trans sdiff_subset)) geo inc light
  rw [Solve14.row_deg rep,Solve14.row_idx rep] at pay
  exact pay

theorem early_bound (hm:Messages6979 w Γ s) (banks:LowerBanks Γ seed s r h)
    (htotal:h.totalDegree ≤ smallMax97 regime87.tier)
    (hindex:Proof04.idx h ≤ smallIdx97 regime87.tier)
    (hf:f ∈ H.factors) (hb:2 ≤ (shape4 f).b) :
    ((incident Γ seed s f).card:ℝ) ≤ Crit01.earlyCost (shape4 f).b (shape4 f).j:=
  Crit01.early_bill banks hf hb (earlyCounts hm banks htotal hindex hf hb)

theorem paid (hm:Messages6979 w Γ s) (banks:LowerBanks Γ seed s r h)
    (htotal:h.totalDegree ≤ smallMax97 regime87.tier)
    (hindex:Proof04.idx h ≤ smallIdx97 regime87.tier)
    (tab:HeadTable price) (hf:f ∈ H.factors) :
    (incident Γ seed s f).card ≤ price (shape4 f).b (shape4 f).j:=
  Crit01.paid_early hm banks tab (fun _ hg => earlyCounts hm banks htotal hindex hg) f hf

end
end Koala6979.Link14
