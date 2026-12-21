import ProximityPrize.SubmissionLower.LiftTable7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringSlab7049 : CommRing Poly5 := inferInstance


open K1 (K)
open Koala7039.Projection (Device proved)
open Koala7024 Koala7024.Contact Koala7000.Cascade26A

def roof (d r u a : ℕ) : Class4 := ((d,r,u,r),a)

/-- A degree interval for one irreducible factor. -/
def Slab (lo hi d r u a b k : ℕ) : Prop :=
  ∀ {w del} {M : P1.ModelAt 35309 w del} {Γ : Finset K} {F : P1.FamilyAt 178953 M Γ}
    {p : Poly4} {Δ : Finset K},
    391 ≤ M.overhead → M.overhead ≤ 3516 → lo ≤ M.overhead.toNat → M.overhead.toNat ≤ hi →
    Irreducible p → HasCap4 p (roof d r u b) → 0 < p.degreeOf 2 → 0 < p.degreeOf 3 →
    a ≤ p.degreeOf 3 → Δ ⊆ Γ → (∀ γ ∈ Δ, Regular p (jetPoint M F γ)) → Δ.card ≤ k

variable {lo hi d r u a b k : ℕ} {s : Device} {ss : List Device} {h : Class4} {D : ℕ}
theorem slab_of {a' : ℕ} (ha : a' ≤ a) (hc : Chamber4 (roof d r u b).1)
    (src : ∀ v ∈ s::ss, proved lo hi v)
    (cert : certified (roof d r u b) h D a' k s ss) :
    Slab lo hi d r u a b k := by
  intro w del M Γ F p Δ hlo hhi hl hh hp hcap he hz h0 hs hr
  exact certified_count (F:=F) hlo hhi hl hh src cert hp hcap hc he hz (ha.trans h0) hs hr

lemma restrict_roof {p : Poly4} {d' r' u' : ℕ}
    (hc : HasCap4 p (roof d r u a)) (hd : d ≤ d') (hr : r ≤ r') (hu : u ≤ u')
    (hb : p.degreeOf 3 ≤ b) :
    HasCap4 p (roof d' r' u' b) := by
  have h := leClass4_exactClass4_of_hasCap4 hc
  apply hasCap4_mono _ (hasCap4_exactClass4 p)
  exact ⟨⟨h.1.1.trans hd, h.1.2.1.trans hr, h.1.2.2.1.trans hu, h.1.2.2.2.trans hr⟩,hb⟩

lemma Slab.join {m : ℕ} (x : Slab lo hi d r u a m k)
    (y : Slab lo hi d r u (m+1) b k) : Slab lo hi d r u a b k := by
  intro w del M Γ F p Δ hlo hhi hl hh hp hcap he hz h0 hs ht
  rcases le_or_gt (p.degreeOf 3) m with hlw|hup
  · exact x (F:=F) hlo hhi hl hh hp (restrict_roof hcap le_rfl le_rfl le_rfl hlw) he hz h0 hs ht
  · exact y (F:=F) hlo hhi hl hh hp hcap he hz hup hs ht


end
end Koala7049.Lift
