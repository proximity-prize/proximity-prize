import ProximityPrize.SubmissionLower.QuinticCurve
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
variable {l t s k f A B x y : ℕ}
def PeakColumn (l t s k f g A B : ℕ) : Prop :=
  Row l t s k f A B 1 80 ∧ Row l t s k g A B 81 100

def peakCharge (peak : Bool) (a b : ℕ) : ℕ :=
  if 80 < b then (if peak then 980 else 1050) else
  if a ≤ 900 then (if peak then 730 else 785) else
  if a ≤ 3000 then (if peak then 770 else 830) else
  if a ≤ 6000 then (if peak then 830 else 870) else
  (if peak then 919 else 960)

def PeakLane (l t s k : ℕ) (peak : Bool) : Prop :=
  PeakColumn l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
  PeakColumn l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
  PeakColumn l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
  PeakColumn l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000

theorem PeakColumn.find {g : ℕ} (c : PeakColumn l t s k f g A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then g else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  split
  · exact c.2 a b ha ha' (by omega) hb'
  · exact c.1 a b ha ha' hb (by omega)

theorem PeakLane.find {peak : Bool} (u : PeakLane l t s k peak) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 100) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=peakCharge peak a b ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold peakCharge
  by_cases h : a ≤ 900
  · simp only [if_pos h]
    exact PeakColumn.find u.1 ha h hb hb'
  simp only [if_neg h]
  by_cases j : a ≤ 3000
  · simp only [if_pos j]
    exact PeakColumn.find u.2.1 (by omega) j hb hb'
  simp only [if_neg j]
  by_cases k' : a ≤ 6000
  · simp only [if_pos k']
    exact PeakColumn.find u.2.2.1 (by omega) k' hb hb'
  simp only [if_neg k']
  exact PeakColumn.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Catalog
namespace Iris71.Geo.Radial.Quintic.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ} {peak : Bool}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem PeakLane.price (u : PeakLane l t j k peak) (cutoff : (if l = 1000 then 1125 else if l = 1468 then 1590 else 1049) ≤ h)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 100) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178324 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < peakCharge peak (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by rw [h₀]; exact cutoff,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  unfold rate
  gcongr
def Tight5 (g : Decoders) (s : K) (U₀ : Finset K) (h m : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {Γ : Finset K} {d : ℕ},
    Γ ⊆ U₀ → planeX F = 5 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 100 → On g s P Γ →
    PlaneLaw P F d → InGraph P F H → TwoLight P →
    Γ.card < peakCharge true (planeA F) (planeB F)*100000000000000


theorem PeakLane.components (u : PeakLane 1008 1124 883 0 true)
    (hl : 1049 ≤ h) (hu : h ≤ 1124) (hm : m ≤ h) (hs : 883 ≤ m)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178324 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Tight5 g s U₀ h m := by
  intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
  exact u.price (by norm_num; omega) (by omega) hu hs hm (by omega) hx hy ha ha' hb hb' on₀
    (samples72 ch agree he (by omega) (by omega) hsub) (weight_nn72 h) (weight_ceiling (by omega))
    hsub ch agree he lif law graph light (weight_rate h).le

end Iris71.Geo.Radial.Quintic.Catalog
end
