import ProximityPrize.SubmissionLower.RevisedClosing
import ProximityPrize.SubmissionLower.PeakFlex7117
import ProximityPrize.SubmissionLower.RidgePrices7117
import ProximityPrize.SubmissionLower.Gap7117
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

def RidgeTop7117 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1032 ≤ h ∧ h ≤ 1042 ∧ h < m+(Flex.ridgePanel h).save ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)

theorem no_ridge7117 (hcol : Reported72) (peak : ¬ Peak7114)
    (top : ¬ RidgeTop7117) : ¬ Ridge7117 := by
  rintro ⟨g,w,t,h,m₀,r,B,V,f,a,c,hn,agree,eq,low,hl,hu,ha,hs,_,hm₀,sharp₀⟩
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧
      h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by omega
  have chosen : ∃ m ≤ h, (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m →
        Atlas71.Lift.HasMixedLift g w t h τ C) ∧
      (h ≤ 1033 → 766 ≤ m → m ≤ 806 → ∃ cost : ℕ, View.PeakPicked g w t cost) := by
    by_cases small : h ≤ 1033
    · obtain ⟨m,hm,lift,gap⟩ := gap7117 c hn agree eq low hl small
      refine ⟨m,hm,lift,fun _ lo hi => ?_⟩
      have ok := Flex.ridgeReady hl hu
      have place : (Flex.ridgePanel h).matches h 806 := by
        interval_cases h <;> simp [Flex.Panel.matches, Flex.ridgePanel]
      obtain ⟨nh,U,u⟩ := gap lo hi _ ok place
      exact ⟨_,Flex.selectRidge (m:=806) ⟨ok,place,Donor.hi u⟩ u⟩
    exact ⟨m₀,hm₀,sharp₀,fun bad => (small bad).elim⟩
  obtain ⟨m,hm,sharp,gap⟩ := chosen
  by_cases far : m+360 ≤ h
  · have lift : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m →
        Atlas71.Lift.HasMixedLift g w t h τ C :=
      fun C τ ha hb hc => sharp C τ ha hb (by omega)
    have h5 : Catalog.Tight5 g w t h m := joint_terrace (by omega : 1026 ≤ h) hu far c agree he lift
    exact exclude_reported_at hcol c hn agree (by omega) (by omega) he hm
      ⟨h5.relax,.inr (.inr ⟨by omega,hu,.inl far⟩),lift⟩
  obtain ⟨p5,p6⟩ := ridge7117 hl hu (by omega : 667 ≤ m) hm c agree (by omega) sharp
  by_cases band : m+267 ≤ h
  · exact exclude_bridge hcol c hn agree eq low hl hu band p5.relax sharp
  have base : 766 ≤ m := by omega
  have hagr : Iris71.Geo.Ruling.Tuned.Agreement g w t h := ⟨r,B,V,f,a,c,agree,he⟩
  by_cases hi : m+(Flex.ridgePanel h).save ≤ h
  · apply peak
    refine ⟨g,w,t,h,m,hagr,hn,hl,by omega,by omega,hm,.inr (.inr ⟨base,?_⟩),p5,p6,sharp,?_⟩
    · simp only [Flex.ridgePanel] at hi
      split_ifs at hi <;> omega
    by_cases exception : h ≤ 1033 ∧ m ≤ 806
    · exact gap exception.1 base exception.2
    exact Flex.pickRidge c agree he hl hu base (by omega) (by omega) hi sharp
  exact top ⟨g,w,t,h,m,hagr,hn,hl,hu,by omega,hm,p5,p6,sharp⟩
end Atlas71.Physical.Mixed.Numeric
end
