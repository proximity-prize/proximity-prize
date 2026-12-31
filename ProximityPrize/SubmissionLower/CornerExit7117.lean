import ProximityPrize.SubmissionLower.CornerNarrow16
import ProximityPrize.SubmissionLower.RidgeEnd7117

set_option maxHeartbeats 4800000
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

def ChosenCorner7117 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1032 ≤ h ∧ h ≤ 1081 ∧ (if h ≤ 1042 then 951 else 978) ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → (if h ≤ 1042 then 47236 else 47275)+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) ∧
    ∃ c, View.CornerPickedNarrow g w t c

theorem corner16_chosen : Corner7116 → ChosenCorner7117 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift⟩
  have ready : peakCorner16.Ready := ⟨valid88021_64474,peakCorner16_ok⟩
  have ok : peakCorner16.matches h m := by simp [Panel.matches,peakCorner16]; omega
  refine ⟨g,w,t,h,m,u,hn,by omega,ht,by rw [if_neg (by omega)]; omega,hm,h5,h6,by rw [if_neg (by omega : ¬ h ≤ 1042)]; exact lift,?_⟩
  obtain ⟨r,B,V,f,a,ch,agree,he⟩ := u
  obtain ⟨nh,U,works⟩ := Panel.obtain_layer ready ok hm ch agree he lift
  have view : View peakCorner16 h m nh := ⟨ready,ok,Donor.hi works⟩
  exact ⟨_,view.selectCornerNarrow works⟩

theorem top17_chosen : RidgeTop7117 → ChosenCorner7117 := by
  rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift⟩
  have low : 951 ≤ m := by
    unfold Flex.ridgePanel at hs
    split_ifs at hs <;> simp only at hs <;> omega
  have ready : Flex.ridgeCorner16.Ready := ⟨valid88021_64474,Flex.ridgeCorner16_ok⟩
  have ok : Flex.ridgeCorner16.matches h m := by simp [Flex.Panel.matches,Flex.ridgeCorner16]; omega
  refine ⟨g,w,t,h,m,u,hn,hl,by omega,by rw [if_pos ht]; exact low,hm,h5,h6,by rw [if_pos ht]; exact lift,?_⟩
  obtain ⟨r,B,V,f,a,ch,agree,he⟩ := u
  obtain ⟨nh,U,works⟩ := Flex.Panel.obtain_layer ready ok hm ch agree he lift
  have view : Flex.View Flex.ridgeCorner16 h m nh := ⟨ready,ok,Donor.hi works⟩
  exact ⟨_,View.selectTopNarrow view works⟩

end Atlas71.Physical.Mixed.Numeric
end
