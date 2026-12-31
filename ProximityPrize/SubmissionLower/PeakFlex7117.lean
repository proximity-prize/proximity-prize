import ProximityPrize.SubmissionLower.FlexPanel7117
import ProximityPrize.SubmissionLower.PeakWindow7114
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 36000

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric.Flex
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h m nh a : ℕ} {U : Submodule L Source2}
variable {g f : Decoders} {t : Finset K} {w : K} {r : I → K} {B V : Polynomial K}

def ridgePanel (h : ℕ) : Panel :=
  let s := if h = 1032 then 82 else if h = 1033 then 80 else if h = 1034 then 79 else
           if h = 1035 then 77 else if h = 1036 then 75 else if h = 1037 then 74 else
           if h = 1038 then 72 else if h = 1039 then 71 else if h = 1040 then 69 else
           if h = 1041 then 67 else 66
  let a := if h = 1032 then 806 else if h = 1033 then 768 else 766
  ⟨x88021_64474,4806,h,h+1,a,s,11431922,15480⟩

theorem ridgeReady (hl : 1032 ≤ h) (hu : h ≤ 1042) : (ridgePanel h).Ready := by
  refine ⟨valid88021_64474,?_⟩
  interval_cases h <;> decide +kernel

theorem selectRidge (v : View (ridgePanel h) h m nh)
    (u : (ridgePanel h).Works g w t h (bill h m) nh U) :
    Numeric.View.PeakPicked g w t ((ridgePanel h).cost h) := by
  have hx := v.read u
  let c := (ridgePanel h).cost h
  obtain ⟨i,j,hl,hb⟩ := boundsPeakFlex (v.meter u)
    ⟨g,w,t,c*15480,limits,by change 2*(c*1000) ≤ c*15480; omega,fun _ _ => Iff.rfl⟩
    (G:=c*15480) (by change 3*(c*15480) ≤ 1000*(47*c);omega) hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.peakSafe hl.row hl.chosen hl.adjacent,fun _ hz => v.sample hz⟩

theorem pickRidge (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (hl : 1032 ≤ h) (hu : h ≤ 1042) (hm : 766 ≤ m)
    (lo : h = 1032 → 806 ≤ m) (lo' : h = 1033 → 768 ≤ m)
    (hi : m + (ridgePanel h).save ≤ h)
    (sharp : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) :
    ∃ c : ℕ, Numeric.View.PeakPicked g w t c := by
  have ok := ridgeReady hl hu
  have place : (ridgePanel h).matches h m := by
    refine ⟨le_rfl,Nat.le_succ _,?_,by omega⟩
    change (if h = 1032 then 806 else if h = 1033 then 768 else 766) ≤ m
    split_ifs <;> omega
  obtain ⟨nh,U,u⟩ := Panel.obtain_layer ok place (by omega) ch agree he sharp
  have v : View (ridgePanel h) h m nh := ⟨ok,place,Donor.hi u⟩
  exact ⟨_,selectRidge v u⟩
end Atlas71.Physical.Mixed.Numeric.Flex
end
