import ProximityPrize.SubmissionLower.BendRows
import ProximityPrize.SubmissionLower.DoubleGuard
import ProximityPrize.SubmissionLower.BevelGridTwo
import ProximityPrize.SubmissionLower.BevelRate
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable {a b u w t : ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain (a w t : ℕ) :=
  let z := w+t/2-2*t
  let n := min (t/2+1) (w+t/2+1-2*t)
  let h := 2*(a-(t-t/2))+2
  n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w t = vol a w t := by
  let z := rem w t
  let n := length w t
  let h := 2*(a-cut t)+2
  have hz : z ≤ h := by unfold h z rem cut;omega
  let L := 6*(z+1)*(h-z)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ) = ↑(h-z) := by unfold h at *;omega
  have he : integrated z (↑(h-z:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w b u q t : ℕ) :=
  plain a w t - (if q ≤ t then plain (a-b) (w-u) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows

namespace Aster71.Swell
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}
open Finset
theorem cropRow (i x : ℕ) (xs : List Node) (a w b u : ℕ) :
    rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
    rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+t/2+1-2*t = 0 := by omega
  have hz : LinearRows.plain a w t = 0 := by
    simp only [LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [LinearRows.simple,hz,Nat.zero_sub,zero_mul]

end Aster71.Swell
end
end MixedTotal

section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def planD (b a w z p r : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
  evalNat := fun t => 6 * (DoubleCut.volume a w z p r 0 t - DoubleCut.volume (a-b) (w-6) (z-2) (p-r) r (2*r) t)
  stride := if r=2 then 2 else 6
  valid := fun i j => if r=2 then
    twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
    else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
  breaks := cuts

def OrderedD (b a w z p r : ℕ) := ∀ t : ℕ,
    (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card ≤ (rowC a w z p r 0 t).card

theorem planD_sound (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r)) (ho : OrderedD b a w z p r) :
    (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)) := by
  constructor
  · simp only [planD]
    split <;> decide
  · intro t
    simp only [planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
  · intro i j hh
    rcases hr with rfl|rfl
    · simp only [planD,ite_true,Bool.and_eq_true] at hh ⊢
      exact (two_series ha hh.1).sub (two_series ht hh.2)
    simp only [planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)
  · intro t
    simp only [planD,clearRow]
    have hle : DoubleCut.volume (a-b) (w-6) (z-2) (p-r) r (2*r) t ≤ DoubleCut.volume a w z p r 0 t := by
      rw [←DoubleCut.volume_eq ha.cap.tall hr, ←DoubleCut.volume_eq ht.cap.tall hr]
      exact ho t
    rw [Nat.cast_mul, Nat.cast_sub hle, mul_sub]
    rfl

theorem bankD (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r))
    (hs : (planD b a w z p r cuts).full w 0 i x xs=some c)
    (ho : OrderedD b a w z p r) :
    (∑ t ∈ range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t) ≤ c := by
  have he := RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
  rw [←range_eq_Ico] at he
  simp only [bdr,show 6*radius 6=6 by decide,show ∀ t:ℕ,6*t/6=t by intro t;omega]
  exact he

end Aster71.Swell
end
end BevelBank

section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure Card (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem card (h : pageMix b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    Card b u a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive hk ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

structure CardC (b u a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (r t)

theorem cardC (h : pageMix b u a w l e i x xs=true) (hu : 0<u)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,fun t ht => bdr_mix ha.positive le_rfl ht hc⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

def withinCardCost (c : ℕ) (o : Option ℕ) : Bool :=
  match o with
  | none => false
  | some z => Nat.ble z c

theorem withinCardCost_sound {o : Option ℕ} (h : withinCardCost c o=true) :
    ∃ z, o=some z ∧ z≤c := by
  cases o with
  | none => contradiction
  | some z => exact ⟨z,rfl,Nat.ble_eq.mp h⟩

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : withinCardCost c ((planD b a w z p r cuts).full w 0 i x xs)=true) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  obtain ⟨c₀,hc₀,hcost⟩ := withinCardCost_sound hs
  exact ⟨ha,hr,fun ho => ⟨bdr 6 6 i x xs,(bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hc₀ ho).trans hcost,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩⟩

def MixedLin (b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

structure CardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u a w l e t (r t)

theorem cardM (h : pageMix b 6 a w l e i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    CardM b 6 a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := march_mix ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end BevelCards
