import ProximityPrize.SubmissionLower.ExtendedHead
import ProximityPrize.SubmissionLower.LowPrices6979

/- Price from a full fourth-order section whenever the product is late.
   An early product is accounted for by an earlier cut on the retained side. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Koala6979.Solve12
noncomputable section
open Join03 (Head Word delay)
open Koala6978.Jet4.Subcase2bCore (shape4)
namespace Vol
def special : ℕ → ℕ → ℕ
  | 12, 8 => 54967670049012571
  | 32, 8 => 131836554011422526
  | 7, 9 => 53808818915442990
  | 8, 9 => 61842628705085834
  | 14, 9 => 85620467037842729
  | 19, 10 => 148175759990114911
  | 22, 10 => 169063460608286512
  | 24, 10 => 184646286957522975
  | 12, 11 => 133220784966983375
  | 16, 11 => 169734189161196209
  | 18, 11 => 181434554484342586
  | 11, 12 => 153324736471358758
  | 12, 12 => 167555251544093958
  | _, _ => 0

end Vol

def reduced (b j : ℕ) : ℕ :=
  if Vol.special b j = 0 then price b j else Vol.special b j

def charge {w:Word} (H:Head w) :=
  let b := (shape4 H.product).b
  let j := (shape4 H.product).j
  if delay w H.product ≤ 3 then price b j else reduced b j

theorem reduced_le (b j : ℕ) : reduced b j ≤ price b j := by
  unfold reduced Vol.special
  split <;> first | (subst_vars; decide +kernel) | (simp only [if_true, le_refl])

theorem charge_le {w:Word} (H:Head w) :
    charge H ≤ price (shape4 H.product).b (shape4 H.product).j := by
  unfold charge
  dsimp only
  split
  · exact le_rfl
  · exact reduced_le _ _

def splitTest (j k:ℕ):=
  every (fun b => every (fun a =>
    decide (j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ reduced (b+a) (j+k))) (lastB (j+k))) (lastB (j+k))

private theorem split_ok {j k:ℕ} (hj:3 ≤ j) (hk:3 ≤ k) (h:j+k ≤ 13) :
    splitTest j k = true:=by
  have hj' :j ≤ 10:=by omega
  have hk' :k ≤ 10:=by omega
  interval_cases j <;> interval_cases k <;> decide +kernel

theorem reduced_merge {b j a k:ℕ} (h₁:State b j) (h₂:State a k)
    (h₃:State (b+a) (j+k)) (h₄ : 0 < b) (h₅ : 0 < a):price b j + price a k ≤ reduced (b+a) (j+k):=by
  rcases h₁ with ⟨rfl,rfl⟩ | ⟨hj,_,hji,_⟩
  · omega
  rcases h₂ with ⟨rfl,rfl⟩ | ⟨hk,_,hki,_⟩
  · omega
  obtain ⟨_,hjk,_,hba⟩:=Or.resolve_left h₃ (by omega)
  have h:=split_ok hj hk hjk
  unfold splitTest at h
  have hinner:=every_spec (n:=lastB (j+k)) (i:=b) h (by omega)
  have check:=every_spec (n:=lastB (j+k)) (i:=a) hinner (by omega)
  have hc:j ≤ 3*b → k ≤ 3*a → b+a ≤ lastB (j+k) →
      price b j + price a k ≤ reduced (b+a) (j+k):=of_decide_eq_true check
  exact hc hji hki hba



#print axioms reduced_merge
#print axioms charge_le
end
end Koala6979.Solve12
