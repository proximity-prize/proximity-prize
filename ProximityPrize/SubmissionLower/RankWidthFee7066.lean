import ProximityPrize.SubmissionLower.RankRoof7066
import ProximityPrize.SubmissionLower.RankVisible7066
import ProximityPrize.SubmissionLower.RankGrant7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
open Fast Range Rise
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.StaticDiff (b7000 Cstat)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open K1 (K)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7054.Layer

variable {D w q k s b r a τ x M u : ℕ}
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}
variable {lo hi x₀ x₁ h₀ h₁ f N A B S : ℕ} {ρ σ : ℤ}
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178798 M₀ Γ} {π : Grid}


open Koala7000.StaticSurface (exactCap4)
variable {ss tt : ℕ}
variable {d₁ d₂ : Seed} {s₂ : Strip} {r₁ r₂ : ℕ} {A₀ B₀ : Finset K} {g₀ : Poly4}
variable {d fseed : Seed} {L : Cap4} {loss : ℤ}


open Koala7000.StaticDiff (hasCap4_zCoeff)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob (cap4OfPoly5)
open scoped Classical

structure TicketWidth where
  radius : ℕ
  top : ℕ
  bound : ℕ
  fee : ℕ

def restFee (x : Box) (hi r : ℕ) :=
  up (x.back hi) ((r+1)^2) + up (1642000*x.size) (r+1) + 542000*x.size

def feeCheck (x : Box) (hi r W N : ℕ) : Bool :=
  decide ((2710000+3*ceiling hi)*3*x.d*W^2 + 2*(r+1)*restFee x hi r ≤ 2*(r+1)*N)

def widthPrice (L : Cap4) (T : ℚ) (r W : ℕ) :=
  (Roof.shortRate T W*L.1+542000*(J4 L:ℚ))/(r+1:ℚ) +
    Roof.extra L L T/(r+1:ℚ)^2 + 1100000*(J4 L:ℚ)/(r+1:ℚ) + 542000*(J4 L:ℚ)

lemma feeCheck_sound {x : Box} {W : ℕ} (hx : x.run = true) (hc : feeCheck x hi r W N = true) :
    widthPrice x.cap (ceiling hi) r W ≤ N := by
  have hs := Box.estimate hx
  unfold feeCheck at hc
  have hh := of_decide_eq_true hc
  have hm : Roof.shortRate (ceiling hi) W * (x.d:ℚ)/(r+1:ℚ) + restFee x hi r ≤ N := by
    have hu := (Nat.cast_le (α:=ℚ)).mpr hh
    push_cast at hu
    rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    unfold Roof.shortRate
    linarith only [hu]
  have he := up_bound (x.back hi) (by positivity : 0 < (r+1)^2)
  have hy := up_bound (1642000*x.size) (by positivity : 0 < r+1)
  have hz := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℚ) ≤ 1642000)) (by positivity : (0:ℚ) ≤ r+1)
  unfold restFee at hm
  push_cast at hm he hy
  unfold widthPrice
  rw [Box.extra,add_div]
  change Roof.shortRate (ceiling hi) W * (x.d:ℚ)/(r+1:ℚ) + _ + _ + _ + _ ≤ _
  simp only [div_eq_mul_inv] at he hy hz hm ⊢
  linarith only [hs,he,hy,hz,hm]

variable {a₁ a₂ τ : ℕ} {s : Split M₀ P D w a₁ a₂ τ v}

lemma split_dark {W : ℕ} {T : ℚ} (h : Room (Slim.box D w)) (hm : RangeOK M₀)
    (ht : Roof.peak M₀ ≤ T) (hs : A₀ ⊆ Γ) (hx : Roof.crossedAt M₀ P A₀ (Slim.box D w) W)
    (hb : ∀ γ ∈ A₀, ¬s.good r γ) : (A₀.card:ℚ) ≤ widthPrice (Slim.box D w) T r W := by
  let L := Slim.box D w
  have hc : leCap4 (exactCap4 s.S) L ∧ leCap4 (cap4OfPoly5 s.f) L := by
    have h0 := s.total
    unfold L
    simp only [leCap4,addCap4] at h0 ⊢
    omega
  have h₁ := Roof.either_group h hm ht s.sn (s.cap hc.1) s.weight s.fac r hs hx
  have h₂ : Loss A₀ (fun γ => load s.fac (origin M₀ P γ) ≤ r)
      ((Roof.shortRate T W*L.1+542000*(J4 L:ℚ))/(r+1:ℚ) + Roof.extra L L T/(r+1:ℚ)^2
        + 1100000*(J4 L:ℚ)/(r+1:ℚ)) := by
    refine h₁.combine fun Δ hd ho => (le_div_iff₀ (by positivity)).mpr ?_
    rw [mul_comm]
    exact overload_total (F:=P) h hm s.sn (s.cap hc.1) s.fac (hd.trans hs)
      (fun γ hγ => ⟨(ho γ hγ).1,lt_of_not_ge (ho γ hγ).2⟩)
  have h₃ : Loss A₀ (fun γ => Visible s.f (mark M₀ P γ)) (542000*(J4 L:ℚ)) := by
    intro Δ hd ho
    exact s.prim.price h hm s.fn (fun j => hasCap4_mono
      (show leClass4 (cap4OfPoly5 s.f,a₁) (L,a₁) from ⟨hc.2,le_rfl⟩) (s.szf.2 j)) (hd.trans hs) ho
  exact h₂.both h₃ A₀ (Subset.refl _) hb

end
end Koala7054.Columns.Tight
