import ProximityPrize.SubmissionLower.RankWidthFee7066
import ProximityPrize.SubmissionLower.RankSide7066
import ProximityPrize.SubmissionLower.RankWidth7066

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
open scoped Classical

def checkGrantWidth (π : Grid) (loss : ℤ) (a b e n lo hi : ℕ) (y : TicketWidth) : Bool :=
  let d := rankSeed π a e n y.radius lo hi
  decide (b ≤ a ∧ a < p7000 ∧ 0 < e) && safeRankRun d loss lo hi b && (finish d).run &&
    sale π a b (plainPlus π loss a) (plainPlus π loss b) lo hi e y.top &&
    Two.widthOK π.D π.w y.top n e y.bound π.C.count.toNat &&
    feeCheck (finish d) hi y.radius y.bound y.fee

def litAt (M : P1.ModelAt 35619 u₀ δ) {Γ : Finset K} (P : P1.FamilyAt 178798 M Γ)
    (π : Grid) (a b ss tt n : ℕ) (γ : K) :=
  Lit (denseFrac M P Γ (cutBox π.D π.w a) b ss tt (tt*n)) (mark M P γ)

theorem grantWidth {e : ℕ} {y : TicketWidth} (P : P1.FamilyAt 178798 M₀ Γ)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt)
    (hπ : Ready π) (hl : GoodLoss π loss) (hrat : tt ≤ ss) (hceil : ss ≤ tt*e)
    (hc : checkGrantWidth π loss a b e n lo hi y = true) :
    Loss Γ (litAt M₀ P π a b ss tt n) y.fee := by
  simp only [checkGrantWidth,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb,ha,he⟩,hc⟩,hr⟩,hs⟩,hw⟩,hf⟩ := hc
  have sup := Ready_supplyRank hπ P hm he hprice
    (ordinaryPlus hπ hl a) (ordinaryPlus hπ hl b) hs
  rw [←hπ.board,←card_eq hπ.shape,table_count,Int.toNat_natCast] at hw
  let d := rankSeed π a e n y.radius lo hi
  have hg : Ready d.grid := hπ
  obtain ⟨st⟩ := (safeRank_ok d loss lo hi b hc).obtain P hm hg hl hb
  have hroom := Box.room hr
  have hcost := feeCheck_sound hr hf
  rw [Rise.shape hg.shape] at hroom hcost
  have hv := st.span.order_le (k:=1) (c:=e) (t:=n) (r:=y.radius) le_rfl le_rfl
  simp only [order,tax,one_mul,spend] at hv
  have hn : (47729+M₀.overhead.toNat)*y.radius + (3*M₀.overhead.toNat)*n ≤ st.v := by omega
  intro Δ hd ho
  have hx : Roof.crossedAt M₀ P Δ (Slim.box π.D π.w) y.bound := by
    intro p hp hcap hwide
    obtain ⟨f,hf,j,i,hcross⟩ := Two.crossWide sup hw hrat hceil hp hcap hwide
    refine ⟨Koala7000.StaticDiff.zCoeff i (f.coeff j),hcross,hasCap4_zCoeff (hf.1.cap j) i,?_⟩
    exact fun γ hγ => blackout (fun hy => ho γ hγ ⟨f,hf,hy⟩) i j
  refine (split_dark (s:=st.split) (r:=y.radius) hroom hm.rangeOK (ceiling_peak hm.top)
    hd hx ?_).trans hcost
  intro γ hγ hgood
  exact ho γ hγ (split_lit hroom (by omega) hprice.pos (hprice.price hm.base) st.tiny hn
    ha (hb.trans_lt ha) hgood)

end
end Koala7054.Columns.Tight
