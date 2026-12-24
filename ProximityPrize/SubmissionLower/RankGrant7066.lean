import ProximityPrize.SubmissionLower.RankStash7066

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


/-- Each entry gives the upper corner and a separate capital allowance for a strip. -/
structure TicketRank where
  radius : ℕ
  fee : ℕ
  parts : List (Box × ℕ)

def rankLine (s : Strip) (hi r N B : ℕ) : Bool :=
  s.run && viable s hi B N 16000 0 [⟨r,100000000,0⟩]

def rankParts (d : Seed) (hi r N : ℕ) : Box → List (Box × ℕ) → Bool
  | _, [] => false
  | a,(c,B)::cs => rankLine (strip d a c) hi r N B &&
      (if cs.isEmpty then decide (c.d = d.grid.D ∧ c.w = d.grid.w)
       else rankParts d hi r N c cs)

def rankSeed (π : Grid) (a e n r lo hi : ℕ) : Seed :=
  ⟨π,a,order 1 e n r lo,order 1 e n r hi⟩

def checkGrantRank (π : Grid) (loss : ℤ) (a b e n lo hi : ℕ) (y : TicketRank) : Bool :=
  let d := rankSeed π a e n y.radius lo hi
  decide (b ≤ a) && safeRankRun d loss lo hi b && (finish d).run &&
    rankParts d hi y.radius y.fee empty y.parts

variable {st : StashRank M₀ P d b lo hi} {s₀ : Strip}

lemma lineLossRank (hm : Interval M₀ lo hi) (hc : rankLine s₀ hi r N B = true)
    (hu : WithinRank st s₀) : Loss Γ (st.split.good r) (N:ℚ) := by
  have h := schedule s₀ hi N B [⟨r,100000000,0⟩] (fun i n => i=r ∧ n=0)
    hc ⟨⟨rfl,rfl⟩,trivial⟩
  obtain ⟨i,j,⟨rfl,rfl⟩,hl⟩ := takeRank h hm hu
  simpa only [Nat.cast_zero,sub_zero] using hl

lemma partsLossRank {a₀ : Box} {cs : List (Box × ℕ)} (hm : Interval M₀ lo hi)
    (hc : rankParts d hi r N a₀ cs = true)
    (hb : BelowRank st a₀) : Loss Γ (st.split.good r) (N:ℚ) := by
  induction cs generalizing a₀ with
  | nil => simp [rankParts] at hc
  | cons entry cs ih =>
    obtain ⟨c,B⟩ := entry
    rw [rankParts,Bool.and_eq_true] at hc
    rcases hb.split c with hu|hu
    · exact lineLossRank hm hc.1 hu
    split at hc
    · have eq := of_decide_eq_true hc.2
      have he : c = finish d := by
        cases c
        exact congrArg₂ Box.mk eq.1 eq.2
      rw [he] at hc
      exact lineLossRank hm hc.1 hb.last
    exact ih hc.2 hu

/-- The witness can be restricted to any retained subfamily without another charge. -/
def Award (M₀ : P1.ModelAt 35619 u₀ δ) {Γ : Finset K} (P : P1.FamilyAt 178798 M₀ Γ)
    (π : Grid) (a b ss tt n N : ℕ) : Prop :=
  ∃ (f : Poly5) (ok : K → Prop), Loss Γ ok (N:ℚ) ∧
    ∀ A ⊆ Γ, (∀ γ ∈ A, ok γ) →
      GrantFrac M₀ P A (Slim.box π.D π.w) a b ss tt n f

theorem grantRank {e : ℕ} {y : TicketRank} (P : P1.FamilyAt 178798 M₀ Γ)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt)
    (hπ : Ready π) (hl : GoodLoss π loss)
    (hc : checkGrantRank π loss a b e n lo hi y = true) :
    Award M₀ P π a b ss tt n y.fee := by
  simp only [checkGrantRank,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hb,hc⟩,hr⟩,hp⟩ := hc
  let d := rankSeed π a e n y.radius lo hi
  have hg : Ready d.grid := hπ
  obtain ⟨st⟩ := (safeRank_ok d loss lo hi b hc).obtain P hm hg hl hb
  have hz := partsLossRank hm hp (BelowRank.first st)
  refine ⟨st.split.f,st.split.good y.radius,hz,?_⟩
  intro A hA ha
  have hroom := Box.room hr
  rw [Rise.shape hg.shape] at hroom
  have hsize := st.split.total
  have hx : leCap4 (exactCap4 st.split.S) (Slim.box d.grid.D d.grid.w) ∧
      leCap4 (cap4OfPoly5 st.split.f) (Slim.box d.grid.D d.grid.w) := by
    simp only [leCap4,addCap4] at hsize ⊢
    omega
  have hv := st.span.order_le (k:=1) (c:=e) (t:=n) (r:=y.radius) le_rfl le_rfl
  simp only [order,tax,one_mul,spend] at hv
  apply Split.grantFrac hroom hx.1 hx.2 hA ha (by omega) st.tiny hprice.pos (hprice.price hm.base)
  omega

end
end Koala7054.Columns.Tight
