import ProximityPrize.SubmissionLower.RankWidthGrant7066
import ProximityPrize.SubmissionLower.RankWindows7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t ss tt : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount

open Koala7000.TriNodeRank (triCount)
open Absolute


namespace Route
variable {p : Panel}

structure LocalLights (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (A : Finset K) (p : Panel) (ss tt : ℕ) : Prop where
  side : ∀ γ ∈ A, Lit (denseFrac M F A p.slot p.b ss tt (tt*(p.m-p.i))) (mark M F γ)
  double : ∀ γ ∈ A, ∃ f ∈ denseFrac M F A p.slot p.b ss tt (tt*(2*(p.m-p.j))),
    (∀ k, HasCap4 (f.coeff k) (cutBox p.D p.w p.b)) ∧ Visible f (mark M F γ)
  single : ∃ q : Poly4, Polynomial.C q ∈ denseFrac M F A p.slot p.b ss tt (tt*(p.m-p.j)) ∧
    ∀ γ ∈ A, Signal q (mark M F γ)

lemma LocalLights.open_width (h : LocalLights M F A p ss tt) (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hv : ViewsRank M F p ss tt) : Loss A (fun γ => OpenAt
      (weightedRampFrac M F A p.slot p.b ss tt p.m (denseFrac.fewer hs hv.top)) 4 p.i (mark M F γ))
      p.price := by
  intro Δ hΔ ho
  unfold Panel.price
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  have hl := hp.ij.trans_lt hp.four
  exact_mod_cast expenseRank (denseFrac.fewer hs hv.top) hm hp.kp hp.kh hv.factor
    (hp.ij.trans hp.jm) (hl.trans (by decide)) htt hrat hceil hp.small hs hv.side hv.cert
    (hΔ.trans hs) (fun _ hγ => h.side _ (hΔ hγ)) ho

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
theorem SchemaSemi.countWidth (s : SchemaSemi p M ss tt) (rule : IsolatedJet22JSpec7014)
    (hp : Good p) (htt : 0 < tt) (hrat : tt ≤ ss) (hceil : ss ≤ tt*p.e) (hm : RangeOK M) (hs : A ⊆ Γ) (hv : ViewsRank M F p ss tt) (h : LocalLights M F A p ss tt) :
    (A.card:ℚ) ≤ s.total := by
  have h₀ := denseFrac.fewer hs hv.top
  obtain ⟨Δ,hΔ,ho,hc⟩ := ((h.open_width hp htt hrat hceil hm hs hv).both (s.limit hp hrat hceil hm hs h₀)).take
  apply hc.trans
  refine add_le_add le_rfl ((s.covering hrat h₀).count (F:=F) rule hm (hΔ.trans hs) ?_)
  intro γ hγ
  obtain ⟨y,hy,hy',hy''⟩ := h.double γ (hΔ hγ)
  obtain ⟨q,hq,hq'⟩ := h.single
  exact groupPoolFrac.widen h₀ hs (hΔ hγ) hy hy' hy'' hq (hq' _ (hΔ hγ))
    hp.ij htt hrat hp.lj hp.lp hp.zw hp.lz hp.small (tuned_smallFrac hs hv.endcap)
    (ho γ hγ).1 (ho γ hγ).2


theorem SoundFracSemi.countWidth {s : Suite} {hi : ℕ} (u : SoundFracSemi s hi ss tt)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi)
    (hv : ViewsRank M F s.p ss tt) (hA : A ⊆ Γ) (hl : LocalLights M F A s.p ss tt) :
    (A.card:ℚ) ≤ s.charge hi :=
  ((u.schema hm hs).countWidth rule u.base.good u.base.ttpos u.base.ratio u.base.ceil hm hA hv hl).trans
    (u.bound hm hs)

end Route
end Ladder
end Rect
end
end Koala7054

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


lemma widthLights {p : Panel} {q : Poly5} (hs : A₀ ⊆ Γ)
    (hq : GrantFrac M₀ P A₀ (Slim.box D w) a 0 ss tt (p.m-p.j) q)
    (hx : ∀ γ ∈ A₀, litAt M₀ P π p.a p.b ss tt (p.m-p.i) γ)
    (hy : ∀ γ ∈ A₀, litAt M₀ P π p.b p.b ss tt (2*(p.m-p.j)) γ)
    (hd : D ≤ p.D) (hw : w ≤ p.w) (ha : a ≤ p.a)
    (he : π.D ≤ p.D) (hz : π.w ≤ p.w) (hb : p.b ≤ p.a) :
    LocalLights M₀ P A₀ p ss tt := by
  have hq' : leCap4 (Slim.box D w) (Slim.box p.D p.w) :=
    ⟨hd,hw,Nat.div_le_div_right hw,hw⟩
  have hc : leCap4 (Slim.box π.D π.w) (Slim.box p.D p.w) :=
    ⟨he,hz,Nat.div_le_div_right hz,hz⟩
  obtain ⟨f,hf,hv⟩ := hq.single
  refine ⟨?_,?_,⟨f,hf.symm ▸ hq.share hq' ha (Nat.zero_le _) le_rfl,hv⟩⟩
  · intro γ hγ
    obtain ⟨x,h₁,h₂⟩ := hx γ hγ
    have hu := denseFrac.steady hs h₁
    exact ⟨x,⟨hu.1.mono ⟨hc,le_rfl⟩ le_rfl,hu.2⟩,h₂⟩
  intro γ hγ
  obtain ⟨y,h₁,h₂⟩ := hy γ hγ
  have hu := denseFrac.steady hs h₁
  exact ⟨y,⟨hu.1.mono ⟨hc,hb⟩ le_rfl,hu.2⟩,(hu.1.mono (d:=cutBox p.D p.w p.b) ⟨hc,le_rfl⟩ (le_refl p.b)).cap,h₂⟩

def widthStart (d : Seed) (s : Suite) (π : Grid) (lo hi r N : ℕ) (side double : TicketWidth) : Bool :=
  let p := s.p
  decide (d.grid.D ≤ p.D ∧ d.grid.w ≤ p.w ∧ d.a ≤ p.a ∧ π.D ≤ p.D ∧ π.w ≤ p.w ∧ p.b ≤ p.a) &&
    enough (now d r) lo hi 0 0 p.e (p.m-p.j) &&
    decide (side.fee + double.fee + s.charge hi ≤ N)

theorem widthWindow (s : Suite) (π : Grid) (loss : ℤ) (lo hi ss tt r N : ℕ)
    (side double : TicketWidth) (hπ : Ready π) (hl : GoodLoss π loss)
    (hs : SoundFracSemi s hi ss tt)
    (hv : ∀ {u δ} {M : P1.ModelAt 35619 u δ} {Γ : Finset K} (P : P1.FamilyAt 178798 M Γ),
      Interval M lo hi → ViewsRank M P s.p ss tt)
    (hc : widthStart d s π lo hi r N side double = true)
    (hx : checkGrantWidth π loss s.p.a s.p.b s.p.e (s.p.m-s.p.i) lo hi side = true)
    (hy : checkGrantWidth π loss s.p.b s.p.b s.p.e (2*(s.p.m-s.p.j)) lo hi double = true) :
    windowRank d lo hi ss tt r N := by
  simp only [widthStart,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd,hw,ha,he,hz,hb⟩,hu⟩,hn⟩ := hc
  intro _ _ M Γ P B q rule hm hprice hB hq hg
  have lx := grantWidth P hm hprice hπ hl hs.base.ratio hs.base.ceil hx
  have ly := grantWidth P hm hprice hπ hl hs.base.ratio hs.base.ceil hy
  have l : Loss B (fun γ =>
      litAt M P π s.p.a s.p.b ss tt (s.p.m-s.p.i) γ ∧
      litAt M P π s.p.b s.p.b ss tt (2*(s.p.m-s.p.j)) γ) ((side.fee:ℚ)+double.fee) :=
    fun Δ hΔ ho => lx.both ly Δ (hΔ.trans hB) ho
  obtain ⟨Δ,hΔ,hgood,hcount⟩ := l.take
  have hsub := hΔ.trans hB
  have hvq : ∀ γ ∈ Δ, clear M P q γ := fun γ hγ => hg γ (hΔ hγ)
  have hu' := use_now hm hu
  unfold spend at hu'
  have price0 : 47729*tt ≤ ss*(3*M.overhead.toNat) :=
    (Nat.mul_le_mul_right tt (Nat.le_add_right 47729 _)).trans (hprice.price hm.base)
  have gq := layerGrantFrac hq hsub hvq hprice.pos price0
    (by omega : 3*M.overhead.toNat*(s.p.m-s.p.j) ≤ r)
  have lights := widthLights (p:=s.p) (π:=π) hsub gq (fun γ hγ => (hgood γ hγ).1)
    (fun γ hγ => (hgood γ hγ).2) hd hw ha he hz hb
  have hsize := hs.countWidth rule hm.rangeOK hm.top (hv P hm) hsub lights
  exact (hcount.trans (add_le_add le_rfl hsize)).trans (by exact_mod_cast hn)

end
end Koala7054.Columns.Tight
