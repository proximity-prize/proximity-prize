import ProximityPrize.SubmissionLower.FractionBridge7063

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {γ : K} {D w S A B τ v W : ℕ}


theorem keep_unequal (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (hv : v < S*178798+2*M.overhead.toNat*(D+w))
    (hW : S*178798+2*M.overhead.toNat*(D+w)-v ≤ p7000)
    (hp : Budget M.overhead.toNat S 178798 (b7000+M.overhead.toNat) D w w (w/2) 0 0 A B v) :
    Nonempty (Stored M F D w A B (47729+M.overhead.toNat) v) := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]


  obtain ⟨P,hpne,hamb,hphys,h0,h1⟩ := two_donor hhlo hhhi Dpole Crt wordL S 178798
    (b7000+h) D w w (w/2) 0 0 A B v hp
  refine ⟨P,_,hpne,hW,hamb,?_⟩
  intro γ hγ
  apply reserve.of_motion (by omega)
  intro i j d hd
  refine ⟨_,(entry_steps P i j).symm,?_⟩
  have hk : b7000 = 131071 := rfl
  exact two_order (r:=0) (l:=0) (τ:=47729+h) (v:=v) hamb (by omega) (by omega) hphys
    (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
    (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 le_rfl le_rfl (by omega)
    (le_of_eq (Nat.sub_add_cancel hv.le)) hd


end
end Koala7054.Contact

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


open Koala7000.StaticSurface (chamber4_exactCap4)

structure StashRank (M₀ : P1.ModelAt 35619 u₀ δ) {Γ : Finset K}
    (P : P1.FamilyAt 178798 M₀ Γ) (d : Seed) (b lo hi : ℕ) where
  v : ℕ
  tiny : v < p7000
  span : Span lo hi M₀.overhead.toNat d.lower d.upper v
  split : Split M₀ P d.grid.D d.grid.w d.a b (47729+M₀.overhead.toNat) v

def offerRank (d : Seed) (loss : ℤ) (b : ℕ) :=
  d.grid.price d.a b (plainPlus d.grid loss d.a) (plainPlus d.grid loss b)

structure SafeRank (d : Seed) (loss : ℤ) (lo hi b : ℕ) : Prop where
  vl : d.lower < p7000
  vh : d.upper < p7000
  bl : d.lower < d.grid.S*178798
  bh : d.upper < d.grid.S*178798
  xl : d.depth 1 lo ≤ d.lower+p7000
  xh : d.depth 1 hi ≤ d.upper+p7000
  pl : 0 < (offerRank d loss b).value lo d.lower
  ph : 0 < (offerRank d loss b).value hi d.upper

def safeRankRun (d : Seed) (loss : ℤ) (lo hi b : ℕ) : Bool :=
  (((decide (d.lower < p7000) &&
    decide (d.upper < p7000)) &&
    (decide (d.lower < d.grid.S*178798) &&
    decide (d.upper < d.grid.S*178798))) &&
    ((decide (d.depth 1 lo ≤ d.lower+p7000) &&
    decide (d.depth 1 hi ≤ d.upper+p7000)) &&
    (decide (0 < (offerRank d loss b).value lo d.lower) &&
    decide (0 < (offerRank d loss b).value hi d.upper))))

lemma safeRank_ok (d : Seed) (loss : ℤ) (lo hi b : ℕ) (h : safeRankRun d loss lo hi b = true) : SafeRank d loss lo hi b := by
  simp only [safeRankRun,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨vl,vh⟩,⟨bl,bh⟩⟩,⟨⟨xl,xh⟩,⟨pl,ph⟩⟩⟩ := h
  exact ⟨vl,vh,bl,bh,xl,xh,pl,ph⟩


lemma SafeRank.width (hd : SafeRank d loss lo hi b) (hz : Span lo hi h d.lower d.upper v) :
    d.depth 1 h - v ≤ p7000 := by
  have key (i j : ℕ) : d.depth 1 i ≤ j+p7000 ↔
      (↑d.grid.S:ℤ)*178798-p7000+((1+1:ℤ)*(d.grid.D+d.grid.w:ℤ))*i ≤ j := by
    unfold Seed.depth
    zify
    constructor <;> intro le <;> linarith
  exact Nat.sub_le_iff_le_add'.mpr ((key h v).mpr
    (hz.offset ((key lo _).mp hd.xl) ((key hi _).mp hd.xh)))


theorem SafeRank.obtain (hd : SafeRank d loss lo hi b) (P : P1.FamilyAt 178798 M₀ Γ)
    (hm : Interval M₀ lo hi) (hg : Ready d.grid) (hloss : GoodLoss d.grid loss) (hb : b ≤ d.a) :
    Nonempty (StashRank M₀ P d b lo hi) := by
  obtain ⟨v,hz⟩ := interpolate hm.base hm.top d.lower d.upper
  have hw := hd.width hz
  have hv : v < d.grid.S * 178798 := hz.small hd.bl hd.bh
  have hn := hd.pl
  have hx := hd.ph
  rw [offerRank,hg.cash] at hn hx
  have ht := Price.between hg.shape hz hn hx
  have hu : Nonempty (Contact.Stored M₀ P d.grid.D d.grid.w d.a b
      (47729+M₀.overhead.toNat) v) :=
    Contact.keep_unequal hm.low hm.high (hv.trans_le (Nat.le_add_right _ _)) hw
      (Price.budget hg.shape hg.step (ordinaryPlus hg hloss d.a) (ordinaryPlus hg hloss b) ht)
  obtain ⟨store⟩ := hu
  obtain ⟨y⟩ := split_of_stored store hb
  exact ⟨v,hz.small hd.vl hd.vh,hz,y⟩

def WithinRank (y : StashRank M₀ P d b lo hi) (s : Strip) :=
  leCap4 (cap4OfPoly5 y.split.f) s.base.cap ∧
    (s.side.covers (exactCap4 y.split.S) ∨ s.top.covers (exactCap4 y.split.S))

def BelowRank (y : StashRank M₀ P d b lo hi) (a : Box) :=
  a.d ≤ (exactCap4 y.split.S).1 ∧ a.w ≤ (exactCap4 y.split.S).2.2.2

variable {y : StashRank M₀ P d b lo hi} {a₀ b₀ : Box} {s₀ : Strip}


lemma BelowRank.first (y : StashRank M₀ P d b lo hi) : BelowRank y empty :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩

lemma BelowRank.fit (ha : BelowRank y a₀) :
    leCap4 (cap4OfPoly5 y.split.f) (strip d a₀ b₀).base.cap := by
  have h := y.split.total
  simp only [leCap4,addCap4,Slim.box] at h
  apply Box.le (chamber4_cap4OfPoly5 _)
  simp only [Box.covers,strip]
  unfold BelowRank at ha
  omega

lemma BelowRank.split (ha : BelowRank y a₀) (b₀ : Box) :
    WithinRank y (strip d a₀ b₀) ∨ BelowRank y b₀ := by
  have h := y.split.total
  have hc := chamber4_exactCap4 y.split.S
  simp only [leCap4,addCap4,Slim.box] at h
  by_cases hh : BelowRank y b₀
  · exact .inr hh
  refine .inl ⟨ha.fit,?_⟩
  simp only [strip,Box.covers]
  unfold BelowRank at hh
  unfold Chamber4 at hc
  omega

lemma BelowRank.last (ha : BelowRank y a₀) : WithinRank y (strip d a₀ (finish d)) := by
  refine ⟨ha.fit,.inr ?_⟩
  have h := y.split.total
  simp only [leCap4,addCap4,Slim.box] at h
  simp only [strip,finish,Box.covers]
  omega

lemma WithinRank.full (y : StashRank M₀ P d b lo hi) : WithinRank y (whole d) := (BelowRank.first y).last

lemma WithinRank.choose (hy : WithinRank y s₀) (hs : s₀.run = true) :
    ∃ x : Box, x.run = true ∧ leCap4 (exactCap4 y.split.S) x.cap ∧
      x.capital hi ≤ s₀.capital hi ∧ ∀ r, x.fee s₀.base hi r ≤ s₀.fee hi r := by
  simp only [Strip.run,Bool.and_eq_true] at hs
  rcases hy.2 with h|h
  · exact ⟨s₀.side,hs.1.2,Box.le (chamber4_exactCap4 _) h,le_max_left _ _,
      fun _ => le_max_left _ _⟩
  exact ⟨s₀.top,hs.2,Box.le (chamber4_exactCap4 _) h,le_max_right _ _,
    fun _ => le_max_right _ _⟩

lemma takeRank {R : ℕ → ℕ → Prop} (h : Schedule s₀ hi N R) (hm : Interval M₀ lo hi)
    (hy : WithinRank y s₀) :
    ∃ r n, R r n ∧ Loss Γ (y.split.good r) ((N:ℚ)-n) := by
  obtain ⟨B,hB⟩ := h.ladder
  obtain ⟨x,hx,hl,hg,hf⟩ := hy.choose h.ok
  have hb := h.ok
  simp only [Strip.run,Bool.and_eq_true] at hb
  have hc := hb.1.1
  obtain ⟨r,C,⟨n,hc',hr⟩,hLoss⟩ := y.split.find (Box.room hx) (Box.room hc)
    hm.rangeOK (ceiling_peak hm.top) hl hy.1 hB ((Box.fund hx hi).trans (Nat.cast_le.mpr hg))
  refine ⟨r,n,hr,hLoss.mono (fun _ _ h => h) ?_⟩
  exact (add_le_add le_rfl ((Box.over hx hc hi r).trans (Nat.cast_le.mpr (hf r)))).trans hc'


end
end Koala7054.Columns.Tight
