import ProximityPrize.SubmissionLower.FractionViews7063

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
variable {u₀ δ} {M₀ : P1.ModelAt 35579 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178818 M₀ Γ} {π : Grid}


open Koala7000.StaticSurface (exactCap4)
variable {ss tt : ℕ}
variable {d₁ d₂ : Seed} {s₂ : Strip} {r₁ r₂ : ℕ} {A₀ B₀ : Finset K} {g₀ : Poly4}
variable {d fseed : Seed} {L : Cap4} {loss : ℤ}

structure PreparedSemantic (s : Suite) (lo hi ss tt : ℕ) : Prop where
  count : ∀ {u δ} {M : P1.ModelAt 35579 u δ} {Γ : Finset K}
    {P : P1.FamilyAt 178818 M Γ} {A : Finset K} {c L : Cap4}
    {f y : Poly5} {m n a b : ℕ},
    (rule : IsolatedJet22JSpec7014) → Interval M lo hi →
    Fits s.p c L a b m n → A ⊆ Γ →
    GrantFrac M P A c a 0 ss tt m f →
    GrantFrac M P A L b b ss tt n y →
    (A.card:ℚ) ≤ s.charge hi

def LeafSemantic (x y : Box) (d₁ d₂ : Seed) (lo hi ss tt r₁ r₂ N : ℕ) : Prop :=
  ∃ (s : Suite) (m n : ℕ), PreparedSemantic s lo hi ss tt ∧
    Range.ready x y d₁ d₂ lo hi r₁ r₂ N s m n = true

lemma layerGrantFrac (hq : Hold M₀ P D w A r g₀) (hΔ : A₀ ⊆ Γ)
    (hg : ∀ γ ∈ A₀, clear M₀ P g₀ γ) (htt : 0 < tt)
    (hprice : 47749*tt ≤ ss*(3*M₀.overhead.toNat))
    (hb : (3*M₀.overhead.toNat)*m ≤ r) :
    GrantFrac M₀ P A₀ (Slim.box D w) A 0 ss tt m (Polynomial.C g₀) := by
  refine ⟨⟨⟨by simp,?_⟩,?_⟩,fun _ hγ => bright (hg _ hγ)⟩
  · intro j
    cases j with
    | zero => rw [Polynomial.coeff_C_zero];exact hq.cap
    | succ j => simp [HasCap4]
  intro γ hγ l hl
  have h0 : reserve (liftIdeal (mark M₀ P γ)) 47749 (3*M₀.overhead.toNat)
      (3*M₀.overhead.toNat*m) (base g₀) :=
    fun a b d hd => hq.deep γ (hΔ hγ) a b d (hd.trans hb)
  exact (h0.changeFrac htt hprice).uniformFrac l hl

lemma withinGrantFrac {f : Stash M₀ P d₂ lo hi 1} (hf : Within f s₂)
    (hs : s₂.run = true) (hA : A₀ ⊆ Γ) (ha : ∀ γ ∈ A₀, f.split.good r₂ γ)
    (htt : 0 < tt) (hprice : (47749+M₀.overhead.toNat)*tt ≤ ss*(3*M₀.overhead.toNat))
    (he : enough d₂ lo hi 1 r₂ i n = true) :
    GrantFrac M₀ P A₀ s₂.base.cap d₂.a (1*d₂.a) ss tt n f.split.f := by
  obtain ⟨x,hx,hc,_,_⟩ := hf.choose hs
  have hB := f.use he
  unfold spend at hB
  apply Split.grantFrac (Box.room hx) hc hf.1 hA ha
    (by unfold tax;omega) f.tiny htt
  · simpa [tax] using hprice
  · omega

abbrev testStripSemantic (d₁ d₂ : Seed) (s₂ : Strip) (lo hi ss tt r₁ : ℕ) :=
  LeafSemantic (finish d₁) s₂.base (now d₁ r₁) d₂ lo hi ss tt 0

theorem pieceStripSemantic (h : testStripSemantic d₁ d₂ s₂ lo hi ss tt r₁ r₂ N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt)
    (hq : Hold M₀ P d₁.grid.D d₁.grid.w d₁.a r₁ g₀)
    {f : Stash M₀ P d₂ lo hi 1} (hf : Within f s₂)
    (h₂ : s₂.run = true) (hA : A₀ ⊆ Γ)
    (hvq : ∀ γ ∈ A₀, clear M₀ P g₀ γ) (ha : ∀ γ ∈ A₀, f.split.good r₂ γ) :
    (A₀.card:ℚ) ≤ N := by
  obtain ⟨s,m,n,hp,hr⟩ := h
  simp only [Range.ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩,⟨⟨aq,af⟩,bf⟩⟩,⟨⟨ht,hm'⟩,hn'⟩⟩,⟨hc,hd⟩⟩,hn⟩ := hr
  have price := hprice.price hm.base
  have price0 : 47749*tt ≤ ss*(3*M₀.overhead.toNat) :=
    (Nat.mul_le_mul_right tt (Nat.le_add_right 47749 _)).trans price
  have hu0 := use_now hm hc
  unfold spend at hu0
  have hu := layerGrantFrac hq hA hvq hprice.pos price0 (by omega : 3*M₀.overhead.toNat*m ≤ r₁)
  have hv := withinGrantFrac hf h₂ hA ha hprice.pos price hd
  have hv' : GrantFrac M₀ P A₀ s₂.base.cap d₂.a d₂.a ss tt n f.split.f := by
    simpa only [one_mul] using hv
  have hh : Fits s.p (Slim.box d₁.grid.D d₁.grid.w) s₂.base.cap d₁.a d₂.a m n :=
    ⟨⟨x₁,x₂,Nat.div_le_div_right x₂,x₂⟩,Box.packed y₁ y₂,aq,af,bf,ht,hm',hn'⟩
  exact (hp.count rule hm hh hA hu hv').trans (Nat.cast_le.mpr hn)
inductive WindowCoverSemantic (d f : Seed) (lo hi ss tt r n : ℕ) : Box → Prop
  | last (a : Box) :
      Schedule (strip f a (finish f)) hi n (testStripSemantic d f (strip f a (finish f)) lo hi ss tt r) →
      WindowCoverSemantic d f lo hi ss tt r n a
  | more (a b : Box) :
      Schedule (strip f a b) hi n (testStripSemantic d f (strip f a b) lo hi ss tt r) →
      WindowCoverSemantic d f lo hi ss tt r n b →
      WindowCoverSemantic d f lo hi ss tt r n a

lemma WindowCoverSemantic.limit {f : Seed} {a₀ : Box}
    (h : WindowCoverSemantic d f lo hi ss tt r N a₀) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hB : B₀ ⊆ Γ)
    (hq : Hold M₀ P d.grid.D d.grid.w d.a r g₀)
    (hg : ∀ γ ∈ B₀, clear M₀ P g₀ γ)
    {st : Stash M₀ P f lo hi 1} (hb : Below st a₀) : (B₀.card:ℚ) ≤ N := by
  induction h with
  | last a hs =>
    have hu := hb.last
    obtain ⟨i,j,hL,hc⟩ := hs.take hm hu
    have hx : Loss B₀ (st.split.good i) ((N:ℚ)-j) := fun D hD hh => hc _ (hD.trans hB) hh
    obtain ⟨A,hA,ha,hl⟩ := hx.take
    have hp := pieceStripSemantic hL rule hm hprice hq hu hs.ok (hA.trans hB) (fun γ hγ => hg _ (hA hγ)) ha
    linarith only [hl,hp]
  | more a b hs _ ih =>
    rcases hb.split b with hu | hb'
    · obtain ⟨i,j,hL,hc⟩ := hs.take hm hu
      have hx : Loss B₀ (st.split.good i) ((N:ℚ)-j) := fun D hD hh => hc _ (hD.trans hB) hh
      obtain ⟨A,hA,ha,hl⟩ := hx.take
      have hp := pieceStripSemantic hL rule hm hprice hq hu hs.ok (hA.trans hB) (fun γ hγ => hg _ (hA hγ)) ha
      linarith only [hl,hp]
    · exact ih hb'

def windowSemantic (d : Seed) (lo hi ss tt r n : ℕ) : Prop :=
  ∃ f : Seed, ∃ loss : ℤ, Ready f.grid ∧ GoodLoss f.grid loss ∧ SafePlus f loss lo hi 1 ∧
    WindowCoverSemantic d f lo hi ss tt r n empty

lemma windowSemantic_limit (h : windowSemantic d lo hi ss tt r N) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hB : B₀ ⊆ Γ)
    (hq : Hold M₀ P d.grid.D d.grid.w d.a r g₀)
    (hg : ∀ γ ∈ B₀, clear M₀ P g₀ γ) : (B₀.card:ℚ) ≤ N := by
  obtain ⟨f,loss,hf,hl,hy,hc⟩ := h
  obtain ⟨a⟩ := hy.obtain P hm hf hl (.inr rfl)
  exact hc.limit rule hm hprice hB hq hg (Below.first a)

lemma windowSemantic_due (h : windowSemantic d lo hi ss tt r n) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : n + 542000 * (finish d).size + z ≤ N)
    (hn : N < Γ.card) :
    forcedAt M₀ P d hi r z := by
  have he := Box.estimate hu
  have ht := Box.room hu
  rw [Rise.shape hx] at he ht
  apply force_limit hm.rangeOK ht (ceiling_peak hm.top) (constant_le hm.rangeOK) hn
  intro B hB q hq hg
  have hd := windowSemantic_limit h rule hm hprice hB hq hg
  have hy : (n:ℚ) + 542000 * ((finish d).size:ℚ) + z ≤ N := by exact_mod_cast hb
  linarith only [hd,he,hy]


def doorsSemantic (d : Seed) (lo hi ss tt : ℕ) : List Stop → Prop
 | [] => True
 | t::ts => windowSemantic d lo hi ss tt t.v t.n ∧ doorsSemantic d lo hi ss tt ts

lemma doorsSemantic_sound {ts : List Stop} (h : doorsSemantic d lo hi ss tt ts) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hprice : FracPrice lo ss tt) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : ts.all (costOK d N) = true) (hn : N < Γ.card) :
    secured M₀ P d hi ts := by
  intro t ht
  have hw : windowSemantic d lo hi ss tt t.v t.n := by
    clear hb
    induction ts with
    | nil => simp at ht
    | cons a ts ih =>
      rcases List.mem_cons.mp ht with h'|h'
      · subst t;exact h.1
      exact ih h.2 h'
  exact windowSemantic_due hw rule hm hprice hx hu (of_decide_eq_true (List.all_eq_true.mp hb _ ht)) hn

theorem collectRankSemantic (d : Seed) (loss : ℤ) (lo hi ss tt N : ℕ) (ts : List Stop) (y : Ticket)
    (hg : Ready d.grid) (hloss : GoodLoss d.grid loss) (hprice : FracPrice lo ss tt) (h : doorsSemantic d lo hi ss tt ts)
    (ht : y.ready d hi = true) (hq : y.ok d hi ts = true)
    (h₀ : fitAllPlus d loss lo hi N ts = true) : Works lo hi N := by
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := doorsSemantic_sound h (P:=P) rule hm hprice hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (fundedPlus (safePlus_ok _ _ _ _ _ ha) he hg hloss hm)



#print axioms collectRankSemantic
end
end Koala7054.Columns.Tight
