import ProximityPrize.SubmissionLower.PluckerTight7063
import ProximityPrize.SubmissionLower.BookRankBridge7059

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
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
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
variable {u₀ δ} {M₀ : P1.ModelAt 35561 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178827 M₀ Γ} {π : Grid}

def GoodLoss (π : Grid) (loss : ℤ) : Prop :=
  24*(pluckerG π.D π.w π.w (π.w/2) (π.D+π.w) 0:ℤ) ≤ loss

def checkLoss (π : Grid) (loss : ℤ) : Bool :=
  decide (π.C.loss ≤ loss) ||
    (decide (0 < π.w) && decide (2*π.w ≤ π.D) &&
      decide (π.C.loss - 12*((π.D+1-2*π.w:ℕ):ℤ)*correction π.w (π.w/6) ≤ loss))

lemma checkLoss_ok (π : Grid) (loss : ℤ) (hπ : Ready π)
    (h : checkLoss π loss = true) : GoodLoss π loss := by
  simp only [checkLoss,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold GoodLoss
  rcases h with h | ⟨⟨hpos,hD⟩,hl⟩
  · rw [←hπ.board,←card_eq hπ.shape] at h
    exact le_trans (table_loss hπ.shape) h
  rw [←hπ.board,←card_eq hπ.shape] at hl
  have hp := penalty (t:=π.w/6) hpos hD (by omega)
  linarith only [hp,hl]

def plainPlus (π : Grid) (loss : ℤ) (A : ℕ) := 36*((A:ℤ)+1)*π.C.degree-3*loss

lemma ordinaryPlus (hπ : Ready π) {loss : ℤ} (hl : GoodLoss π loss) (A : ℕ) :
    Band.Earn π.D π.w 0 A (plainPlus π loss A) := by
  unfold Band.Earn plainPlus GoodLoss at *
  rw [←hπ.board,←card_eq hπ.shape,table_degree hπ.shape,units π.D π.w]
  linarith only [hl]

variable {d : Seed} {loss : ℤ}

def offerPlus (d : Seed) (loss : ℤ) (k : ℕ) :=
  d.grid.price d.a (k*d.a) (plainPlus d.grid loss d.a) ((k:ℤ)*plainPlus d.grid loss d.a)


structure SafePlus (d : Seed) (loss : ℤ) (lo hi k : ℕ) : Prop where
  vl : d.lower < p7000
  vh : d.upper < p7000
  bl : d.lower < d.grid.S*178827
  bh : d.upper < d.grid.S*178827
  xl : d.depth k lo ≤ d.lower+p7000
  xh : d.depth k hi ≤ d.upper+p7000
  pl : 0 < (offerPlus d loss k).value lo d.lower
  ph : 0 < (offerPlus d loss k).value hi d.upper

def safePlusRun (d : Seed) (loss : ℤ) (lo hi k : ℕ) : Bool :=
  (((decide (d.lower < p7000) &&
    decide (d.upper < p7000)) &&
    (decide (d.lower < d.grid.S*178827) &&
    decide (d.upper < d.grid.S*178827))) &&
    ((decide (d.depth k lo ≤ d.lower+p7000) &&
    decide (d.depth k hi ≤ d.upper+p7000)) &&
    (decide (0 < (offerPlus d loss k).value lo d.lower) &&
    decide (0 < (offerPlus d loss k).value hi d.upper))))

lemma safePlus_ok (d : Seed) (loss : ℤ) (lo hi k : ℕ) (h : safePlusRun d loss lo hi k = true) : SafePlus d loss lo hi k := by
  simp only [safePlusRun,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨vl,vh⟩,⟨bl,bh⟩⟩,⟨⟨xl,xh⟩,⟨pl,ph⟩⟩⟩ := h
  exact ⟨vl,vh,bl,bh,xl,xh,pl,ph⟩


lemma SafePlus.width (hd : SafePlus d loss lo hi k) (hz : Span lo hi h d.lower d.upper v) :
    d.depth k h - v ≤ p7000 := by
  have key (i j : ℕ) : d.depth k i ≤ j+p7000 ↔
      (↑d.grid.S:ℤ)*178827-p7000+((k+1:ℤ)*(d.grid.D+d.grid.w:ℤ))*i ≤ j := by
    unfold Seed.depth
    zify
    constructor <;> intro le <;> linarith
  exact Nat.sub_le_iff_le_add'.mpr ((key h v).mpr
    (hz.offset ((key lo _).mp hd.xl) ((key hi _).mp hd.xh)))

theorem SafePlus.obtain (hd : SafePlus d loss lo hi k) (P : P1.FamilyAt 178827 M₀ Γ)
    (hm : Interval M₀ lo hi) (hg : Ready d.grid) (hloss : GoodLoss d.grid loss) (hk : k=0 ∨ k=1) :
    Nonempty (Stash M₀ P d lo hi k) := by
  obtain ⟨v,hz⟩ := interpolate hm.base hm.top d.lower d.upper
  have hw := hd.width hz
  have hv : v < d.grid.S * 178827 := hz.small hd.bl hd.bh
  have hn := hd.pl
  have hx := hd.ph
  rw [offerPlus,hg.cash] at hn hx
  have ht := Price.between hg.shape hz hn hx
  have hu : Nonempty (Contact.Stored M₀ P d.grid.D d.grid.w d.a (k*d.a)
      (tax k M₀.overhead.toNat) v) := by
    rcases hk with rfl | rfl
    · simp only [tax,Seed.depth,zero_mul,Nat.cast_zero,zero_add,one_mul,add_zero] at ht hw ⊢
      exact Contact.keep_one hm.low hm.high (hv.trans_le (Nat.le_add_right _ _)) hw
        (Price.single hg.shape hg.step (ordinaryPlus hg hloss d.a) ht)
    simp only [tax,Seed.depth,one_mul,Nat.cast_one] at ht hw ⊢
    exact Contact.keep_two hm.low hm.high (hv.trans_le (Nat.le_add_right _ _)) hw
      (Price.budget hg.shape hg.step (ordinaryPlus hg hloss d.a) (ordinaryPlus hg hloss d.a) ht)
  obtain ⟨store⟩ := hu
  obtain ⟨y⟩ := split_of_stored store (by rcases hk with rfl|rfl <;> simp)
  exact ⟨v,hz.small hd.vl hd.vh,hz,y⟩

def inspectPlus (s : Suite) (lo hi : ℕ) (π η : Grid) (pl ρ σ μ ν : ℤ) : Bool :=
  let p := s.p
  Sound.run s hi &&
  (decide (π.D=p.D) && decide (π.w=p.w)) &&
  (decide (η.D=p.D) && decide (η.w=p.z)) &&
  (sale π p.a p.b (plainPlus π pl p.a) (plainPlus π pl p.b) lo hi p.e p.m &&
   sale π p.a p.b ρ (plainPlus π pl p.b) lo hi p.e (p.m-p.i) &&
   sale π p.a p.b (plainPlus π pl p.a) σ lo hi p.e (p.m-p.i) &&
   sale η p.a p.b μ ν lo hi p.e (p.m-p.j))

theorem preparePlus (s : Suite) (lo hi : ℕ) (π η : Grid) (pl ρ σ μ ν : ℤ)
    (hπ : Ready π) (hη : Ready η) (hl : GoodLoss π pl)
    (hρ : Band.Earn π.D π.w s.p.g s.p.a ρ)
    (hσ : Band.Earn π.D π.w s.p.g s.p.b σ)
    (hμ : Band.Earn η.D η.w s.p.l s.p.a μ)
    (hν : Band.Earn η.D η.w s.p.l s.p.b ν)
    (hc : inspectPlus s lo hi π η pl ρ σ μ ν = true) : Prepared s lo hi := by
  simp only [inspectPlus,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs,⟨hd,hw⟩⟩,⟨he,hz⟩⟩,⟨⟨⟨hm,h₁⟩,h₂⟩,h₃⟩⟩ := hc
  have hs' := Sound.ok _ _ hs
  refine ⟨hs',?_⟩
  intro _ _ M₀ Γ P ht
  have hp := hs'.base.ep
  have ha := ordinaryPlus hπ hl s.p.a
  have hb := ordinaryPlus hπ hl s.p.b
  have hu := hπ.tuned P ht hp ha hb hm
  have hv := hπ.tuned P ht hp hρ hb h₁
  have hx := hπ.tuned P ht hp ha hσ h₂
  have hy := hη.tuned P ht hp hμ hν h₃
  rw [hd,hw] at hu hv hx
  rw [he,hz] at hy
  refine ⟨?_,⟨hv,hx⟩,hy⟩
  intro h
  obtain ⟨f,hne,hf,_⟩ := hu.sample
  exact hne (Ideal.mem_bot.mp (h f hf))


variable {d fseed : Seed} {L : Cap4} {B₀ : Finset K} {g₀ : Poly4}

def windowPlus (d : Seed) (lo hi r n : ℕ) : Prop :=
  ∃ f : Seed, ∃ loss : ℤ, Ready f.grid ∧ GoodLoss f.grid loss ∧ SafePlus f loss lo hi 1 ∧
    WindowCover d f lo hi r n empty

lemma windowPlus_limit (h : windowPlus d lo hi r N) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hB : B₀ ⊆ Γ)
    (hq : Hold M₀ P d.grid.D d.grid.w d.a r g₀)
    (hg : ∀ γ ∈ B₀, clear M₀ P g₀ γ) : (B₀.card:ℚ) ≤ N := by
  obtain ⟨f,loss,hf,hl,hy,hc⟩ := h
  obtain ⟨a⟩ := hy.obtain P hm hf hl (.inr rfl)
  exact hc.limit rule hm hB hq hg (Below.first a)

lemma windowPlus_due (h : windowPlus d lo hi r n) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : n + 542000 * (finish d).size + z ≤ N)
    (hn : N < Γ.card) :
    forcedAt M₀ P d hi r z := by
  have he := Box.estimate hu
  have ht := Box.room hu
  rw [Rise.shape hx] at he ht
  apply force_limit hm.rangeOK ht (ceiling_peak hm.top) (constant_le hm.rangeOK) hn
  intro B hB q hq hg
  have hd := windowPlus_limit h rule hm hB hq hg
  have hy : (n:ℚ) + 542000 * ((finish d).size:ℚ) + z ≤ N := by exact_mod_cast hb
  linarith only [hd,he,hy]


def doorsPlus (d : Seed) (lo hi : ℕ) : List Stop → Prop
 | [] => True
 | t::ts => windowPlus d lo hi t.v t.n ∧ doorsPlus d lo hi ts

lemma doorsPlus_sound {ts : List Stop} (h : doorsPlus d lo hi ts) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : ts.all (costOK d N) = true) (hn : N < Γ.card) :
    secured M₀ P d hi ts := by
  intro t ht
  have hw : windowPlus d lo hi t.v t.n := by
    clear hb
    induction ts with
    | nil => simp at ht
    | cons a ts ih =>
      rcases List.mem_cons.mp ht with h'|h'
      · subst t;exact h.1
      exact ih h.2 h'
  exact windowPlus_due hw rule hm hx hu (of_decide_eq_true (List.all_eq_true.mp hb _ ht)) hn

lemma fundedPlus (hd : SafePlus d loss lo hi 0) (he : d.lower = d.upper) (hg : Ready d.grid) (hloss : GoodLoss d.grid loss)
    (hm : Interval M₀ lo hi) :
    Supply M₀ P d.grid.D d.grid.w d.a
      (d.grid.S*178827+M₀.overhead.toNat*(d.grid.D+d.grid.w)) d.lower := by
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top d.lower d.upper
  have hx : v = d.lower := by
    obtain ⟨a,b,ha,_,h⟩ := hv.mix
    rw [h,←he,←Nat.add_mul,Nat.mul_div_cancel_left _ ha]
  subst v
  have hl := hd.pl
  have hh := hd.ph
  rw [offerPlus,hg.cash] at hl hh
  have ht := Price.between hg.shape hv hl hh
  simp only [zero_mul,Nat.cast_zero] at ht
  exact Layer.income hm.low hm.high (Price.single hg.shape hg.step (ordinaryPlus hg hloss d.a) ht)

def fitAllPlus (d : Seed) (loss : ℤ) (lo hi N : ℕ) (ts : List Stop) :=
  safePlusRun d loss lo hi 0 && decide (d.lower = d.upper) &&
  decide (d.grid.S*178827+hi*(d.grid.D+d.grid.w) ≤ p7000) &&
  decide (d.grid.D < p7000) && (finish d).run &&
  ts.all (costOK d N)

theorem collectRankPlus (d : Seed) (loss : ℤ) (lo hi N : ℕ) (ts : List Stop) (y : Ticket)
    (hg : Ready d.grid) (hloss : GoodLoss d.grid loss) (h : doorsPlus d lo hi ts)
    (ht : y.ready d hi = true) (hq : y.ok d hi ts = true)
    (h₀ : fitAllPlus d loss lo hi N ts = true) : Works lo hi N := by
  simp only [fitAllPlus,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := doorsPlus_sound h (P:=P) rule hm hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (fundedPlus (safePlus_ok _ _ _ _ _ ha) he hg hloss hm)


#print axioms collectRankPlus
#print axioms preparePlus
end
end Koala7054.Columns.Tight
