import ProximityPrize.SubmissionLower.FractionWindow7063
import ProximityPrize.SubmissionLower.FractionGrant7063
import ProximityPrize.SubmissionLower.PluckerFullLoss7063
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Rect.Ladder
noncomputable section
open Koala7054.Contact
open Finset Koala7000.IsolatedJet22J Koala7014.Bezout4Cap
open scoped Classical BigOperators
open K1 (K)
open Koala7044.Five
open LocalCount
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A : Finset K}
variable {d₀ w₀ a₀ b₀ d w a b e m t v g l ss tt : ℕ}
variable {p : Route.Panel}
variable {c L : Cap4} {f y : Poly5}

theorem tuned_ofFrac (ha : Window (denseFrac M F A (cap4OfRow d₀ w w (w/2), a₀) b₀ ss tt (tt*m)) g l) :
    Tuned (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) d₀ w a₀ b₀ g l := by
  rw [cap4OfRow,min_eq_left (Nat.le_add_right _ _)] at ha
  exact ⟨fun _ hh => hh.1,ha⟩

namespace Route
structure ViewsFrac (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (p : Panel) (ss tt : ℕ) : Prop where
  top : ¬baseOf (denseFrac M F Γ p.slot p.b ss tt (tt*p.m)) ⊥
  side : TwinTuned (denseFrac M F Γ p.slot p.b ss tt (tt*(p.m-p.i))) p.D p.w p.a p.b p.g
  endcap : Tuned (denseFrac M F Γ (cutBox p.D p.z p.a) p.b ss tt (tt*(p.m-p.j)))
    p.D p.z p.a p.b p.l p.l


lemma tuned_smallFrac (hs : A ⊆ Γ) (h : Tuned (denseFrac M F Γ (cutBox d₀ w a) b₀ ss tt (tt*t))
    d₀ w a b₀ g l) : Tuned (denseFrac M F A (cutBox d₀ w a) b₀ ss tt (tt*t)) d₀ w a b₀ g l := by
  obtain ⟨q,hq,hq',ha⟩ := h.sample
  refine ⟨fun _ hh => hh.1,q,hq,denseFrac.steady hs hq',?_⟩
  intro i hi j hj
  obtain ⟨z,hz,hz'⟩ := ha _ hi _ hj
  exact ⟨z,denseFrac.steady hs hz,hz'⟩

structure LightsFrac (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A : Finset K) (p : Panel) (ss tt : ℕ) : Prop where
  side : ∀ γ ∈ A, Lit (denseFrac M F A p.slot p.b ss tt (tt*(p.m-p.i))) (mark M F γ)
  double : ∃ f ∈ denseFrac M F A p.slot p.b ss tt (tt*(2*(p.m-p.j))),
    (∀ k, HasCap4 (f.coeff k) (cutBox p.D p.w p.b)) ∧ ∀ γ ∈ A, Visible f (mark M F γ)
  single : ∃ q : Poly4, Polynomial.C q ∈ denseFrac M F A p.slot p.b ss tt (tt*(p.m-p.j)) ∧
    ∀ γ ∈ A, Signal q (mark M F γ)

theorem Fits.lightFrac (h : Fits p c L a₀ b₀ t v) (hq : GrantFrac M F A c a₀ 0 ss tt t f)
    (hf : GrantFrac M F A L b₀ b₀ ss tt v y) : LightsFrac M F A p ss tt := by
  obtain ⟨q,he,hh⟩ := hq.single
  refine ⟨?_,⟨y,hf.share h.cf h.af h.bf h.f,?_,hf.lit⟩,⟨q,he.symm ▸ hq.share h.cq h.aq
    (Nat.zero_le _) h.q,hh⟩⟩
  · intro γ hγ
    rcases le_max_iff.mp h.top with h₁|h₂
    · exact hq.light h.cq h.aq (Nat.zero_le _) h₁ hγ
    · exact hf.light h.cf h.af h.bf h₂ hγ
  · exact (hf.share h.cf h.bf h.bf h.f).1.cap

end Route
end
end Koala7054.Rect.Ladder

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
open Koala7054.Contact
variable {D w q k s b r a τ x M u : ℕ}
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}
variable {lo hi x₀ x₁ h₀ h₁ f N A B S ss tt : ℕ} {ρ σ : ℤ}
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
  {P : P1.FamilyAt 178798 M₀ Γ} {π : Grid}

/-- Numerator/denominator of a fixed conservative fractional scalar order. -/
structure FracPrice (lo ss tt : ℕ) : Prop where
  pos : 0 < tt
  slope : tt ≤ 3*ss
  low : (47729+lo)*tt ≤ ss*(3*lo)

lemma FracPrice.price (p : FracPrice lo ss tt) {z : ℕ} (h : lo≤z) :
    (47729+z)*tt ≤ ss*(3*z) := by
  calc
    _ = (47729+lo)*tt + tt*(z-lo) := by
      rw [mul_comm tt (z-lo),←add_mul]
      congr 1
      omega
    _ ≤ ss*(3*lo)+(3*ss)*(z-lo) :=
      Nat.add_le_add p.low (Nat.mul_le_mul_right _ p.slope)
    _ = ss*(3*(lo+(z-lo))) := by ring
    _ = _ := by rw [Nat.add_sub_of_le h]

lemma Ready_tunedFrac (hg : Ready π) (P : P1.FamilyAt 178798 M₀ Γ)
    (hm : Interval M₀ lo hi) (he : 0 < c)
    (hprice : FracPrice lo ss tt)
    (ha : Band.Earn π.D π.w g A ρ) (hb : Band.Earn π.D π.w f B σ)
    (hp : sale π A B ρ σ lo hi c t = true) :
    Tuned (denseFrac M₀ P Γ (cutBox π.D π.w A) B ss tt (tt*t)) π.D π.w A B g f := by
  simp only [sale,sold,Bool.and_eq_true,decide_eq_true_eq,hg.cash] at hp
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top (order 1 c t 0 lo) (order 1 c t 0 hi)
  have hq := Price.between hg.shape hv hp.1.2 hp.2.2
  have hx := hv.order_le le_rfl le_rfl
  simp only [order,tax,one_mul,mul_zero,zero_add] at hx
  have hx' : (3*M₀.overhead.toNat)*t ≤ v := by
    unfold spend at hx
    omega
  apply tuned_ofFrac
  exact rounded_windowFrac M₀ P hm.low hm.high hprice.pos (hprice.price hm.base) hx'
    ((hv.small hp.1.1 hp.2.1).trans_le (Nat.le_add_right _ _))
    (Price.budget hg.shape hg.step ha hb hq)
def inspectViewsFrac (s : Suite) (lo hi : ℕ) (π η : Grid) (pl ρ σ μ ν : ℤ) : Bool :=
  let p := s.p
  decide (0 < p.e) &&
  (decide (π.D=p.D) && decide (π.w=p.w)) &&
  (decide (η.D=p.D) && decide (η.w=p.z)) &&
  (sale π p.a p.b (plainPlus π pl p.a) (plainPlus π pl p.b) lo hi p.e p.m &&
   sale π p.a p.b ρ (plainPlus π pl p.b) lo hi p.e (p.m-p.i) &&
   sale π p.a p.b (plainPlus π pl p.a) σ lo hi p.e (p.m-p.i) &&
   sale η p.a p.b μ ν lo hi p.e (p.m-p.j))

theorem prepareViewsFrac (s : Suite) (lo hi : ℕ) (π η : Grid) (pl ρ σ μ ν : ℤ)
    (hπ : Ready π) (hη : Ready η) (hl : GoodLoss π pl) (hprice : FracPrice lo ss tt)
    (hρ : Band.Earn π.D π.w s.p.g s.p.a ρ)
    (hσ : Band.Earn π.D π.w s.p.g s.p.b σ)
    (hμ : Band.Earn η.D η.w s.p.l s.p.a μ)
    (hν : Band.Earn η.D η.w s.p.l s.p.b ν)
    (hc : inspectViewsFrac s lo hi π η pl ρ σ μ ν = true) :
    ∀ {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K}
      (P : P1.FamilyAt 178798 M₀ Γ), Interval M₀ lo hi → ViewsFrac M₀ P s.p ss tt := by
  simp only [inspectViewsFrac,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs,⟨hd,hw⟩⟩,⟨he,hz⟩⟩,⟨⟨⟨hm,h₁⟩,h₂⟩,h₃⟩⟩ := hc
  intro _ _ M₀ Γ P ht
  have hp := hs
  have ha := ordinaryPlus hπ hl s.p.a
  have hb := ordinaryPlus hπ hl s.p.b
  have hu := Ready_tunedFrac hπ P ht hp hprice ha hb hm
  have hv := Ready_tunedFrac hπ P ht hp hprice hρ hb h₁
  have hx := Ready_tunedFrac hπ P ht hp hprice ha hσ h₂
  have hy := Ready_tunedFrac hη P ht hp hprice hμ hν h₃
  rw [hd,hw] at hu hv hx
  rw [he,hz] at hy
  refine ⟨?_,⟨hv,hx⟩,hy⟩
  intro h
  obtain ⟨f,hne,hf,_⟩ := hu.sample
  exact hne (Ideal.mem_bot.mp (h f hf))

#print axioms prepareViewsFrac
end
end Koala7054.Columns.Tight
