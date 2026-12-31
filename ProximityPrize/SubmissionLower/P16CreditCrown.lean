import ProximityPrize.SubmissionLower.P17CreditStagesGroup
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def court : Trial := ⟨0,0,0,0,[14,17,20,22,25,27,29,30,30,27]⟩

def prizeRow (u : ℕ) : List ℕ :=
  ([
   [428,428,428,1282,2137,2991,3845,4700,5554,6409,7263,8118,8972,9827,10681],
   [3418,3419,3419,3419,6837,10255,13673,17091,20508,23926,27344,30762,34180,37598,41016,44434,47852,51270],
   [21788,21789,21789,21790,21791,35461,49132,62803,76474,90145,103816,117488,131159,144830,158501,172172,115100,117700,119208,145000,145000],
   [264940,264940,64000,140000,145000,135000,145000,215000,198000,214000,215000,215000,231000,230000,222000,214000,207000,234800,177000,130000,130000,116000,116000],
   [264940,264940,264940,123300,160600,163700,163700,168000,179000,226000,216000,215000,218000,222000,219000,224000,214000,228500,234800,167000,130200,116200,116200,176000,176000,176000],
   [264940,264940,264940,115600,115600,115600,117100,117100,131100,131100,131100,131100,131100,156000,174000,174000,199000,196000,174000,174000,137100,137100,136400,136400,122400,122400,122400,122400],
   [264940,264940,264940,166000,166000,166000,147000,147000,147000,147000,147000,152000,137200,137200,137200,137200,137200,137200,137200,137200,137200,137200,137200,137200,137200,123200,123200,123200,123200,123200],
   [264940,264940,264940,264940,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,189000,189000,189000,189000,189000,189000,189000,189000,189000,175000,175000,175000,175000,175000],
   [264940,264940,264940,264940,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,189000,189000,189000,189000,189000,189000,189000,189000,189000,175000,175000,175000,175000,175000],
   [264940,264940,264940,264940,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,175000,189000,189000,189000]]: List (List ℕ))[u-3]?.getD []

def purse (b u : ℕ) := ((prizeRow u)[b]?.getD 0)*1000000000000

set_option synthInstance.maxSize 8000
set_option maxSynthPendingDepth 256
local instance (b u : ℕ) : Decidable (narrow b u) := by unfold narrow;infer_instance
local instance (b u : ℕ) : Decidable (core b u) := by unfold core;infer_instance

def testCap (b u : ℕ) := decide (
  graphI b u (purse b u) true ∨
  (b=20 ∧ u=5 ∧ 145000000000000000 ≤ purse b u) ∨
  (core b u ∧ u≤12 ∧ (u=12 → b≤27) ∧ income b u ≤ purse b u ∧
   Below b u (295+b) (128+u) (income b u) ∧ (u=5 → graphI b u (purse b u) false)))

set_option maxHeartbeats 3200000 in
theorem testCaps : limits court testCap = true := by decide +kernel

structure Winner (f : Family) (y : K → Coord → E) (R H : Form k) : Prop
    extends PrimeCase f y R H where
  height : ix H ≤ 12
  top : ix H = 12 → H.totalDegree ≤ 27
  rich : purse H.totalDegree (ix H) < (hits f y H).card

def ceiling (b u : ℕ) :=
  if b≤court.limit u then purse b u else
  if special15 b u then 65000000000000000 else openingPrice b u

def InRange (b u : ℕ) := 3≤u ∧ u≤14 ∧ u≤3*b ∧ b<bottom7110 u
instance : Decidable (InRange b u) := by unfold InRange;infer_instance

structure Fence (f : Family) (y : K → Coord → E) (R : Form k) : Prop where
  outer : ∀ (Q : Form k), Rich f y R Q (openingPrice Q.totalDegree (ix Q)) →
    InRange Q.totalDegree (ix Q) → court.limit (ix Q) < Q.totalDegree →
      special15 Q.totalDegree (ix Q) ∧ (hits f y Q).card≤65000000000000000
  twenty : ∀ (Q : Form k), Rich f y R Q 145000000000000000 → Q.totalDegree=20 → ix Q=5 → False

def Capped (f : Family) (y : K → Coord → E) (R : Form k) :=
  ∀ (Q : Form k) {q}, Rich f y R Q q → InRange Q.totalDegree (ix Q) →
    (hits f y Q).card ≤ ceiling Q.totalDegree (ix Q)

theorem capped_of (g : Concrete k f y) (hr : Seed f y R) (ff : Fence f y R)
    (nc : ∀ Q, ¬Winner f y R Q) : Capped f y R := by
  intro Q q h hin
  by_contra! hbig
  unfold ceiling at hbig
  split at hbig
  · rename_i h₀
    have chk := limits_sound testCaps (h.possible hr h₀)
    unfold testCap at chk
    rcases of_decide_eq_true chk with h₁ | ⟨hb,hu,h₁⟩ | ⟨hb,hu,ht,h₁,h₂,h₃⟩
    · exact hbig.not_ge (h.graph g hr (graph_sound h₁) (fun _ => rfl))
    · exact ff.twenty Q ⟨h.toAtom,h.full,h₁.trans_lt hbig⟩ hb hu
    apply nc Q
    refine ⟨⟨⟨h.toAtom,h.full,h₁.trans_lt hbig⟩,hb,?_,h₂.sound⟩,hu,ht,hbig⟩
    intro he
    by_contra hbad
    exact hbig.not_ge (h.graph g hr (graph_sound (h₃ he)) (fun he' => (hbad he').elim))
  rename_i h₀
  have hh : openingPrice Q.totalDegree (ix Q)<(hits f y Q).card := by
    split at hbig
    · have h₁ := hin.2.1
      unfold openingPrice;omega
    exact hbig
  obtain ⟨hx,hy⟩ := ff.outer Q ⟨h.toAtom,h.full,hh⟩ hin (lt_of_not_ge h₀)
  rw [if_pos hx] at hbig
  omega

def rival (b u n e v : ℕ) :=
  min (ceiling e v) (if e=b ∧ v=u then n else
    if v≤12 ∧ e≤broad.limit v ∧ rankCost b u n < rankCost e v (openingPrice e v+1) then
      openingPrice e v else
    if v≤12 ∧ e≤broad.limit v ∧ openingPrice e v ≤ 46000000000000000 ∧
       rankCost b u n < rankCost e v 46000000000000001 then 46000000000000000 else ceiling e v)

theorem rival_bound (hc : Capped f y R) (rank : Ranked f y R H)
    (hn : (hits f y H).card ≤ n) (h : Rich f y R Q p) (hin : InRange Q.totalDegree (ix Q)) :
    (hits f y Q).card ≤ rival H.totalDegree (ix H) n Q.totalDegree (ix Q) := by
  have he {x : ℕ} (h₁ : ix Q≤12) (h₂ : Q.totalDegree≤broad.limit (ix Q))
      (h₃ : openingPrice Q.totalDegree (ix Q)≤x)
      (h₄ : rankCost H.totalDegree (ix H) n < rankCost Q.totalDegree (ix Q) (x+1)) :
      (hits f y Q).card≤x := by
    by_contra! hbig
    have hr := rank.1 Q h.toAtom ⟨h₁,h₂⟩ (h₃.trans_lt hbig)
    exact h₄.not_ge ((rankCost_mono hbig).trans (hr.trans (rankCost_mono hn)))
  unfold rival
  refine le_min (hc Q h hin) ?_
  split
  · rename_i h₀
    exact (rank.2 Q h.toAtom h₀.1 h₀.2).trans hn
  split
  · rename_i h₀
    exact he h₀.1 h₀.2.1 le_rfl h₀.2.2
  split
  · rename_i h₀
    exact he h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2
  exact hc Q h hin

end Pine71.Credits
end
