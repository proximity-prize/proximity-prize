import ProximityPrize.SubmissionLower.P17HalfContactGroup

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third.Cliff
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w x y z L : ℕ}


variable {ι : Type} [Fintype ι] {μ : ι → ℕ} {S : Split ι}
variable {xs : List Band} {p q : Band} {A K M η F : ℕ}

theorem aggregate (h : S.Valid b u w d L μ)
    (hd : d≤132140) (ha : L ≤ 132140*b+A)
    (hx : xs.map key = scheme S)
    (he : ∀ p∈xs,drift b u w xs p ≤ η*p.times) :
    (∑ i,pile xs (fare (obs S w i) xs (μ i))) ≤
      pile xs (flat b u w xs) + pile xs Band.slope*A +
        η*∑ j∈S.S,j*S.slack j := by
  rw [pile_sum]
  refine (pile_le (fun p hp => loose h hd ha hx hp)).trans ?_
  rw [pile_add,pile_add,pile_add,pile_mul xs Band.slope]
  rw [pile_switch xs xs (fun p q => p.join q*p.rank*S.slack q.times)]
  rw [add_assoc,add_assoc,←pile_add,←convert_sum hx,←pile_mul_left,add_assoc]
  refine Nat.add_le_add_left (Nat.add_le_add_left (pile_le ?_) _) _
  intro p hp
  rw [pile_mul,←add_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ (he p hp)

structure Pay where
  K : ℕ
  M : ℕ
  rate : ℕ
  floor : ℕ

structure Ledger where
  η : ℕ
  goal : ℕ
  terms : List Band

def weight (xs : List Band) := pile xs fun p => p.times*p.rank

def Ledger.ready (y : Ledger) (P : Pay) (b u w v : ℕ) :=
  let xs := y.terms
  decide (0<P.K ∧ y.η + pile xs Band.slope ≤ P.rate ∧
    P.floor + y.η*(132140*(b-(weight xs+w))) + pile xs (flat b u w xs) ≤ 262144*y.goal ∧
    ∀ p∈xs, drift b u w xs p ≤ y.η*p.times) &&
  hike P.K P.M y.η w xs [] w v (adjThree w) (Half.adjust w) 0 y.goal

theorem mass_eq (hx : xs.map key = scheme S) : weight xs = S.mass := by
  rw [weight,Split.mass,←convert_sum hx]
  have hl (p) (hp : p∈xs) : p.times*p.rank = p.times*S.rank p.times :=
    congrArg (p.times*·) (relate hx hp).2.symm
  exact le_antisymm (pile_le (fun p hp => (hl p hp).le)) (pile_le (fun p hp => (hl p hp).ge))

def award (P : Pay) (b L d : ℕ) (μ : ι → ℕ) :=
  P.floor ≤ P.K*(∑ i,reward P.M (μ i))+P.rate*(L-d*b)

theorem award_of {y : Ledger} {P : Pay}
    (h : S.Valid b u w d L μ)
    (h₂ : ∀ i,μ i ≤ 2*S.vertical i+S.full i+v)
    (hn : Fintype.card ι=262144)
    (hd : d≤132140)
    (hx : y.terms.map key = scheme S) (hr : y.ready P b u w v=true) :
    award P b L d μ := by
  simp only [Ledger.ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨hk,he,hf,hq⟩,ht⟩ := hr
  have ha : L ≤ 132140*b+(L-d*b) := by have := Nat.mul_le_mul_right b hd;omega
  have hv := aggregate h hd ha hx hq
  have hj := sum_le_sum (s:=univ) (fun i _ => visit_ok h h₂ hk hx ht i)
  rw [sum_const,card_univ,hn,smul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hj
  rw [mass_eq hx] at hf
  have hc : (∑ i,S.vertical i) + (∑ j∈S.S,j*S.slack j) ≤ (L-d*b)+132140*(b-(S.mass+w)) := by
    have hu := h.cap
    have hh := Nat.mul_le_mul_right (b-(S.mass+w)) hd
    rw [Nat.mul_sub_left_distrib] at hh
    omega
  unfold award
  linarith only [hf,hj,hv,Nat.mul_le_mul_left y.η hc,Nat.mul_le_mul_right (L-d*b) he]

end Pine71.Spire.Third.Cliff
