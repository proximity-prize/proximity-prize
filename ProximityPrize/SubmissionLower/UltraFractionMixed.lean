import ProximityPrize.SubmissionLower.UltraFractionLocalBase
import ProximityPrize.SubmissionLower.UltraPhysicalStrong
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators ENat
noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
namespace Rect
namespace Ladder
open Absolute Tower
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K} {F : P1.FamilyAt 178818 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}

inductive OpBudget (ss tt : ℕ) : (Op × ℕ) → Prop
  | scalar {D : Op} : allowed D → OpBudget ss tt (D,ss)
  | label (i : Fin 5) : 3 ≤ i.val → OpBudget ss tt (basic i,tt)

def mixedCost (ops : List (Op × ℕ)) : ℕ := (ops.map Prod.snd).sum

def mixedAction : List (Op × ℕ) → Poly5 → Poly5
  | [],f => f
  | o::ops,f => mixedAction ops (act o.1 f)

lemma mixedCost_append (a b : List (Op × ℕ)) : mixedCost (a++b) = mixedCost a + mixedCost b := by
  simp [mixedCost]
lemma mixedCost_replicate (D : Op) (c j : ℕ) :
    mixedCost (List.replicate j (D,c)) = c*j := by simp [mixedCost,mul_comm]
lemma mixedAction_append (a b : List (Op × ℕ)) (f : Poly5) :
    mixedAction (a++b) f = mixedAction b (mixedAction a f) := by
  induction a generalizing f with
  | nil => rfl
  | cons o os ih =>
    simpa only [List.cons_append,mixedAction] using ih (act o.1 f)
lemma mixedAction_replicate (D : Op) (c j : ℕ) (f : Poly5) :
    mixedAction (List.replicate j (D,c)) f = (act D)^[j] f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,mixedAction,ih,Function.iterate_succ_apply]

lemma denseFrac.actBudget {o : Op × ℕ} (ho : OpBudget ss tt o) (htt : tt ≤ ss)
    (hf : f ∈ denseFrac M F A C b ss tt m) (hn : n+o.2 ≤ m) :
    act o.1 f ∈ denseFrac M F A C b ss tt n := by
  cases ho with
  | scalar hd => exact denseFrac.flow hd htt hf hn
  | label i hi =>
    have he : act (basic i) f = partials [i] f := by
      apply (pack BaseField).injective
      rw [packed_act,packed_partials]
      rfl
    rw [he]
    apply denseFrac.shift hf
    have hwt : wordWtFrac ss tt [i] = tt := by
      simp [wordWtFrac,stepWtFrac,show ¬i.val < 3 by omega]
    simpa only [hwt] using hn

lemma denseFrac.mixedAction (ops : List (Op × ℕ)) (htt : tt ≤ ss)
    (hops : ∀ o ∈ ops, OpBudget ss tt o)
    (hf : f ∈ denseFrac M F A C b ss tt m) (hn : n+mixedCost ops ≤ m) :
    mixedAction ops f ∈ denseFrac M F A C b ss tt n := by
  induction ops generalizing f m with
  | nil => exact denseFrac.mono_budget (by simpa [mixedCost] using hn) hf
  | cons o ops ih =>
    have hc : mixedCost (o::ops) = o.2 + mixedCost ops := rfl
    have he := denseFrac.actBudget (hops o (by simp)) htt hf
      (n:=n+mixedCost ops) (by rw [hc] at hn;omega)
    exact ih (fun o ho => hops o (by simp [ho])) he le_rfl

def MixedFlowFrac (R₀ : Ramp) (ss tt m : ℕ) :=
  ∀ {i j : ℕ} {f : Poly5}, i ≤ j → j ≤ m → f ∈ R₀.floor i →
    ∀ ops : List (Op × ℕ), (∀ o ∈ ops, OpBudget ss tt o) →
    mixedCost ops ≤ tt*(j-i) → mixedAction ops f ∈ R₀.floor j

lemma weightedRampFrac.mixed (htt : tt ≤ ss)
    (hx : ¬baseOf (denseFrac M F A C b ss tt (tt*m)) ⊥) :
    MixedFlowFrac (weightedRampFrac M F A C b ss tt m hx) ss tt m := by
  intro i j f hij hjm hf ops hops hcost
  exact denseFrac.mixedAction ops htt hops hf (by
    change tt*(m-j)+mixedCost ops ≤ tt*(m-i)
    have he : (m-j)+(j-i)=m-i := by omega
    calc
      tt*(m-j)+mixedCost ops ≤ tt*(m-j)+tt*(j-i) := Nat.add_le_add_left hcost _
      _ = tt*(m-i) := by rw [←Nat.mul_add,he])

def scaledGap (tt n k : ℕ) : ℕ := tt*(n-k)+1

def AtFrac (I : Layer (liftIdeal W)) (R₀ : Ramp) (ss tt n : ℕ) :=
  ∀ {l k : ℕ} {f : Poly5}, f ∈ R₀.floor k → k ≤ n →
    ∀ ops : List (Op × ℕ), (∀ o ∈ ops, OpBudget ss tt o) →
      mixedCost ops+l ≤ scaledGap tt n k → pack BaseField (mixedAction ops f) ∈ I.part l

lemma AtFrac.start (hp : (liftIdeal W).IsPrime) (hy : MixedFlowFrac R₀ ss tt m)
    (hn : n ≤ m) (hb : baseOf (R₀.floor n) W) : AtFrac (W:=W) (start hp) R₀ ss tt n := by
  intro l k f hf hk ops hops hbudget
  by_cases hz : l=0
  · rw [hz,(Tower.start hp).zero];exact Submodule.mem_top
  have h1 := hy hk hn hf ops hops (show mixedCost ops ≤ tt*(n-k) by unfold scaledGap at hbudget;omega)
  simp only [Tower.start,ite_eq_right hz]
  exact mem_pack.mpr (hb _ h1)

lemma AtFrac.push {I : Layer (liftIdeal W)} {D : Op} {c : ℕ}
    (ha : AtFrac (W:=W) I R₀ ss tt n) (hd : OpBudget ss tt (D,c)) :
    AtFrac (W:=W) (Tower.push I D c) R₀ ss tt n := by
  intro l k f hf hk ops hops hbudget
  apply push_iff.mpr
  intro j
  by_cases hz : l-c*j=0
  · rw [hz,I.zero];exact Submodule.mem_top
  have hs : ∀ o ∈ ops++List.replicate j (D,c), OpBudget ss tt o := by
    intro o ho
    rcases List.mem_append.mp ho with h | h
    · exact hops o h
    have he := List.eq_of_mem_replicate h
    simpa [he] using hd
  have he := ha hf hk (ops++List.replicate j (D,c)) hs
    (l:=l-c*j) (by rw [mixedCost_append,mixedCost_replicate];omega)
  rw [mixedAction_append,mixedAction_replicate,act_repeat] at he
  exact he

lemma AtFrac.obtain {I : Layer (liftIdeal W)} (ha : AtFrac (W:=W) I R₀ ss tt n)
    (hf : f ∈ R₀.floor k) (hk : k ≤ n) :
    pack BaseField f ∈ I.part (scaledGap tt n k) := by
  exact ha hf hk [] (by simp) (by simp [mixedCost])

def BottomScaled {W : Ideal Jets5} (I : Layer W) (tt : ℕ) :=
  W ≤ I.part tt
lemma BottomScaled.start {W : Ideal Jets5} (hp : W.IsPrime) (tt : ℕ) :
    BottomScaled (start hp) tt := by
  intro f hf
  change f ∈ (if tt=0 then ⊤ else W)
  split <;> simp_all
lemma BottomScaled.push {W : Ideal Jets5} {I : Layer W} {D : Op} {tt c : ℕ}
    (h : BottomScaled I tt) (hle : tt ≤ c) :
    BottomScaled (Tower.push I D c) tt := by
  intro f hf;apply push_iff.mpr;intro j
  cases j with
  | zero => simpa using h hf
  | succ j =>
    have hz : tt-c*(j+1)=0 := Nat.sub_eq_zero_of_le (hle.trans (by rw [Nat.mul_succ];omega))
    rw [hz,I.zero];exact Submodule.mem_top

end Ladder
end Rect
end
end Koala7054
