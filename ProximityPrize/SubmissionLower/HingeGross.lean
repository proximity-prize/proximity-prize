import ProximityPrize.SubmissionLower.HingeEdges
-- PairWalk
import ProximityPrize.SubmissionLower.BevelTangent
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section PairWalk
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Tests Contact
variable {a b c d e h i j k l m n p q r s t u v w L : ℕ}

def feasible (d b u i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178324 ∧ e*(j+178324-d)+j ≤ m*178324) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def pairFits (d b u n c v p : ℕ) (x : Step) :=
  decide (PairBudget d b u n c v x.total x.width (pairDepth d (b+c) x.depth x.step) ∧
    PairBudget d c v p b u x.total x.width (pairDepth d (b+c) x.depth x.step))

def walk (d b u : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178324 ≤ i)
  | i,x::xs => feasible d b u i x && walk d b u x.high xs

theorem traverse {xs : List Step} (h : walk d (b+c) (u+v) i xs=true)
    (hf : xs.all (pairFits d b u n c v p)=true)
    (hi : i≤L) (hl : L≤(b+c+(u+v))*178324) (hj : i<L) :
    ∃ a w m e δ,Meter (b+c) (u+v) a w m e δ ∧ Gain d L (b+c) (u+v) a w m e δ ∧
      PairBudget d b u n c v a w (pairDepth d (b+c) m e) ∧ PairBudget d c v p b u a w (pairDepth d (b+c) m e) := by
  induction xs generalizing i with
  | nil =>
    rw [walk,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
    by_cases hx : L≤x.high
    · have he := h.1
      simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
      exact ⟨_,_,_,_,_,meter_sound hm,
        interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
    exact ih h.2 hf.2 (by omega) (by omega)

theorem walked {x : Step} {xs : List Step}
    (h : walk d (b+c) (u+v) (d*(b+c)) (x::xs)=true)
    (hf : (x::xs).all (pairFits d b u n c v p)=true)
    (hc : Below b u (251+b) (109+u) n ∧ Below c v (251+c) (109+v) p) :
    JointCertificate d b u n c v p := by
  refine ⟨hc.1,hc.2,fun L hi hl => ?_⟩
  rw [walk,Bool.and_eq_true] at h
  rw [List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
  by_cases hx : L≤x.high
  · have he := h.1
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩ := he
    exact ⟨_,_,_,_,_,meter_sound hm,
      interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
  exact traverse h.2 hf.2 (by omega) hl (by omega)
end Aster71.Biv
end
end PairWalk
namespace Aster71.Swell

def attachTiers : List Coupon → List (Tiers × Tiers) → List Coupon
  | z::zs, t::ts => { z with fst := t.1, snd := t.2 } :: attachTiers zs ts
  | zs, _ => zs

theorem ready.attach {b u i : ℕ} {zs : List Coupon} (hr : ready b u i zs=true)
    (ts : List (Tiers × Tiers)) : ready b u i (attachTiers zs ts)=true := by
  induction zs generalizing i ts with
  | nil => cases ts <;> exact hr
  | cons z zs ih =>
    cases ts with
    | nil => exact hr
    | cons t ts =>
      rw [ready,Bool.and_eq_true] at hr
      rw [attachTiers,ready,Bool.and_eq_true]
      exact ⟨hr.1,ih hr.2 ts⟩

def blank : Tiers := ⟨0,0,[]⟩
end Aster71.Swell
