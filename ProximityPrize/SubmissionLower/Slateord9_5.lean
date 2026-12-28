-- Optimized Horner-polynomial / pure-Nat kernel evaluator over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved.
-- TwinProof
import ProximityPrize.SubmissionLower.Slateord9_4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TwinProof
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Finset Contact
variable {a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁ : ℕ}

theorem BelowLine.mul (h : BelowLine p q a b c) (v : ℕ) :
    BelowLine p q (v*a) (v*b) (v*c) := by
  unfold BelowLine at *
  rw [mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
  exact Nat.mul_le_mul_left v h

def twinLeft (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*degBox A U)
    < p*(n*sizeBox a w)+q*((M*178353-r₁*L)*sizeBox A U)

theorem twinLeft.sound (hx : twinLeft d L b u a w m e A U M r₁ p q δ) :
    TwinGain d L b u a w m e A U M r₁ p q δ := by
  have hx' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
    (Nat.mul_le_mul_left q (linear_lower A U d (M*178353-r₁*L))))
  rw [mul_add,mul_add q] at hx'
  unfold TwinGain
  dsimp only
  omega

theorem twinInterpolation (h₁ : twinLeft d i b u a w m e A U M r₁ p q δ)
    (h₂ : twinLeft d l b u a w m e A U M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178353) (hi : i≤j) (hl : j≤l) :
    TwinGain d j b u a w m e A U M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*degBox A U))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (sizeBox A U)).scale q)
  exact twinLeft.sound (hc.strict hd hr h₁ h₂)

def twinEnd (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  Nat.blt 0 d && Nat.ble w a && Nat.ble (w - u) (a - b) && Nat.ble U A && Nat.ble (d * (w - u)) (n - L) &&
    Nat.blt (262144 * δ + p * columnsFast (a - b) (w - u) d (n - L)
      + p * (d * degFast a w) + q * (d * degFast A U))
      (p * (n * massFast a w) + q * ((M * 178353 - r₁ * L) * massFast A U))

theorem twinEnd.sound (h₀ : twinEnd d L b u a w m e A U M r₁ p q δ=true) :
    twinLeft d L b u a w m e A U M r₁ p q δ := by
  simp only [twinEnd,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h₀
  obtain ⟨⟨⟨⟨⟨hd,ha⟩,ht⟩,hU⟩,hw⟩,he⟩ := h₀
  unfold twinLeft
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha,deg_fast hU,mass_fast hU]
  exact he

def twinMeterTest (b u a w m e A U M r₁ p q δ : ℕ) :=
  Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w - u) (a - b) && Nat.ble U A &&
    hot (a - b) (w - u) m &&
    Tests.check (fun j => Nat.ble (p * costFast a w (m - e * j) + q * costFast A U (M - r₁ * j))
      (δ + p * costFast (a - b) (w - u) (m - (e + 1) * j))) (b + u + 1)

theorem twinMeterTest.sound (h : twinMeterTest b u a w m e A U M r₁ p q δ=true) :
    TwinMeter b u a w m e A U M r₁ p q δ := by
  simp only [twinMeterTest,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hu⟩,hw⟩,ht⟩,hU⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  unfold shortCost
  rw [cost_fast hw,cost_fast ht,cost_fast hU]
  have hc := Tests.checked hj (Nat.lt_succ_of_le h)
  exact Nat.ble_eq.mp hc

structure TwinStep where
  high : ℕ
  degree : ℕ
  width : ℕ
  depth : ℕ
  charge : ℕ
  cover : ℕ
  copies : ℕ
  first : ℕ
  second : ℕ
  bill : ℕ

def TwinStep.test (b u n A U i : ℕ) (x : TwinStep) :=
  let d := 132040
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  Nat.ble (e * (j + 178353 - d) + j) (m * 178353) && Nat.blt 0 r₁ && Nat.ble (r₁ * j) (M * 178353) &&
    Nat.ble M 170 && Tests.belowFast b u (a + b) (w + u) n &&
    twinEnd d i b u a w m e A U M r₁ p q δ &&
    twinEnd d j b u a w m e A U M r₁ p q δ && twinMeterTest b u a w m e A U M r₁ p q δ

theorem TwinStep.sound {x : TwinStep} (h : x.test b u n A U i=true)
    (hi : i≤L) (hl : L≤x.high) : TwinUsable L b u n A U := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨he,hr⟩,hf⟩,hm⟩,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,twinMeterTest.sound hc,
    twinInterpolation (twinEnd.sound h₁) (twinEnd.sound h₂) ⟨by decide,he⟩ hf hi hl,
    Tests.belowFast_sound hb,hm⟩

def twinSchedule (b u n A U : ℕ) : ℕ → List TwinStep → Bool
  | i,[] => Nat.blt ((b+u)*178353) i
  | i,x::xs => x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs

theorem twinSchedule.sound {xs : List TwinStep} (h : twinSchedule b u n A U i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178353) : TwinUsable L b u n A U := by
  induction xs generalizing i with
  | nil =>
    rw [twinSchedule,Nat.blt_eq] at h
    omega
  | cons x xs ih =>
    rw [twinSchedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def twinTest (b u n A U : ℕ) (xs : List TwinStep) :=
  Nat.ble (A + b) 229 && Nat.ble (U + u) 98 && Tests.belowFast b u (229 + b) (98 + u) n &&
    twinSchedule b u n A U (132040 * b) xs

theorem twinTest.sound {xs : List TwinStep} (h : twinTest b u n A U xs=true) :
    TwinPlan b u n A U := by
  simp only [twinTest,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨⟨h.1.1.1,h.1.1.2⟩,Tests.belowFast_sound h.1.2,fun _ hi hl => twinSchedule.sound h.2 hi hl⟩

end Aster71.Biv
end
end TwinProof
