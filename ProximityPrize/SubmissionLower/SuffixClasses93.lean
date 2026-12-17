/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixTrace93
import ProximityPrize.SubmissionLower.Basis91

/-!
The five auxiliary opening stages and their class-price recurrence.
The class split and the coordinate pricing argument are adapted from
gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixClasses93
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (L Jet Shape jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet)
open K1_14_2_2 (Fits mass sectionDegree sum_union_le dot sum_dot)
open K1_14_2_2_2 (ordinaryBudget)
open P1_7_4_1 (IntroFactors SectionGeometry factorMass factorMass_mono)
open _root_.Band78A1.C10 (ClassCover unionAll classMass terminalMass tariff_sum)
open _root_.Band78A1.Early80
  (Trip Vec project project_eq
   delta max3 mul3 step3 dot_add dot_dom ord_le)
open scoped Classical Polynomial

def retain (i : Fin 5) : Trip := ![(SuffixClassData93.cap i).b,(SuffixClassData93.cap i).j,(SuffixClassData93.cap i).u]
def shrink (i : Fin 5) (cap : Trip) : Trip := fun j => min (cap j) (retain i j)
def final : List (Fin 5) → Trip → Trip
  | [], cap => cap
  | i :: rest, cap => final rest (shrink i cap)

theorem final_caps : final [0,1,2,3,4] ![193,43,2176] = ![9,2,132] := by
  funext j
  fin_cases j <;> decide

inductive Split (terminal : Shape) : List (Fin 5) → Trip → List ClassCover → Prop
  | last (total : Trip) (S : Finset (Ideal Ambient))
      (geom : SectionGeometry S) (fit : Fits S (terminalMass terminal total)) :
      Split terminal [] total [(S,total)]
  | next (i : Fin 5) (is : List (Fin 5)) (total d rest : Trip)
      (S : Finset (Ideal Ambient)) (cs : List ClassCover)
      (sum : ∀ j, d j + rest j = total j) (cap : ∀ j, rest j ≤ retain i j)
      (geom : SectionGeometry S) (fit : Fits S (classMass (SuffixClassData93.bank i).shape d))
      (tail : Split terminal is rest cs) :
      Split terminal (i :: is) total ((S,d) :: cs)

def Traces (tests : Fin 5 → Jet → Prop) (D : Finset Jet) :
    List (Fin 5) → List ClassCover → Prop
  | [], _ => True
  | _ :: _, [] => False
  | i :: is, c :: cs => (∀ J ∈ c.1, SuffixTrace93.Through D (tests i) J) ∧ Traces tests D is cs

theorem traces_mono {tests : Fin 5 → Jet → Prop} {D E : Finset Jet}
    (sub : D ⊆ E) : ∀ is cs, Traces tests D is cs → Traces tests E is cs := by
  intro is
  induction is with
  | nil => intro cs tr; trivial
  | cons i is ih =>
    intro cs tr
    cases cs with
    | nil => exact False.elim tr
    | cons c cs =>
      refine ⟨?_,ih cs tr.2⟩
      intro J hJ
      obtain ⟨f,hf,on,br⟩ := tr.1 J hJ
      exact ⟨f,sub hf,on,br⟩

abbrev Menu := Option (Fin 5) → Vec

def charge (terminal : Shape) (menu : Menu) : List (Fin 5) → Trip → Trip → ℕ
  | [], cap, prior =>
    mul3 (delta (project (menu none) terminal) prior) cap +
      dot (menu none) (ordinaryBudget (cap 2) (cap 0))
  | i :: is, cap, prior =>
    let v := project (menu (some i)) (SuffixClassData93.bank i).shape
    mul3 (delta v prior) cap + charge terminal menu is (shrink i cap) (max3 v prior)

def Pays (expense : Ideal Ambient → ℕ) (menu : Menu) :
    List (Fin 5) → List ClassCover → Prop
  | [], [(S,_) ] => ∀ J ∈ S, expense J ≤ dot (menu none) (sectionDegree J)
  | i :: is, c :: cs =>
      (∀ J ∈ c.1, expense J ≤ dot (menu (some i)) (sectionDegree J)) ∧ Pays expense menu is cs
  | _, _ => False

/-- The ledger can supply the component inequalities independently of the
opening geometry. The projection recurrence then pays the union once. -/
theorem charge_bound {terminal : Shape} {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (split : Split terminal is d cs) (expense : Ideal Ambient → ℕ) (menu : Menu)
    (cap prior : Trip) (bounded : ∀ j, d j ≤ cap j)
    (pay : Pays expense menu is cs) :
    ∑ J ∈ unionAll cs, expense J ≤ charge terminal menu is cap prior + mul3 prior d := by
  induction split generalizing cap prior with
  | last tot S geom fit =>
    have base : (∑ J ∈ S, expense J) ≤ dot (menu none) (mass S) := by
      rw [← sum_dot]
      exact sum_le_sum pay
    have linear := step3 (project (menu none) terminal) prior cap tot (fun _ => 0) tot
      bounded (fun _ => Nat.add_zero _)
    simp only [mul3,mul_zero,sum_const_zero,add_zero] at linear
    have upper : dot (menu none) (mass S) ≤ dot (menu none) (classMass terminal tot) +
        dot (menu none) (ordinaryBudget (cap 2) (cap 0)) := by
      rw [← dot_add]
      exact dot_dom (fun k => (fit k).trans (Nat.add_le_add_left (ord_le bounded k) _)) _
    rw [project_eq] at upper
    simp only [unionAll,union_empty,charge]
    exact base.trans (upper.trans ((Nat.add_le_add_right linear _).trans_eq (by unfold mul3; ac_rfl)))
  | next i is tot d rest S cs eq ret geom fit tail ih =>
    have rs (j : Fin 3) : rest j ≤ shrink i cap j :=
      le_min ((Nat.le_add_left _ _).trans ((eq j).le.trans (bounded j))) (ret j)
    have base : (∑ J ∈ S, expense J) ≤ dot (menu (some i)) (mass S) := by
      rw [← sum_dot]
      exact sum_le_sum pay.1
    have p := base.trans ((dot_dom fit _).trans_eq (project_eq _ _ _))
    let v := project (menu (some i)) (SuffixClassData93.bank i).shape
    have next := ih (shrink i cap) (max3 v prior) rs pay.2
    have step := step3 v prior cap d rest tot bounded eq
    rw [charge,unionAll]
    exact (sum_union_le _ _ _).trans ((Nat.add_le_add p next).trans (by
      change mul3 v d + (_ + mul3 (max3 v prior) rest) ≤
        mul3 (delta v prior) cap + charge terminal menu is (shrink i cap) (max3 v prior) + mul3 prior tot
      omega))

/-- The geometric split determines each entering mass. The ledger can use a
joint bound for its projection increment at that mass and add the terminal
ordinary allowance once. -/
def JointCharges (terminal : Shape) (menu : Menu) :
    List (Fin 5) → Trip → List ClassCover → Trip → List ℕ → Prop
  | [], total, [_], prior, [fee] =>
      mul3 (delta (project (menu none) terminal) prior) total +
        dot (menu none) (ordinaryBudget (total 2) (total 0)) ≤ fee
  | i :: is, total, c :: cs, prior, fee :: fees =>
      let v := project (menu (some i)) (SuffixClassData93.bank i).shape
      mul3 (delta v prior) total ≤ fee ∧
        JointCharges terminal menu is (fun j => total j - c.2 j) cs (max3 v prior) fees
  | _, _, _, _, _ => False

theorem charge_joint {terminal : Shape} {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (split : Split terminal is d cs) (expense : Ideal Ambient → ℕ) (menu : Menu)
    (prior : Trip) (fees : List ℕ) (pay : Pays expense menu is cs)
    (joint : JointCharges terminal menu is d cs prior fees) :
    ∑ J ∈ unionAll cs, expense J ≤ fees.sum + mul3 prior d := by
  induction split generalizing prior fees with
  | last tot S geom fit =>
    cases fees with
    | nil => exact False.elim joint
    | cons fee fees =>
      cases fees with
      | cons next rest => exact False.elim joint
      | nil =>
        have base : (∑ J ∈ S, expense J) ≤ dot (menu none) (mass S) := by
          rw [← sum_dot]
          exact sum_le_sum pay
        have upper : dot (menu none) (mass S) ≤ dot (menu none) (classMass terminal tot) +
            dot (menu none) (ordinaryBudget (tot 2) (tot 0)) := by
          rw [← dot_add]
          exact dot_dom fit _
        change mul3 (delta (project (menu none) terminal) prior) tot +
          dot (menu none) (ordinaryBudget (tot 2) (tot 0)) ≤ fee at joint
        have linear := step3 (project (menu none) terminal) prior tot tot (fun _ => 0) tot
          (fun _ => le_rfl) (fun _ => Nat.add_zero _)
        simp only [mul3,mul_zero,sum_const_zero,add_zero] at linear
        have paid := base.trans upper
        rw [project_eq] at paid
        simpa only [unionAll,union_empty,List.sum_cons,List.sum_nil,add_zero] using
          (show (∑ J ∈ S, expense J) ≤ fee + mul3 prior tot from by
            unfold mul3 at *; omega)
  | next i is tot d rest S cs eq ret geom fit tail ih =>
    cases fees with
    | nil => exact False.elim joint
    | cons fee fees =>
      let v := project (menu (some i)) (SuffixClassData93.bank i).shape
      change mul3 (delta v prior) tot ≤ fee ∧
        JointCharges terminal menu is (fun j => tot j - d j) cs (max3 v prior) fees at joint
      have rem : (fun j => tot j - d j) = rest := by
        funext j
        have := eq j
        omega
      rw [rem] at joint
      have base : (∑ J ∈ S, expense J) ≤ dot (menu (some i)) (mass S) := by
        rw [← sum_dot]
        exact sum_le_sum pay.1
      have p := base.trans ((dot_dom fit _).trans_eq (project_eq _ _ _))
      have next := ih (max3 v prior) fees pay.2 joint.2
      have step := step3 v prior tot d rest tot (fun _ => le_rfl) eq
      rw [unionAll,List.sum_cons]
      exact (sum_union_le _ _ _).trans ((Nat.add_le_add p next).trans (by
        change mul3 v d + (_ + mul3 (max3 v prior) rest) ≤ fee + _ + mul3 prior tot
        have := joint.1
        omega))

#print axioms charge_bound
#print axioms charge_joint

end
end Koala6978.Band78A1.SuffixClasses93
