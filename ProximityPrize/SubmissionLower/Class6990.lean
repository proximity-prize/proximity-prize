import ProximityPrize.SubmissionLower.Trace6990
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

namespace Koala6978.Band78A1.Class6990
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

def retain (i : Fin 5) : Trip := ![(Retain6990.cap i).b,(Retain6990.cap i).j,(Retain6990.cap i).u]
def shrink (i : Fin 5) (cap : Trip) : Trip := fun j => min (cap j) (retain i j)
def final : List (Fin 5) → Trip → Trip
  | [], cap => cap
  | i :: rest, cap => final rest (shrink i cap)

theorem final_caps : final [0,1,2,3,4] ![196,44,2074] = ![9,2,132] := by
  funext j
  fin_cases j <;> decide

inductive Split (terminal : Shape) : List (Fin 5) → Trip → List ClassCover → Prop
  | last (total : Trip) (S : Finset (Ideal Ambient))
      (geom : SectionGeometry S) (fit : Fits S (terminalMass terminal total)) :
      Split terminal [] total [(S,total)]
  | next (i : Fin 5) (is : List (Fin 5)) (total d rest : Trip)
      (S : Finset (Ideal Ambient)) (cs : List ClassCover)
      (sum : ∀ j, d j + rest j = total j) (cap : ∀ j, rest j ≤ retain i j)
      (geom : SectionGeometry S) (fit : Fits S (classMass (Retain6990.bank i).shape d))
      (tail : Split terminal is rest cs) :
      Split terminal (i :: is) total ((S,d) :: cs)

def Traces (tests : Fin 5 → Jet → Prop) (D : Finset Jet) :
    List (Fin 5) → List ClassCover → Prop
  | [], _ => True
  | _ :: _, [] => False
  | i :: is, c :: cs => (∀ J ∈ c.1, Trace6990.Through D (tests i) J) ∧ Traces tests D is cs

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

structure OpeningCut {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) (A : Finset Jet) where
  rest : Finset Jet
  sections : Finset (Ideal Ambient)
  sub : rest ⊆ A
  common : Retain6990.Passes Crt word i rest
  bound : ∀ j, factorMass rest j ≤ retain i j
  geom : SectionGeometry sections
  fit : Fits sections (classMass (Retain6990.bank i).shape (factorMass (A \ rest)))
  traces : ∀ J ∈ sections, Trace6990.Through A (Retain6990.Rows Crt word i) J
  cover : ∀ z R, (∀ Q, Retain6990.Rows Crt word i Q → jetAt Q z R = 0) →
    (∃ f ∈ A, jetAt f z R = 0) →
    (∃ J ∈ sections, OnJet J z R) ∨ ∃ f ∈ rest, jetAt f z R = 0

theorem opening_cut {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) {P : Jet} {A : Finset Jet} (facts : IntroFactors P A) :
    Nonempty (OpeningCut Crt word i A) := by
  let tests := Retain6990.Rows Crt word i
  let T := A.filter (fun f => ¬ Trace6990.Breaks tests f)
  have sub : T ⊆ A := filter_subset _ _
  obtain ⟨S,geom,fit,traces,_,roots⟩ := Trace6990.discard facts
    (s := (Retain6990.bank i).shape) (by fin_cases i <;> decide) tests
    (fun Q row => Trace6990.auxiliary_caps Crt word row)
  have common : Retain6990.Passes Crt word i T := by
    intro f hf Q row
    by_contra no
    exact (mem_filter.mp hf).2 ⟨Q,row,no⟩
  obtain ⟨hb,hj,hu⟩ := Retain6990.common_product lo hi Crt word (facts.mono sub) common
  have ret (j : Fin 3) : factorMass T j ≤ retain i j := by
    fin_cases j <;> first | exact hb | exact hj | exact hu
  exact ⟨⟨T,S,sub,common,ret,geom,fun k => (fit k).trans_eq (tariff_sum _ _ _),traces,roots⟩⟩

/-- Apply the opening cuts consecutively. The last class is supplied by the
terminal geometry at the final retained cap. -/
theorem build {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (terminal : Shape)
    (terminalTest : K → Polynomial K → Prop)
    (is : List (Fin 5)) (cap limit : Trip) (allowed : ∀ j, final is cap j ≤ limit j)
    {P : Jet} {A : Finset Jet} (facts : IntroFactors P A)
    (bounded : ∀ j, factorMass A j ≤ cap j)
    (last : ∀ E ⊆ A, (∀ j, factorMass E j ≤ limit j) →
      ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
        Fits S (terminalMass terminal (factorMass E)) ∧
        ∀ z R, terminalTest z R → (∃ f ∈ E, jetAt f z R = 0) → ∃ J ∈ S, OnJet J z R) :
    ∃ cs, Split terminal is (factorMass A) cs ∧
      Traces (Retain6990.Rows Crt word) A is cs ∧
      ∀ z R, (∀ i ∈ is, ∀ Q, Retain6990.Rows Crt word i Q → jetAt Q z R = 0) →
        terminalTest z R → (∃ f ∈ A, jetAt f z R = 0) → ∃ J ∈ unionAll cs, OnJet J z R := by
  induction is generalizing cap A with
  | nil =>
    obtain ⟨S,geom,fit,roots⟩ := last A subset_rfl (fun j => (bounded j).trans (allowed j))
    refine ⟨[(S,factorMass A)],Split.last _ _ geom fit,trivial,?_⟩
    intro z R _ test hit
    simpa [unionAll] using roots z R test hit
  | cons i is ih =>
    obtain ⟨cut⟩ := opening_cut (by omega) hi Crt word i facts
    have newBound (j : Fin 3) : factorMass cut.rest j ≤ shrink i cap j :=
      le_min ((factorMass_mono cut.sub j).trans (bounded j)) (cut.bound j)
    obtain ⟨cs,sp,tr,covered⟩ := ih (cap := shrink i cap) (A := cut.rest) allowed
      (facts.mono cut.sub) newBound (fun E hE rate => last E (hE.trans cut.sub) rate)
    refine ⟨(cut.sections,factorMass (A \ cut.rest)) :: cs,
      Split.next i is _ _ _ _ cs (fun j => sum_sdiff cut.sub) cut.bound cut.geom cut.fit sp,
      ⟨cut.traces,traces_mono cut.sub is cs tr⟩,?_⟩
    intro z R all test rootsA
    rcases cut.cover z R (all i (List.mem_cons_self ..)) rootsA with paid | rest
    · obtain ⟨J,hJ,mark⟩ := paid
      exact ⟨J,mem_union_left _ hJ,mark⟩
    · obtain ⟨J,hJ,mark⟩ := covered z R (fun j hj => all j (List.mem_cons_of_mem _ hj)) test rest
      exact ⟨J,mem_union_right _ hJ,mark⟩

abbrev Menu := Option (Fin 5) → Vec

def charge (terminal : Shape) (menu : Menu) : List (Fin 5) → Trip → Trip → ℕ
  | [], cap, prior =>
    mul3 (delta (project (menu none) terminal) prior) cap +
      dot (menu none) (ordinaryBudget (cap 2) (cap 0))
  | i :: is, cap, prior =>
    let v := project (menu (some i)) (Retain6990.bank i).shape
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
    let v := project (menu (some i)) (Retain6990.bank i).shape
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
      let v := project (menu (some i)) (Retain6990.bank i).shape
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
      let v := project (menu (some i)) (Retain6990.bank i).shape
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

#print axioms build
#print axioms charge_bound
#print axioms charge_joint

end
end Koala6978.Band78A1.Class6990
