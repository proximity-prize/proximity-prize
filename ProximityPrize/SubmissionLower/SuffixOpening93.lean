/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixClasses93
import ProximityPrize.SubmissionLower.SuffixJointPrice93

/-!
Opening geometry and its six-class bill at agreement 179506.
The split pricing and proper intersections are adapted from gunjoh001's
Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
The revised invoice is the campaign calculation in math_6_cert.txt.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixOpening93
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (L Jet Shape jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet)
open K1_14_2_2 (Fits RowCaps dot)
open K1_14_2_2_2 (ordinaryBudget)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (IntroFactors SectionGeometry factorDegree factorMass factorMass_mono factorTariff ordinary_charge residual_tariff collect terminal_piece)
open _root_.Band78A1.C10 (ClassCover unionAll classMass terminalMass tariff_sum)
open _root_.Band78A1.Early80 (Trip Vec project delta max3 mul3 class_le ord_le dot_dom)
open SuffixClasses93 (Split Traces Pays JointCharges)
open SuffixOpenRows93 (OpeningCut)
open scoped Classical

def coordinate (i : Option (Fin 5)) : Fin 6 :=
  i.elim 5 Fin.castSucc

def menu (i : Option (Fin 5)) : Vec :=
  (![![462335655246,48407445801,8484555989,379170316],![416591482087,48407445801,8484555989,379170328],![3193696381739,155626466630,17921084495,1985525650],![2937738224570,158833688545,19293104313,897053875],![2842672115390,160240461604,15985851803,764500852],![3282423544850,154696766801,18418966691,767512048]] : Fin 6 → Vec) (coordinate i)

def sectionCap (i : Option (Fin 5)) : Vec :=
  (![![17089,206951,925755,4960886],![6962,81275,347225,1712657],SuffixJointPrice93.sectionCap 0,SuffixJointPrice93.sectionCap 1,SuffixJointPrice93.sectionCap 2,SuffixJointPrice93.sectionCap 3] : Fin 6 → Vec) (coordinate i)

abbrev terminal : Shape := SuffixJointPrice93.nextShape 3

def prior : ℕ → Trip
  | 0 => fun _ => 0
  | n + 1 =>
    if h : n < 5 then
      max3 (project (menu (some ⟨n,h⟩)) (SuffixClassData93.bank ⟨n,h⟩).shape) (prior n)
    else prior n

def fees : List ℕ :=
  [27654464170318316, 1785630881147609, SuffixJointPrice93.fee 0, SuffixJointPrice93.fee 1,
    SuffixJointPrice93.fee 2, SuffixJointPrice93.fee 3 + dot (menu none) (ordinaryBudget 132 9)]

theorem opening_invoice : fees.sum = 55482534995513261 := by decide +kernel

private theorem linear_mono (v : Trip) {d c : Trip} (bounded : ∀ k, d k ≤ c k) :
    mul3 v d ≤ mul3 v c := by
  exact sum_le_sum fun k _ => Nat.mul_le_mul_left _ (bounded k)

theorem retained_price {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 4)
    {P : Jet} {A : Finset Jet} (factors : IntroFactors P A)
    (pass : SuffixOpenRows93.Passes Crt word (SuffixJointPrice93.stage i) A)
    (bounds : ∀ j, factorMass A j ≤
      (![ (SuffixJointPrice93.cap i).b, (SuffixJointPrice93.cap i).j, (SuffixJointPrice93.cap i).u] : Trip) j) :
    mul3 (SuffixJointPrice93.coeff i) (factorMass A) ≤ SuffixJointPrice93.fee i ∧
      ∀ k, classMass (SuffixJointPrice93.nextShape i) (factorMass A) k +
        SuffixJointPrice93.ordinary i k ≤ SuffixJointPrice93.sectionCap i k := by
  by_cases ne : A.Nonempty
  · obtain ⟨G,nz,positive,degree,forced⟩ :=
      SuffixOpenRows93.product_of_passes (by omega) Crt word factors pass ne
    have fits : Layer89.Above (Layer89.grade G) (SuffixJointPrice93.cap i) := by
      rw [← degree] at bounds
      exact ⟨bounds 0,bounds 1,bounds 2⟩
    obtain ⟨bill,cap⟩ := SuffixJointPrice93.physical_fee lo hi Crt word i nz positive fits forced
    rw [← degree]
    refine ⟨bill,?_⟩
    intro k
    have eq : classMass (SuffixJointPrice93.nextShape i) (factorDegree G) k =
        Layer89.fee (SuffixJointPrice93.nextShape i) k G :=
      (residual_tariff G _ (by fin_cases i <;> decide) k).symm
    rw [eq]
    exact cap k
  · rw [not_nonempty_iff_eq_empty.mp ne]
    constructor
    · simp [factorMass,mul3]
    · intro k
      have z : classMass (SuffixJointPrice93.nextShape i) (factorMass ∅) k = 0 := by
        simp [classMass,factorMass]
      rw [z,zero_add]
      fin_cases i <;> fin_cases k <;> decide

private def late (i : Fin 4) : Option (Fin 5) :=
  if h : i.val + 2 < 5 then some ⟨i.val + 2,h⟩ else none

private def rowShape (i : Option (Fin 5)) : Shape :=
  i.elim terminal (fun j => (SuffixClassData93.bank j).shape)

private theorem late_delta (i : Fin 4) :
    delta (project (menu (late i)) (rowShape (late i))) (prior (i.val + 2)) =
      SuffixJointPrice93.coeff i := by
  funext j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- A component belongs to a priced class with the certified section cap. -/
def Limits : List (Fin 5) → List ClassCover → Prop
  | [], [c] => Fits c.1 (sectionCap none)
  | i :: is, c :: cs => Fits c.1 (sectionCap (some i)) ∧ Limits is cs
  | _, _ => False

structure Result {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (test : K → Polynomial K → Prop) (indices : List (Fin 5)) (A : Finset Jet)
    (paid : Trip) (bills : List ℕ) where
  classes : List ClassCover
  split : Split terminal indices (factorMass A) classes
  trace : Traces (SuffixOpenRows93.Rows Crt word) A indices classes
  limits : Limits indices classes
  joint : JointCharges terminal menu indices (factorMass A) classes paid bills
  cover : ∀ z R, (∀ i ∈ indices, ∀ Q, SuffixOpenRows93.Rows Crt word i Q → jetAt Q z R = 0) →
    test z R → (∃ f ∈ A, jetAt f z R = 0) → ∃ J ∈ unionAll classes, OnJet J z R

private def prepend {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {test : K → Polynomial K → Prop} {i : Fin 5} {is : List (Fin 5)} {A : Finset Jet}
    (cut : OpeningCut Crt word i A) (paid : Trip) {f : ℕ} {fs : List ℕ}
    (cap : Fits cut.sections (sectionCap (some i)))
    (bill : mul3 (delta (project (menu (some i)) (SuffixClassData93.bank i).shape) paid)
      (factorMass A) ≤ f)
    (tail : Result Crt word test is cut.rest
      (max3 (project (menu (some i)) (SuffixClassData93.bank i).shape) paid) fs) :
    Result Crt word test (i :: is) A paid (f :: fs) where
  classes := (cut.sections, factorMass (A \ cut.rest)) :: tail.classes
  split := Split.next i is _ _ _ _ _ (fun j => sum_sdiff cut.sub) cut.bound cut.geom cut.fit tail.split
  trace := ⟨cut.traces,SuffixClasses93.traces_mono cut.sub is tail.classes tail.trace⟩
  limits := ⟨cap,tail.limits⟩
  joint := by
    refine ⟨bill,?_⟩
    have rem : (fun j => factorMass A j - factorMass (A \ cut.rest) j) = factorMass cut.rest := by
      funext j
      have eq : factorMass (A \ cut.rest) j + factorMass cut.rest j = factorMass A j :=
        sum_sdiff cut.sub
      omega
    rw [rem]
    exact tail.joint
  cover := by
    intro z R rows ht hA
    rcases cut.cover z R (rows i (List.mem_cons_self ..)) hA with done | next
    · obtain ⟨J,mem,on⟩ := done
      exact ⟨J,mem_union_left _ mem,on⟩
    · obtain ⟨J,mem,on⟩ := tail.cover z R (fun j mj => rows j (List.mem_cons_of_mem _ mj)) ht next
      exact ⟨J,mem_union_right _ mem,on⟩

private theorem cut_cap {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {i : Fin 5} {A : Finset Jet} (cut : OpeningCut Crt word i A)
    (b : ∀ k, classMass (SuffixClassData93.bank i).shape (factorMass A) k ≤ sectionCap (some i) k) :
    Fits cut.sections (sectionCap (some i)) :=
  fun k => (cut.fit k).trans ((class_le _ (factorMass_mono sdiff_subset) k).trans (b k))

private theorem cut_bill {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {i : Fin 5} {A : Finset Jet} (cut : OpeningCut Crt word i A) (c : Trip)
    (b : ∀ k, factorMass A k ≤ c k) (paid : Trip) {f : ℕ}
    (hc : mul3 (delta (project (menu (some i)) (SuffixClassData93.bank i).shape) paid) c ≤ f) :
    mul3 (delta (project (menu (some i)) (SuffixClassData93.bank i).shape) paid) (factorMass A) ≤ f :=
  (linear_mono _ b).trans hc

private theorem last_result {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {P Q : Jet} {A : Finset Jet} (facts : IntroFactors P A)
    (safe : NoMovingCommon P Q) (fitQ : RowCaps Q terminal) (nzQ : Q ≠ 0)
    (b : ∀ j, factorMass A j ≤ (![9,2,132] : Trip) j)
    (cap : ∀ k, classMass terminal (factorMass A) k + ordinaryBudget 132 9 k ≤ sectionCap none k)
    (fee : mul3 (SuffixJointPrice93.coeff 3) (factorMass A) ≤ SuffixJointPrice93.fee 3) :
    Nonempty (Result Crt word (fun z R => jetAt Q z R = 0) [] A (prior 5)
      [SuffixJointPrice93.fee 3 + dot (menu none) (ordinaryBudget 132 9)]) := by
  obtain ⟨S,geom,fit,cover⟩ := collect A
    (fun f k => factorTariff terminal k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
    (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
    (terminal_piece facts safe fitQ (by decide) (by decide) nzQ)
  have massFit : Fits S (terminalMass terminal (factorMass A)) := by
    intro k
    exact (fit k).trans (by
      dsimp only
      rw [sum_add_distrib, tariff_sum, terminalMass]
      exact Nat.add_le_add_left (ordinary_charge A _ (fun _ => le_rfl) k) _)
  refine ⟨⟨[(S,factorMass A)], Split.last _ _ geom massFit, trivial, ?_, ?_, ?_⟩⟩
  · change Fits S (sectionCap none)
    intro k
    exact (massFit k).trans ((Nat.add_le_add_left (ord_le b k) _).trans (cap k))
  · change mul3 (delta (project (menu none) terminal) (prior 5)) (factorMass A) +
      dot (menu none) (ordinaryBudget (factorMass A 2) (factorMass A 0)) ≤ _
    rw [show delta (project (menu none) terminal) (prior 5) = SuffixJointPrice93.coeff 3 from late_delta 3]
    exact Nat.add_le_add fee (dot_dom (ord_le b) _)
  · rintro z R _ hQ ⟨f,hf,hf0⟩
    simpa only [unionAll,union_empty] using cover f hf z R ⟨hf0,hQ⟩

/-- Form all six classes and prove their caps and actual projection invoice.
The terminal row is the unpowered first helper. -/
theorem build {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {P Q : Jet} {A : Finset Jet} (facts : IntroFactors P A)
    (bounds : ∀ j, factorMass A j ≤ (![193,43,2198] : Trip) j)
    (safe : NoMovingCommon P Q) (fitQ : RowCaps Q terminal) (nzQ : Q ≠ 0) :
    Nonempty (Result Crt word (fun z R => jetAt Q z R = 0) [0,1,2,3,4] A (prior 0) fees) := by
  obtain ⟨c0⟩ := SuffixOpenRows93.opening_cut lo hi Crt word 0 facts
  have f1 := facts.mono c0.sub
  obtain ⟨c1⟩ := SuffixOpenRows93.opening_cut lo hi Crt word 1 f1
  have f2 := f1.mono c1.sub
  obtain ⟨c2⟩ := SuffixOpenRows93.opening_cut lo hi Crt word 2 f2
  have f3 := f2.mono c2.sub
  obtain ⟨c3⟩ := SuffixOpenRows93.opening_cut lo hi Crt word 3 f3
  have f4 := f3.mono c3.sub
  obtain ⟨c4⟩ := SuffixOpenRows93.opening_cut lo hi Crt word 4 f4
  have f5 := f4.mono c4.sub
  have b5 (j : Fin 3) : factorMass c4.rest j ≤ (![9,2,132] : Trip) j := by
    fin_cases j
    · exact c4.bound 0
    · exact c4.bound 1
    · exact (factorMass_mono c4.sub 2).trans (c3.bound 2)
  have p2 := retained_price lo hi Crt word 0 f2 c1.common c1.bound
  have p3 := retained_price lo hi Crt word 1 f3 c2.common c2.bound
  have p4 := retained_price lo hi Crt word 2 f4 c3.common c3.bound
  have p5 := retained_price lo hi Crt word 3 f5 c4.common b5
  obtain ⟨base⟩ := last_result (Crt := Crt) (word := word) f5 safe fitQ nzQ b5 p5.2 p5.1
  have e4 : mul3 (delta (project (menu (some 4)) (SuffixClassData93.bank 4).shape) (prior 4))
      (factorMass c3.rest) ≤ SuffixJointPrice93.fee 2 := by
    rw [show delta (project (menu (some 4)) (SuffixClassData93.bank 4).shape) (prior 4) =
      SuffixJointPrice93.coeff 2 from late_delta 2]
    exact p4.1
  have e3 : mul3 (delta (project (menu (some 3)) (SuffixClassData93.bank 3).shape) (prior 3))
      (factorMass c2.rest) ≤ SuffixJointPrice93.fee 1 := by
    rw [show delta (project (menu (some 3)) (SuffixClassData93.bank 3).shape) (prior 3) =
      SuffixJointPrice93.coeff 1 from late_delta 1]
    exact p3.1
  have e2 : mul3 (delta (project (menu (some 2)) (SuffixClassData93.bank 2).shape) (prior 2))
      (factorMass c1.rest) ≤ SuffixJointPrice93.fee 0 := by
    rw [show delta (project (menu (some 2)) (SuffixClassData93.bank 2).shape) (prior 2) =
      SuffixJointPrice93.coeff 0 from late_delta 0]
    exact p2.1
  have cap0 : Fits c0.sections (sectionCap (some 0)) :=
    cut_cap c0 fun k => (class_le _ bounds k).trans (by fin_cases k <;> decide +kernel)
  have cap1 : Fits c1.sections (sectionCap (some 1)) :=
    cut_cap c1 fun k => (class_le _ c0.bound k).trans (by fin_cases k <;> decide +kernel)
  have e0 := cut_bill c0 (![193,43,2198] : Trip) bounds (prior 0)
    (f := 27654464170318316) (by decide +kernel)
  have e1 := cut_bill c1 (SuffixClasses93.retain 0) c0.bound (prior 1)
    (f := 1785630881147609) (by decide +kernel)
  refine ⟨prepend c0 (prior 0) cap0 e0 (prepend c1 (prior 1) cap1 e1 ?_)⟩
  exact prepend c2 (prior 2) (cut_cap c2 fun k => (Nat.le_add_right _ _).trans (p2.2 k)) e2
    (prepend c3 (prior 3) (cut_cap c3 fun k => (Nat.le_add_right _ _).trans (p3.2 k)) e3
      (prepend c4 (prior 4) (cut_cap c4 fun k => (Nat.le_add_right _ _).trans (p4.2 k)) e4 base))

theorem charge {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {test : K → Polynomial K → Prop} {A : Finset Jet}
    (result : Result Crt word test [0,1,2,3,4] A (prior 0) fees)
    (expense : Ideal Ambient → ℕ)
    (pays : Pays expense menu [0,1,2,3,4] result.classes) :
    ∑ J ∈ unionAll result.classes, expense J ≤ 55482534995513261 := by
  have paid := SuffixClasses93.charge_joint result.split expense menu (prior 0) fees pays result.joint
  simpa [opening_invoice,prior,mul3] using paid

#print axioms retained_price
#print axioms build
#print axioms charge

end
end Koala6978.Band78A1.SuffixOpening93
