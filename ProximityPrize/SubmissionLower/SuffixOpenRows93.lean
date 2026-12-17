/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixClasses93
import ProximityPrize.SubmissionLower.SuffixFour93
import ProximityPrize.SubmissionLower.SuffixOpeningReceipts93
import ProximityPrize.SubmissionLower.Mid93Rescue

/-!
The five early opening banks on the 2412–2669 suffix. The retained product
and class splitting reuse the private SuffixClassData93 and SuffixClasses93 proofs and
gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
Codex GPT-6 integration lane.
-/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixOpenRows93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds Equation L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient OnJet)
open K1_14_2_2 (Fits RowCaps)
open K1_14_2_2_2_1 (jetDegree jetDegree_C seedDegree seedDegree_le)
open K1_14_3_2_1 (ordinary_factor)
open P1_7_4_1 (IntroFactors SectionGeometry factorDegree factorDegree_prod factorMass own_J_le_B)
open Layer89 (Above Force grade band)
open Research6969.PhysicalWindow (Cover)
open GateMath93 (Check93 request93)
open SuffixOpeningReceipts93
open SuffixClassData93 (bank bank_ok cap probe side)
open Lower6960.HelperSource (cutoffCount WidthGuard width_at_height)
open Koala6993.MidRescue (Model Family word contact_at_mark zero_of_contact)
open _root_.Band78A1.Early80 (Trip)
open _root_.Band78A1.C10 (classMass tariff_sum)
open SuffixClasses93 (retain)
open scoped Classical Polynomial

abbrev Rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 5) :=
  band Crt word (bank i).shape (cutoffCount (bank i).shape 179506 h 0) (side i)

theorem auxiliary_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {i : Fin 5} {Q : Jet} (row : Rows Crt word i Q) : RowCaps Q (bank i).shape :=
  K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ row)

private theorem width (i : Fin 5) : WidthGuard (bank i) 179506 2412 0 := by
  fin_cases i <;> unfold WidthGuard <;> decide +kernel

theorem auxiliary_at_mark {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {i : Fin 5} {Q : Jet} (row : Rows Crt (word M) i Q)
    (z : K) (mem : z ∈ Γ) : jetAt Q (M.label z) (F.scalar z) = 0 := by
  have fit := width_at_height (bank i) 179506 2412 M.overhead.toNat 0 lo (by omega)
    (by simp) (width i)
  have limit := Lower6960.FreeSource.buffered_fit (bank i) 179506 M.overhead.toNat 0 fit
  exact zero_of_contact (contact_at_mark F Crt safe res
    (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ row) limit z mem)

private def shortSide : Fin 5 → Fin 3 → ℕ :=
  ![![1595,1602,1602],![2213,2223,2442],![2684,2695,2960],![5268,5788,2226],![11004,12132,3103]]

private def longSide : Fin 5 → Fin 3 → ℕ :=
  ![![1595,1602,1602],![2213,2223,2442],![2684,2695,2960],![5268,5788,6382],![11004,12132,13120]]

private theorem rule (i : Fin 5) (j : Fin 3) :
    ∃ ends, Cover (Check93
      (request93 (bank i) 0 (probe i j).b (probe i j).j (probe i j).u) (shortSide i j) (longSide i j))
      2669 2412 ends := by
  fin_cases i <;> fin_cases j
  · exact ⟨_,opening0_0⟩
  · exact ⟨_,opening0_1⟩
  · exact ⟨_,opening0_2⟩
  · exact ⟨_,opening1_0⟩
  · exact ⟨_,opening1_1⟩
  · exact ⟨_,opening1_2⟩
  · exact ⟨_,opening2_0⟩
  · exact ⟨_,opening2_1⟩
  · exact ⟨_,opening2_2⟩
  · exact ⟨_,opening3_0⟩
  · exact ⟨_,opening3_1⟩
  · exact ⟨_,opening3_2⟩
  · exact ⟨_,opening4_0⟩
  · exact ⟨_,opening4_1⟩
  · exact ⟨_,opening4_2⟩

private theorem hit {i : Fin 5} {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {G : Jet} (nz : G ≠ 0)
    (force : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179506 h 0) (side i) G)
    (j : Fin 3) (ge : Above (probe i j) (grade G)) : False := by
  obtain ⟨ends,cert⟩ := rule i j
  exact SuffixRetain93.excludeRectangle cert (bank_ok i) (by fin_cases i <;> fin_cases j <;> decide)
    (by fin_cases i <;> fin_cases j <;> decide) (by fin_cases i <;> fin_cases j <;> decide)
    (by fin_cases i <;> decide) (by simp) (width i)
    (by fin_cases i <;> fin_cases j <;> decide) (by decide) (by decide)
    lo hi (by omega) Crt word nz force ge

def Passes {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) (T : Finset Jet) : Prop :=
  ∀ f ∈ T, ∀ Q, Rows Crt word i Q → f ∣ Q

/-- All retained factors give one product to which the joint rank tests apply. -/
theorem product_of_passes {i : Fin 5} {h : ℕ} (hh : 0 < h)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {P : Jet} {T : Finset Jet}
    (factors : IntroFactors P T) (all : Passes Crt word i T) (empty : T.Nonempty) :
    ∃ G : Jet, G ≠ 0 ∧ 0 < seedDegree G ∧ factorDegree G = factorMass T ∧
      Force Crt word (bank i).shape (cutoffCount (bank i).shape 179506 h 0) (side i) G := by
  let G := ∏ f ∈ T, f
  have each (f : Jet) (hf : f ∈ T) : f ≠ 0 := (factors.factors f hf).1.ne_zero
  have nz : G ≠ 0 := prod_ne_zero_iff.mpr each
  have fact (j : Fin 3) : factorDegree G j = factorMass T j := by
    exact factorDegree_prod (f := id) each j
  have small : (bank i).shape.U < p := by fin_cases i <;> decide
  have forced : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179506 h 0) (side i) G := by
    let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
    let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
    intro U axes W limit Q mem
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg distinct
      exact (factors.pairwise hf hg distinct).pow
    · intro f hf
      have fs := factors.factors f hf
      exact (Layer89.forced hh small fs.1 fs.2.2.1 (all f hf)) U axes W limit Q mem
  obtain ⟨f,hf⟩ := empty
  have fSeed : 0 < seedDegree f := by
    obtain ⟨j,k,coeff⟩ := (factors.factors f hf).2.2.1
    exact coeff.trans_le ((seedDegree_le ..).mp le_rfl j k)
  have gSeed : 0 < seedDegree G := by
    rw [show seedDegree G = factorDegree G 2 from rfl, fact]
    exact fSeed.trans_le (single_le_sum (fun g _ => Nat.zero_le (factorDegree g 2)) hf)
  exact ⟨G,nz,gSeed,funext fact,forced⟩

/-- A nonempty retained product cannot pass one of the three probes if it
exceeds the corresponding degree, slope or seed limit. -/
theorem common_product {i : Fin 5} {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {P : Jet} {T : Finset Jet}
    (factors : IntroFactors P T) (all : Passes Crt word i T) :
    factorMass T 0 ≤ (cap i).b ∧ factorMass T 1 ≤ (cap i).j ∧ factorMass T 2 ≤ (cap i).u := by
  by_cases empty : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at empty
    subst T
    simp [factorMass]
  obtain ⟨G,nz,gSeed,fact,forced⟩ := product_of_passes (by omega) Crt word factors all empty
  have fJet : 0 < factorMass T 0 := by
    obtain ⟨f,hf⟩ := empty
    have fs := factors.factors f hf
    have pos : 0 < jetDegree f := by
      by_cases sl : 0 < f.natDegree
      · exact sl.trans_le (own_J_le_B fs.1.ne_zero)
      · obtain ⟨eq,_,pos⟩ := ordinary_factor fs.1 (by omega) fs.2.2.2.1
        rw [← eq, jetDegree_C]
        exact pos
    exact pos.trans_le (single_le_sum (fun g _ => Nat.zero_le (factorDegree g 0)) hf)
  have gJet : 0 < jetDegree G := by
    rwa [show jetDegree G = factorDegree G 0 from rfl, fact]
  have gSlope : G.natDegree ≤ jetDegree G := own_J_le_B nz
  rw [← fact]
  change jetDegree G ≤ (cap i).b ∧ G.natDegree ≤ (cap i).j ∧ seedDegree G ≤ (cap i).u
  refine ⟨?_,?_,?_⟩
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 0
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 1
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 2
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega

structure OpeningCut {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) (A : Finset Jet) where
  rest : Finset Jet
  sections : Finset (Ideal Ambient)
  sub : rest ⊆ A
  common : Passes Crt word i rest
  bound : ∀ j, factorMass rest j ≤ retain i j
  geom : SectionGeometry sections
  fit : Fits sections (classMass (SuffixClassData93.bank i).shape (factorMass (A \ rest)))
  traces : ∀ J ∈ sections, SuffixTrace93.Through A (Rows Crt word i) J
  cover : ∀ z R, (∀ Q, Rows Crt word i Q → jetAt Q z R = 0) →
    (∃ f ∈ A, jetAt f z R = 0) →
    (∃ J ∈ sections, OnJet J z R) ∨ ∃ f ∈ rest, jetAt f z R = 0

theorem opening_cut {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) {P : Jet} {A : Finset Jet} (facts : IntroFactors P A) :
    Nonempty (OpeningCut Crt word i A) := by
  let tests := Rows Crt word i
  let T := A.filter (fun f => ¬ SuffixTrace93.Breaks tests f)
  have sub : T ⊆ A := filter_subset _ _
  obtain ⟨S,geom,fit,traces,_,roots⟩ := SuffixTrace93.discard facts
    (s := (SuffixClassData93.bank i).shape) (by fin_cases i <;> decide) tests
    (fun Q row => auxiliary_caps Crt word row)
  have common : Passes Crt word i T := by
    intro f hf Q row
    by_contra no
    exact (mem_filter.mp hf).2 ⟨Q,row,no⟩
  obtain ⟨hb,hj,hu⟩ := common_product lo hi Crt word (facts.mono sub) common
  have ret (j : Fin 3) : factorMass T j ≤ retain i j := by
    fin_cases j <;> first | exact hb | exact hj | exact hu
  exact ⟨⟨T,S,sub,common,ret,geom,fun k => (fit k).trans_eq (tariff_sum _ _ _),traces,roots⟩⟩

#print axioms auxiliary_at_mark
#print axioms opening_cut
end
end Koala6978.Band78A1.SuffixOpenRows93
