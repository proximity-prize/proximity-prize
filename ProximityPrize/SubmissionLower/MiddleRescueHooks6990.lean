import ProximityPrize.SubmissionLower.MiddleGross6990
import ProximityPrize.SubmissionLower.Band78_O2SmallSubst
import ProximityPrize.SubmissionLower.MiddleCommon6990

/-!
Connect exceptional graph equations to the pointwise-width packet, using
the campaign's adjacent-window projection and the Apache-2.0 donor
gunjoh001 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleRescueHooks6990
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (Equation Jet Shape FX atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960.Far6978RescueGeometry (Model Family word)
open Research6966.NonlinearMarkRows (evaluate)
open Koala6971.Order2 (jacDet)
open WideRows6990 (Rows)
open MiddleGross6990 (Piece)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del}
  {Γ T : Finset K} {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

abbrev equationShape (b v : ℕ) : Shape := ⟨0,b,0,v⟩

theorem equation_cutter {G : Jet} {H : Equation} {b v : ℕ} (slope : G.natDegree = 1)
    (hn : H ≠ 0) (degree : H.natDegree ≤ b) (seed : ∀ i, (H.coeff i).totalDegree ≤ v)
    (roots : ∀ z ∈ T, evaluate (Research6969.NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H = 0) :
    ∃ P : Jet, RowCaps P (equationShape b v) ∧ ¬ G ∣ P ∧
      ∀ z ∈ T, jetAt P (M.label z) (F.scalar z) = 0 := by
  refine ⟨Polynomial.C H,?_,?_,?_⟩
  · intro j i nz
    have j0 : j = 0 := by
      by_contra no
      rw [coeff_C_of_ne_zero no,coeff_zero] at nz
      contradiction
    subst j
    rw [coeff_C_zero] at nz ⊢
    exact ⟨by simpa using (le_natDegree_of_ne_zero nz).trans degree,le_rfl,seed i⟩
  · intro d
    have le := Polynomial.natDegree_le_of_dvd d (C_ne_zero.mpr hn)
    rw [slope,natDegree_C] at le
    omega
  · intro z hz
    simpa [jetAt, evaluate, Research6969.NativeSurfaceCount.label, K1_14.graphEval] using roots z hz

abbrev exception (R : Rows F Crt) (k : Fin 5) : Finset K :=
  Γ.filter (fun z => jetAt (R.exception k) (M.label z) (F.scalar z) = 0)

theorem exception_cover (R : Rows F Crt) :
    MiddleAssembly6990.exceptionalMarks R ⊆ (univ : Finset (Fin 5)).biUnion (exception R) := by
  intro z hz
  obtain ⟨mem,out⟩ := mem_sdiff.mp hz
  have fail : ¬ ∀ k, jetAt (R.exception k) (M.label z) (F.scalar z) ≠ 0 := fun h =>
    out (mem_filter.mpr ⟨mem,h⟩)
  push Not at fail
  obtain ⟨k,root⟩ := fail
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem,root⟩⟩

theorem affine_piece (R : Rows F Crt) (k : Fin 5)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (affine : R.exception k = 1 ∨ jetDegree (R.exception k) = 1) :
    Nonempty (Piece F Crt (exception R k) (MiddleOverhead6990.affineFee k) 0 0) := by
  refine ⟨Piece.of_card ?_⟩
  rcases affine with unit | linear
  · simp [exception,unit,jetAt]
  · exact MiddleOverhead6990.affine_count k R lo hi linear

def Piece.weaken {a b e f v w : ℕ} (P : Piece F Crt T a e v)
    (fee : a ≤ b) (deg : e ≤ f) (seed : v ≤ w) : Piece F Crt T b f w where
  paid := P.paid
  parents := P.parents
  src := P.src
  payment := P.payment.trans fee
  active := P.active
  mass0 := P.mass0.trans deg
  mass1 := P.mass1.trans seed
  geo := P.geo
  terminal := P.terminal
  origin := P.origin
  axes := P.axes
  cover := P.cover

theorem combine {α : Type*} (S : Finset α) (marks : α → Finset K) (fee e v : α → ℕ)
    (piece : ∀ i ∈ S, Nonempty (Piece F Crt (marks i) (fee i) (e i) (v i))) :
    Nonempty (Piece F Crt (S.biUnion marks) (∑ i ∈ S, fee i) (∑ i ∈ S, e i) (∑ i ∈ S, v i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (show Nonempty (Piece F Crt ∅ 0 0 0) from ⟨Piece.of_card (by simp)⟩)
  | insert i S fresh ih =>
    obtain ⟨P⟩ := piece i (mem_insert_self ..)
    obtain ⟨Q⟩ := ih (fun j hj => piece j (mem_insert_of_mem hj))
    simpa only [biUnion_insert,sum_insert fresh] using (show Nonempty _ from ⟨P.union Q⟩)

theorem assemble (R : Rows F Crt) (S : Finset (Fin 5)) (fee e v : Fin 5 → ℕ)
    (pieces : ∀ k ∈ S, Nonempty (Piece F Crt (exception R k) (fee k) (e k) (v k)))
    (covered : MiddleAssembly6990.exceptionalMarks R ⊆ S.biUnion (exception R))
    (cash : ∑ k ∈ S, fee k ≤ 12961179698502938)
    (degree : ∑ k ∈ S, e k ≤ 2689) (seed : ∑ k ∈ S, v k ≤ 50795) :
    Nonempty (Piece F Crt (MiddleAssembly6990.exceptionalMarks R) 12961179698502938 2689 50795) := by
  obtain ⟨merged⟩ := combine S (exception R) fee e v pieces
  exact ⟨Piece.weaken (merged.restrict covered) cash degree seed⟩

theorem all_affine (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (affine : ∀ k, R.exception k = 1 ∨ jetDegree (R.exception k) = 1) :
    Nonempty (Piece F Crt (MiddleAssembly6990.exceptionalMarks R) 12961179698502938 2689 50795) :=
  assemble R univ MiddleOverhead6990.affineFee (fun _ => 0) (fun _ => 0)
    (fun k _ => affine_piece R k lo hi (affine k)) (exception_cover R)
    (MiddleOverhead6990.affine_total.le.trans (by decide)) (by decide) (by decide)

#print axioms equation_cutter
#print axioms combine
#print axioms all_affine

end
end Koala6978.Band78A1.MiddleRescueHooks6990
