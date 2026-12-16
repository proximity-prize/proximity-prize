import ProximityPrize.SubmissionLower.MarkedBridge
import ProximityPrize.SubmissionLower.Quick2407

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Koala6980.Quick

open K1 (K)
open K1_14_1 (PoleData CRTLift)
open _root_.Lower6960
open Far6969RescueGeometry (Model Family)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core (FastProf Box)
open Koala6980.Marked (env)
open scoped Classical

variable {u : P1.Words} {del : Finset K1.I} {M : Model u del} {Γ : Finset K} {D : PoleData M.overhead.toNat}

private theorem merge_tail (F : Family M Γ) (Crt : CRTLift D)
    (bs : List Box) (Ts : ℕ → Finset K) (act : ℕ → Bool)
    (pieces : ∀ i, i < bs.length → act i = true →
      Nonempty (NormalPiece F Crt env (Ts i)
        (atD bs i zero).f (atD bs i zero).e (atD bs i zero).v)) :
    ∃ T, (∀ i, i < bs.length → act i = true → Ts i ⊆ T) ∧
      Nonempty (NormalPiece F Crt env T (total bs).f (total bs).e (total bs).v) := by
  induction bs generalizing Ts act with
  | nil => exact ⟨∅,by simp,⟨NormalPiece.empty F Crt env⟩⟩
  | cons b bs ih =>
    have rest : ∀ i, i < bs.length → act (i+1) = true →
        Nonempty (NormalPiece F Crt env (Ts (i+1))
          (atD bs i zero).f (atD bs i zero).e (atD bs i zero).v) := by
      intro i hi ha
      simpa only [atD,List.getElem?_cons_succ] using
        pieces (i+1) (by simpa using hi) ha
    obtain ⟨T,hT,⟨pT⟩⟩ := ih (fun i => Ts (i+1)) (fun i => act (i+1)) rest
    have first : ∃ S, (act 0 = true → Ts 0 ⊆ S) ∧
        Nonempty (NormalPiece F Crt env S b.f b.e b.v) := by
      by_cases h : act 0 = true
      · exact ⟨Ts 0,fun _ => Finset.Subset.refl _,by simpa [atD] using pieces 0 (by simp) h⟩
      · exact ⟨∅,fun ha => (h ha).elim,
          ⟨(NormalPiece.empty F Crt env).mono (Finset.Subset.refl _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _)⟩⟩
    obtain ⟨S,hS,⟨pS⟩⟩ := first
    refine ⟨S ∪ T,?_,⟨pS.union pT⟩⟩
    intro i hi ha
    cases i with
    | zero => exact (hS ha).trans Finset.subset_union_left
    | succ i => exact (hT i (by simpa using hi) ha).trans Finset.subset_union_right

theorem merge (F : Family M Γ) (Crt : CRTLift D) (prof : FastProf)
    (part : List ℕ) (bs : List Box) (len : bs.length = part.length)
    (Ts : ℕ → Finset K) {A : Finset K}
    (aff : NormalPiece F Crt env A prof.affFee 0 0)
    (pieces : ∀ i, i < part.length → live part prof i = true →
      Nonempty (NormalPiece F Crt env (Ts i)
        (atD bs i zero).f (atD bs i zero).e (atD bs i zero).v)) :
    ∃ T, A ⊆ T ∧ (∀ i, i < part.length → live part prof i = true → Ts i ⊆ T) ∧
      Nonempty (NormalPiece F Crt env T
        (prof.affFee + (total bs).f) (total bs).e (total bs).v) := by
  obtain ⟨T,hT,⟨pT⟩⟩ := merge_tail F Crt bs Ts (live part prof)
    (fun i hi => pieces i (hi.trans_eq len))
  refine ⟨A ∪ T,Finset.subset_union_left,
    fun i hi ha => (hT i (hi.trans_eq len.symm) ha).trans Finset.subset_union_right,?_⟩
  exact ⟨(aff.union pT).mono (Finset.Subset.refl _) le_rfl (by simp) (by simp)⟩

#print axioms merge
end Koala6980.Quick
