import ProximityPrize.SubmissionLower.Band78A1_PairBanks
import ProximityPrize.SubmissionLower.Band78A1_HelperForbid
set_option autoImplicit false
set_option maxRecDepth 30000
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace Koala6978.Band78A1.Partner88
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow PhysicalWindow.Compact
open Helper5 (bankAt helperBank helperReserve helperU helperCutoff bankAt_ok helperSub)
open HelperForbid (IsDeep)
open scoped Classical

variable {h : ℕ} {D : PoleData h} {G H : Jet}

private theorem sub_aux (Crt : CRTLift D) (word : K1.I → L)
    {s t : Shape} {W V : ℕ} (hm : s.m = t.m) (hb : s.B = t.B) (hj : s.J = t.J)
    (hu : s.U ≤ t.U) (hx : s.U ≤ Oct86.side t.U) (hw : W ≤ V) :
    evaluated Crt word s W ≤ KoalaRect.rectEvaluated Crt word t V (Oct86.auxBox t.U) := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro Q hQ
  refine ⟨K1_14_1.complete_mono Crt word hm hb hj hu hw hQ, ?_⟩
  intro j i a e hn z
  have ha : K1_14_1.trueEligible h s W j i a e := by
    by_contra he
    exact hn (hQ.1.1 j i a e he)
  apply le_trans _ (ha.2.2.1.trans hx)
  rw [K1_14_1.seedWeight, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases z <;> simp

structure Witness (Crt : CRTLift D) (word : K1.I → L) (G H : Jet) (k : Fin 5) where
  mg : HelperPhysicalModel.Model Crt G
  mh : HelperPhysicalModel.Model Crt H
  ig : Irreducible G
  ih : Irreducible H
  cop : IsRelPrime G H
  sg : 0 < G.natDegree
  sh : 0 < H.natDegree
  ug : UsesSeed G
  uh : UsesSeed H
  wg : jetDegree G * 128496 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) mg.raw
  wh : jetDegree H * 128496 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) mh.raw
  jh : 2 ≤ jetDegree H
  uh' : 1 ≤ seedDegree H
  common : ∀ Q ∈ helperSub Crt word k, H ∣ Q

def Can (Crt : CRTLift D) (word : K1.I → L) (G : Jet) (st : P1_7.Bank × ℕ) : Prop :=
  ∃ Q ∈ evaluated Crt word st.1.shape
    (HelperSource.cutoffCount st.1.shape 179555 h st.2 - 1), ¬ G ∣ Q

def Safe (k : Fin 5) (d : Bool) (a s : ℕ) (b : P1_7.Bank) (r : ℕ) : Prop :=
  ∀ {h : ℕ}, 2401 ≤ h → h ≤ 2575 → ∀ {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G H : Jet}, Witness Crt word G H k → (d = true → IsDeep (jetDegree H) (seedDegree H)) →
      a ≤ jetDegree G → s ≤ seedDegree G → Can Crt word G (b, r)

private theorem pairFee (C a b c x y : ℕ) (u : a*C - 1 ≤ x) (v : b*C - 1 ≤ y) (w : c ≤ a+b) :
    c*C - 2 ≤ x+y := by
  have hw : c*C ≤ a*C + b*C := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right C w
  omega

theorem cut {k : Fin 5} {b : P1_7.Bank} {r a s x y : ℕ}
    (ends : List ℕ)
    (xy : x ≤ y) (yu : y ≤ b.shape.U)
    (hb : P3_7_1.BankOK b)
    (hj : b.shape.J < 131071 - 2575) (hu : b.shape.U < K1.p)
    (hw : HelperSource.WidthGuard b 179555 2401 r)
    (hr : 2 * r ≤ b.shape.B)
    (hm : b.shape.m = (helperBank k).shape.m) (hh : b.shape.B = (helperBank k).shape.B)
    (he : b.shape.J = (helperBank k).shape.J)
    (hs : b.shape.U ≤ (helperBank k).shape.U)
    (hx : b.shape.U ≤ Oct86.side (helperBank k).shape.U)
    (hp : helperReserve k ≤ r)
    (hc : Cover (Oct86.Check ⟨b, r, a, 2, a*128496-2, s⟩ x y) 2575 2401 ends)
    (lo : 2401 ≤ h) (hi : h ≤ 2575) {Crt : CRTLift D} {word : K1.I → L}
    (E : Witness Crt word G H k)
    (ha : a ≤ jetDegree G + jetDegree H) (hd : s ≤ seedDegree G + seedDegree H) :
    Can Crt word G (b,r) := by
  have wt : a*128496 - 2 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) E.mg.raw +
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) E.mh.raw := by
    exact pairFee 128496 _ _ _ _ _ E.wg E.wh ha
  rcases PairBanks.avoiding_either_cover ⟨b,r,a,2,a*128496-2,s⟩ x y xy yu ends hb rfl hj hu hw hr hc lo hi
    Crt word E.mg E.mh E.ig E.ih E.cop E.sg E.sh E.ug E.uh ha wt hd with ok | ⟨Q,hQ,hno⟩
  · exact ok
  · have le : HelperSource.cutoffCount b.shape 179555 h r - 1 ≤ helperCutoff k h := by
      unfold helperCutoff HelperSource.cutoffCount
      rw [hm]
      exact Nat.sub_le_sub_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hp) _) _
    exact (hno (E.common Q (sub_aux Crt word hm hh he hs hx le hQ))).elim

end
end Koala6978.Band78A1.Partner88

