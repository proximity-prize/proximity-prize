import ProximityPrize.SubmissionLower.Off6990
import ProximityPrize.SubmissionLower.Cases6990
/- Adapted from gunjoh001 8991a39f OrdinaryCellS2, Apache-2.0. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6978.Band78A1.MiddleGross6990
open Research6966 Research6969 Leaf6990
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Lower6960.Far6978RescueGeometry (Model Family)
open MiddlePacket6990 Koala6978.ShaveS2Core
open scoped Classical
variable {u : P1.Words} {del : Finset K1.I} {M : Model u del} {Γ : Finset K1.K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

theorem marked_on {P : Packet F Crt} {G : Jet} {H J : Equation}
    (S : Off6990.Parts F (Γ \ P.paid) P.parents G P.projected H J)
    (hi : M.overhead.toNat ≤ 2619) (dg : S.onEq.natDegree ≤ 63)
    {v : ℕ} (hn : H ≠ 0) (cap : KoalaRect.axisDegree H 1 ≤ v) :
    S.onLabels.card ≤ 2149680000 + grossH S.onEq.natDegree * v := by
  have sc : K1_14_4.seedDegree S.onEq ≤ 60000 := (Nat.le_add_left _ _).trans (S.seed.le.trans P.seed)
  have ch := Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 dg) 1) sc
  have pay := marked_count (F:=F) (S.onSub.trans sdiff_subset) hi S.onEq S.primitive S.separable
    (by omega) (ch.trans_lt (by decide)) S.onRoots
  have cost := pay.trans (base_pay 0 (axisDegree_le_seedDegree S.onEq 1) dg)
  have pad : (0+coeffP 63)*60000 + 2*63^2 ≤ 2149680000 := by decide +kernel
  have sm := Nat.mul_le_mul_left (0+coeffP 63) sc
  have sq := Nat.pow_le_pow_left dg 2
  have rate : net 0 S.onEq.natDegree ≤ grossH S.onEq.natDegree := by
    unfold net grossH
    rw [Nat.sub_zero,mul_comm (coeffP _)]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  have pr := Nat.mul_le_mul rate ((axisDegree_le_of_dvd S.divides hn 1).trans cap)
  omega

theorem combine (P : Packet F Crt) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (price : ∀ (G : Pade.Row SeedField) (N : PadeNativeQuotient.Native G)
      {H J : Equation} (S : Off6990.Parts F (Γ \ P.paid) P.parents N.poly P.projected H J),
      G.primitive → G.graphDegree ≤ 6 → 39 ≤ P.projected.natDegree →
      ProjectedProduct P.parents P.projected → P.parents.Nonempty →
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents)
        (content P.projected.natDegree G.graphDegree) →
      NativeWitnessBank.witnessed N (NearBook.owning N.poly P.parents) H →
      J.natDegree ≤ content P.projected.natDegree G.graphDegree - G.graphDegree →
      S.onLabels.card + regularL J.natDegree + 149400002149680000 ≤ 274758629620597812) :
    Γ.card ≤ 274758629620597812 := by
  apply cases6990 Crt P lo hi
  intro pr live large G gp cap ctl
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  have small : content P.projected.natDegree G.graphDegree ≤ 26 := by
    generalize G.graphDegree = a at cap ⊢
    interval_cases a <;> unfold content <;> split_ifs <;> simp [content52,content53] <;> omega
  obtain ⟨H,J,seen,off,lim,_⟩ := NearTerminal.partition P.geo pr _ (small.trans_lt (by omega)) N gp ctl
  have marks : ∀ z ∈ Γ \ P.paid, ∃ q ∈ P.parents, Lower6960.Far6978RescueGeometry.OnSurface F q z :=
    fun z hz => (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
  obtain ⟨S⟩ := Off6990.parts F P.parents N.poly (Or.inl pr) (Or.inl seen.1) off marks
  have due := off_count S sdiff_subset P.geo pr P.axes hi P.seed (by omega) off
  have on := price G N S gp cap large pr live ctl seen lim
  have partition := S.partition
  have fee := P.fee
  have cov : Γ.card ≤ (Γ \ P.paid).card + P.paid.card := card_le_card_sdiff_add_card
  omega
#print axioms marked_on
#print axioms combine
end Koala6978.Band78A1.MiddleGross6990
