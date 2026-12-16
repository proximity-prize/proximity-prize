import ProximityPrize.SubmissionLower.TierAxis6990
import ProximityPrize.SubmissionLower.MiddleAssembly6990
import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.MasterBridge6978

/-!
Merge the regular terminal packet and the exception pieces without debiting
their degree and seed bounds. The pointwise projected-factor witness survives
union. Adapted from gunjoh001's Apache-2.0 NormalPiece and JointProjection,
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e, with math_7_gross.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleGross6990
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active dot mass mass_mono sectionDegree sum_union_le)
open K1_14_2_2_2_1 (jetDegree)
open K1_14_3 (Surface Parent)
open K1_14_4 (seedDegree)
open Lower6960.Far6978RescueGeometry (Model Family word OnSurface)
open Research6966.TerminalBanks (Pass)
open Research6969.JointProjection (Product exists_product measures)
open WideData (terminalShape)
open WideRows6990 (Rows Initial history)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def AxisWitness (q : Surface) : Prop :=
  ∃ H : Equation, H ≠ 0 ∧ Polynomial.C H ∈ q.asIdeal ∧ KoalaRect.axisDegree H 1 ≤ 4559

structure Piece (F : Family M Γ) (Crt : CRTLift D) (T : Finset K) (fee eCap vCap : ℕ) where
  paid : Finset K
  parents : Finset Surface
  src : Finset (Ideal Ambient)
  payment : paid.card ≤ fee
  active : ∀ J ∈ src, Active J
  mass0 : mass src 0 ≤ eCap
  mass1 : mass src 1 ≤ vCap
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, Pass Crt (word M) 179526 terminalShape q
  origin : ∀ q ∈ parents, ∃ J ∈ src, q.asIdeal = J.comap toJet
  axes : ∀ q ∈ parents, AxisWitness q
  cover : ∀ z ∈ T, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

def Piece.of_card {T : Finset K} {fee : ℕ} (payment : T.card ≤ fee) :
    Piece F Crt T fee 0 0 where
  paid := T
  parents := ∅
  src := ∅
  payment := payment
  active := by simp
  mass0 := by simp [mass]
  mass1 := by simp [mass]
  geo := by simp
  terminal := by simp
  origin := by simp
  axes := by simp
  cover := fun _ mem => Or.inl mem

def Piece.union {T U : Finset K} {a b e f v w : ℕ}
    (P : Piece F Crt T a e v) (Q : Piece F Crt U b f w) :
    Piece F Crt (T ∪ U) (a+b) (e+f) (v+w) where
  paid := P.paid ∪ Q.paid
  parents := P.parents ∪ Q.parents
  src := P.src ∪ Q.src
  payment := (card_union_le _ _).trans (Nat.add_le_add P.payment Q.payment)
  active := fun J mem => (mem_union.mp mem).elim (P.active J) (Q.active J)
  mass0 := (sum_union_le (fun J => sectionDegree J 0) P.src Q.src).trans
    (Nat.add_le_add P.mass0 Q.mass0)
  mass1 := (sum_union_le (fun J => sectionDegree J 1) P.src Q.src).trans
    (Nat.add_le_add P.mass1 Q.mass1)
  geo := fun q mem => (mem_union.mp mem).elim (P.geo q) (Q.geo q)
  terminal := fun q mem => (mem_union.mp mem).elim (P.terminal q) (Q.terminal q)
  origin := fun q mem => (mem_union.mp mem).elim
    (fun h => let ⟨J,hJ,e⟩ := P.origin q h; ⟨J,mem_union_left _ hJ,e⟩)
    (fun h => let ⟨J,hJ,e⟩ := Q.origin q h; ⟨J,mem_union_right _ hJ,e⟩)
  axes := fun q mem => (mem_union.mp mem).elim (P.axes q) (Q.axes q)
  cover := fun z mem => (mem_union.mp mem).elim
    (fun h => (P.cover z h).imp (mem_union_left _) (fun ⟨q,hq,on⟩ => ⟨q,mem_union_left _ hq,on⟩))
    (fun h => (Q.cover z h).imp (mem_union_right _) (fun ⟨q,hq,on⟩ => ⟨q,mem_union_right _ hq,on⟩))

def Piece.restrict {T U : Finset K} {a e v : ℕ} (P : Piece F Crt T a e v)
    (sub : U ⊆ T) : Piece F Crt U a e v where
  paid := P.paid
  parents := P.parents
  src := P.src
  payment := P.payment
  active := P.active
  mass0 := P.mass0
  mass1 := P.mass1
  geo := P.geo
  terminal := P.terminal
  origin := P.origin
  axes := P.axes
  cover := fun z mem => P.cover z (sub mem)

theorem axis_of_project {S : Finset Surface} {H : Equation} (project : Product S H)
    (bound : KoalaRect.axisDegree H 1 ≤ 4559) : ∀ q ∈ S, AxisWitness q := by
  rcases project with yes | ⟨rfl,rfl⟩
  · exact fun q mem => ⟨H,yes.primitive.ne_zero,yes.vanishes q mem,bound⟩
  · simp

/-- Construct directional witnesses from a rescue's projected seed limit. -/
theorem axes_of_seed {S : Finset Surface} {src : Finset (Ideal Ambient)}
    (geo : ∀ q ∈ S, Parent q)
    (active : ∀ J ∈ src, Active J)
    (origin : ∀ q ∈ S, ∃ J ∈ src, q.asIdeal = J.comap toJet)
    (bound : mass src 1 ≤ 4559) : ∀ q ∈ S, AxisWitness q := by
  obtain ⟨H,h⟩ := exists_product S geo
  exact axis_of_project h ((Koala6978.ShaveS2Core.axisDegree_le_seedDegree H 1).trans
    ((measures h src active origin).2.trans bound))

abbrev regularFee : ℕ := 74990107352166049 + MiddleTickets6990.historyBill

private def regularPaid (ini : Initial R) : Finset K :=
  R.fixedMarks ∪ (MiddleOverhead6990.contentMarks ini ∪ (MiddleOverhead6990.seedMarks ini ∪
    (MiddleOverhead6990.ordinateMarks ini ∪ MiddleAssembly6990.lostMarks ini)))

theorem regular_piece_of (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (cap : Fin 25 → Fin 4 → ℕ) {cash : ℕ}
    (invoice : (MiddleAssembly6990.lostMarks ini).card ≤
      72200627089226061 + ∑ i : Fin 25, dot (MiddleTickets6990.extraCredit i) (cap i))
    (fund : 74990107352166049 + (∑ i : Fin 25, dot (MiddleTickets6990.extraCredit i) (cap i)) ≤ cash) :
    Nonempty (Piece F Crt R.marks cash 309 9113) := by
  obtain ⟨S,geom,src,covered⟩ := ini.terminal_surfaces
  have geo (q : Surface) (mem : q ∈ S) := (geom q mem).1
  have act (J : Ideal Ambient) (mem : J ∈ ini.final) := (MiddlePacket6990.final_geometry ini mem).1
  have pay : (regularPaid ini).card ≤ cash := by
    have first := MiddleOverhead6990.fixed_count R hi
    have second := MiddleOverhead6990.content_count ini
    have third := MiddleOverhead6990.seed_count ini
    have fourth := MiddleOverhead6990.ordinate_count ini
    unfold regularPaid
    have w1 := card_union_le R.fixedMarks (MiddleOverhead6990.contentMarks ini ∪
      (MiddleOverhead6990.seedMarks ini ∪ (MiddleOverhead6990.ordinateMarks ini ∪ MiddleAssembly6990.lostMarks ini)))
    have w2 := card_union_le (MiddleOverhead6990.contentMarks ini)
      (MiddleOverhead6990.seedMarks ini ∪ (MiddleOverhead6990.ordinateMarks ini ∪ MiddleAssembly6990.lostMarks ini))
    have w3 := card_union_le (MiddleOverhead6990.seedMarks ini)
      (MiddleOverhead6990.ordinateMarks ini ∪ MiddleAssembly6990.lostMarks ini)
    have w4 := card_union_le (MiddleOverhead6990.ordinateMarks ini) (MiddleAssembly6990.lostMarks ini)
    omega
  have axes : ∀ q ∈ S, AxisWitness q := by
    obtain ⟨H,h⟩ := exists_product S geo
    rcases h with project | ⟨rfl,rfl⟩
    · apply axis_of_project (Or.inl project)
      refine (Koala6978.ShaveS2Core.projected_axisDegree_le 1 project ini.final
        (MiddlePacket6990.final_axis_finite ini 1) src).trans ?_
      exact R.axis_tier 1 lo hi (fun J mem => (MiddlePacket6990.final_axis_pass ini mem 1).2.2.2)
        (R.fixedFree (.inr 1))
        (fun J mem => let h := MiddlePacket6990.final_geometry ini mem; ⟨h.1,h.2.1⟩)
        (fun J mem => (MiddlePacket6990.final_geometry ini mem).2.2.2.1 (.inr 1))
        (fun J mem => (MiddlePacket6990.final_axis_pass ini mem 1).2.2.1)
        (fun J mem => (MiddlePacket6990.final_axis_pass ini mem 1).1.1)
        (fun J mem => (MiddlePacket6990.final_axis_pass ini mem 1).2.1)
    · simp
  have h1 : mass ini.final 1 ≤ 9113 :=
    (mass_mono (filter_subset _ _) 1).trans ((ini.history_bound lo hi 24 (by decide) 1).trans (by decide +kernel))
  refine ⟨⟨regularPaid ini,S,ini.final,pay,act,ini.final_degree lo hi,h1,geo,
    fun q mem => (geom q mem).2,src,axes,?_⟩⟩
  intro z hz
  rcases MiddleAssembly6990.cover ini z (mem_filter.mp hz).1 with paid | live
  · exact Or.inl ((mem_union.mp paid).resolve_left (fun out => (mem_sdiff.mp out).2 hz))
  · exact Or.inr (covered z live)

theorem regular_piece (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Nonempty (Piece F Crt R.marks regularFee 309 9113) := by
  apply regular_piece_of ini lo hi history
  · have b := MiddleAssembly6990.loss_invoice ini lo hi safe res
    rw [MiddleTickets6990.bill_history]
    omega
  · rw [MiddleTickets6990.bill_history]

structure Packet (F : Family M Γ) (Crt : CRTLift D) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : Product parents projected
  fee : paid.card ≤ 149400000000000000
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, Pass Crt (word M) 179526 terminalShape q
  degree : projected.natDegree ≤ 3000
  seed : seedDegree projected ≤ 60000
  axes : ∀ q ∈ parents, AxisWitness q
  cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

theorem merge (R : Rows F Crt) {base fee e v : ℕ}
    (regular : Piece F Crt R.marks base 309 9113)
    (rescues : Piece F Crt (MiddleAssembly6990.exceptionalMarks R) fee e v)
    (cheap : base + fee ≤ 149400000000000000) (grade : 309+e ≤ 3000) (seed : 9113+v ≤ 60000) :
    Nonempty (Packet F Crt) := by
  have U : Γ ⊆ R.marks ∪ MiddleAssembly6990.exceptionalMarks R := by
    intro z hz
    by_cases good : z ∈ R.marks
    · exact mem_union_left _ good
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,good⟩)
  let merged := (regular.union rescues).restrict U
  obtain ⟨H,h⟩ := exists_product merged.parents merged.geo
  obtain ⟨d,s⟩ := measures h merged.src merged.active merged.origin
  exact ⟨⟨merged.paid,merged.parents,H,h,merged.payment.trans cheap,merged.geo,merged.terminal,
    d.trans (merged.mass0.trans grade),s.trans (merged.mass1.trans seed),merged.axes,merged.cover⟩⟩

theorem build (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) {fee e v : ℕ}
    (rescues : Piece F Crt (MiddleAssembly6990.exceptionalMarks R) fee e v)
    (cheap : regularFee + fee ≤ 149400000000000000) (grade : 309+e ≤ 3000) (seed : 9113+v ≤ 60000) :
    Nonempty (Packet F Crt) := by
  obtain ⟨P⟩ := regular_piece ini lo hi safe res
  exact merge R P rescues cheap grade seed

/-- The true protocol window follows once the exceptional piece and the
    remaining terminal count have both been discharged. -/
theorem window_of (rescue : ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
      {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
      (R : Rows F Crt),
    2390 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2619 →
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) →
      (∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) →
      Nonempty (Piece F Crt (MiddleAssembly6990.exceptionalMarks R)
        (149400000000000000 - regularFee) 2691 50887))
    (finish : ∀ {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
      {F : Family M Γ} {D : PoleData M.overhead.toNat} (Crt : CRTLift D),
    2390 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2619 →
      Packet F Crt → Γ.card ≤ 274758629620597812) :
    Koala6978.Closing.WindowBound 2390 2619 274758629620597812 := by
  intro u del M Γ F lo hi
  have low : 2390 ≤ M.overhead.toNat := by omega
  have high : M.overhead.toNat ≤ 2619 := by omega
  obtain ⟨D,⟨Crt⟩,safe,res⟩ := Lower6960.Far6978PoleChart.of_family M F
  obtain ⟨R⟩ := WideRows6990.exists_rows F Crt low high safe res
  obtain ⟨ini⟩ := R.initial_cover low high safe res
  obtain ⟨outside⟩ := rescue R low high safe res
  obtain ⟨packet⟩ := build ini low high safe res outside (by decide) (by decide) (by decide)
  exact finish Crt low high packet

#print axioms regular_piece
#print axioms build
#print axioms window_of

end
end Koala6978.Band78A1.MiddleGross6990
