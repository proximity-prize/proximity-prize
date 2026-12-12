import ProximityPrize.SubmissionBinaryLower.H16OldJointUnion6412
import ProximityPrize.SubmissionBinaryLower.H16JointAt6412
import ProximityPrize.SubmissionBinaryLower.BandFullPositive6411
import ProximityPrize.SubmissionBinaryLower.BandFullFrontier6411
import ProximityPrize.SubmissionBinaryLower.BandRemainingNative6411
namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
open B6407NativeLabelAssembly B6407SmallGateOrdinary B6411BandCollar
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

def Mid {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ∀ up : Bool,
  0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1) (count f.k 3)
    (B6407LabelAlphabet.exceptions f).card
def Upper {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ∀ up : Bool,
  0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1) (count f.k 3)
    (B6407LabelAlphabet.exceptions f).card

private theorem native_fit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) :
    3*1481627+1048574+G_val f.WF f.k Az-(f.WF:ℤ)≤4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ) := by
  obtain ⟨c0,c1,_,c3⟩ := same_counts d cap
  have a := d.D.a_sum_eq_card
  have n := d.D.hAz_card
  have paid3 := B6407GateOrdinary.forced_a3 d cap
  have g := gap_native d.D
  rw [d.weight,d.orders,d.fitSet] at g
  obtain ⟨a0,a1,_,_⟩ := d.D.a_le_n
  rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
  push_cast at g; change 1481627≤d.D.Az.card at n; omega

theorem payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5420101≤f.WF) (seed : wYZ q f.F≤1902) (ht : mixed q f.F<40*q)
    (chg : B6407LabelAlphabet.charge f≤63426)
    (fm : ¬(f.WF≤5528231 ∧ Mid f)) (fu : ¬Upper f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤32799)
    (jointFail : f.WF≤5540540 → B6412JointH16Total.Failed f ∧ B6407H16Total.Failed f)
    (gapNarrow : f.WF≤5470000 → ∀ z∈S, G_val f.WF f.k (Az z)≤26999) :
    FamilyPayment u₀ u₁ q S P Az (851000000000000000*q) := by
  classical
  by_cases nonempty : S.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨w⟩ := native z hz
    have cap (i : I) : f.k i≤3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have ex := equals_exceptions f
    have f3 : (B6407LabelAlphabet.forced f).card=count f.k 3 := rfl
    have c0 : 0≤(count f.k 0:ℤ) := Int.natCast_nonneg _
    have c1 : 0≤(count f.k 1:ℤ) := Int.natCast_nonneg _
    have c3 : 0≤(count f.k 3:ℤ) := Int.natCast_nonneg _
    have ce : 0≤((B6407LabelAlphabet.exceptions f).card:ℤ) := Int.natCast_nonneg _
    have charge := chg
    unfold B6407LabelAlphabet.charge at charge
    rw [f3] at charge
    have ch : ((B6407LabelAlphabet.exceptions f).card:ℤ)+3*(count f.k 3:ℤ)≤63426 := by omega
    have fitw := native_fit w cap
    have upper := upper_failure q hq _ _ _ _ _ fu
    have hiZ := weight_of_upper_failure c0 c1 c3 ce (gap z hz).1 fitw upper
    have hi : f.WF≤5528231 := by omega
    have notMid : ¬Mid f := fun h => fm ⟨hi,h⟩
    have mid := mid_failure q hq _ _ _ _ _ notMid
    have frontier := full_frontier_of_failed (by exact_mod_cast (show 5420001 ≤ f.WF by omega)) hiZ c0 c1 c3 ce (gap z hz).1 (gap z hz).2 ch fitw mid upper
    have pair : count f.k 0+count f.k 1≤68488 := by exact_mod_cast frontier.1
    have corr : 7*f.WF+8*(count f.k 0+count f.k 1)<38797281 := by exact_mod_cast frontier.2
    let r (z : K) (hz : z∈S) := Classical.choice (native z hz)
    have deg (z : K) (hz : z∈S) : (P z).natDegree≤wY := (r z hz).message ▸ (r z hz).D.hPdeg
    have many (z : K) (hz : z∈S) : B6407HybridP64.A≤(Az z).card := (r z hz).fitSet ▸ (r z hz).D.hAz_card
    have fit (z : K) (hz : z∈S) (i : I) (h : i∈Az z) :
        (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i := by
      rw [←(r z hz).message,←(r z hz).received i]
      exact ((r z hz).fullFits i).mp ((r z hz).fitSet.symm ▸ h)
    rcases B6411BandCollarOpening.paid_or_geometric_representative hq f lo hi seed ht (by omega) pair corr S P Az native deg many fit gap with paid|⟨window,geom,der,plane,_,_⟩
    · obtain ⟨E,k,ps,cs,hp,hc,ht,hb⟩ := paid
      exact ⟨E,k,ps,cs,hp,hc,ht,by omega⟩
    rcases B6411RemainingBand.residue hq f window ht.le lo hi geom notMid fu S P Az native gap with paid|⟨z,hz,d,s,den,_,pn,red,stable⟩
    · exact paid
    obtain ⟨b0,b1,b2,b3⟩ := same_counts d cap
    have failed := jointFail (by omega)
    have unpaid := B6407H16Total.failed_at_native_wide6412 d cap failed.2
    have small := payment_of_p0_nonzero hq f window lo hi geom notMid fu S P Az native gap hz d den red stable s pn der plane unpaid (B6412JointAt.failed_at_native d cap failed.1) gapNarrow
    obtain ⟨E,k,ps,cs,hp,hc,ht,hb⟩ := small
    exact ⟨E,k,ps,cs,hp,hc,ht,by omega⟩
  · have e : S=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,by simp [e]⟩
end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
