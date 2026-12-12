import ProximityPrize.SubmissionBinaryLower.BandTiltPayment6412
import ProximityPrize.SubmissionBinaryLower.BandTiltBridge6412
import ProximityPrize.SubmissionBinaryLower.BandCollarOpening6411
import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410

namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402MixedDegree (mixed)
open B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407GradedShear B6407ScaledShearPullback B6407ExteriorNative
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
open B6411BandCollar
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000

theorem equals_exceptions {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    B6407H16Total.exceptionalCount f=(B6407LabelAlphabet.exceptions f).card := by
  classical
  have h : (regular f).card+(B6407LabelAlphabet.exceptions f).card=count f.k 2 := by
    have disj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
      rw [Finset.disjoint_left]
      exact fun _ l r => (Finset.mem_filter.mp l).2.2 (Finset.mem_filter.mp r).2.2
    rw [←Finset.card_union_of_disjoint disj]
    unfold count; apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,regular,B6407LabelAlphabet.exceptions,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  unfold B6407H16Total.exceptionalCount
  omega

theorem mid_failure (q : ℕ) (hq : q=1 ∨ q=2) (wf n₀ n₁ n₃ e : ℤ)
    (failed : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up wf n₀ n₁ n₃ e) :
    mid0 wf n₀ n₁ n₃ e≤0 ∨ mid1 wf n₀ n₁ n₃ e≤0 ∨ mid2 wf n₀ n₁ n₃ e≤0 ∨ mid3 wf n₀ n₁ n₃ e≤0 := by
  push Not at failed
  obtain ⟨up,h⟩ := failed
  rcases hq with rfl|rfl <;> cases up
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem upper_failure (q : ℕ) (hq : q=1 ∨ q=2) (wf n₀ n₁ n₃ e : ℤ)
    (failed : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up wf n₀ n₁ n₃ e) :
    upper0 wf n₀ n₁ n₃ e≤0 ∨ upper1 wf n₀ n₁ n₃ e≤0 ∨ upper2 wf n₀ n₁ n₃ e≤0 ∨ upper3 wf n₀ n₁ n₃ e≤0 := by
  push Not at failed
  obtain ⟨up,h⟩ := failed
  rcases hq with rfl|rfl <;> cases up
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem payment_of_p0_zero {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (height : mixed q f.F≤40*q)
    (lo : 5420101≤f.WF) (hi : f.WF≤5528231)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (failMid : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (failUpper : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤32799)
    {z : K} (hz : z∈S) (d : NativeAt f z (P z) (Az z))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) :
    FamilyPayment u₀ u₁ q S P Az (851000000000000000*q) := by
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  obtain ⟨c0,c1,c2,c3⟩ := same_counts d cap
  have f4 := geom.fourth
  unfold B6407GateOrdinary.FourthGate at f4
  have gate : 7*d.D.W_F+2097152+8<8*(d.D.n2+d.D.n3)+23*wY := by simpa only [d.weight,c2,c3] using f4
  have tax := tax_from_profile s p0 gate (fun i => d.orders ▸ cap i)
  rw [nativeExceptionalTwoSites_fibre,stable] at tax
  change 15*(den.natDegree:ℤ)≤14*(d.D.W_F:ℤ)-52428740-11*2097152+
    21*d.D.n0+20*d.D.n1-8*d.D.n3+10*(B6407H16Total.nativeExceptional d.D:ℤ)+
    5*G_val d.D.W_F d.D.k d.D.Az at tax
  rw [d.weight,c0,c1,c3,←B6407H16Total.exceptional_eq_native d,d.orders,d.fitSet] at tax
  have e := equals_exceptions f
  have nforced : (B6407LabelAlphabet.forced f).card=count f.k 3 := rfl
  have n3eq : (three f).card=count f.k 3 := rfl
  have budget := window.charge
  unfold B6407LabelAlphabet.charge at budget
  rw [nforced] at budget
  have cap3 : (three f).card≤21142 := by rw [n3eq]; omega
  have charge : (B6407H16Total.exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤63426 := by omega
  have a := d.D.a_sum_eq_card
  have n := d.D.hAz_card
  have paid3 := B6407GateOrdinary.forced_a3 d cap
  have g := gap_native d.D
  rw [d.weight,d.orders,d.fitSet] at g
  obtain ⟨a0,a1,_,_⟩ := d.D.a_le_n
  rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
  push_cast at g; change 1481627≤d.D.Az.card at n
  have fit : 3*1481627+1048574+G_val f.WF f.k (Az z)-(f.WF:ℤ)≤4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ) := by omega
  rw [←e] at failUpper
  have ep := B6412PureTiltBounds.pass_of_tax hq (by exact_mod_cast lo) (by exact_mod_cast hi)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (gap z hz).1 (gap z hz).2 charge fit tax
    (upper_failure q hq _ _ _ _ _ failUpper)
  have fp := B6412TiltCapture.affine_of_encoded hq _ _ _ _ _ _ ep
  have hfi : (B6407BetaMarked.finiteOnes f false).card=0 := by simp [B6407BetaMarked.finiteOnes]
  apply B6412TiltCapture.payment_of_native_surplus (marks:=false) hq f window height den red cap hi cap3
    S P Az native (fun u h => ⟨(gap u h).1, by have := (gap u h).2; omega⟩)
  apply B6412TiltCapture.surplus_of_affine hq f window.lower hi height cap den red
  simpa only [B6412TiltCapture.AffinePassFor,hfi,Nat.cast_zero] using fp

end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
