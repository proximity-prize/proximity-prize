import ProximityPrize.SubmissionBinaryLower.PureTiltBreaker6419
import ProximityPrize.SubmissionBinaryLower.BandTiltBridge6412
import ProximityPrize.SubmissionBinaryLower.BandCollarOpening6411
import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407

namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402MixedDegree (mixed)
open B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407GradedShear B6407ScaledShearPullback B6407ExteriorNative B6407P0Profile B6407ZeroMiddle
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count same_counts)
open B6411BandCollar
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem width_gate_of_plane (wf n0 n1 : ℕ)
    (h : (wf - 5242874) + 2 * (n0 + n1) < 433774) :
    wf + 1 - 5 * 1048575 + 2 * (n0 + n1) < 433774 := by
  simpa only [show 5 * 1048575 = 5242874 + 1 by decide, Nat.add_sub_add_right] using h

private theorem high_card {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T
    · simp only [hi,true_and]; omega
    · simp only [hi,false_and,or_self]
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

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
    (lo : 5397001≤f.WF) (hi : f.WF≤5535838)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (failMid : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (failUpper : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤34999)
    {z : K} (hz : z∈S) (d : NativeAt f z (P z) (Az z))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) :
    FamilyPayment u₀ u₁ q S P Az (130000000000000000*q) := by
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have capD (i : I) : d.D.k i≤3 := d.orders ▸ cap i
  obtain ⟨c0,c1,c2,c3⟩ := same_counts d cap
  have e := equals_exceptions f
  have nforced : (B6407LabelAlphabet.forced f).card=count f.k 3 := rfl
  have n3eq : (three f).card=count f.k 3 := rfl
  have budget := window.charge
  unfold B6407LabelAlphabet.charge at budget
  rw [nforced] at budget
  have cap3 : (three f).card≤25000 := by rw [n3eq]; omega
  have charge : (B6407H16Total.exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤75001 := by omega
  have a := d.D.a_sum_eq_card
  have n := d.D.hAz_card
  have paid3 := B6407GateOrdinary.forced_a3 d cap
  have g := gap_native d.D
  rw [d.weight,d.orders,d.fitSet] at g
  obtain ⟨a0,a1,_,_⟩ := d.D.a_le_n
  rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
  push_cast at g; change 1481386≤d.D.Az.card at n
  have fit : 3*1481386+1048574+G_val f.WF f.k (Az z)-(f.WF:ℤ)≤4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ) := by omega
  rw [←e] at failUpper
  have ufail := upper_failure q hq _ _ _ _ _ failUpper
  have ep : B6412PureTiltBounds.encodedPass q f.WF (count f.k 0) (count f.k 1) (count f.k 3)
      (B6407H16Total.exceptionalCount f) den.natDegree := by
    by_cases h4 : 7*d.D.W_F+2097152+8<8*(d.D.n2+d.D.n3)+23*wY
    · by_cases mid : d.D.gj 1=0
      · have card : ((Finset.univ : Finset I).filter fun i => 2≤d.D.k i).card=d.D.n2+d.D.n3 := by
          unfold KerD45Data.n2 KerD45Data.n3
          exact high_card Finset.univ d.D.k
        have wf : 5*wY≤d.D.W_F+1 := d.D.hWF_lo
        have room : 2097152+wY≤d.D.W_F+2 :=
          (by decide : 2097152+wY≤5*wY).trans (wf.trans (Nat.le_succ _))
        have hbudget : 2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<4*((Finset.univ : Finset I).filter fun i => 2≤d.D.k i).card := by
          rw [card]; clear * - h4 wf room; omega
        obtain ⟨κ,rel,kill⟩ := native_operator_zero d.D mid hbudget
        have ztax := zero_middle_mixed_simple_root_budget d.D mid capD κ rel kill
        rw [stable] at ztax
        have dg2 := d.D.natDegree_gj_le 2
        have dlo := d.D.hWF_lo
        change (d.D.gj 2).natDegree ≤ d.D.W_F+1-5242875 at dg2
        change 5242875 ≤ d.D.W_F+1 at dlo
        have hmin : min (nativeFiniteOneSites d.D).card d.D.a1 ≤ d.D.n1 := (Nat.min_le_right _ _).trans d.D.a_le_n.2.1
        rw [d.weight,c0,c3,d.orders,d.fitSet] at ztax
        rw [d.weight] at dg2 dlo
        rw [c1] at hmin
        have ztax' : 3*(den.natDegree:ℤ) ≤ (f.WF:ℤ)-5242874+2*(G_val f.WF f.k (Az z)+(count f.k 0:ℤ)+(count f.k 1:ℤ)+(count f.k 3:ℤ)) := by
          have ha0 : (0:ℤ) ≤ d.D.a0 := Int.natCast_nonneg _
          have hminZ : ((min (nativeFiniteOneSites d.D).card d.D.a1 : ℕ) : ℤ) ≤ (count f.k 1 : ℤ) := by exact_mod_cast hmin
          have dg2Z : ((d.D.gj 2).natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := by clear * - dg2 dlo; omega
          linarith only [ztax, ha0, hminZ, dg2Z]
        exact B6412PureTiltBounds.pass_of_zero_middle_tax hq (by exact_mod_cast lo) (by exact_mod_cast hi)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (gap z hz).1 (gap z hz).2 charge fit ztax' ufail
      · have widthGate : d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<433774 := by
          rw [d.weight,c0,c1,show wY = 1048575 from rfl]
          exact width_gate_of_plane _ _ _ geom.plane
        have gpos : 0 ≤ G_val d.D.W_F d.D.k d.D.Az := by
          rw [d.weight,d.orders,d.fitSet]; have hg := (gap z hz).1; clear * - hg; omega
        let sl : ℕ := (G_val d.D.W_F d.D.k d.D.Az).toNat
        have hSlack : d.D.W_F-wY+1-fitLoad d.D ≤ sl := by
          have fx := fit_slack_le_signed_gap d.D
          have ha0 : (0:ℤ) ≤ ((d.D.Az.filter (fun i => d.D.k i=0)).card : ℤ) := Int.natCast_nonneg _
          exact fx.trans (Int.toNat_le_toNat (by linarith only [ha0]))
        have f4 := geom.fourth
        unfold B6407GateOrdinary.FourthGate at f4
        have gate : 7*d.D.W_F+2097152+8<8*(d.D.n2+2*d.D.n3)+23*wY := by simpa only [d.weight,c2,c3] using f4
        have otax := native_zero_P0_profile_odd_bound s p0 mid capD (fun i _ => d.primitiveFibre i) gate widthGate sl hSlack
        rw [nativeExceptionalTwoSites_fibre,stable] at otax
        have hexN : ({i : I | d.D.k i = 2 ∧ d.D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0} : Finset I).card =
            B6407H16Total.nativeExceptional d.D := rfl
        have hf1 : (nativeFiniteOneSites d.D).card ≤ d.D.n1 := by
          unfold nativeFiniteOneSites KerD45Data.n1
          exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
        have hsl : (sl : ℤ) = G_val d.D.W_F d.D.k d.D.Az := Int.toNat_of_nonneg gpos
        rw [hsl, hexN, ←B6407H16Total.exceptional_eq_native d, d.weight, c0, c1, c3, d.orders, d.fitSet] at otax
        rw [c1] at hf1
        have otax' : 27*(den.natDegree:ℤ) ≤
            25*(f.WF:ℤ)-135266202+42*(count f.k 0:ℤ)+32*(count f.k 1:ℤ)-16*(count f.k 3:ℤ)+
            16*(B6407H16Total.exceptionalCount f:ℤ)+10*G_val f.WF f.k (Az z) := by
          have hf1Z : ((nativeFiniteOneSites d.D).card : ℤ) ≤ (count f.k 1 : ℤ) := by exact_mod_cast hf1
          have hsub : ((f.WF + 1 - 5 * wY : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by
            rw [show wY = 1048575 from rfl]; clear * - lo; omega
          have hwZ : ((wY : ℕ) : ℤ) = 1048575 := rfl
          rw [hsub, hwZ] at otax
          linarith only [otax, hf1Z]
        exact B6412PureTiltBounds.pass_of_odd_tax hq (by exact_mod_cast lo) (by exact_mod_cast hi)
          (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (gap z hz).1 (gap z hz).2 charge fit otax' ufail
    · have f4 := geom.fourth
      unfold B6407GateOrdinary.FourthGate at f4
      have gate : 7*d.D.W_F+2097152+8<8*(d.D.n2+2*d.D.n3)+23*wY := by simpa only [d.weight,c2,c3] using f4
      have tax := tax_from_profile s p0 gate capD
      rw [nativeExceptionalTwoSites_fibre,stable] at tax
      change 15*(den.natDegree:ℤ)≤14*(d.D.W_F:ℤ)-52428740-11*2097152+
        21*d.D.n0+20*d.D.n1-8*d.D.n3+10*(B6407H16Total.nativeExceptional d.D:ℤ)+
        5*G_val d.D.W_F d.D.k d.D.Az at tax
      have hsum := d.D.n_sum_eq_N
      change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at hsum
      have notH4 : 38797281 ≤ 7*(f.WF:ℤ)+8*((count f.k 0:ℤ)+(count f.k 1:ℤ)) := by
        rw [d.weight, show wY = 1048575 from rfl] at h4
        rw [c0,c1] at hsum
        clear * - h4 hsum; omega
      rw [d.weight,c0,c1,c3,←B6407H16Total.exceptional_eq_native d,d.orders,d.fitSet] at tax
      exact B6412PureTiltBounds.pass_of_not_h4_tax hq (by exact_mod_cast lo) (by exact_mod_cast hi)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (gap z hz).1 (gap z hz).2 charge fit tax notH4 ufail
  have fp := B6419PureTiltBreaker.affine_of_encoded hq _ _ _ _ _ _ ep
  have hfi : (B6407BetaMarked.finiteOnes f false).card=0 := by simp [B6407BetaMarked.finiteOnes]
  apply B6419PureTiltBreaker.payment_of_native_surplus (marks:=false) hq f window height den red cap hi cap3
    S P Az native (fun u h => ⟨(gap u h).1, by have := (gap u h).2; omega⟩)
  apply B6419PureTiltBreaker.surplus_of_affine hq f window.lower hi height cap den red
  simpa only [B6419PureTiltBreaker.AffinePassFor,hfi,Nat.cast_zero] using fp

end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
