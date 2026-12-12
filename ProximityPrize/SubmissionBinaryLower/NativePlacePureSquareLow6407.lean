import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.NativePlaceOriginalResultantSum6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareFinite6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407P0Profile B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401Params B6401FactorBound B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem native_all_exceptional_count (D : KerD45Data) :
    (exceptionalSites D).card≤(nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3 := by
  let nonTwo := (Finset.univ : Finset I).filter fun i => ¬D.k i=2
  have sub : exceptionalSites D\nativeExceptionalTwoSites D⊆nonTwo := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => b (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h,(Finset.mem_filter.mp a).2⟩)⟩
  have h := (Finset.card_le_card_sdiff_add_card (s:=exceptionalSites D)
    (t:=nativeExceptionalTwoSites D))
  have cnt := Finset.card_le_card sub
  have part := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset I)) (fun i => D.k i=2)
  have n := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at n
  rw [Finset.card_univ,BinaryIRSProfile.card_index] at part
  have eq : ((Finset.univ : Finset I).filter fun i => D.k i=2).card=D.n2 := by
    unfold n2
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  rw [eq] at part
  change D.n2+nonTwo.card=2097152 at part
  omega


private theorem tax_from_orders (tax wf ex E n0 n1 n2 n3 u1 u2 u3 gap origin : ℤ)
    (bound : 15*tax+origin≤9*wf-26214370+5*(wf-5242874)+10*ex+5*gap)
    (orders : origin+3*u1+5*u2+5*u3=4*n1+16*n2+34*n3)
    (exterior : ex≤E+n0+n1+n3) :
    15*tax≤9*wf-26214370+5*(wf-5242874)+10*(E+n0+n1+n3)+5*gap-
      4*n1-16*n2-34*n3+3*u1+5*u2+5*u3 := by omega

set_option maxHeartbeats 500000 in
/-- The 15-fold tax estimate in the exact signed native profile variables. -/
theorem native_pure_square_tax {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (high : 7*D.W_F+2097152+8<8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874)) (small : ∀ i,D.k i≤3) :
    15*((denominator (D.gj 2)).natDegree:ℤ)≤
      9*(D.W_F:ℤ)-26214370+5*((D.W_F:ℤ)-5242874)+
        10*((nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3:ℕ)+
        5*(G_val D.W_F D.k D.Az-D.a0)-4*D.n1-16*D.n2-34*D.n3+
        3*S.n1U+5*S.n2U+5*S.n3U := by
  obtain ⟨κ,_,_,gate⟩ := hasse_zero_of_high_sites_with_coefficient S (native_hasse_budget_of_profile S high)
  have h := exterior_content_denominator_signed_bound S p0 κ gate
  have o := native_original_resultant_sum_small S small
  have ex := native_all_exceptional_count D
  have base := D.hWF_lo
  change 5242875≤D.W_F+1 at base
  have gap := gap_native D
  have fit := D.a1_3a2_5a3_le
  change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at fit
  have nn : 0≤G_val D.W_F D.k D.Az-(D.a0:ℤ) := by rw [gap]; push_cast; omega
  have a0 : (D.Az.filter fun i => D.k i=0).card=D.a0 := by unfold a0; rfl
  rw [a0] at h
  have hs : (15*((denominator (D.gj 2)).natDegree:ℤ))+(∑ i : I,originalOrder S i :ℕ) ≤
      (9*D.W_F-25*wY+5:ℕ)+5*(D.W_F-5242874:ℕ)+10*(exceptionalSites D).card+
        5*((G_val D.W_F D.k D.Az-D.a0).toNat:ℕ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg nn] at hs
  simp only [show wY=1048575 from rfl,show (25*1048575:ℕ)=26214375 by decide] at hs
  have lower1 : 26214375≤9*D.W_F := by omega
  have lower2 : 5242874≤D.W_F := by omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub lower1,Nat.cast_sub lower2,Nat.cast_ofNat] at hs
  have oz := congrArg (fun n : ℕ => (n:ℤ)) o
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at oz
  have ez := Int.ofNat_le.mpr ex
  simp only [Nat.cast_add] at ez
  simp only [Nat.cast_add]
  exact tax_from_orders _ _ _ _ _ _ _ _ _ _ _ _ _ (by linarith only [hs]) oz ez

/-- The genuine pure-square branch at a low representative supplies the
finite-place charge and all actual square-root inputs to the Table 4B rows. -/
theorem low_representative_pure_square_rows {u₀ u₁ : I→K} {seedPower : ℕ} {f : Model u₀ u₁ seedPower}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : LowRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy native.D) (p0 : S.P0=0) (bn : native.D.gj 1≠0)
    (flat : rationalDerivative (nativeBetaCoefficient native.D)=0) :
    let D := native.D
    ∃ p q r : K[X], ∃ data : NativePureSquareData S p q r,
      q≠0 ∧ S.M21≠0 ∧ p^2=(D.gj 2*D.gj 0).derivative ∧
      q^2=(D.gj 2*D.gj 1).derivative ∧ r^2=(D.gj 1*D.gj 0).derivative ∧
      2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 ∧
      3*((D.gj 2).natDegree:ℤ)≤10*spatialDegree data.rootK+
        9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
  obtain ⟨hi,width⟩ := native_representative_beta_gates native low geometry
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn width
  obtain ⟨data⟩ := native_pure_square_data S p0 hi p q r qn p2 q2 r2 flat
  exact ⟨p,q,r,data,qn,native_M21_nonzero_of_middle S bn width,p2,q2,r2,data.q_degree bn qn,
    data.finite_degree_bound bn qn p2 q2 r2 low.orderCap native.primitiveFibre⟩

theorem native_pure_square_derivative_gate {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : GeometricRepresentative native) (gate : B6407SmallGateOrdinary.DerivativeGate f) :
    3*(native.D.W_F-5242874)+4*(native.D.n0+native.D.n1)<1048576 := by
  obtain ⟨e0,e1,_,_⟩ := B6407GateOrdinary.same_counts native (native.orders ▸ low.orderCap)
  rw [native.weight,e0,e1]
  exact gate


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
