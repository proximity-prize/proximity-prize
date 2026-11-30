import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaTowerDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRooms6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedNativeAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6402HardFactor B6407NativePlace B6407Table4Common B6407Table4K
open B6407NativeLabelAssembly B6407ExteriorNative B6407TerminalResultant
open B6407BetaMarked
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def j0Weight (D : KerD45Data) : ℤ := (D.W_F:ℤ)-5242874

theorem j0_middle_slack (D : KerD45Data) :
    ((D.gj 1).natDegree:ℚ)-2097152+2≤(D.W_F:ℚ)-5242874 := by
  have h := D.natDegree_gj_le 1
  have lo := D.hWF_lo
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at h
  change 5242875≤D.W_F+1 at lo
  have e : (D.gj 1).natDegree+3145724≤D.W_F := by omega
  have e' : ((D.gj 1).natDegree:ℚ)+3145724≤D.W_F := by exact_mod_cast e
  linarith only [e']

theorem j0_native_tax {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy d.D) (hP0 : S.P0=0) (middle : d.D.gj 1≠0) :
    let D := d.D
    27*(J0Ledger.taxDegree D:ℤ) ≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-
      16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D := by
  have budget := low_representative_odd_degree_bound d low geom S hP0 middle
  dsimp only at budget ⊢
  have maxSlack : (min 20971
      (B6401FactorBound.G_val d.D.W_F d.D.k d.D.Az-
        ((d.D.Az.filter fun i => d.D.k i=0).card:ℤ)).toNat:ℤ)≤20971 := by
    exact_mod_cast min_le_left 20971 _
  have ex : (nativeExceptionalTwoSites d.D).card=J0Ledger.exceptionalCount d.D := by
    rw [nativeExceptionalTwoSites_fibre]
    rfl
  have lower := d.D.hWF_lo
  change 5242875≤d.D.W_F+1 at lower
  have w : 5242874≤d.D.W_F := by omega
  rw [ex] at budget
  change 27*(J0Ledger.taxDegree d.D:ℤ)≤_ at budget
  simp only [show wY=1048575 by rfl,Nat.cast_ofNat] at budget
  have ne : d.D.W_F+1-5242875=d.D.W_F-5242874 := by omega
  rw [ne] at budget
  push_cast [Nat.cast_sub w] at budget
  change 27*(J0Ledger.taxDegree d.D:ℤ)≤
    _+16*(J0Ledger.finiteOneCount d.D:ℤ)+16*(J0Ledger.exceptionalCount d.D:ℤ)+20*d.D.n3 at budget
  unfold j0Weight
  linarith only [budget,maxSlack]

theorem j0_signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0=0) (m21 : S.M21≠0) :
    let kd := mkKerD45KData S p0 m21
    1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree=
      5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree ∧
    ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ)=
      S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 := by
  have w := native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
  dsimp only at w ⊢
  rw [natDegree_comp_X_sq,show 2*S.p.natDegree/2=S.p.natDegree by omega,←S.D1_natDegree] at w
  have qI : (q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree := data.degree_wronskian
  have qQ := congrArg (fun x : ℤ => (x:ℚ)) qI
  have qL : (q.natDegree:ℚ)+2*S.D1.natDegree=
      5*(S.p.natDegree:ℚ)+(mkKerD45KData S p0 m21).K1.natDegree+
        (mkKerD45KData S p0 m21).Lam1.natDegree := by exact_mod_cast w.1
  have rL := congrArg (fun x : ℤ => (x:ℚ)) w.2
  have rQ := congrArg (fun x : ℤ => (x:ℚ)) data.degree_rootK
  push_cast at qQ rL rQ
  constructor
  · linarith only [qQ,qL]
  · linarith only [rQ,rL]

theorem native_marked_margin_failure (t n0 n1 n3 E F tax : ℤ)
    (room₁ : 0≤1201747786-3354*n0-3354*n1-3354*E+184*F-4953*tax)
    (room₂ : 0≤1201747787-t-3354*n0-3354*n1-3354*E+184*F-4952*tax)
    (failure : ¬AffinePass t n0 n1 n3 E F tax) :
    -343726864050+1363823*t+3062315*n0+1531030*n1-1548125*n3+19*E+1644*F-169801*tax≤0 := by
  by_contra! positive
  apply failure
  refine ⟨?_,?_,?_⟩
  · linarith only [room₁]
  · linarith only [room₂]
  · unfold affineMargin
    linarith only [positive]

theorem actual_marked_margin_failure {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (S : KerD45Syzygy d.D) (p0 : S.P0=0) (middle : d.D.gj 1≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    let D := d.D
    (-343726864050+1363823*j0Weight D+3062315*(D.n0:ℤ)+1531030*D.n1-1548125*D.n3+
      19*J0Ledger.exceptionalCount D+1644*J0Ledger.finiteOneCount D-169801*J0Ledger.taxDegree D≤0) := by
  let D := d.D
  have c (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  obtain ⟨c0,c1,_,c3⟩ := B6407GateOrdinary.same_counts d c
  have roomHi : j0Weight D≤275668+2*(D.n3:ℤ) := by
    have h : (D.W_F:ℤ)≤5518542+2*(D.n3:ℤ) := by exact_mod_cast low.weightHi
    unfold j0Weight
    omega
  have lower := D.hWF_lo
  change 5242875≤D.W_F+1 at lower
  have w : 5242874≤D.W_F := by omega
  have der : 3*j0Weight D+4*((D.n0:ℤ)+D.n1)<1048576 := by
    have h : 3*(D.W_F-5242874)+4*(D.n0+D.n1)<1048576 := by
      rw [d.weight,c0,c1]
      exact deriv
    have casted := Int.ofNat_lt.mpr h
    push_cast [Nat.cast_sub w] at casted
    exact casted
  have finite : J0Ledger.finiteOneCount D≤D.n1 := by
    unfold J0Ledger.finiteOneCount nativeFiniteOneSites KerD45Data.n1
    exact Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩)
  have tax := j0_native_tax d low geom S p0 middle
  have rooms := native_rectangle_rooms (j0Weight D) D.n0 D.n1 D.n3
    (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)
    ((D.n0:ℤ)+D.n1) (Int.natCast_nonneg _) (by exact_mod_cast finite) rfl tangent alphabet roomHi der tax
  have ex := B6407H16Total.exceptional_eq_native d
  have ff := congrArg Finset.card (native_representative_marker_sites d).1
  change J0Ledger.finiteOneCount D=(finiteOnes f).card at ff
  have fa : ¬AffinePass (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D)
      (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D) := by
    change ¬AffinePass _ _ _ _ _ _ _ at unpaid
    change B6407H16Total.exceptionalCount f=J0Ledger.exceptionalCount D at ex
    unfold j0Weight
    rw [d.weight,c0,c1,c3,←ex,ff]
    exact unpaid
  exact native_marked_margin_failure _ _ _ _ _ _ _ rooms.1 rooms.2 fa


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
