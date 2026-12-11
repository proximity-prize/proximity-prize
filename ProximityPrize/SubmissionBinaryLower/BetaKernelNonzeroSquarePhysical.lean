import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquareRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroBoundRows
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4NonK B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open B6407IntFarkas
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open NonzeroFields

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] pointA

noncomputable def physicalBase {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) : ℕ→ℚ
  | 1 => D.W_F
  | 2 => (D.W_F:ℚ)-5242874
  | 3 => (D.n0:ℚ)+D.n1
  | 4 => D.n0
  | 5 => D.n1
  | 6 => D.n3
  | 7 => B6407H16Total.nativeExceptional D
  | 8 => (D.gj 2).natDegree
  | 9 => ((D.gj 1).natDegree:ℚ)-2097152
  | 10 => q.natDegree
  | 11 => (S.R.natDegree:ℚ)-2*S.p.natDegree
  | 12 => max 0 ((spatialDegree (planeValue S):ℚ)-1048575)
  | 13 => spatialDegree d.determinant
  | 14 => spatialDegree d.T
  | 15 => nativeSquarePolarMass d
  | 16 => S.P0.natDegree
  | 17 => S.Q2.natDegree
  | _ => 0

private theorem rat_nonneg {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
private theorem rat_pos {a : ℤ} (h : (0:ℚ)<a) : 0<a := by exact_mod_cast h

theorem total_failure {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 1=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (e : x 7=exc)
    (unpaid : ¬B6407H16Total.EncodedPass wf n₀ n₁ n₃ exc) : PriceFailure x := by
  by_contra h
  apply unpaid
  unfold PriceFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate33 at h₁
  unfold Predicate38 at h₂
  unfold Predicate39 at h₃
  unfold Predicate40 at h₄
  unfold Predicate41 at h₅
  unfold Predicate42 at h₆
  rw [a,b,c,e] at h₁
  rw [w,a,b,c,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₂]
  · intro q hq u
    apply rat_pos
    rcases hq with rfl|rfl <;> cases u <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast
    · linarith only [lt_of_not_ge h₃]
    · linarith only [lt_of_not_ge h₄]
    · linarith only [lt_of_not_ge h₅]
    · linarith only [lt_of_not_ge h₆]

theorem native_alphabet_charge {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az)
    (low : LowRepresentative n) (window : ResidualWindow f) :
    B6407H16Total.nativeExceptional n.D+3*n.D.n3≤44620 := by
  have e : B6407H16Total.nativeExceptional n.D=(B6407LabelAlphabet.exceptions f).card := by
    unfold B6407H16Total.nativeExceptional B6407LabelAlphabet.exceptions
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,n.orders,n.slopeFibre]
  have a : n.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←n.orders]
    have cap := low.orderCap i
    omega
  have ch := window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega

theorem native_plane6410 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : LowRepresentative native)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433453) :
    native.D.W_F + 1 - 5 * wY + 2 * (native.D.n0 + native.D.n1) < 433453 := by
  have cap (i : I) : f.k i ≤ 3 := native.orders ▸ low.orderCap i
  have hs := B6407GateOrdinary.same_counts native cap
  rw [native.weight, hs.1, hs.2.1]
  norm_num [wY]
  omega

/-- The actual nonzero-P₀ square-coefficient branch contradicts failure of
the single total-degree price. -/
theorem native_nonzero_square_excluded {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) (low : LowRepresentative n)
    (window : ResidualWindow f) (geometry : B6407SmallGateOrdinary.Geometry f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433453)
    (S : KerD45Syzygy n.D) (p0 : S.P0≠0)
    (square : rationalDerivative (nativeBetaCoefficient n.D)=0)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False := by
  let D := n.D
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero S z)
  obtain ⟨high,gate⟩ := native_representative_beta_gates n low geometry
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn gate
  obtain ⟨d⟩ := native_nonzero_square_data S p0 high p q r p2 q2 r2 square
  let x := withTable S (physicalBase d)
  have x0 : x 0=1 := overlay_zero tableSlot (pointA S) (physicalBase d)
  have s (i : ℕ) (nz : i≠0) (hi : i<18) : x i=physicalBase d i :=
    scalar_coordinate S (physicalBase d) i nz hi
  have tc (i : Fin 23) : x (tableSlot i)=pointA S i := table_coordinate S (physicalBase d) i
  have x1 : x 1=(D.W_F:ℚ) := s 1 (by decide) (by decide)
  have x2 : x 2=(D.W_F:ℚ)-5242874 := s 2 (by decide) (by decide)
  have x3 : x 3=(D.n0:ℚ)+D.n1 := s 3 (by decide) (by decide)
  have x4 : x 4=(D.n0:ℚ) := s 4 (by decide) (by decide)
  have x5 : x 5=(D.n1:ℚ) := s 5 (by decide) (by decide)
  have x6 : x 6=(D.n3:ℚ) := s 6 (by decide) (by decide)
  have x7 : x 7=(B6407H16Total.nativeExceptional D:ℚ) := s 7 (by decide) (by decide)
  have x8 : x 8=((D.gj 2).natDegree:ℚ) := s 8 (by decide) (by decide)
  have x9 : x 9=((D.gj 1).natDegree:ℚ)-2097152 := s 9 (by decide) (by decide)
  have x10 : x 10=(q.natDegree:ℚ) := s 10 (by decide) (by decide)
  have x11 : x 11=(S.R.natDegree:ℚ)-2*S.p.natDegree := s 11 (by decide) (by decide)
  have x12 : x 12=max 0 ((spatialDegree (planeValue S):ℚ)-1048575) := s 12 (by decide) (by decide)
  have x13 : x 13=(spatialDegree d.determinant:ℚ) := s 13 (by decide) (by decide)
  have x14 : x 14=(spatialDegree d.T:ℚ) := s 14 (by decide) (by decide)
  have x15 : x 15=(nativeSquarePolarMass d:ℚ) := s 15 (by decide) (by decide)
  have x16 : x 16=(S.P0.natDegree:ℚ) := s 16 (by decide) (by decide)
  have x17 : x 17=(S.Q2.natDegree:ℚ) := s 17 (by decide) (by decide)
  have z0 : x 18=pointA S 0 := tc 0
  have z1 : x 19=pointA S 1 := tc 1
  have z2 : x 20=pointA S 2 := tc 2
  have z3 : x 21=pointA S 3 := tc 3
  have z9 : x 27=pointA S 9 := tc 9
  have z10 : x 28=pointA S 10 := tc 10
  have z12 : x 30=pointA S 12 := tc 12
  have z14 : x 32=pointA S 14 := tc 14
  have z15 : x 33=pointA S 15 := tc 15
  have z16 : x 34=pointA S 16 := tc 16
  have z17 : x 35=pointA S 17 := tc 17
  have z22 : x 40=pointA S 22 := tc 22
  have c := coordinatesA S
  dsimp only at c
  rcases c with ⟨c0,c1,c2,c3,_,_,_,_,_,c9,c10,_,c12,_,c14,c15,c16,c17,c22⟩
  have vCoord : 2097152*(pointA S 10-pointA S 9)=(S.R.natDegree:ℚ)-2*S.p.natDegree := by
    rw [c10,c9]
    norm_num [N]
    ring
  have qp := q_coordinate S q qn q2
  have qmid := native_square_middle_q_degree bn qn d.q_square
  have ⟨kdne,kcap⟩ := native_square_determinant_size S d p2 q2 r2
  have Qn : planeMap q≠0 := fun e => qn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have qTn : planeMap q*d.T≠0 := mul_ne_zero Qn d.T_ne
  have comp : Evalue S q r=(planeMap q*d.T)^2 := native_square_companion_value d
  have cd : spatialDegree (Evalue S q r)=2*((q.natDegree:ℤ)+spatialDegree d.T) := by
    rw [comp,spatialDegree_pow qTn,spatialDegree_mul Qn d.T_ne,spatialDegree_algebraMap]
    ring
  have de : kval p q r=d.determinant^2 := by
    unfold kval
    rw [d.determinant_sq,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀]
    apply pow_ne_zero
    intro e
    have z := (IsFractionRing.injective K[X] E) (show planeMap Ndom=planeMap 0 by simpa [planeMap] using e)
    have l := locator_degree
    rw [z,natDegree_zero] at l
    omega
  have vP0 := shifted_degree S p0 q r qn q2 r2
  have vQ2 := determinant_degree S p q r p2 q2 r2
  rw [de,spatialDegree_pow kdne] at vQ2
  have p0I : (S.P0.natDegree:ℤ)=((3*S.p.natDegree:ℕ):ℤ)+4194304+q.natDegree+2*spatialDegree d.T := by
    rw [cd] at vP0
    push_cast
    omega
  have q2I : (S.Q2.natDegree:ℤ)=4194304+2*spatialDegree d.determinant-2*S.p.natDegree := by omega
  have lbP0 : ((D.n2:ℚ)+S.n2U+(3*D.n3+S.n3U))≤S.P0.natDegree := by
    have h : ((D.n2:ℚ)+S.n2U+(3*D.n3+S.n3U)+2*D.nt)≤S.P0.natDegree := by exact_mod_cast S.P0_U_bound p0
    have nt : (0:ℚ)≤D.nt := by positivity
    linarith only [h,nt]
  have lbQ2 : (D.n1:ℚ)+4*D.n2+8*D.n3-S.n1U-2*S.n2U-2*S.n3U≤S.Q2.natDegree := by
    have h : (((D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt:ℕ):ℚ)≤S.Q2.natDegree := by
      exact_mod_cast S.Q2_U_bound
    have U := S.U_counts_ineqs
    have U1 : S.n1U≤D.n1 := U.1
    have U2 : S.n2U≤D.n2 := U.2.1
    have U3 : S.n3U≤D.n3 := U.2.2.1
    push_cast [Nat.cast_sub U1,
      Nat.cast_sub (by omega : 2*S.n2U≤4*D.n2),
      Nat.cast_sub (by omega : 2*S.n3U≤8*D.n3)] at h
    have nt : (0:ℚ)≤D.nt := by positivity
    linarith only [h,nt]
  have tot : PriceFailure x := total_failure (by exact_mod_cast x1) (by exact_mod_cast x4)
    (by exact_mod_cast x5) (by exact_mod_cast x6) (by exact_mod_cast x7) unpaid
  have pole : PoleBound x := by
    obtain ⟨_,_,advanced,flat⟩ := native_square_polar_mass d bn qn p2 q2 r2 low.orderCap
    by_cases dq : q.derivative=0
    · right
      unfold Predicate37
      rw [x15,x8,x3]
      exact_mod_cast flat dq
    · left
      unfold Predicate34
      rw [x15,x10,x9,x3]
      have b : 4*(nativeSquarePolarMass d:ℚ)≤2*(q.natDegree:ℚ)+
          (((D.gj 1).natDegree:ℚ)-2097152)+7*((D.n0:ℚ)+D.n1) := by exact_mod_cast advanced dq
      linarith only [b]
  have upper : MinorUpper x := by
    have En := nonzero_E S p0 q r qn q2 r2
    have h := E_degree_bound S q r qn En
    have upperQ : (spatialDegree (Evalue S q r):ℚ)-q.natDegree+4194304≤
      max (r.natDegree:ℚ) ((q.natDegree:ℚ)+2*((S.R.natDegree:ℚ)-2*S.p.natDegree)) := by
      exact_mod_cast h
    have pEQ : (S.P0.natDegree:ℚ)=
      (spatialDegree (Evalue S q r):ℚ)-q.natDegree+4194304+3*S.p.natDegree := by exact_mod_cast vP0
    by_cases choose : (r.natDegree:ℚ)≤(q.natDegree:ℚ)+2*((S.R.natDegree:ℚ)-2*S.p.natDegree)
    · right
      unfold Predicate36
      rw [x16,z10,c10,z12,c12]
      rw [max_eq_right choose] at upperQ
      have qr : (q.natDegree:ℚ)=S.p.natDegree+S.M21.natDegree := by
        rw [c9,c12] at qp
        norm_num [N] at qp
        linarith only [qp]
      norm_num [N]
      linarith only [upperQ,pEQ,qr]
    · left
      unfold Predicate35
      rw [x16,z9,c9,z14,c14]
      rw [max_eq_left (le_of_not_ge choose)] at upperQ
      have rcap : (r.natDegree:ℚ)≤S.p.natDegree+S.M10.natDegree := by exact_mod_cast r_degree_bound S r r2
      norm_num [N]
      linarith only [upperQ,pEQ,rcap]
  have nativeRows : NativeScalarRows x := by
    constructor
    · unfold Predicate11
      rw [x4,z0,c0]
      norm_num [N] <;> ring
    · unfold Predicate12
      rw [x5,z1,c1]
      norm_num [N] <;> ring
    · unfold Predicate13
      rw [x6,z3,c3]
      norm_num [N] <;> ring
    · unfold Predicate14
      rw [x1,z22,c22]
      norm_num [wY] <;> ring
    · unfold Predicate15
      rw [x1,x2]
    · unfold Predicate16
      rw [x3,x4,x5]
    · unfold Predicate17
      rw [x7]
      positivity
    · unfold Predicate18
      rw [x7,x6]
      have h : (B6407H16Total.nativeExceptional D : ℚ) + 3 * D.n3 ≤ 44620 := by exact_mod_cast native_alphabet_charge n low window
      linarith only [h]
    · unfold Predicate19
      rw [x2,x3]
      have wf : 5242874≤D.W_F := by have h := D.hWF_lo; change 5242875≤D.W_F+1 at h; omega
      have g := native_plane6410 n low plane6410
      change D.W_F+1-5242875+2*(D.n0+D.n1)<433453 at g
      have ins : D.W_F+1-5242875=D.W_F-5242874 := by omega
      rw [ins] at g
      have gQ : (↑(D.W_F-5242874:ℕ):ℚ)+2*((D.n0:ℚ)+D.n1)<433453 := by exact_mod_cast g
      rw [Nat.cast_sub wf,Nat.cast_ofNat] at gQ
      linarith only [gQ]
    · unfold Predicate20
      rw [x8,x2]
      have h := D.natDegree_gj_le 2
      change (D.gj 2).natDegree≤D.W_F+1-5242875 at h
      have wf := D.hWF_lo
      change 5242875≤D.W_F+1 at wf
      exact_mod_cast (show ((D.gj 2).natDegree:ℤ)≤(D.W_F:ℤ)-5242874 by omega)
    · unfold Predicate21
      rw [x9,x2]
      have h := D.natDegree_gj_le 1
      change (D.gj 1).natDegree≤D.W_F+1-3145725 at h
      have wf := D.hWF_lo
      change 5242875≤D.W_F+1 at wf
      exact_mod_cast (show ((D.gj 1).natDegree:ℤ)-2097152+2≤(D.W_F:ℤ)-5242874 by omega)
    · unfold Predicate22
      rw [x10,x8,x9]
      have h : 2*(q.natDegree:ℚ)=((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 := by
        exact_mod_cast qmid
      linarith only [h]
    · unfold Predicate23
      rw [x10,z9,z12]
      exact qp
    · unfold Predicate24
      rw [x11,z10,z9,vCoord]
    · unfold Predicate25
      rw [x13,x12,x2]
      change 2*(spatialDegree d.determinant:ℚ)+max 0 ((spatialDegree (planeValue S):ℚ)-1048575)+5≤_
      exact_mod_cast (show 2*spatialDegree d.determinant+max 0 (spatialDegree (planeValue S)-1048575)+5≤
        2*((D.W_F:ℤ)-5242874) by
          change 2*spatialDegree d.determinant+max 0 (spatialDegree (planeValue S)-1048575)+5≤
            2*((D.W_F:ℤ)+1-5242875) at kcap
          linarith only [kcap])
    · unfold Predicate26
      rw [x16,x10,x14,z9,c9]
      have h : (S.P0.natDegree:ℚ)=3*S.p.natDegree+4194304+q.natDegree+2*spatialDegree d.T := by
        exact_mod_cast p0I
      norm_num [N]
      linarith only [h]
    · unfold Predicate27
      rw [x16,z2,c2,z16,c16,z3,c3,z17,c17]
      norm_num [N]
      linarith only [lbP0]
    · unfold Predicate28
      rw [x17,x13,z9,c9]
      have h : (S.Q2.natDegree:ℚ)=4194304+2*spatialDegree d.determinant-2*S.p.natDegree := by exact_mod_cast q2I
      norm_num [N]
      linarith only [h]
    · unfold Predicate29
      rw [x17,z1,c1,z2,c2,z3,c3,z15,c15,z16,c16,z17,c17]
      norm_num [N]
      linarith only [lbQ2]
    · unfold Predicate30
      rw [x14,x10,x15,x3]
      have h := native_square_companion_degree d qn p2 q2 r2
      rw [spatialDegree_mul Qn d.T_ne,spatialDegree_algebraMap] at h
      have z : -(nativeSquarePolarMass d:ℚ)-((D.n0:ℚ)+D.n1)≤(q.natDegree:ℚ)+spatialDegree d.T := by
        exact_mod_cast h
      linarith only [z]
    · unfold Predicate31
      rw [x12]
      exact le_max_left _ _
    · unfold Predicate32
      rw [x12,x11,plane_excess_coordinate S,vCoord]
      exact le_max_right _ _
  exact exclude_rows x x0 (common_rows S (physicalBase d) (nativeWindow low) p0 (by have := native_plane6410 n low plane6410; omega) nativeRows) tot pole upper


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare
