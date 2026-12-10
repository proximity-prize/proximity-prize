import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelPurePhysical
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Syzygy
open B6407Table4K B6407NativePlace B6407ScaledShearPullback B6407NativeLabelAssembly

set_option maxHeartbeats 4500000
set_option maxRecDepth 9200

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] pointB

noncomputable def physical {D : KerD45Data} (S : KerD45Syzygy D) (kd : KerD45KData S)
    (q : Fld[X]) (rootK : E) : ℕ → ℚ :=
  withTableB S kd (pureSquare.physicalBase D q rootK ∅)

private theorem scalar {D : KerD45Data} (S : KerD45Syzygy D) (kd : KerD45KData S)
    (q : Fld[X]) (rootK : E) (n : ℕ) (left : n≠0) (right : n<14) :
    physical S kd q rootK n = pureSquare.physicalBase D q rootK ∅ n := by
  have nope : ¬ ∃ i : Fin 49, tableSlot i=n := by rintro ⟨i,h⟩; unfold tableSlot at h; omega
  simp only [physical,withTableB,overlay,ite_eq_right left,dite_eq_right nope]

private theorem native_table_complete : ∀ i : Fin 9, i.val ∈ Set.range realizedIndex := by
  intro i
  fin_cases i <;> change ∃ j, realizedIndex j = _ <;> decide +kernel

theorem unmarked_alphabet_charge {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (window : ResidualWindow f) :
    B6407H16Total.nativeExceptional d.D+3*d.D.n3≤44420 := by
  have e : B6407H16Total.nativeExceptional d.D=(B6407LabelAlphabet.exceptions f).card := by
    unfold B6407H16Total.nativeExceptional B6407LabelAlphabet.exceptions
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
  have n : d.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←d.orders]
    have cap := low.orderCap i
    omega
  have take := window.charge
  unfold B6407LabelAlphabet.charge at take
  omega

/-- The regular-only j19900 and total-degree tickets cover the actual
pure-square geometry without the mixed marker ceilings. -/
theorem physical_common_rows {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (S : KerD45Syzygy d.D) {p q r : Fld[X]} (data : NativePureSquareData S p q r)
    (Pzero : S.P0=0) (Mnonzero : S.M21≠0) (bn : d.D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(d.D.gj 2*d.D.gj 0).derivative)
    (q2 : q^2=(d.D.gj 2*d.D.gj 1).derivative)
    (r2 : r^2=(d.D.gj 1*d.D.gj 0).derivative) :
    ∀ i, i<31 → BetaKernel.pureRegular.Holds (physical S (mkKerD45KData S Pzero Mnonzero) q data.rootK) i := by
  let D := d.D
  let kd := mkKerD45KData S Pzero Mnonzero
  let x := physical S kd q data.rootK
  have x0 : x 0=1 := overlay_zero tableSlot (pointB S kd) (pureSquare.physicalBase D q data.rootK ∅)
  have v (n : ℕ) (hn : n≠0) (h : n<14) : x n=pureSquare.physicalBase D q data.rootK ∅ n :=
    scalar S kd q data.rootK n hn h
  have zc (i : Fin 49) : x (tableSlot i)=pointB S kd i := withTableB_coord S kd _ i
  have x14 : x 14=pointB S kd 0 := zc 0
  have x15 : x 15=pointB S kd 1 := zc 1
  have x16 : x 16=pointB S kd 2 := zc 2
  have x17 : x 17=pointB S kd 3 := zc 3
  have x19 : x 19=pointB S kd 5 := zc 5
  have x20 : x 20=pointB S kd 6 := zc 6
  have x21 : x 21=pointB S kd 7 := zc 7
  have x22 : x 22=pointB S kd 8 := zc 8
  have x23 : x 23=pointB S kd 9 := zc 9
  have x24 : x 24=pointB S kd 10 := zc 10
  have x25 : x 25=pointB S kd 11 := zc 11
  have x26 : x 26=pointB S kd 12 := zc 12
  have x27 : x 27=pointB S kd 13 := zc 13
  have x30 : x 30=pointB S kd 16 := zc 16
  have x31 : x 31=pointB S kd 17 := zc 17
  have x32 : x 32=pointB S kd 18 := zc 18
  have x33 : x 33=pointB S kd 19 := zc 19
  have x34 : x 34=pointB S kd 20 := zc 20
  have x62 : x 62=pointB S kd 48 := zc 48
  have c := coordinatesB S kd
  dsimp only at c
  rcases c with ⟨c0,c1,c2,c3,_,c5,c6,c7,c8,c9,c10,c11,c12,c13,_,_,c16,c17,c18,c19,c20,c48⟩
  have tbl := realizeB_at S kd (nativeWindow low)
  have w := data.table4B_degree_links Pzero Mnonzero qn p2 q2 r2
  change q.natDegree+2*S.D2.natDegree=5*((S.p.comp (X^2)).natDegree/2)+
    kd.K1.natDegree+kd.Lam1.natDegree ∧
    spatialDegree data.rootK+2097152=((S.p.comp (X^2)).natDegree/2:ℕ)+kd.Lam1.natDegree+kd.M0s.natDegree at w
  rw [natDegree_comp_X_sq S.p,show 2*S.p.natDegree/2=S.p.natDegree by omega] at w
  rw [← S.D1_natDegree] at w
  have qLink : (q.natDegree : ℚ)+2*S.D1.natDegree =
      5*S.p.natDegree+kd.K1.natDegree+kd.Lam1.natDegree := by exact_mod_cast w.1
  have qPure : 2*(q.natDegree : ℚ) =
      ((D.gj 2).natDegree : ℚ)+(D.gj 1).natDegree-2097152 := by exact_mod_cast data.q_degree bn qn
  have kLink : (spatialDegree data.rootK : ℚ)+2097152 =
      (S.p.natDegree : ℚ)+kd.Lam1.natDegree+kd.M0s.natDegree := by exact_mod_cast w.2
  have finite : 3*((D.gj 2).natDegree : ℚ) ≤ 10*(spatialDegree data.rootK : ℚ)+
      9*((D.n0+D.n1:ℕ):ℚ)+4*D.n0-27*D.n3 := by
    exact_mod_cast data.finite_degree_bound bn qn p2 q2 r2 low.orderCap d.primitiveFibre
  have gapI := low.gapHi
  rw [gap_native] at gapI
  have gapQ : (D.W_F : ℚ)-1048574-((D.a1+3*D.a2+5*D.a3:ℕ):ℚ)+(D.a0 : ℚ)≤20971 := by
    exact_mod_cast gapI
  have taxN : (denominator (D.gj 2)).natDegree≤(D.gj 2).natDegree := by
    obtain ⟨g,_,_,e⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    exact natDegree_le_of_dvd ⟨g,e.symm.trans (mul_comm _ _)⟩ D.g2_ne_zero
  intro i hi
  by_cases bx : i<9
  · obtain ⟨j,eq⟩ := native_table_complete ⟨i,bx⟩
    change realizedIndex j=i at eq
    rw [←eq]
    exact realizedB (pointB S kd) (pureSquare.physicalBase D q data.rootK ∅) tbl.1 tbl.2 j
  interval_cases i
  · apply predicate9 x x0
    unfold Predicate9
    rw [v 3 (by decide) (by decide),x14,c0]
    norm_num [pureSquare.physicalBase,N] <;> ring
  · apply predicate10 x x0
    unfold Predicate10
    rw [v 4 (by decide) (by decide),x15,c1]
    norm_num [pureSquare.physicalBase,N] <;> ring
  · apply predicate11 x x0
    unfold Predicate11
    rw [v 1 (by decide) (by decide),x62,c48]
    norm_num [pureSquare.physicalBase,wY] <;> ring
  · apply predicate12 x x0
    unfold Predicate12
    rw [v 1 (by decide) (by decide),x19,c5,x20,c6,x21,c7,x22,c8]
    norm_num [pureSquare.physicalBase,N]
    push_cast at gapQ
    linarith only [gapQ]
  · apply predicate13 x x0
    unfold Predicate13
    rw [v 2 (by decide) (by decide),x25,c11]
    norm_num [pureSquare.physicalBase,N]
    have ts : ((denominator (D.gj 2)).natDegree : ℚ) ≤ (D.gj 2).natDegree := by exact_mod_cast taxN
    linarith only [ts]

  · apply predicate14 x x0
    unfold Predicate14
    rw [v 2 (by decide) (by decide),v 1 (by decide) (by decide),v 3 (by decide) (by decide),
      v 4 (by decide) (by decide),v 5 (by decide) (by decide),v 6 (by decide) (by decide),
      x14,c0,x15,c1,x16,c2,x17,c3,x19,c5,x20,c6,x21,c7,x22,c8,x32,c18,x33,c19,x34,c20]
    have fact := native_pure_square_tax S Pzero
      (native_representative_beta_gates d low geometry).1 low.orderCap
    have ex : (nativeExceptionalTwoSites D).card = B6407H16Total.nativeExceptional D := by
      rw [nativeExceptionalTwoSites_fibre]
      rfl
    change 15*((denominator (D.gj 2)).natDegree:ℤ)≤_ at fact
    rw [gap_native,ex] at fact
    push_cast at fact
    have tkI : (15:ℤ)*(denominator (D.gj 2)).natDegree ≤
        9*(D.W_F:ℤ)-26214370+5*((D.W_F:ℤ)-5242874)+
          10*((B6407H16Total.nativeExceptional D:ℤ)+D.n0+D.n1+D.n3)+
          5*((D.W_F:ℤ)-1048574-D.a1-3*D.a2-5*D.a3+(D.a0:ℤ)-D.a0)-
          4*D.n1-16*D.n2-34*D.n3+3*S.n1U+5*S.n2U+5*S.n3U := by
      linarith only [fact]
    have tk : (15:ℚ)*(denominator (D.gj 2)).natDegree ≤
        9*(D.W_F:ℚ)-26214370+5*((D.W_F:ℚ)-5242874)+
          10*((B6407H16Total.nativeExceptional D:ℚ)+D.n0+D.n1+D.n3)+
          5*((D.W_F:ℚ)-1048574-D.a1-3*D.a2-5*D.a3+(D.a0:ℚ)-D.a0)-
          4*D.n1-16*D.n2-34*D.n3+3*S.n1U+5*S.n2U+5*S.n3U := by
      exact_mod_cast tkI
    change (15:ℚ)*((denominator (D.gj 2)).natDegree:ℚ)≤_
    dsimp only [pureSquare.physicalBase]
    simp only [show N = 2097152 from rfl,Nat.cast_ofNat]
    linarith only [tk]
  · apply predicate15 x x0
    unfold Predicate15
    rw [v 1 (by decide) (by decide)]
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    change (5242874:ℚ)≤(D.W_F:ℚ)
    exact_mod_cast (show 5242874≤D.W_F by omega)
  · apply predicate16 x x0
    unfold Predicate16
    rw [v 1 (by decide) (by decide),v 2 (by decide) (by decide)]
    have a := D.natDegree_gj_le 2
    change (D.gj 2).natDegree≤D.W_F+1-5242875 at a
    have w := D.hWF_lo
    change 5242875≤D.W_F+1 at w
    have g : (D.gj 2).natDegree+5242874≤D.W_F := by omega
    have gQ : ((D.gj 2).natDegree:ℚ)+5242874≤D.W_F := by exact_mod_cast g
    have tQ : ((denominator (D.gj 2)).natDegree:ℚ)≤(D.gj 2).natDegree := by exact_mod_cast taxN
    norm_num [pureSquare.physicalBase]
    linarith only [gQ,tQ]
  · apply predicate17 x x0
    unfold Predicate17
    rw [v 3 (by decide) (by decide)]
    change (0:ℚ)≤D.n0
    positivity
  · apply predicate18 x x0
    unfold Predicate18
    rw [v 5 (by decide) (by decide)]
    change (0:ℚ)≤D.n3
    positivity
  · apply predicate19 x x0
    unfold Predicate19
    rw [v 6 (by decide) (by decide)]
    change (0:ℚ)≤B6407H16Total.nativeExceptional D
    positivity
  · apply predicate20 x x0
    unfold Predicate20
    rw [v 6 (by decide) (by decide),v 5 (by decide) (by decide)]
    change (B6407H16Total.nativeExceptional D : ℚ)+3*D.n3≤44420
    exact_mod_cast unmarked_alphabet_charge d low window
  · apply predicate21 x x0
    unfold Predicate21
    rw [v 7 (by decide) (by decide),v 3 (by decide) (by decide),v 4 (by decide) (by decide)]
    rfl

  · apply predicate22 x x0
    unfold Predicate22
    rw [v 8 (by decide) (by decide),v 1 (by decide) (by decide)]
    rfl
  · apply predicate23 x x0
    unfold Predicate23
    rw [v 8 (by decide) (by decide),v 7 (by decide) (by decide)]
    have g := native_pure_square_derivative_gate d low gate
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    have gQ : (3:ℚ)*((D.W_F-5242874:ℕ):ℚ)+4*((D.n0+D.n1:ℕ):ℚ)<1048576 := by
      exact_mod_cast g
    push_cast [Nat.cast_sub (by omega : 5242874≤D.W_F)] at gQ
    exact gQ
  · apply predicate24 x x0
    unfold Predicate24
    rw [v 9 (by decide) (by decide)]
    rfl
  · apply predicate25 x x0
    unfold Predicate25
    rw [v 10 (by decide) (by decide),x25,c11]
    norm_num [pureSquare.physicalBase,N] <;> ring
  · apply predicate26 x x0
    unfold Predicate26
    rw [v 11 (by decide) (by decide),x26,c12]
    norm_num [pureSquare.physicalBase,N] <;> ring
  · apply predicate27 x x0
    unfold Predicate27
    rw [v 12 (by decide) (by decide),x23,c9,x31,c17,x24,c10,x30,c16]
    push_cast
    norm_num [pureSquare.physicalBase,N]
    linarith only [qLink]
  · apply predicate28 x x0
    unfold Predicate28
    rw [v 12 (by decide) (by decide),v 10 (by decide) (by decide),v 11 (by decide) (by decide)]
    norm_num [pureSquare.physicalBase]
    linarith only [qPure]
  · apply predicate29 x x0
    unfold Predicate29
    rw [v 13 (by decide) (by decide),x30,c16,x27,c13,x23,c9]
    push_cast
    norm_num [pureSquare.physicalBase,N]
    linarith only [kLink]
  · apply predicate30 x x0
    unfold Predicate30
    rw [v 10 (by decide) (by decide),v 13 (by decide) (by decide),v 7 (by decide) (by decide),
      v 3 (by decide) (by decide),v 5 (by decide) (by decide)]
    push_cast at finite
    norm_num [pureSquare.physicalBase]
    linarith only [finite]

theorem exclude_physical {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (S : KerD45Syzygy d.D) {p q r : Fld[X]} (data : NativePureSquareData S p q r)
    (Pzero : S.P0=0) (Mnonzero : S.M21≠0) (bn : d.D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(d.D.gj 2*d.D.gj 0).derivative)
    (q2 : q^2=(d.D.gj 2*d.D.gj 1).derivative)
    (r2 : r^2=(d.D.gj 1*d.D.gj 0).derivative)
    (total : TotalFailure (physical S (mkKerD45KData S Pzero Mnonzero) q data.rootK))
    (shear : ShearFailure (physical S (mkKerD45KData S Pzero Mnonzero) q data.rootK)) : False :=
  exclude_of_failures _ (overlay_zero tableSlot (pointB S (mkKerD45KData S Pzero Mnonzero))
    (pureSquare.physicalBase d.D q data.rootK ∅))
    (physical_common_rows d low window geometry gate S data Pzero Mnonzero bn qn p2 q2 r2) total shear

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular
