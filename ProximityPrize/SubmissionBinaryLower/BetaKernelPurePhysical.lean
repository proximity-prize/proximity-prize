import ProximityPrize.SubmissionBinaryLower.BetaKernelPureNativeRows
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareFinite6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.ExteriorRootCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Syzygy
open B6407Table4K B6407NativePlace B6407ExteriorNative B6407ScaledShearPullback
open B6407NativeLabelAssembly

set_option maxHeartbeats 4600000
set_option maxRecDepth 9400

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] pointB

noncomputable def physicalBase (D : KerD45Data) (q : Fld[X]) (rootK : E) (marked : Finset I) :
    ℕ → ℚ
  | 1 => D.W_F
  | 2 => (denominator (D.gj 2)).natDegree
  | 3 => D.n0
  | 4 => D.n1
  | 5 => D.n3
  | 6 => B6407H16Total.nativeExceptional D
  | 7 => (D.n0 : ℚ)+D.n1
  | 8 => (D.W_F : ℚ)-5242874
  | 9 => marked.card
  | 10 => (D.gj 2).natDegree
  | 11 => ((D.gj 1).natDegree : ℚ)-2097152
  | 12 => q.natDegree
  | 13 => spatialDegree rootK
  | _ => 0

noncomputable def physical {D : KerD45Data} (S : KerD45Syzygy D) (kd : KerD45KData S)
    (q : Fld[X]) (rootK : E) (marked : Finset I) : ℕ → ℚ :=
  withTableB S kd (physicalBase D q rootK marked)

private theorem scalar {D : KerD45Data} (S : KerD45Syzygy D) (kd : KerD45KData S)
    (q : Fld[X]) (rootK : E) (marked : Finset I) (n : ℕ) (left : n≠0) (right : n<14) :
    physical S kd q rootK marked n = physicalBase D q rootK marked n := by
  have nope : ¬ ∃ i : Fin 49, tableSlot i=n := by
    rintro ⟨i,h⟩
    unfold tableSlot at h
    omega
  simp only [physical,withTableB,overlay,ite_eq_right left,dite_eq_right nope]

/-- Only the marked geometry predicates remain after the pure-square degree
coordinates, native profile rows and primitive finite-place bound are supplied. -/
structure MarkedGeometry (x : ℕ → ℚ) : Prop where
  taxBound : Predicate14 x
  siteBound : Predicate21 x
  countBound : Predicate22 x


theorem exclude_physical {u₀ u₁ : I → Fld} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (S : KerD45Syzygy d.D) {p q r : Fld[X]} (data : NativePureSquareData S p q r)
    (Pzero : S.P0=0) (Mnonzero : S.M21≠0) (bn : d.D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(d.D.gj 2*d.D.gj 0).derivative)
    (q2 : q^2=(d.D.gj 2*d.D.gj 1).derivative)
    (r2 : r^2=(d.D.gj 1*d.D.gj 0).derivative)
    (gate : 3*((d.D.W_F:ℚ)-5242874)+4*((d.D.n0:ℚ)+d.D.n1)<1048576)
    (marked : Finset I)
    (geometry : MarkedGeometry (physical S (mkKerD45KData S Pzero Mnonzero) q data.rootK marked))
    (failed : PriceFailure (physical S (mkKerD45KData S Pzero Mnonzero) q data.rootK marked)) : False := by
  let D := d.D
  let kd := mkKerD45KData S Pzero Mnonzero
  let x := physical S kd q data.rootK marked
  have x0 : x 0=1 := overlay_zero tableSlot (pointB S kd) (physicalBase D q data.rootK marked)
  have v (n : ℕ) (hn : n≠0) (h : n<14) : x n=physicalBase D q data.rootK marked n :=
    scalar S kd q data.rootK marked n hn h
  have zc (i : Fin 49) : x (tableSlot i)=pointB S kd i := withTableB_coord S kd _ i
  have x14 : x 14=pointB S kd 0 := zc 0
  have x15 : x 15=pointB S kd 1 := zc 1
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
  have x62 : x 62=pointB S kd 48 := zc 48
  have c := coordinatesB S kd
  dsimp only at c
  rcases c with ⟨c0,c1,_,_,_,c5,c6,c7,c8,c9,c10,c11,c12,c13,_,_,c16,c17,_,_,_,c48⟩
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
  apply exclude_of_failure x x0 ?_ failed
  intro i hi
  by_cases bx : i<9
  · obtain ⟨j,eq⟩ := native_table_complete ⟨i,bx⟩
    change realizedIndex j=i at eq
    rw [←eq]
    exact realizedB (pointB S kd) (physicalBase D q data.rootK marked) tbl.1 tbl.2 j
  interval_cases i
  · apply predicate9 x x0
    unfold Predicate9
    rw [v 3 (by decide) (by decide),x14,c0]
    norm_num [physicalBase,N] <;> ring
  · apply predicate10 x x0
    unfold Predicate10
    rw [v 4 (by decide) (by decide),x15,c1]
    norm_num [physicalBase,N] <;> ring
  · apply predicate11 x x0
    unfold Predicate11
    rw [v 1 (by decide) (by decide),x62,c48]
    norm_num [physicalBase,wY] <;> ring
  · apply predicate12 x x0
    unfold Predicate12
    rw [v 1 (by decide) (by decide),x19,c5,x20,c6,x21,c7,x22,c8]
    norm_num [physicalBase,N]
    push_cast at gapQ
    linarith only [gapQ]
  · apply predicate13 x x0
    unfold Predicate13
    rw [v 2 (by decide) (by decide),x25,c11]
    norm_num [physicalBase,N]
    have ts : ((denominator (D.gj 2)).natDegree : ℚ) ≤ (D.gj 2).natDegree := by exact_mod_cast taxN
    linarith only [ts]
  · exact predicate14 x x0 geometry.taxBound
  · apply predicate15 x x0
    unfold Predicate15
    rw [v 3 (by decide) (by decide)]
    simp [physicalBase]
  · apply predicate16 x x0
    unfold Predicate16
    rw [v 5 (by decide) (by decide)]
    simp [physicalBase]
  · apply predicate17 x x0
    unfold Predicate17
    rw [v 6 (by decide) (by decide)]
    change (0 : ℚ) ≤ (B6407H16Total.nativeExceptional D : ℚ)
    positivity
  · apply predicate18 x x0
    unfold Predicate18
    rw [v 7 (by decide) (by decide),v 3 (by decide) (by decide),v 4 (by decide) (by decide)]
    rfl
  · apply predicate19 x x0
    unfold Predicate19
    rw [v 8 (by decide) (by decide),v 1 (by decide) (by decide)]
    rfl
  · apply predicate20 x x0
    unfold Predicate20
    rw [v 8 (by decide) (by decide),v 7 (by decide) (by decide)]
    exact gate
  · exact predicate21 x x0 geometry.siteBound
  · exact predicate22 x x0 geometry.countBound
  · apply predicate23 x x0
    unfold Predicate23
    rw [v 10 (by decide) (by decide),x25,c11]
    norm_num [physicalBase,N] <;> ring
  · apply predicate24 x x0
    unfold Predicate24
    rw [v 11 (by decide) (by decide),x26,c12]
    norm_num [physicalBase,N] <;> ring
  · apply predicate25 x x0
    unfold Predicate25
    rw [v 12 (by decide) (by decide),x23,c9,x31,c17,x24,c10,x30,c16]
    push_cast
    norm_num [physicalBase,N]
    linarith only [qLink]
  · apply predicate26 x x0
    unfold Predicate26
    rw [v 12 (by decide) (by decide),v 10 (by decide) (by decide),v 11 (by decide) (by decide)]
    norm_num [physicalBase]
    linarith only [qPure]
  · apply predicate27 x x0
    unfold Predicate27
    rw [v 13 (by decide) (by decide),x30,c16,x27,c13,x23,c9]
    push_cast
    norm_num [physicalBase,N]
    linarith only [kLink]
  · apply predicate28 x x0
    unfold Predicate28
    rw [v 10 (by decide) (by decide),v 13 (by decide) (by decide),v 7 (by decide) (by decide),
      v 3 (by decide) (by decide),v 5 (by decide) (by decide)]
    push_cast at finite
    norm_num [physicalBase]
    linarith only [finite]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare
