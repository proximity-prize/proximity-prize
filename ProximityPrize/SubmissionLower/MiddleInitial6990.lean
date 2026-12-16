import ProximityPrize.SubmissionLower.Opening6990
import ProximityPrize.SubmissionLower.WideRows6990

/-!
The initial marked section cover on the second window. The geometric split
into fixed, seed, ordinate, rank and dual cases is adapted from the
Apache-2.0 gunjoh001 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideRows6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Seeds FX atX jetAt graphEval)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient ODE OnJet fixedAt)
open K1_14_2_2 (Fits mass dot sectionDegree ordinateIncl Active dual FixedPart fixedOn mass_mono)
open K1_14_2_2_2 (ordinate_eq length_le_mass)
open K1_14_3 (SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P0_10R_1 (seed_projection)
open P1_7_4_1 (IntroFactors SectionGeometry factorMass initial_factors strip)
open Lower6960.Far6978RescueGeometry (Model Family word OnMark zero_of_contact label_injective)
open _root_.Band78A1.C10 (ClassCover unionAll)
open _root_.Band78A1.Early80 (Trip Vec mul3)
open Class6990 (Split Pays)
open WideData (Ext)
open scoped Classical

variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

def Rows.family (R : Rows F Crt) : Family M R.marks :=
  ⟨F.scalar, fun z hz => F.mark z (mem_filter.mp hz).1, F.distinct.mono (filter_subset _ _)⟩

def Rows.fixedFree (R : Rows F Crt) (i : Ext) : FixedPart (R.free i) (shape i) :=
  Classical.choice (K1_14_2_2_1.proof _ _ ((R.slot (helperIndex i)).free_ne i)
    ((R.slot (helperIndex i)).free_caps i))

def Rows.fixedMoving (R : Rows F Crt) (i : Fin 25) : FixedPart (R.moving (.inl i)) (movingShape (.inl i)) :=
  Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ (R.slot (helperIndex (.inl i))).helper_ne)
    ((R.slot (helperIndex (.inl i))).moving_caps (.inl i)))

def Rows.fixedMarksOf (R : Rows F Crt) (eq : ODE) : Finset K :=
  R.marks.filter (fun z => fixedAt eq (F.scalar z) = 0)

def Rows.fixedMarks (R : Rows F Crt) : Finset K :=
  (univ : Finset Ext).biUnion (fun i => R.fixedMarksOf (R.fixedFree i).equation) ∪
  (univ : Finset (Fin 25)).biUnion (fun i => R.fixedMarksOf (R.fixedMoving i).equation)

def Rows.Clean (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  (∀ i, ¬ fixedOn (R.fixedFree i).equation J) ∧
  (∀ i, ¬ fixedOn (R.fixedMoving i).equation J)

theorem Rows.mem_fixed_free (R : Rows F Crt) {z : K} (mem : z ∈ R.marks) (i : Ext)
    (root : fixedAt (R.fixedFree i).equation (F.scalar z) = 0) : z ∈ R.fixedMarks :=
  mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,root⟩⟩)

theorem Rows.mem_fixed_moving (R : Rows F Crt) {z : K} (mem : z ∈ R.marks) (i : Fin 25)
    (root : fixedAt (R.fixedMoving i).equation (F.scalar z) = 0) : z ∈ R.fixedMarks :=
  mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,root⟩⟩)

theorem Rows.fixed_of_not_clean (R : Rows F Crt) {J : Ideal Ambient} {z : K}
    (mem : z ∈ R.marks) (on : OnMark F J z) (bad : ¬ R.Clean J) : z ∈ R.fixedMarks := by
  by_contra absent
  apply bad
  constructor
  · intro i hit
    exact absent (R.mem_fixed_free mem i (by
      simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on hit)))
  · intro i hit
    exact absent (R.mem_fixed_moving mem i (by
      simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on hit)))

def initialCap : Vec := ![20926,276366,1242427,7392370]
private abbrev indices : List (Fin 5) := [0,1,2,3,4]
private abbrev initialTrip : Trip := ![196,44,2074]

private def basis (k : Fin 4) : Class6990.Menu :=
  fun _ j => if j = k then 1 else 0

private theorem dot_basis (k : Fin 4) (i : Option (Fin 5)) (v : Vec) :
    dot (basis k i) v = v k := by
  simp [dot,basis,ite_mul]

private theorem split_geom {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (split : Split Opening6990.terminal is d cs) :
    SectionGeometry (unionAll cs) := by
  induction split with
  | last total S geom fit => simpa only [unionAll,union_empty] using geom
  | next i is tot d rest S cs eq ret geom fit tail ih =>
    intro J mem
    exact (mem_union.mp mem).elim (geom J) (ih J)

private theorem split_pays {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (split : Split Opening6990.terminal is d cs) (k : Fin 4) :
    Pays (fun J => sectionDegree J k) (basis k) is cs := by
  induction split with
  | last tot S geom fit =>
    intro J _
    exact (dot_basis k none _).ge
  | next i is tot d rest S cs eq ret geom fit tail ih =>
    exact ⟨fun J _ => (dot_basis k (some i) _).ge, ih⟩

theorem initial_fit {A : Finset Jet} {cs : List ClassCover}
    (split : Split Opening6990.terminal indices (factorMass A) cs)
    (bound : ∀ j, factorMass A j ≤ initialTrip j) : Fits (unionAll cs) initialCap := by
  intro k
  have cap := Class6990.charge_bound split (fun J => sectionDegree J k) (basis k)
    initialTrip (fun _ => 0) bound (split_pays split k)
  have eq : Class6990.charge Opening6990.terminal (basis k) indices initialTrip (fun _ => 0) =
      initialCap k := by fin_cases k <;> decide +kernel
  simpa only [K1_14_2_2.mass,eq,mul3,zero_mul,sum_const_zero,add_zero] using cap

abbrev Rows.startTest (R : Rows F Crt) (z : K) (S : K[X]) : Prop :=
  jetAt (R.helper 0) z S = 0

theorem Rows.opening_cover (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    ∃ (A : Finset Jet) (opening : Opening6990.Result Crt (word M) R.startTest indices A
        (Opening6990.prior 0) Opening6990.fees) (content : Seeds),
      IntroFactors (R.free (.inl 0)) A ∧ (∀ j, factorMass A j ≤ initialTrip j) ∧ content ≠ 0 ∧ content.totalDegree ≤ 2074 ∧
      ∀ z ∈ R.marks, z ∈ R.fixedMarks ∨ graphEval (M.label z) content = 0 ∨
        ∃ J ∈ unionAll opening.classes, OnMark F J z := by
  let i : Ext := .inl 0
  let slot := R.slot (helperIndex i)
  obtain ⟨a⟩ := strip (slot.free_ne i) (slot.free_caps i) (R.fixedFree i)
  obtain ⟨A,facts,bound,roots⟩ := initial_factors a
  have caps : ∀ j, factorMass A j ≤ initialTrip j := bound
  have nom : K1_14_3.NoMovingCommon (R.free i) (R.helper 0) := by
    have h := slot.no_moving i
    have eq : R.helper (helperIndex i) ^ copies i = R.helper 0 := by
      change R.helper 0 ^ copies i = R.helper 0
      rw [show copies i = 1 by decide, pow_one]
    rwa [show slot.helper = R.helper (helperIndex i) from rfl, eq] at h
  obtain ⟨openResult⟩ := Opening6990.build2390 lo hi Crt (word M) facts caps nom
    (R.helper_caps 0 _ (R.slot 0).helper_mem) (R.slot 0).helper_ne
  refine ⟨A,openResult,a.content,facts,caps,a.content_ne,a.content_le,?_⟩
  intro z hz
  obtain ⟨p0,_⟩ := R.contact i hz
  have q0 := R.helper_contact 0 z (mem_filter.mp hz).1 _ (R.slot 0).helper_mem
  rcases a.covers _ _ (zero_of_contact p0) with hc | fixed | stripped
  · exact Or.inr (Or.inl hc)
  · exact Or.inl (R.mem_fixed_free hz i fixed)
  · exact Or.inr (Or.inr (openResult.cover _ _ (fun j _ Q row =>
      Trace6990.auxiliary_at_mark F lo hi Crt safe res row z (mem_filter.mp hz).1)
      (zero_of_contact q0) (roots _ _ stripped)))

structure Initial (R : Rows F Crt) where
  factors : Finset Jet
  good : IntroFactors (R.free (.inl 0)) factors
  opening : Opening6990.Result Crt (word M) R.startTest indices factors (Opening6990.prior 0) Opening6990.fees
  content : Seeds
  content_ne : content ≠ 0
  content_cap : content.totalDegree ≤ 2074
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ initialCap 2
  seed_points : seed.points.card ≤ initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ initialCap 0
  rank : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  sub : rank ∪ parents ⊆ unionAll opening.classes
  fits : Fits (rank ∪ parents) initialCap
  rank_geom : ∀ J ∈ rank, Active J ∧ ¬ dual J ∧ R.Clean J
  parent_geom : ∀ J ∈ parents, Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J
  covers : ∀ z ∈ R.marks, z ∈ R.fixedMarks ∨ graphEval (M.label z) content = 0 ∨
    seed.Covers (M.label z) ∨ atX (F.scalar z) ∈ ordinates ∨
    (∃ J ∈ rank, OnMark F J z) ∨ ∃ J ∈ parents, OnMark F J z

theorem Rows.initial_cover (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Nonempty (Initial R) := by
  obtain ⟨A,opening,content,good,bounded,cn,cc,cover⟩ := R.opening_cover lo hi safe res
  let S := unionAll opening.classes
  have geom : SectionGeometry S := split_geom opening.split
  have fit : Fits S initialCap := initial_fit opening.split bounded
  let noSeeds := S.filter (fun J => sectionDegree J 0 = 0)
  let constY := S.filter (fun J => 0 < sectionDegree J 0 ∧
    ¬ Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J => 0 < sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J => R.Clean J ∧ ¬ dual J)
  let parents := active.filter (fun J => R.Clean J ∧ dual J)
  have activeGeom (J : Ideal Ambient) (mem : J ∈ active) : Active J ∧ J.height = 2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt
      (show initialCap k < p by fin_cases k <;> decide))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J ∈ noSeeds) :
      ∃ C : SeedCover, C.curve.totalDegree ≤ sectionDegree J 2 ∧ C.points.card ≤ sectionDegree J 3 ∧
        ∀ z T, OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J ∈ noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J ∈ noSeeds) :
      (seedImage J).curve.totalDegree ≤ sectionDegree J 2 ∧
        (seedImage J).points.card ≤ sectionDegree J 3 ∧
        ∀ z T, OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) := (R.marks.filter (OnMark F J)).image fun z => atX (F.scalar z)
  have ordinate_bound (J : Ideal Ambient) (mem : J ∈ constY) : (onY J).card ≤ sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b := 1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have sub : rank ∪ parents ⊆ S :=
    union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  refine ⟨⟨A,good,opening,content,cn,cc,joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,
    rank,parents,sub,K1_14_2_2.fits_mono sub fit,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem => (seed_spec J mem).1).trans
      ((mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem => (seed_spec J mem).2.1).trans
      ((mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · intro J mem
    obtain ⟨hin,clean,ndu⟩ := mem_filter.mp mem
    exact ⟨(activeGeom J hin).1,ndu,clean⟩
  · intro J mem
    obtain ⟨hin,clean,du⟩ := mem_filter.mp mem
    exact ⟨(activeGeom J hin).1,du,(activeGeom J hin).2,clean⟩
  · intro z hz
    rcases cover z hz with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases zero : sectionDegree J 0 = 0
      · have mem : J ∈ noSeeds := mem_filter.mpr ⟨hin,zero⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J ∈ active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero zero,ord⟩
          by_cases clean : R.Clean J
          · by_cases du : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,du⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,du⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hz on clean)
        · have mem : J ∈ constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero zero,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,on⟩,rfl⟩⟩))))

#print axioms initial_fit
#print axioms Rows.opening_cover
#print axioms Rows.initial_cover

end
end Koala6978.Band78A1.WideRows6990
