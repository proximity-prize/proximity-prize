/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Piece93
import ProximityPrize.SubmissionLower.MiddleRates93
import ProximityPrize.SubmissionLower.R6970Height2313Rescue

/-!
One auxiliary equation supplies an actual normal rescue piece. Adapted
from the Apache-2.0 gunjoh001 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e,
especially RescueCore, with the campaign math_7_one pricing.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixOneRescue93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (FX Jet Equation Shape atX jetAt graphEval)
open K1_14_1 (CRTLift PoleData nodeL MarkResidues evaluated_shape)
open K1_14_2 (Ambient ODE OnJet toJet fixedAt)
open K1_14_2_2 (Active RowCaps Fits ODECaps FixedPart dual mass mass_mono sectionDegree ordinateIncl
  CutCover dot weight sum_dot emptyCut joinCuts joinCuts_cost)
open K1_14_2_2_2 (length_le_mass ordinate_eq)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (SeedCover Surface joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P0_10R_1 (seed_projection)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4_1 (irreducible_cut own_J_le_B own_caps)
open _root_.Band78A1.Early80 (traced_cover dot_dom)
open Koala6993.MidRescue (Model Family word OnMark OnSurface proper_cut contact_at_mark
  zero_of_contact label_injective)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open Research6969
open Research6966.TerminalBanks (Pass)
abbrev terminalShape := Research6966.AxisNarrow93.envelope
open Koala6993.MiddleRates93 (fixedPrice fixed_count93 fixed_word_at)
open Koala6993.Middle93 (Piece)
abbrev equationShape (b v : ℕ) : Shape := ⟨0,b,0,v⟩
open scoped Polynomial BigOperators Differential Classical

abbrev graphShape (a u : ℕ) : Shape := ⟨0,a,1,u⟩
theorem graphShape_caps {G : Jet} {a s : ℕ}
    (slope : G.natDegree = 1) (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s) :
    RowCaps G (graphShape a s) := by
  intro j i hne
  have hjle : j ≤ 1 := by
    have h1 : j ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      intro hz; rw [hz, Polynomial.coeff_zero] at hne; exact hne rfl)
    omega
  have hjb : i + j ≤ a := (K1_14_2_2_2_1.jetDegree_le G a).mp hjd j i hne
  have hsu : ((G.coeff j).coeff i).totalDegree ≤ s := (K1_14_2_2_2_1.seedDegree_le G s).mp hsd j i
  exact ⟨hjb, hjle, hsu⟩

abbrev denominator (G : Jet) := G.coeff 1
abbrev numerator (G : Jet) := -G.coeff 0
abbrev regular := Lower6960.Prefix6969Rescue.regular

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ T : Finset K}
  {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

structure Initial (F : Family M Γ) (G Q₀ : Jet) (budget : Fin 4 → ℕ) where
  seeds : SeedCover
  seed_degree : seeds.curve.totalDegree ≤ budget 2
  seed_points : seeds.points.card ≤ budget 3
  ordinates : Finset FX
  ordinate_card : ordinates.card ≤ budget 0
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  rank_geom : ∀ J ∈ rankExit, Active J ∧ ¬ dual J
  parent_geom : ∀ J ∈ parents, Active J ∧ dual J ∧ J.height = 2 ∧ toJet G ∈ J ∧ toJet Q₀ ∈ J
  disjoint : Disjoint rankExit parents
  fits : Fits (rankExit ∪ parents) budget
  covers : ∀ z ∈ Γ, jetAt G (M.label z) (F.scalar z) = 0 →
    seeds.Covers (M.label z) ∨ atX (F.scalar z) ∈ ordinates ∨
      (∃ J ∈ rankExit, OnMark F J z) ∨ ∃ J ∈ parents, OnMark F J z

private theorem classify (F : Family M Γ)
    {G Q₀ : Jet} {budget : Fin 4 → ℕ} {A : Finset (Ideal Ambient)}
    (geom : P1_7_4_1.SectionGeometry A) (fit : Fits A budget)
    (smallBudget : ∀ k, budget k < p)
    (rows : ∀ J∈A,toJet G∈J ∧ toJet Q₀∈J)
    (cover : ∀ γ∈Γ,jetAt G (M.label γ) (F.scalar γ)=0 → ∃ J∈A,OnMark F J γ) :
    Nonempty (Initial F G Q₀ budget) := by
  classical
  let noSeeds := A.filter (fun J=>sectionDegree J 0=0)
  let constY := A.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := A.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>¬dual J)
  let parents := active.filter dual
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (smallBudget k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z S,OnJet J z S → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) := (Γ.filter (OnMark F J)).image fun γ=>atX (F.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2⟩
  · intro J mem
    obtain ⟨hin,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,rows J (mem_filter.mp hin).1⟩
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2 (mem_filter.mp b).2
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · intro γ hγ zero
    obtain ⟨J,hin,on⟩ := cover γ hγ zero
    by_cases z : sectionDegree J 0=0
    · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
      exact Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))
    · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
      · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        by_cases d : dual J
        · exact Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,d⟩,on⟩))
      · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
        exact Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
          mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))

private theorem equation_caps {H : Equation} {b v : ℕ} (d : H.natDegree ≤ b)
    (s : ∀ i, (H.coeff i).totalDegree ≤ v) : RowCaps (Polynomial.C H) (equationShape b v) := by
  intro j i nz
  have j0 : j = 0 := by
    by_contra no
    rw [coeff_C_of_ne_zero no,coeff_zero] at nz
    contradiction
  subst j
  rw [coeff_C_zero] at nz ⊢
  exact ⟨by simpa using (le_natDegree_of_ne_zero nz).trans d,le_rfl,s i⟩

def capPair (a s b v : ℕ) : Fin 4 → ℕ := pairCap (graphShape a s) (equationShape b v)

private theorem capPair_values (a s b v : ℕ) : capPair a s b v = ![b, v, s*b+a*v, s*v] := by
  funext k
  fin_cases k <;> simp [capPair, pairCap, graphShape, equationShape, Nat.mul_comm, Nat.add_comm]

private theorem get_initial (F : Family M Γ) {G : Jet} {H : Equation} {a s b v : ℕ}
    (irr : Irreducible G) (slope : G.natDegree = 1) (ac : 2 ≤ a)
    (caps : RowCaps G (graphShape a s)) (hn : H ≠ 0) (hd : H.natDegree ≤ b)
    (hs : ∀ i, (H.coeff i).totalDegree ≤ v) (small : ∀ k, capPair a s b v k < p)
    (on : ∀ z ∈ Γ, jetAt (Polynomial.C H) (M.label z) (F.scalar z) = 0) :
    Nonempty (Initial F G (Polynomial.C H) (capPair a s b v)) := by
  have avoid : ¬ G ∣ Polynomial.C H := by
    intro h
    have le := Polynomial.natDegree_le_of_dvd h (C_ne_zero.mpr hn)
    rw [slope,natDegree_C] at le
    omega
  obtain ⟨A,geom,through,fit,cover⟩ := traced_cover (irreducible_cut irr avoid)
    (show 1 ≤ a by omega) (Nat.zero_le b) caps (equation_caps hd hs)
  exact classify F geom fit small through (fun z mem root => cover _ _ root (on z mem))

private theorem evaluation_eq (P : Eqn (Fin 2) FX) (z : K) (S : Polynomial K) :
    evaluate (NativeLostCurve.seed z) (atX S) P = P.eval₂ (graphEval z) (atX S) := rfl

private theorem seed_cap {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u))
    (j i : ℕ) : ((G.coeff j).coeff i).totalDegree ≤ u := by
  by_cases hz : (G.coeff j).coeff i = 0
  · simp [hz]
  · exact (caps j i hz).2.2

theorem coefficient_cap {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) (j : ℕ) :
    cap (fun _ => 1) u (G.coeff j) := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  change m.weight (fun _ => 1) ≤ u
  rw [← Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (seed_cap caps j i)

private theorem denominator_degree {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) :
    (denominator G).natDegree ≤ a - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  have hb := (caps 1 i hn).1
  change i + 1 ≤ a at hb
  omega

private theorem numerator_degree {G : Jet} {a u : ℕ} (caps : RowCaps G (graphShape a u)) :
    (numerator G).natDegree ≤ a := by
  rw [show numerator G = -G.coeff 0 from rfl, natDegree_neg]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  have hb := (caps 0 i hn).1
  change i + 0 ≤ a at hb
  omega

private theorem regular_cut_count
    (F : Family M Γ) (sub : T ⊆ Γ) (C : CutCover)
    (inside : ∀ z∈T, ∃ Q∈C.curves, OnMark F Q z)
    {G : Jet} {a u d : ℕ} (ha : 2 ≤ a) (hu : 0 < u) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u))
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z) = 0)
    (good : ∀ z∈T, regular G (M.label z) (F.scalar z))
    (dp : 0 < d) (gap : d < 179506) (deg : ∀ z∈T, (F.scalar z).natDegree ≤ d) :
    (T.card : ℚ) ≤ ((u * C.cost 0 + (a-1) * C.cost 1 : ℕ) : ℚ) *
      MarkedAdaptive.price 262144 d 179506 := by
  have bcap : cap (fun _ => 1) u (numerator G) := by
    intro i
    rw [show numerator G = -G.coeff 0 from rfl, coeff_neg]
    exact Submodule.neg_mem _ (coefficient_cap caps 0 i)
  have cards : Fintype.card I = 262144 := Fintype.card_fin (2 ^ 18)
  have possible : 179506 ≤ Fintype.card I := by rw [cards]; decide
  have tame : d < p := gap.trans (by decide)
  have numDegree : (numerator G).natDegree ≤ a - 1 + 1 :=
    (numerator_degree caps).trans (by omega)
  have bound := NativeLostCurve.cut_count F sub C inside
    (show 1 ≤ a - 1 by omega) hu dp gap possible tame
    (denominator G) (numerator G) (denominator_degree caps) numDegree (coefficient_cap caps 1)
    bcap deg (fun z hz => Lower6960.Prefix6969Rescue.graph_law slope (roots z hz)) good
  simpa only [cards] using bound

private theorem singular_count
    (F : Family M Γ) {G : Jet} {a u : ℕ} (prime : Prime G) (slope : G.natDegree = 1)
    (caps : RowCaps G (graphShape a u)) (small : (2 * a - 1) * u < p)
    (roots : ∀ z∈T, jetAt G (M.label z) (F.scalar z) = 0)
    (bad : ∀ z∈T, ¬ regular G (M.label z) (F.scalar z)) :
    T.card ≤ (2 * a - 1) * ((p + 1) * u) := by
  let H := PhysicalHelperTariff.graphOf G
  let N := PhysicalHelperTariff.realization prime slope
  have prim := PhysicalHelperTariff.primitive prime slope
  have graph : H.graphDegree ≤ a := by
    rw [← HelperWeightCap.native_degree N prim]
    apply (K1_14_2_2_2_1.jetDegree_le G a).mpr
    intro j i nz
    exact (caps j i nz).1
  have char : (2 * H.graphDegree - 1) * u < p := by
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ graph) _)).trans_lt small
  have coeff (j i : ℕ) (z : Fin 2) : ((G.coeff j).coeff i).degreeOf z ≤ u :=
    (((G.coeff j).coeff i).degreeOf_le_totalDegree z).trans (seed_cap caps j i)
  have zeros (z : K) (hz : z∈T) :
      (G.coeff 1).eval₂ (graphEval (M.label z)) (atX (F.scalar z)) = 0 := by
    have hb := not_ne_iff.mp (bad z hz)
    change evaluate (NativeLostCurve.seed (M.label z)) (atX (F.scalar z)) (denominator G) = 0 at hb
    simpa only [denominator, evaluation_eq] using hb
  have other (z : K) (hz : z∈T) :
      (-G.coeff 0).eval₂ (graphEval (M.label z)) (atX (F.scalar z)) = 0 := by
    have law := Lower6960.Prefix6969Rescue.graph_law slope (roots z hz)
    rw [evaluation_eq, evaluation_eq, zeros z hz, zero_mul] at law
    exact law.symm
  have bound := NativeGraphExceptional.singular_count N prim (fun _ => u) coeff char
    T M.label (label_injective M).injOn (fun z => atX (F.scalar z)) zeros other
  exact bound.trans (by
    have rate : 2 * H.graphDegree - 1 ≤ 2 * a - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left _ graph) _
    calc
      _ ≤ (2 * a - 1) * (u + p * u) := Nat.mul_le_mul_right _ rate
      _ = _ := by ring)


def fee (a s b v : ℕ) : ℕ :=
  let n := s*b+a*v
  let curveWeight := 460000*b+3245*v+900*n
  let ordinateWeight := 460000*v+900*s*v
  let directWeight := 460000*n+4145*s*v
  fixedPrice n v + ((p+1)*n+s*v) + b + (2*a-1)*((p+1)*s) +
    directWeight + 390620*(s*curveWeight+(a-1)*ordinateWeight)

private def marks (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun z => jetAt G (M.label z) (F.scalar z) = 0)

theorem of_equation (F : Family M Γ) (Crt : CRTLift D) (sub : T ⊆ Γ)
    (hi : M.overhead.toNat ≤ 2669) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} {H : Equation} {a s b v : ℕ} (irr : Irreducible G) (prime : Prime G)
    (ha : 2 ≤ a) (hs : 0 < s) (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a s))
    (char : (2*a-1)*s < p) (small : ∀ k, capPair a s b v k < p)
    (vpos : 0 < v) (vlim : v ≤ 4193)
    (hn : H ≠ 0) (hd : H.natDegree ≤ b) (hw : ∀ i, (H.coeff i).totalDegree ≤ v)
    (roots : ∀ z ∈ T, jetAt G (M.label z) (F.scalar z) = 0)
    (on : ∀ z ∈ T, evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H = 0) :
    Nonempty (Piece F Crt (word M) T (fee a s b v) b v) := by
  let FT : Family M T := ⟨F.scalar,fun z hm => F.mark z (sub hm),F.distinct.mono sub⟩
  have zero (z : K) (mem : z ∈ T) : jetAt (Polynomial.C H) (M.label z) (FT.scalar z) = 0 := by
    simpa [jetAt, evaluate, NativeSurfaceCount.label, graphEval] using on z mem
  obtain ⟨ini⟩ := get_initial FT irr slope ha caps hn hd hw small zero
  let term := ini.parents.filter (fun J => ∀ q : Shape, TerminalBanks.inside q terminalShape →
    ∀ P ∈ K1_14_1.evaluated Crt (word M) q (q.m*179506-1), toJet P ∈ J)
  let lost := ini.parents \ term
  have par : Fits ini.parents (capPair a s b v) := K1_14_2_2.fits_mono subset_union_right ini.fits
  have rank : Fits ini.rankExit (capPair a s b v) := K1_14_2_2.fits_mono subset_union_left ini.fits
  have npos : 2 ≤ s*b+a*v :=
    (show 2*1 ≤ s*b+a*v from (Nat.mul_le_mul ha vpos).trans (Nat.le_add_left _ _))
  have vn : v ≤ s*b+a*v := by
    simpa only [one_mul] using
      (Nat.mul_le_mul_right v (show 1 ≤ a by omega)).trans (Nat.le_add_left _ (s*b))
  let rankMarks := T.filter (fun z => ∃ J ∈ ini.rankExit, OnMark FT J z)
  have rankPaid : rankMarks.card ≤ fixedPrice (s*b+a*v) v := by
    obtain ⟨E,fit,here⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom (rank 1) (rank 2)
    have size : s*b+a*v < p := by simpa [capPair_values] using small 2
    have guard : P1_7_4.ODEGuard (s*b+a*v) v := ⟨npos,vpos,vn,size⟩
    have capsE : ODECaps E (s*b+a*v) v := by simpa [capPair_values] using fit
    refine fixed_count93 FT hi guard E capsE (filter_subset _ _) ?_
    intro z hz
    obtain ⟨J,hJ,onJ⟩ := (mem_filter.mp hz).2
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (onJ (here J hJ))
  let seedMarks := T.filter (fun z => ini.seeds.Covers (M.label z))
  have seedPaid : seedMarks.card ≤ (p+1)*(s*b+a*v)+s*v := by
    have price := K1_14_3.seed_count (T := seedMarks) (label_injective M).injOn ini.seeds
      (ini.seed_degree.trans_lt (small 2)) (fun _ hz => (mem_filter.mp hz).2)
    have seedDegree : ini.seeds.curve.totalDegree ≤ s*b+a*v := by
      simpa [capPair_values] using ini.seed_degree
    have seedPoints : ini.seeds.points.card ≤ s*v := by simpa [capPair_values] using ini.seed_points
    exact price.trans (Nat.add_le_add (Nat.mul_le_mul_left _ seedDegree) seedPoints)
  let ordMarks := T.filter (fun z => atX (FT.scalar z) ∈ ini.ordinates)
  have ordPaid : ordMarks.card ≤ b := by
    have count : ordMarks.card ≤ ini.ordinates.card := by
      apply card_le_card_of_injOn (fun z => atX (FT.scalar z)) (fun _ hz => (mem_filter.mp hz).2)
      intro z hz w hw eq
      exact FT.distinct (mem_filter.mp hz).1 (mem_filter.mp hw).1 (K1_14_3.scalar_atX_injective eq)
    exact count.trans (by simpa [capPair_values] using ini.ordinate_card)
  let singular := T.filter (fun z => ¬ regular G (M.label z) (FT.scalar z))
  have singPaid : singular.card ≤ (2*a-1)*((p+1)*s) :=
    singular_count FT prime slope caps char (fun z hz => roots z (mem_filter.mp hz).1)
      (fun z hz => (mem_filter.mp hz).2)
  have oneCut (J : Ideal Ambient) (mem : J ∈ lost) :
      ∃ C : CutCover, (∀ k, C.cost k ≤ dot (weight terminalShape k) (sectionDegree J)) ∧
        ∀ z ∈ T, OnMark FT J z → z ∈ C.direct ∨ ∃ Q ∈ C.curves, OnMark FT Q z := by
    obtain ⟨present,absent⟩ := mem_sdiff.mp mem
    let q := surfaceOf J (ini.parent_geom J present).1.prime
    have fail : ¬ Pass Crt (word M) 179506 terminalShape q :=
      fun h => absent (mem_filter.mpr ⟨present,h⟩)
    obtain ⟨P,pc,out,root⟩ := TerminalBanks.failed_cutter Crt (word M) (by decide : 0 < 179506) safe fail
    have van (z : K) (hz : z ∈ T) : jetAt P (M.label z) (FT.scalar z) = 0 := by
      have marked := FT.mark z hz
      refine root (M.label z) (FT.scalar z) (res z (sub hz)) (Polynomial.natDegree_map_le.trans ?_)
        marked.bad.support marked.bad.agreement ?_
      · rcases marked.scalar_degree with eq | le
        · simp [eq]
        · change ((FT.scalar z).natDegree : ℤ) ≤ 131071+M.overhead at le
          omega
      · intro i hin
        dsimp only [K1_14.liftPoly,nodeL,word]
        rw [eval_map_apply,marked.scalar_hits i hin]
    exact proper_cut FT terminalShape (by decide) (ini.parent_geom J present).1 pc out van
  let cell (J : Ideal Ambient) : CutCover := if h : J ∈ lost then Classical.choose (oneCut J h) else emptyCut
  have valid (J : Ideal Ambient) (mem : J ∈ lost) :
      (∀ k, (cell J).cost k ≤ dot (weight terminalShape k) (sectionDegree J)) ∧
        ∀ z ∈ T, OnMark FT J z → z ∈ (cell J).direct ∨ ∃ Q ∈ (cell J).curves, OnMark FT Q z := by
    simpa only [cell,dif_pos mem] using Classical.choose_spec (oneCut J mem)
  let C := joinCuts lost cell
  have cost (k : Fin 3) : C.cost k ≤ dot (weight terminalShape k) (capPair a s b v) := by
    refine (joinCuts_cost _ _ k).trans ((sum_le_sum fun J mem => (valid J mem).1 k).trans ?_)
    rw [sum_dot]
    exact dot_dom (fun i => (mass_mono sdiff_subset i).trans (par i)) _
  have points : C.direct.card ≤ 460000*(s*b+a*v)+4145*s*v := by
    have h := cost 2
    change C.direct.card ≤ _ at h
    simp [dot,Fin.sum_univ_four,weight,capPair,pairCap,terminalShape,Research6966.AxisNarrow93.envelope,graphShape,equationShape,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
    exact h
  let curves := T.filter (fun z => regular G (M.label z) (FT.scalar z) ∧ ∃ Q ∈ C.curves, OnMark FT Q z)
  have curvePaid :
      curves.card ≤ 390620*(s*(460000*b+3245*v+900*(s*b+a*v))+(a-1)*(460000*v+900*s*v)) := by
    have degree := fixed_word_at FT hi (filter_subset _ _ : curves ⊆ T)
    have bill := regular_cut_count FT (filter_subset _ _) C (fun z hz => (mem_filter.mp hz).2.2)
      ha hs slope caps (fun z hz => roots z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2.1)
      (by decide : 0 < 133740) (by decide) degree.degree
    have tariff : MarkedAdaptive.price 262144 133740 179506 ≤ (390620 : ℚ) := by decide +kernel
    have integer := bill.trans (mul_le_mul_of_nonneg_left tariff (Nat.cast_nonneg _))
    have integer' : curves.card ≤ (s*C.cost 0+(a-1)*C.cost 1)*390620 := by exact_mod_cast integer
    rw [Nat.mul_comm] at integer'
    refine integer'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
      (Nat.mul_le_mul_left _ ?_)))
    · simpa [dot,Fin.sum_univ_four,weight,capPair,pairCap,terminalShape,Research6966.AxisNarrow93.envelope,graphShape,equationShape,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc] using cost 0
    · simpa [dot,Fin.sum_univ_four,weight,capPair,pairCap,terminalShape,Research6966.AxisNarrow93.envelope,graphShape,equationShape,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc] using cost 1
  let paid := ((((rankMarks ∪ seedMarks) ∪ ordMarks) ∪ singular) ∪ C.direct) ∪ curves
  have feePaid : paid.card ≤ fee a s b v := by
    have p1 := card_union_le rankMarks seedMarks
    have p2 := card_union_le (rankMarks ∪ seedMarks) ordMarks
    have p3 := card_union_le ((rankMarks ∪ seedMarks) ∪ ordMarks) singular
    have p4 := card_union_le (((rankMarks ∪ seedMarks) ∪ ordMarks) ∪ singular) C.direct
    have p5 := card_union_le ((((rankMarks ∪ seedMarks) ∪ ordMarks) ∪ singular) ∪ C.direct) curves
    dsimp only [paid, fee]
    omega
  let g (J : term) := ini.parent_geom J.val (mem_filter.mp J.property).1
  let surf (J : term) := surfaceOf J.val (g J).1.prime
  let parents := term.attach.image surf
  have identify (q : Surface) (mem : q ∈ parents) : ∃ J : term, q = surf J := by
    obtain ⟨J,_,rfl⟩ := mem_image.mp mem
    exact ⟨J,rfl⟩
  have axis : KoalaRect.axisDegree H 1 ≤ 4193 :=
    (Koala6978.ShaveS2Core.axisDegree_le_seedDegree H 1).trans
      (((K1_14_4.seedDegree_le_iff H v).mpr hw).trans vlim)
  refine ⟨⟨paid,parents,term,feePaid,fun J mem => (g ⟨J,mem⟩).1,
    (mass_mono (filter_subset _ _) 0).trans (by simpa [capPair_values] using par 0),
    (mass_mono (filter_subset _ _) 1).trans (by simpa [capPair_values] using par 1),?_,?_,?_,?_,?_⟩⟩
  · intro q mem
    obtain ⟨J,rfl⟩ := identify q mem
    exact parent_of_dual (g J).1 (g J).2.2.1 (g J).2.1
  · intro q mem
    obtain ⟨J,rfl⟩ := identify q mem
    exact (mem_filter.mp J.property).2
  · intro q mem
    obtain ⟨J,rfl⟩ := identify q mem
    exact ⟨J.val,J.property,rfl⟩
  · intro q mem
    obtain ⟨J,rfl⟩ := identify q mem
    exact ⟨H,hn,(g J).2.2.2.2,axis⟩
  · intro z hz
    by_cases ordinary : regular G (M.label z) (FT.scalar z)
    swap
    · exact Or.inl (by simp [paid,singular,hz,ordinary])
    rcases ini.covers z hz (roots z hz) with seed | ord | ⟨J,rank,onJ⟩ | ⟨J,par,onJ⟩
    · exact Or.inl (by simp [paid,seedMarks,hz,seed])
    · exact Or.inl (by simp [paid,ordMarks,hz,ord])
    · have hit : z ∈ rankMarks := mem_filter.mpr ⟨hz,J,rank,onJ⟩
      exact Or.inl (by simp [paid,hit])
    by_cases keep : J ∈ term
    · let jp : term := ⟨J,keep⟩
      refine Or.inr ⟨surf jp,mem_image.mpr ⟨jp,mem_attach _ _,rfl⟩,?_⟩
      intro Q hit
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp (onJ (show toJet Q ∈ J from hit))
    · have out : J ∈ lost := mem_sdiff.mpr ⟨par,keep⟩
      rcases (valid J out).2 z hz onJ with direct | ⟨Q,hQ,onQ⟩
      · have hit : z ∈ C.direct := mem_biUnion.mpr ⟨J,out,direct⟩
        exact Or.inl (by simp [paid,hit])
      · have inside : Q ∈ C.curves := mem_biUnion.mpr ⟨J,out,hQ⟩
        have hit : z ∈ curves := mem_filter.mpr ⟨hz,ordinary,Q,inside,onQ⟩
        exact Or.inl (by simp [paid,hit])

#print axioms of_equation

end
end Koala6978.Band78A1.SuffixOneRescue93
