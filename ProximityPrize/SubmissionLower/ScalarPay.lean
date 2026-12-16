import ProximityPrize.SubmissionLower.ScalarChart
import ProximityPrize.SubmissionLower.ScalarDirect

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
namespace Koala6978.ScalarRecover
noncomputable section
open i4 MvPolynomial Finset PolynomialDifferential
open apQ (Equation T4 ahT)

def credit (P : BL 2) : ℚ :=
  (695750492580 : ℚ) * P.totalDegree + (3903920409213 : ℚ) * (P.weightedTotalDegree Fin.val : ℕ) +
  (7208767 : ℚ) * P.degreeOf (Fin.last 2)

def matched (G : Equation) (P : BL 2) (f : Polynomial K) : Prop :=
  differentialSpecialization G f = 0 ∧ eval (ahT f) P = 0 ∧ eval (ahT f) (T4 G) ≠ 0

private theorem full_bound (Tm : Chart 2) (hz : aAQ Tm)
    (hb : bHP target Tm.denominator ∧ ∀ i, bHP target (Tm.numerator i)) :
    affineDegree Tm.ideal ≤ credit Tm.equation := by
  have b := aFz.adr cxc.proof cxd.proof Tm hz (aFz.enK Tm hz).2
    (a₀ target) (D target) (e target) (by decide) (by decide)
    (aFz.aIz.mpr hb.1) (fun i => aFz.aIz.mpr (hb.2 i))
  refine b.trans_eq ?_
  rw [show a₀ target = 4194193 by decide,show D target = 1179619 by decide,
      show e target = 589809 by decide]
  unfold aFz.aJJ aFz.qE credit
  push_cast
  ring

private theorem short_bound (Tm : Chart 2) (hz : aAQ Tm)
    (hb : Tm.denominator ∈ shortBand ∧ ∀ i, Tm.numerator i ∈ shortBand) :
    82628 * (2 * affineDegree Tm.ideal) ≤ 48445 * (3 * credit Tm.equation) := by
  have bound := aFz.adr cxc.proof cxd.proof Tm hz (aFz.enK Tm hz).2
    a₁₇ d₁₇ e₁₇ (by decide) (by decide) hb.1 hb.2
  change affineDegree Tm.ideal ≤ aFz.aJJ 3744001 1053000 526500 Tm.equation.totalDegree
    (Tm.equation.weightedTotalDegree Fin.val : ℕ) (Tm.equation.degreeOf (Fin.last 2)) at bound
  unfold aFz.aJJ at bound
  unfold credit
  linarith only [bound,Nat.cast_nonneg (α:=ℚ) Tm.equation.totalDegree,
    Nat.cast_nonneg (α:=ℚ) (Tm.equation.weightedTotalDegree Fin.val : ℕ),
    Nat.cast_nonneg (α:=ℚ) (Tm.equation.degreeOf (Fin.last 2))]

theorem original (G : Equation) (P : BL 2) (hg : ato target G)
    (hir : Irreducible P) (hdiv : ¬ P ∣ T4 G) :
    aAQ (apQ.bY G P) ∧ affineDegree (apQ.bY G P).ideal ≤ credit P := by
  have h : aAQ (apQ.bY G P) := by
    refine ⟨hir,fun hd => hdiv (hir.prime.dvd_of_dvd_pow hd),?_⟩
    intro u hu j
    apply apQ.a2o
    intro hz
    apply hu.2
    change eval u (T4 G ^ t) = 0
    rw [map_pow,hz,zero_pow (by decide : t ≠ 0)]
  refine ⟨h,?_⟩
  apply full_bound (apQ.bY G P) h
  simp only [apQ.bY]
  exact ⟨apQ.b0p hg,apQ.eFC target_ok hg (cxb.proof _ target_ok G hg)⟩

theorem few {G : Equation} {P : BL 2} (hg : ato target G)
    (hir : Irreducible P) (hdiv : ¬ P ∣ T4 G)
    {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close agreement w)
    (hm : ∀ f ∈ T, matched G P f) (hs : (common T w).card ≤ spare) :
    (T.card : ℚ) ≤ 3 * credit P + 1 := by
  obtain ⟨h,he⟩ := original G P hg hir hdiv
  obtain ⟨hp,hd⟩ := aFz.enK _ h
  have pt : ∀ f ∈ T, Gp f ∈ zeroLocus nU (apQ.bY G P).ideal := by
    intro f hf
    obtain ⟨hz,hp,hsep⟩ := hm f hf
    apply zeroLocus_vanishingIdeal_le
    exact ⟨ahT f,⟨hp,by
      change eval (ahT f) (T4 G ^ t) ≠ 0
      rw [map_pow]
      exact pow_ne_zero _ hsep⟩,
      apQ.dIj G P f (ht hf).1 hz hsep⟩
  linarith [direct ht hs hp hd pt]

theorem many {G : Equation} {P : BL 2} (hg : ato target G)
    (hir : Irreducible P) (hdiv : ¬ P ∣ T4 G)
    {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close agreement w)
    (hm : ∀ f ∈ T, matched G P f) (hs : spare ≤ (common T w).card) :
    (T.card : ℚ) ≤ 3 * credit P + 1 := by
  classical
  obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq hs
  let U := short S hcard w G P
  have h : aAQ U := short_good S hcard w G P hir hdiv
  obtain ⟨hp,hd⟩ := aFz.enK U h
  have pt : ∀ f ∈ T, Gp f ∈ zeroLocus nU U.ideal := by
    intro f hf
    obtain ⟨hz,hp,hsep⟩ := hm f hf
    apply zeroLocus_vanishingIdeal_le
    exact short_point S hcard w G P f (ht hf).1
      (fun i hi => (Finset.mem_filter.mp (hsub hi)).2 f hf) hz hp hsep
  have count := a8X ht ok hp hd pt
  change (48445 : ℚ) * T.card ≤ 82628 * (2 * affineDegree U.ideal) + 48445 at count
  have hb := short_mem S hcard w hg P
  have bond := short_bound (short S hcard w G P) h hb
  change 82628 * (2 * affineDegree U.ideal) ≤ 48445 * (3 * credit P) at bond
  linarith only [bond,count]

abbrev price : ℕ := 105753907366334

theorem count {Q : Equation} (hQ : ato target Q)
    {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close agreement w) (hr : ∀ f ∈ T, ae8 Q f) :
    T.card ≤ price := by
  classical
  obtain ⟨F⟩ := cxa.proof Q hQ.1
  let part (i : Fin F.count) := T.filter (matched (F.source i) (F.equation i))
  have cover : T ⊆ univ.biUnion part := by
    intro f hf
    obtain ⟨i,h⟩ := F.Eh f (hr f hf)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hf,h⟩⟩
  have one (i : Fin F.count) : ((part i).card : ℚ) ≤ 3 * credit (F.equation i) + 1 := by
    have hg := apQ.eHq hQ (F.source_dvd i)
    have ht' : (part i : Set (Polynomial K)) ⊆ close agreement w :=
      fun _ hf => ht (mem_filter.mp hf).1
    have hm : ∀ f ∈ part i, matched (F.source i) (F.equation i) f :=
      fun _ hf => (mem_filter.mp hf).2
    rcases le_total (common (part i) w).card spare with h|h
    · exact few hg (F.irreducible i) (F.regular i) ht' hm h
    · exact many hg (F.irreducible i) (F.regular i) ht' hm h
  obtain ⟨htot,hidx,htop⟩ := apQ.d52 hQ F
  have hf : (F.count : ℚ) ≤ 17 := by exact_mod_cast (apQ.d5P F).trans htot
  have hb : (∑ i, ((F.equation i).totalDegree : ℚ)) ≤ 17 := by exact_mod_cast htot
  have hj : (∑ i, (((F.equation i).weightedTotalDegree Fin.val : ℕ) : ℚ)) ≤ 6 := by exact_mod_cast hidx
  have hc : (∑ i, ((F.equation i).degreeOf (Fin.last 2) : ℚ)) ≤ 3 := by exact_mod_cast htop
  have hz : (T.card : ℚ) ≤ ∑ i, ((part i).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have he := hz.trans (Finset.sum_le_sum fun i _ => one i)
  simp only [credit,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at he
  exact_mod_cast (show (T.card : ℚ) ≤ 105753907366334 by linarith)
#print axioms count
end
end Koala6978.ScalarRecover
