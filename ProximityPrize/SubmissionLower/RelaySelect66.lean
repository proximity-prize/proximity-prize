import ProximityPrize.SubmissionLower.RelayFactor66
import ProximityPrize.SubmissionLower.RelayIncome66

/-! Select directly over the generic field. The filtered layers already
carry their contact inequalities before and after Hasse differentiation. -/
set_option maxRecDepth 18000
-- Layer6971HeightFactors
section
set_option Elab.async false
set_option autoImplicit true
namespace Koala6971.RelayFactors66
noncomputable section
open Koala6971.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open scoped Polynomial BigOperators

open RelaySum66 (Table slots total)
open Koala7054.Columns.Tight (relayRank credit)
open RelayCaps66 (ceiling Test fee bill)
open RelayCap66Quotient (jointSlots top_axes index_le_total)
structure Profile where
  seed : ℕ
  width : ℕ
  lo : 6820 ≤ seed
  hi : seed ≤ 13700
  room : width ≤ min (credit seed) 901083706
  pos : 0 < relayRank seed width
abbrev Profile.cut (q : Profile) := 901083706 - q.width
abbrev Profile.rank (q : Profile) := relayRank q.seed q.width
variable (cfg : Profile)

open RelayCap66Factors (factor_pair70)
open RelayCap66Slots (layerSpan layerSpan_caps wider mem_capSpace27 shape66)
open K1_13_4_4 (FactorsFor factorProduct cutoff_sum_le multiples mem_multiples weighted_pow)
open K1_13_4_4_2 (line line_zero transverse pow_dvd_of_coeff positive_jet_degree)
open K1_13_4_3 (hasse coeff_partial_eq_of_disjoint coeff_partial_eq_zero translate_partial)
open RelayCap66 (Caps27)
open Koala7054.Layer (Spectrum66)
open Koala7000.Relay66 (weightAt80 weightAt80_add weightAt80_le_71 orderAtHeight80_iff_coeff)
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

private theorem zero66 (F : GenericRow) : hasse 0 F = F := by
  apply MvPolynomial.ext
  intro b
  rw [coeff_partial_eq_of_disjoint _ _ _ (by simp),zero_add]

private theorem wdeg66 (v : SeedVar → ℕ) (a : SeedVar →₀ ℕ) (F : GenericRow) :
    (hasse a F).weightedTotalDegree v ≤ F.weightedTotalDegree v := by
  unfold MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro b hb
  have hs : a+b ∈ F.support := MvPolynomial.mem_support_iff.mpr fun hz =>
    MvPolynomial.mem_support_iff.mp hb (coeff_partial_eq_zero _ _ _ hz)
  have h := MvPolynomial.le_weightedTotalDegree v hs
  rw [map_add] at h
  exact (Nat.le_add_left _ _).trans h
private theorem caps66 (a : SeedVar →₀ ℕ) (F : GenericRow) (hF : Caps shape66 F) :
    Caps shape66 (hasse a F) := by
  classical
  obtain ⟨hb, hj, ht, hs⟩ := hF
  refine ⟨(wdeg66 _ a F).trans hb,
    (wdeg66 _ a F).trans hj, ?_, ?_⟩
  · simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
      (wdeg66 (Pi.single (some 2 : SeedVar) 1) a F).trans
        (by simpa only [MvPolynomial.weightedTotalDegree_piSingle] using ht)
  · simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
      (wdeg66 (Pi.single (none : SeedVar) 1) a F).trans
        (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)

private theorem derived66 {Γ s} {P : PoleData Γ s} {t : ℕ} {F : GenericRow}
    (h : F ∈ layerSpan cfg.seed P t) (a : SeedVar →₀ ℕ) (ht : t + weightAt 446 a ≤ cfg.cut) :
    hasse a F ∈ layerSpan cfg.seed P cfg.cut := by
  have e := layerSpan_caps h
  refine ⟨mem_capSpace27.mpr ⟨caps66 a F e.1,?_⟩,fun γ hγ => ?_⟩
  · simpa only [seedDegree,MvPolynomial.weightedTotalDegree_piSingle] using
      (wdeg66 (Pi.single (none : SeedVar) 1) a F).trans
        (by simpa only [seedDegree,MvPolynomial.weightedTotalDegree_piSingle] using e.2)
  · apply orderAtHeight80_iff_coeff.mpr
    intro b hb
    rw [translate_partial]
    apply coeff_partial_eq_zero
    apply orderAtHeight80_iff_coeff.mp (h.2 γ hγ)
    rw [weightAt80_add]
    have := weightAt80_le_71 446 a
    omega
private theorem line_C {R : Type*} [CommSemiring R] (i : SeedVar) (r : R) :
    line i (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [line]
private theorem line_X {R : Type*} [CommSemiring R] (i j : SeedVar) :
    line i (MvPolynomial.X j : SeedRow R) =
      Polynomial.C (MvPolynomial.X j) + if j = i then Polynomial.X else 0 := by
  simp [line]
private theorem line_mul_X {R : Type*} [CommSemiring R] (i j : SeedVar) (F : SeedRow R) :
    line i (F * MvPolynomial.X j) =
      (if j = i then line i F * Polynomial.X else 0) +
        Polynomial.C (MvPolynomial.X j) * line i F := by
  rw [map_mul, line_X]
  by_cases h : j = i <;> simp [h, mul_add, mul_comm, add_comm]
private theorem line_coeff {R : Type*} [CommSemiring R] (i : SeedVar) (F : SeedRow R) (n : ℕ) :
    (line i F).coeff n = K1_13_4_3.hasse (Finsupp.single i n) F := by
  classical
  induction F using MvPolynomial.induction_on generalizing n with
  | C c =>
    cases n <;> simp [line_C, K1_13_4_3.partial_C, Finsupp.single_eq_zero]
  | add P Q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, K1_13_4_3.hasse,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | mul_X P j hp =>
    rw [line_mul_X, Polynomial.coeff_add, Polynomial.coeff_C_mul, hp, K1_13_4_3.partial_mul_X]
    by_cases h : j = i
    · subst j
      cases n with
      | zero => simp [mul_comm]
      | succ n =>
        have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
        simp only [ite_true, Polynomial.coeff_mul_X, hp, Finsupp.mem_support_iff,
          Finsupp.single_eq_same, ← Finsupp.single_tsub, Nat.succ_sub_one]
        rw [ite_eq_left hn, mul_comm (MvPolynomial.X i)]
    · simp [h, Finsupp.single_eq_of_ne h, mul_comm]
def reserveCost (_p : Profile) (moving : Bool) : ℕ := if moving then (3*446) else 48243
def layerPower (e t : ℕ) : ℕ := 1 + (cfg.cut - t) / e
private theorem choose_coordinate {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A) {F f : GenericRow} (hF : F ≠ 0) (hcap : Caps secondBox F)
    (hf : f ∈ A) (hd : f ∣ F) :
    ∃ i : SeedVar, (∀ n, weightAt 446 (Finsupp.single i n) = n * reserveCost cfg moving) ∧
      ¬ f ∣ (line i f).coeff 1 := by
  classical
  cases moving with
  | false =>
    obtain ⟨j, hj⟩ := positive_jet_degree (hA.jets f hf)
    have hjet : jetTotal f ≤ 6820 :=
      (MvPolynomial.weightedTotalDegree_le_of_dvd _ hd hF).trans hcap.1
    have hdeg : f.degreeOf (some j) ≤ jetTotal f :=
      MvPolynomial.degreeOf_le_weightedTotalDegree
        (fun i : SeedVar => i.elim 0 (fun _ => 1)) (some j) Nat.one_pos f
    refine ⟨some j, ?_, transverse hj (hdeg.trans_lt (hjet.trans_lt (by decide)))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
  | true =>
    have hs : 0 < seedDegree f := hA.seed f hf
    have hdeg : seedDegree f ≤ 70000 := by
      simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hd hF).trans
          (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hcap.2.2.2)
    refine ⟨none, ?_, transverse hs (hdeg.trans_lt (by decide))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
theorem factor_power (moving : Bool) (A : Finset GenericRow) (F : GenericRow) (t : ℕ)
    (hA : FactorsFor moving A) (hcap : Caps secondBox F) (ht : t ≤ cfg.cut)
    (htest : ∀ f ∈ A, ∀ a, t + weightAt 446 a ≤ cfg.cut → f ∣ hasse a F) :
    factorProduct A ^ layerPower cfg (reserveCost cfg moving) t ∣ F := by
  classical
  by_cases hF : F = 0
  · rw [hF]
    exact dvd_zero _
  unfold factorProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hfg
    refine IsRelPrime.pow ((hA.irreducible f hf).isRelPrime_iff_not_dvd.mpr ?_)
    intro hd
    exact hA.different hf hg hfg ((hA.irreducible f hf).associated_of_dvd (hA.irreducible g hg) hd)
  · intro f hf
    have hdiv : f ∣ F := by
      simpa [weightAt, zero66] using htest f hf 0 (by simpa [weightAt] using ht)
    obtain ⟨i, hi, hsep⟩ := choose_coordinate cfg hA hF hcap hf hdiv
    apply pow_dvd_of_coeff (line i) (line_zero i)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hA.irreducible f hf)) hsep
    intro a ha
    rw [line_coeff]
    apply htest f hf
    rw [hi]
    have ha' : a ≤ (cfg.cut - t) / reserveCost cfg moving := by
      unfold layerPower at ha
      omega
    have hm := (Nat.mul_le_mul_right (reserveCost cfg moving) ha').trans
      (Nat.div_mul_le_self (cfg.cut - t) (reserveCost cfg moving))
    omega

private theorem has_nonzero_necessary {Γ s} {P : PoleData Γ s}
    (hr : Spectrum66 cfg.seed P cfg.cut cfg.rank) :
    ∃ Q : layerSpan cfg.seed P cfg.cut, Q ≠ 0 := by
  obtain ⟨r,hr,hb⟩ := hr
  have hp : 0 < ∑ t ∈ Finset.range (cfg.cut+1), r t := cfg.pos.trans_le hr
  obtain ⟨t,ht,hr'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  have he : t ≤ cfg.cut := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  obtain ⟨e,li,mem⟩ := hb t he
  let i : Fin (r t) := ⟨0,Nat.pos_of_ne_zero hr'⟩
  have hm : e i ∈ layerSpan cfg.seed P cfg.cut := by
    rw [←zero66 (e i)]
    exact derived66 cfg (mem i) 0 (by simpa [weightAt] using he)
  exact ⟨⟨e i,hm⟩,fun h => li.ne_zero i (congrArg Subtype.val h)⟩

private theorem select_row {Γ s} {P : PoleData Γ s}
    {F : GenericRow} (hF : F ≠ 0) (hr : Spectrum66 cfg.seed P cfg.cut cfg.rank) :
    ∃ G, G ∈ layerSpan cfg.seed P cfg.cut ∧ G ≠ 0 ∧
      ∀ f : GenericRow, Irreducible f → f ∣ F → f ∣ G →
        ∀ Q ∈ layerSpan cfg.seed P cfg.cut, f ∣ Q := by
  classical
  let N := layerSpan cfg.seed P cfg.cut
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let bad := (UniqueFactorizationMonoid.normalizedFactors (F)).toFinset.filter
    (fun f => ∃ Q ∈ N, ¬ f ∣ Q)
  let sub : Option ↥bad → Submodule GenericX N
    | none => ⊥
    | some f => (multiples f.val).comap N.subtype
  have hproper (i : Option ↥bad) : sub i ≠ ⊤ := by
    cases i with
    | none =>
      obtain ⟨Q, hQ⟩ := has_nonzero_necessary cfg hr
      intro h
      have hm : Q ∈ sub none := h ▸ Submodule.mem_top
      exact hQ ((Submodule.mem_bot GenericX).mp hm)
    | some f =>
      obtain ⟨Q, hQ, hnd⟩ := (Finset.mem_filter.mp f.property).2
      intro h
      have hm : (⟨Q, hQ⟩ : N) ∈ sub (some f) := h ▸ Submodule.mem_top
      exact hnd (mem_multiples.mp hm)
  haveI : Infinite GenericX := Infinite.of_injective _
    (IsFractionRing.injective (Polynomial Geom) GenericX)
  obtain ⟨G, hG⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥bad) (K := GenericX) (M := N) sub hproper
  refine ⟨G.val, G.property, ?_, fun f hf hdf hdg Q hQ => ?_⟩
  · intro h
    exact hG none ((Submodule.mem_bot GenericX).mpr (Subtype.ext h))
  · by_contra hn
    obtain ⟨p, hp, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF hf hdf
    have hp' : p ∈ bad := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hp, Q, hQ, fun h => hn (hassoc.dvd_iff_dvd_left.mpr h)⟩
    exact hG (some ⟨p, hp'⟩) (mem_multiples.mpr (hassoc.dvd_iff_dvd_left.mp hdg))

private theorem layer_divides {Γ s} {P : PoleData Γ s} {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A)
    (hcommon : ∀ f ∈ A, ∀ Q ∈ layerSpan cfg.seed P cfg.cut, f ∣ Q)
    {t : ℕ} (ht : t ≤ cfg.cut) :
    layerSpan cfg.seed P t ≤ multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) := by
  intro F hF
  apply mem_multiples.mpr (factor_power cfg moving A F t hA (wider (layerSpan_caps hF)).1 ht ?_)
  intro f hf a ha
  exact hcommon f hf _ (derived66 cfg hF a ha)
private theorem product_ne_zero {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A) :
    factorProduct A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f hf => (hA.irreducible f hf).ne_zero
set_option maxHeartbeats 2500000

def Screen {Γ s} (P : PoleData Γ s) (T : Table) : Prop :=
  ∀ t ≤ cfg.cut, ∀ F : GenericRow, F ∈ layerSpan cfg.seed P t → F ≠ 0 →
    cfg.seed+1-seedDegree F ≤ slots cfg.width T cfg.seed ((cfg.cut-t)/1338)

theorem terminal {Γ s} (P : PoleData Γ s)
    (hrank : Spectrum66 cfg.seed P cfg.cut cfg.rank)
    {a : ℕ} {T : Table} (scr : Screen cfg P ((cfg.seed,a)::T))
    (rankGap : 1338 * (total true cfg.width ((cfg.seed,a)::T) cfg.seed
      (RelaySum66.blocks (a-cfg.width)) * 7337760256) < cfg.rank) : False := by
  obtain ⟨r,hr,hb⟩ := hrank
  let R := (cfg.seed,a)::T
  let q (k : ℕ) := slots cfg.width R cfg.seed k * RelaySum66.weight true k * 7337760256
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) : r t ≤ q ((cfg.cut-t)/1338) := by
    let z := slots cfg.width R cfg.seed ((cfg.cut-t)/1338)
    have dvd : layerSpan cfg.seed P t ≤ multiples ((1:GenericRow)^0) := by
      intro F _
      exact mem_multiples.mpr (by simp)
    have bound : r t ≤ jointSlots 0 0 z := by
      refine RelayCap66Quotient.project (D:=1) (n:=0) one_ne_zero (hb t ht) dvd ?_ (by decide)
      intro Q hn hm
      simp only [pow_zero,one_mul] at hm ⊢
      have cap := layerSpan_caps hm
      exact ⟨by simpa using (show jetTotal Q ≤ 6820 from cap.1.1),
        by simpa using (show jetIndex Q ≤ 2270 from cap.1.2.1),scr t ht Q hm hn⟩
    change r t ≤ z * 1 * 7337760256
    rw [Nat.mul_one, show (7337760256 : ℕ) = 5686 * 1136^2 by decide, ← Nat.mul_assoc]
    exact bound
  have tail (k : ℕ) (hk : RelaySum66.blocks (a-cfg.width) ≤ k) : q k = 0 := by
    simp [q,R,slots,Nat.not_lt.mpr hk]
  have fit := cutoff_sum_le (W:=cfg.cut) (e:=1338) (by decide) r q cmp tail
  unfold q at fit
  rw [← Finset.sum_mul, ← RelaySum66.total_eq true cfg.width R cfg.seed
    (RelaySum66.blocks (a-cfg.width)) (Or.inl rfl)] at fit
  exact (not_le_of_gt rankGap) (hr.trans fit)

private theorem top_impossible {Γ s} {P : PoleData Γ s}
    {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut+1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan cfg.seed P t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan cfg.seed P t ≤ multiples (D ^ layerPower cfg 1338 t))
    {T : Table} (scr : Screen cfg P T)
    (rankGap : 1338 * (total false cfg.width T cfg.seed 1135 * 5686) < cfg.rank)
    (high : 0 < D.degreeOf (some 2)) : False := by
  obtain ⟨dt,dj⟩ := top_axes hD high
  let q (k : ℕ) := slots cfg.width T cfg.seed k * RelaySum66.weight false k * 5686
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) : r t ≤ q ((cfg.cut-t)/1338) := by
    let k := (cfg.cut-t)/1338
    let n := 1+k
    let z := slots cfg.width T cfg.seed k
    have bound : r t ≤ jointSlots n 0 z := by
      refine RelayCap66Quotient.project hD (hb t ht) (hdvd t ht) ?_ (by decide)
      intro Q hn hm
      have caps := RelayCap66Quotient.quotient_caps hD hn (layerSpan_caps hm)
      have h1 : n*jetTotal D + jetTotal Q ≤ 6820 := caps.1
      have h2 : n*jetIndex D + jetIndex Q ≤ 2270 := caps.2.1
      have p1 := Nat.mul_le_mul_left n dt
      have p2 := Nat.mul_le_mul_left n dj
      refine ⟨by omega,by omega,scr t ht _ hm (mul_ne_zero (pow_ne_zero _ hD) hn)⟩
    change r t ≤ z * (1135-k)^2 * 5686
    change r t ≤ z * 5686 * (1136-(1+k))^2 at bound
    rw [show 1136-(1+k)=1135-k by omega,Nat.mul_right_comm] at bound
    exact bound
  have tail (k : ℕ) (hk : 1135 ≤ k) : q k = 0 := by
    simp [q,RelaySum66.weight,Nat.sub_eq_zero_of_le hk]
  have fit := cutoff_sum_le (W:=cfg.cut) (e:=1338) (by decide) r q cmp tail
  unfold q at fit
  rw [← Finset.sum_mul, ← RelaySum66.total_eq false cfg.width T cfg.seed 1135 (Or.inr le_rfl)] at fit
  exact (not_le_of_gt rankGap) (hr.trans fit)

private theorem mixed_impossible {Γ s} {P : PoleData Γ s}
    {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut+1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan cfg.seed P t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan cfg.seed P t ≤ multiples (D ^ layerPower cfg 1338 t))
    (hc : ceiling cfg.seed cfg.rank) (b j u l : ℕ) (test : Test b j u l)
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) : False := by
  let q (k : ℕ) := if k < l then fee cfg.seed b j u (1+k) else 0
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) : r t ≤ q ((cfg.cut-t)/1338) := by
    let n := layerPower cfg 1338 t
    unfold q
    split_ifs with h
    · exact RelayCap66Quotient.mixed_project hD (hb t ht) (hdvd t ht) hB hJ hU
    · have large : 1+l ≤ n := by unfold n layerPower; omega
      have a1 := Nat.mul_le_mul_right b large
      have a2 := Nat.mul_le_mul_right j large
      have a3 := Nat.mul_le_mul_right u large
      have hx := cfg.hi
      have htst := test.tail
      exact (RelayCap66Quotient.vanish hD (hb t ht) (hdvd t ht) hB hJ hU
        (show 6820 < n*b ∨ 2270 < n*j ∨ cfg.seed < n*u by omega)).le
  have fit := cutoff_sum_le (W:=cfg.cut) (n:=l) (e:=1338) (by decide)
    r q cmp (fun _ h => if_neg (Nat.not_lt.mpr h))
  have eq : (∑ k ∈ Finset.range l, q k) =
      Contact83TaperBudget.sumRange (fun k => fee cfg.seed b j u (1+k)) l := by
    rw [Contact83TaperBudget.sumRange_eq]
    exact Finset.sum_congr rfl (fun _ hk => if_pos (Finset.mem_range.mp hk))
  rw [eq] at fit
  exact (not_le_of_gt (test.lt cfg.lo cfg.hi hc)) (hr.trans fit)

theorem select (Γ : Finset K) (s : K → Polynomial K) (P : PoleData Γ s)
    {Xcap : ℕ} (hX : Xcap ≤ 59600) (F : GenericRow) (hF : F ≠ 0)
    (hFCaps : Caps27 Xcap secondBox F) (hRank : Spectrum66 cfg.seed P cfg.cut cfg.rank)
    {T : Table} (scr : Screen cfg P T)
    (rankGap : 1338 * (total false cfg.width T cfg.seed 1135 * 5686) < cfg.rank)
    (hc : ceiling cfg.seed cfg.rank) :
    ∃ G, G ∈ layerSpan cfg.seed P cfg.cut ∧
      Nonempty (RelayCap66.CommonPair70 Xcap cfg.seed F G) := by
  classical
  obtain ⟨G,hG,hGne,hchoose⟩ := select_row cfg hF hRank
  obtain ⟨r,hr,hb⟩ := hRank
  refine ⟨G,hG,factor_pair70 hX _ _ hF hGne hFCaps (wider (layerSpan_caps hG)) ?_⟩
  intro A hA hcomm
  have hdiv (t : ℕ) (ht : t ≤ cfg.cut) :
      layerSpan cfg.seed P t ≤ multiples (factorProduct A ^ layerPower cfg 1338 t) :=
    layer_divides cfg hA
      (fun f hf => hchoose f (hA.irreducible f hf) (hcomm f hf).1 (hcomm f hf).2) ht
  have hD := product_ne_zero hA
  have empty (hs : seedDegree (factorProduct A) = 0) : jetTotal (factorProduct A) = 0 := by
    by_cases hn : A.Nonempty
    · obtain ⟨f,hf⟩ := hn
      have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
      have hd : seedDegree f ≤ seedDegree (factorProduct A) := by
        simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
          MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hfd hD
      have hp : 0 < seedDegree f := hA.seed f hf
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [factorProduct,jetTotal,MvPolynomial.weightedTotalDegree]
  obtain ⟨ht,hj,hu,hts,hjs⟩ := RelayCaps66.classify _ _ _ (index_le_total _) empty
    (mixed_impossible cfg hD hr hb hdiv hc)
  refine ⟨ht,hj,hu,hts,hjs,?_⟩
  intro f hf
  have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
  have hd : f.degreeOf (some 2) ≤ (factorProduct A).degreeOf (some 2) := by
    simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
      MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (some 2 : SeedVar) 1) hfd hD
  by_contra h
  exact top_impossible cfg hD hr hb hdiv scr rankGap (by omega)
end
end Koala6971.RelayFactors66
end

#print axioms Koala6971.RelayFactors66.select
