import ProximityPrize.SubmissionLower.RelaySelect66
import ProximityPrize.SubmissionLower.Finish14Window7000

/-! A common bank and a chain of contact widths for heights 261 through 446. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala7000.Relay66

section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

open Koala6971.DiscreteResultant (volumePrefix)

private def slope (w : ℕ) := slopeValue 1338 47729 w
def volume (w : ℕ) := volumePrefix (slope w) ((w + 1337) / 1338)
private theorem slope_sum {n w : ℕ} (fit : w ≤ 1338*n) :
    (∑ i : Fin n, slope w i.val) = volume w :=
  sum_trim _ _ ((w + 1337) / 1338) _ (by omega)
    (by intro i hi; unfold slope slopeValue; omega) rfl

private theorem slope_le (a b i j : ℕ) :
    slope (a+b) (i+j) ≤ slope a i + slope b j := by
  have hl : a ≤ 1338*i + 47729*slope a i := by unfold slope slopeValue; omega
  have hr : b ≤ 1338*j + 47729*slope b j := by unfold slope slopeValue; omega
  unfold slope slopeValue
  omega

private def colHeight (a b : ℕ) {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => slope a i) (fun i:Fin n => slope b i)

private theorem resultant_order {x y a b : ℕ}
    (ha : a ≤ 1338*x) (hb : b ≤ 1338*y)
    (hc : volume a + volume b + 4502 ≤ volume (a+b))
    {R:Type*} [CommRing R] (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,1338 * i + 47729 * l < a → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,1338 * i + 47729 * l < b → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 4502 ∣ Polynomial.resultant F G x y:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (slope a i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold slope slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (slope b i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold slope slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => slope (a+b) i.val) (colHeight a b (m:=x) (n:=y))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=slope_le a b j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show slope (a+b) i.val - slope a j.val ≤ slope b (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=slope_le a b (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show slope (a+b) i.val - slope b j.val ≤ slope a (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right]
    rw [slope_sum ha, slope_sum hb, slope_sum (show a+b ≤ 1338 * (x+y) by omega)]
    exact hc

end Determinants

section ContactElimRay80
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private theorem mixedWeight80_pos {cap:ℕ} (positive:0 < 3 * cap) {a:SeedVar →₀ ℕ} (ha:a ≠ 0) :
    0 < weightAt80 cap a:=by
  by_contra! h
  change (3 * cap) * a none + 47729 * a.some.degree ≤ 0 at h
  have hn:a none = 0:=by
    by_contra hn
    have:=Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd:a.some.degree = 0:=by omega
  have hs:= (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order80_cancel_coeff {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow) (d:ℕ)
    (hA:A.coeff 0 ≠ 0) (hAB: ∀ a,weightAt80 cap a < d → (A * B).coeff a = 0) :
    ∀ a,weightAt80 cap a < d → B.coeff a = 0:=by
  classical
  suffices h: ∀ n a,weightAt80 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab:=hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs:=Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁:b.1 ≠ 0:=by
        intro hz; apply hbne; exact Prod.ext hz (by simpa [hz] using hs)
      have hw:=weightAt80_add cap b.1 b.2
      rw [hs,ha] at hw
      have hpos:=mixedWeight80_pos positive hb₁
      rw [ih (weightAt80 cap b.2) (by omega) b.2 rfl (by omega),mul_zero]

private theorem mixedOrder80_cancel {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow)
    (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ)
    (hA:MvPolynomial.eval (atPoint z y) A ≠ 0) (h:OrderAtHeight80 cap (A * B) z y d) :
    OrderAtHeight80 cap B z y d:=by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order80_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const80]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private def ray80 (v:Fin 3 → GenericX):Lower →+* Polynomial GenericX:=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray80_monomial (v:Fin 3 → GenericX) (a:Fin 3 →₀ ℕ) (c:GenericX) :
    ray80 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)):=by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray80,MvPolynomial.eval₂Hom_monomial,MvPolynomial.eval_monomial,mul_pow,Finsupp.prod]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply,← mul_assoc]
  simp only [map_mul,map_prod,map_pow]

private theorem ray80_coeff (v:Fin 3 → GenericX) (Q:Lower) (j:ℕ) :
    (ray80 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q):=by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray80_monomial,coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h:a.degree = j
    · simp [h]
    · simp [Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add,coeff_add,hQ,hR,map_add,map_add]

private theorem line_translation80 (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray80 v):=by
  let e:= (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left:= (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray80 v).comp (K1_13_4.translate y))).comp e)
  let right:= (mapRingHom (ray80 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he:left = right:=by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left,right,e,K1_13_4.translate,ray80]
    · intro i; cases i <;> simp [left,right,e,K1_13_4.translate,ray80,atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX)
    (d:ℕ) (hF:OrderAtHeight80 cap F z y d) :
    ∀ i j,(3 * cap) * i + 47729 * j < d →
      ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0:=by
  intro i j h
  change ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation80,coeff_map,ray80_coeff]
  suffices hc:MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc,map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem:a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support:=by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb:=hF _ hmem
  have hweight:weightAt80 cap (a.optionElim i) = (3 * cap) * i + 47729 * j:=by
    change (3 * cap) * a.optionElim i none + 47729 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none,Finsupp.some_optionElim,hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays80 (Q:Lower) (y:Fin 3 → GenericX) (d:ℕ)
    (h: ∀ v,Polynomial.X ^ d ∣ ray80 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d:=by
  let _:Infinite GenericX:=Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm:MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0:=by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← ray80_coeff]
    exact (X_pow_dvd_iff (n:=d) (f:=ray80 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc:=congrArg (fun P:Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order80_pad {cap d:ℕ} {F:GenericRow} {z:GenericX} {y:Fin 3 → GenericX}
    (a:Polynomial Geom) (h:OrderAtHeight80 cap F z y d) :
    OrderAtHeight80 cap (pad F a) z y d:=by
  classical
  intro m hm
  rw [pad,map_mul] at hm
  obtain ⟨u,hu,v,_,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt80_add]; exact Nat.le_add_right _ _)

open K1_13_4_6 (deg_resultant deg_pad_coeff)

open RelaySum66 (Table Excludes slots total blocks)
open Koala6971.RelayFactors66 (Profile Screen)
open Koala7054.Columns.Tight (credit paid66 relayRank)
open Koala7054.Layer (spectrum66 Spectrum66)
open K1_13_4_6 (asSeedPoly_ne_zero)
open Koala6979.Proof04 (idx)
open Koala6979.Finish14 (lower_order_mem)

def Good (Γ : Finset K) (s : K → Polynomial K) :=
  ∃ E ⊆ Γ, E.card ≤ 59600 ∧ Nonempty (Koala6979.Solve14.Pair Γ E s)

private theorem assemble {Γ : Finset K} {s : K → Polynomial K} {E : Finset K}
    (P H R : Lower) (sub : E ⊆ Γ) (hc : E.card ≤ 59600) (hpn : P ≠ 0) (hn : H ≠ 0)
    (ne : R ≠ 0) (hr : R.totalDegree + 9004 * P.totalDegree ≤ 210145900)
    (hj : lowerIndex R + 9004 * lowerIndex P ≤ 71070000)
    (ht : H.totalDegree ≤ 338) (hi : lowerIndex H ≤ 101)
    (orders : ∀ γ ∈ Γ, γ ∉ E → MvPolynomial.eval (trajectory (extend (s γ))) (P * H) = 0 ∨
      LowerOrder R (trajectory (extend (s γ))) 9004) : Good Γ s := by
  have tb : (R * P ^ 9004).totalDegree ≤ 210145900 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) _).trans hr)
  simp only [lowerIndex_eq_weighted] at hj hi
  have ib : idx (R * P ^ 9004) ≤ 71070000 :=
    (MvPolynomial.weightedTotalDegree_mul_le Fin.val _ _).trans
      ((Nat.add_le_add_left (MvPolynomial.weightedTotalDegree_pow_le Fin.val P 9004) _).trans hj)
  refine ⟨E,sub,hc,⟨⟨R * P ^ 9004,H,mul_ne_zero ne (pow_ne_zero _ hpn),hn,tb,ib,ht,hi,?_⟩⟩⟩
  intro a ha hH
  -- Keep both powers symbolic during ideal membership inference.
  generalize (9004 : ℕ) = n at orders ⊢
  rw [Koala6979.Solve14.mark3_eq] at hH ⊢
  obtain ⟨hg,hne⟩ := mem_sdiff.mp ha
  rcases orders a hg hne with h | h
  · rw [map_mul] at h
    have hp := (mul_eq_zero.mp h).resolve_right (fun hz => hH (RingHom.mem_ker.mpr hz))
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (RingHom.mem_ker.mpr hp) n)
  · exact Ideal.mul_mem_right _ _ (lower_order_mem h)

private theorem seed_translation (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) :
    ((asSeedPoly F).map (MvPolynomial.eval y)).taylor z =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map
        (MvPolynomial.eval (fun _ : Fin 3 => (0 : GenericX))) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C z)).comp
    ((mapRingHom (MvPolynomial.eval y)).comp e)
  let right := (mapRingHom (MvPolynomial.eval (fun _ : Fin 3 => (0 : GenericX)))).comp
    (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left,right,e,K1_13_4.translate]
    · intro i; cases i <;> simp [left,right,e,K1_13_4.translate,atPoint]
  exact DFunLike.congr_fun he F

private theorem low_seed {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX} {a : ℕ}
    (ord : OrderAtHeight80 446 F z y a) (small : 1338 * seedDegree F < a) (i : ℕ) :
    MvPolynomial.eval y ((asSeedPoly F).coeff i) = 0 := by
  let g := (asSeedPoly F).map (MvPolynomial.eval y)
  have zero : g.taylor z = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    by_cases h : j ≤ seedDegree F
    · unfold g
      rw [seed_translation,coeff_map,MvPolynomial.eval_zero',MvPolynomial.constantCoeff_eq]
      change ((MvPolynomial.optionEquivLeft GenericX (Fin 3)
        (K1_13_4.translate (atPoint z y) F)).coeff j).coeff 0 = 0
      rw [MvPolynomial.optionEquivLeft_coeff_coeff]
      apply orderAtHeight80_iff_coeff.mp ord
      have hz : (0 : Fin 3 →₀ ℕ).degree = 0 := by
        change ((0 : Fin 3 →₀ ℕ).sum fun _ n => n) = 0
        simp
      rw [weightAt80,Finsupp.optionElim_apply_none,Finsupp.some_optionElim,hz]
      omega
    · apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_taylor]
      have he : (asSeedPoly F).natDegree = seedDegree F := by
        simp only [asSeedPoly,MvPolynomial.natDegree_optionEquivLeft,seedDegree]
      exact natDegree_map_le.trans_lt (he.trans_lt (Nat.lt_of_not_ge h))
  have hz : g = 0 := by
    apply (Polynomial.taylorEquiv z).injective
    rw [map_zero]
    exact zero
  have he := congrArg (fun p : Polynomial GenericX => p.coeff i) hz
  simpa only [g,coeff_map,Polynomial.coeff_zero] using he

private theorem pure_lower {Γ : Finset K} {s : K → Polynomial K} {P : PoleData Γ s}
    {F : GenericRow} (hne : F ≠ 0) (cap : Caps secondBox F) {a : ℕ}
    (ord : ∀ γ ∈ Γ, OrderAtHeight80 446 F (inclConst (P.z γ)) (trajectory (extend (s γ))) a)
    (small : 1338 * seedDegree F < a) : Good Γ s := by
  let i := (asSeedPoly F).natDegree
  let A := (asSeedPoly F).coeff i
  have ha : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (asSeedPoly_ne_zero hne)
  have deg (w : Fin 3 → ℕ) : K1_13_4_6.deg w A ≤
      K1_13_4_6.deg (fun o : SeedVar => o.elim 0 w) F := by
    have h := deg_pad_coeff w F 1 i
    rw [K1_13_4_6.asSeedPoly_pad,Polynomial.map_one,mul_one] at h
    exact h
  have atot : A.totalDegree ≤ 6820 := by
    have h := deg (1 : Fin 3 → ℕ)
    unfold K1_13_4_6.deg at h
    rw [MvPolynomial.weightedTotalDegree_one] at h
    refine le_trans ?_ (show jetTotal F ≤ 6820 from cap.1)
    simpa only [Pi.one_def, jetTotal] using h
  have aidx : lowerIndex A ≤ 2300 := by
    rw [lowerIndex_eq_weighted]
    exact (deg Fin.val).trans cap.2.1
  refine assemble (E:=∅) A 1 1 (Finset.empty_subset Γ) (by simp) ha one_ne_zero one_ne_zero ?_ ?_ ?_ ?_ ?_
  · rw [MvPolynomial.totalDegree_one]; omega
  · have : lowerIndex 1 = 0 := by simp [lowerIndex_eq_weighted,MvPolynomial.weightedTotalDegree]
    rw [this]; omega
  · simp
  · simp [lowerIndex_eq_weighted,MvPolynomial.weightedTotalDegree]
  · intro γ hγ _
    left
    rw [mul_one]
    exact low_seed (ord γ hγ) small i
private theorem eliminate_common_7700 {cap first second:ℕ} (positive:0 < 3 * cap)
    (Γ:Finset K) (z:K → Geom) (S:K → Polynomial Geom) (hzinj:Function.Injective z)
    {x y : ℕ} {F G:GenericRow} (D:RelayCap66.CommonPair70 x y F G)
    (hF : F ≠ 0) (hFC : RelayCap66.Caps27 x secondBox F)
    (hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight80 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (book:Finset K) (P R:Lower),book ⊆ Γ ∧ book.card ≤ 59600 ∧ P ≠ 0 ∧ R ≠ 0 ∧
      P.totalDegree + jetTotal D.left ≤ 6820 ∧ lowerIndex P + jetIndex D.left ≤ 2300 ∧
      R.totalDegree ≤ 338 ∧ lowerIndex R ≤ 101 ∧
      ∀ γ ∈ Γ,γ ∉ book → MvPolynomial.eval (trajectory (S γ)) (P * R) = 0 ∨
        (OrderAtHeight80 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight80 cap D.right (inclConst (z γ)) (trajectory (S γ)) second):=by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f:GenericRow) (hf:f ∈ D.moving):f ≠ 0:= (D.moving_kind f hf).1.ne_zero
  have mov_total: (∑ f ∈ D.moving,jetTotal f) ≤ 17:=by
    simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index: (∑ f ∈ D.moving,jetIndex f) ≤ 4:=by
    simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed: (∑ f ∈ D.moving,seedDegree f) ≤ 101:=by
    simpa only [seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed,seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f:GenericRow) (hf:f ∈ D.moving):seedDegree f ≤ combinedSeed:=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f:GenericRow) (hf:f ∈ D.moving):=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P:Lower:= ∏ f ∈ D.fixed,q f
  let R:Lower:= ∏ f ∈ D.moving,r f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Rn:R ≠ 0:=Finset.prod_ne_zero_iff.mpr rn
  have Pt:P.totalDegree = ∑ f ∈ D.fixed,jetTotal f:=by
    unfold P
    rw [total_prod _ _ qn]
    exact Finset.sum_congr rfl qt
  have Pi:lowerIndex P = ∑ f ∈ D.fixed,jetIndex f:=by
    unfold P
    rw [index_prod _ _ qn]
    exact Finset.sum_congr rfl qi
  have div : (∏ f ∈ D.fixed, f) * D.left ∣ F := by
    refine dvd_trans ?_ (dvd_of_eq D.left_eq.symm)
    apply mul_dvd_mul_right
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.prod_dvd_prod_of_dvd _ _ fun f hf => dvd_pow_self f (D.fixed_pos f hf).ne') _) _
  have Jt : jetTotal ((∏ f ∈ D.fixed, f) * D.left) ≤ 6820 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.1
  have Ji : jetIndex ((∏ f ∈ D.fixed, f) * D.left) ≤ 2300 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.2.1
  have Jn : (∏ f ∈ D.fixed, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fix_ne
  have T : P.totalDegree + jetTotal D.left ≤ 6820 := by
    rw [Pt]
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Jt
  have I : lowerIndex P + jetIndex D.left ≤ 2300 := by
    rw [Pi]
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Ji
  have Rt:R.totalDegree ≤ 338:=by
    change (∏ f ∈ D.moving,r f).totalDegree ≤ 338
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,(2 * combinedSeed) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]
            simp only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
            ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri:lowerIndex R ≤ 101:=by
    change lowerIndex (∏ f ∈ D.moving,r f) ≤ 101
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,((2 * combinedSeed) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving,f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,seed_eq]
          simp only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
          ring
      _ ≤ _ := D.moving_index_seed
  let book:=seedBook Γ z D.pure
  have hbook:book.card ≤ 59600:=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book,P,R,fun _ h => (mem_seedBook.mp h).1,hbook,Pn,Rn,T,I,Rt,Ri,?_⟩
  · intro γ hγ hnot
    let a:=inclConst (z γ)
    let y:=trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn:MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f:GenericRow) (hf:f ∈ D.fixed):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f:GenericRow) (hf:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      intro h0; exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp:D.pure.eval a ≠ 0:=fun he => hnot (mem_seedBook.mpr ⟨hγ,he⟩)
    let A:=pureSeed D.pure * (∏ f ∈ D.fixed,f ^ D.exponent f) * (∏ f ∈ D.moving,f ^ D.exponent f)
    have hA:MvPolynomial.eval (atPoint a y) A ≠ 0:=by
      simp only [A,map_mul,map_prod,map_pow,pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder80_cancel positive A D.left a y _ hA ?_,
      mixedOrder80_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A,← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A,← D.right_eq] using (hOrders γ hγ).2


def Reach {Γ : Finset K} {s : K → Polynomial K} (P : PoleData Γ s) (x a : ℕ) : Prop :=
  ∃ F : GenericRow, F ≠ 0 ∧ RelayCap66.Caps27 x secondBox F ∧
    ∀ γ ∈ Γ, OrderAtHeight80 446 F (inclConst (P.z γ)) (trajectory (extend (s γ))) a


private theorem layer_order {Γ:Finset K} {s:K → Polynomial K}
    {P : PoleData Γ s} {y t d : ℕ} (ht : t+d ≤ 901083706) {F : GenericRow}
    (hF : F ∈ RelayCap66Slots.layerSpan y P t) {γ} (hγ : γ ∈ Γ) :
    OrderAtHeight80 446 F (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  intro a ha
  exact (show d ≤ 901083706-t by omega).trans (hF.2 γ hγ a ha)

private theorem screen {Γ:Finset K} {s:K → Polynomial K} (P:PoleData Γ s)
    (bad : ¬Good Γ s) (cfg : Profile) {T : Table} (old : Excludes (Reach P) T) :
    Screen cfg P T := by
  intro t ht F hF ne
  have cap := RelayCap66Slots.wider (RelayCap66Slots.layerSpan_caps hF)
  have room := cfg.room
  let k := (cfg.cut-t)/1338
  let d := cfg.width+1338*k
  have fit : t + d ≤ 901083706 := by
    unfold d k
    unfold Profile.cut at ht ⊢
    omega
  have low : d ≤ 1338*seedDegree F := by
    by_contra! h
    exact bad (pure_lower (P:=P) ne cap.1 (fun γ hγ => layer_order fit hF hγ) h)
  refine RelaySum66.slots_le (k:=k) (b:=cfg.width) old cap.2 low ?_
  intro x a hx ha
  exact ⟨F,ne,⟨cap.1,hx⟩,fun γ hγ => layer_order
    (show t+a ≤ 901083706 from (Nat.add_le_add_left (show a ≤ d from ha) t).trans fit) hF hγ⟩

structure Step (x a b : ℕ) (T : Table) : Prop where
  sx : x ≤ 8586
  sy : 15406-x ≤ 13700
  room : b ≤ min (credit (15406-x)) 901083706
  paid : paid66 (15406-x)
  left : a ≤ 1338*x
  right : b ≤ 1338*(15406-x)
  det : volume a + volume b + 4502 ≤ volume (a+b)
  mix : RelayCaps66.ceiling (15406-x) (relayRank (15406-x) b)
  top : 1338 * (total false b T (15406-x) 1135 * 5686) < relayRank (15406-x) b

structure Rules (E : ℕ → ℕ → Prop) : Prop where
  down : ∀ {x y a}, y ≤ x → ¬E x a → ¬E y a
  step : ∀ {x a b T}, Step x a b T → Excludes E T → ¬E x a
  close : ∀ {y a T}, 6820 ≤ y → y ≤ 13700 → paid66 y →
    1338 * (total true 0 ((y,a)::T) y (blocks (a-0)) * 7337760256) < relayRank y 0 →
    Excludes E ((y,a)::T) → False

private theorem degree_charge (x y b r u p s : ℕ) (hy : 6820 ≤ y)
    (hxy : x+y=15406) (h : r ≤ x*b+y*u) (ha : p+u ≤ b) (hs : s ≤ 2*r) :
    s+9004*p ≤ 2*15406*b := by
  have h1 := Nat.mul_le_mul_left y ha
  have h2 := Nat.mul_le_mul_right p hy
  have h3 := congrArg (fun n : ℕ => n*b) hxy
  nlinarith only [h,h1,h2,h3,hs,Nat.zero_le p]



private theorem contact_pair {Γ:Finset K} {s:K → Polynomial K}
    (P:PoleData Γ s) (cfg:Profile)
    {x a : ℕ} (sumseed : x+cfg.seed = 15406)
    (F : GenericRow) (hne:F ≠ 0) (hc : RelayCap66.Caps27 x secondBox F)
    (ho : ∀ γ ∈ Γ, OrderAtHeight80 446 F (inclConst (P.z γ)) (trajectory (extend (s γ))) a)
    (right:Spectrum66 cfg.seed P cfg.cut cfg.rank)
    {T : Table} (scr : Screen cfg P T)
    (rankGap : 1338 * (total false cfg.width T cfg.seed 1135 * 5686) < cfg.rank)
    (mix : RelayCaps66.ceiling cfg.seed cfg.rank)
    (det: ∀ F G:Polynomial (Polynomial GenericX),
      (∀ i t:ℕ,1338*i + 47729*t < a → (F.coeff i).coeff t = 0) →
      (∀ i t:ℕ,1338*i + 47729*t < cfg.width → (G.coeff i).coeff t = 0) →
      (Polynomial.X:Polynomial GenericX)^4502 ∣ resultant F G x cfg.seed) : Good Γ s := by
  obtain ⟨G,hG,⟨D⟩⟩ := Koala6971.RelayFactors66.select cfg Γ s P
    (Xcap:=x) (by omega) F hne hc right scr rankGap mix
  have cb : cfg.cut + cfg.width ≤ 901083706 := by
    have := cfg.room
    unfold Profile.cut
    omega
  have hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 446 F (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight80 446 G (inclConst (P.z γ))
        (trajectory (extend (s γ))) cfg.width :=
    fun γ hγ => ⟨ho γ hγ,layer_order cb hG hγ⟩
  obtain ⟨book,A,Q,hsub,hcard,hA,hQ,htA,hiA,htQ,hiQ,hcover⟩:=
    eliminate_common_7700 (cap:=446) (by decide) Γ P.z (fun γ => extend (s γ))
      P.injective D hne hc hOrders
  obtain ⟨l,m,hl,hm,hn⟩:=RelayCap66.padding_exists27 D.left_ne D.right_ne D.proper
    D.left_caps.2 D.right_caps.2
  let R:=RelayCap66.seedResultant27 x cfg.seed (pad D.left l) (pad D.right m)
  have tr : R.totalDegree ≤ x * 6820 + cfg.seed * jetTotal D.left := by
    have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad D.left l))
      (asSeedPoly (pad D.right m)) x cfg.seed (jetTotal D.left) 6820
      (fun i => deg_pad_coeff _ D.left l i)
      (fun i => (deg_pad_coeff _ D.right m i).trans D.right_caps.1.1)
    simpa only [R,RelayCap66.seedResultant27,MvPolynomial.weightedTotalDegree_one] using h
  have ir : lowerIndex R ≤ x * 2300 + cfg.seed * jetIndex D.left := by
    rw [lowerIndex_eq_weighted]
    exact deg_resultant Fin.val (asSeedPoly (pad D.left l))
      (asSeedPoly (pad D.right m)) x cfg.seed (jetIndex D.left) 2300
      (fun i => deg_pad_coeff _ D.left l i)
      (fun i => (deg_pad_coeff _ D.right m i).trans D.right_caps.1.2.1)
  let S := R^2
  have hS : S ≠ 0 := pow_ne_zero _ hn
  have tS : S.totalDegree + 9004 * A.totalDegree ≤ 210145900 := by
    have hs : S.totalDegree ≤ 2 * R.totalDegree := MvPolynomial.totalDegree_pow R 2
    exact (degree_charge _ _ _ _ _ _ _ cfg.lo sumseed tr htA hs).trans (by decide)
  have iS : lowerIndex S + 9004 * lowerIndex A ≤ 71070000 := by
    have hs : lowerIndex S ≤ 2 * lowerIndex R := by
      rw [lowerIndex_eq_weighted,lowerIndex_eq_weighted]
      exact MvPolynomial.weightedTotalDegree_pow_le Fin.val R 2
    exact (degree_charge _ _ _ _ _ _ _ cfg.lo sumseed ir hiA hs).trans (by decide)
  refine assemble A Q S hsub hcard hA hQ hS tS iS htQ hiQ ?_
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder S (trajectory (extend (s γ))) 9004
    apply order_of_rays80
    intro v
    rw [show S = R * R from pow_two R,map_mul,map_mul,
        show 9004 = 4502+4502 by decide,pow_add]
    suffices hv : (Polynomial.X:Polynomial GenericX)^4502 ∣
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R) from mul_dvd_mul hv hv
    have hline :
        resultant ((asSeedPoly (pad D.left l)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right m)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          x cfg.seed =
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R):=by
      unfold R RelayCap66.seedResultant27
      rw [resultant_map_map,RingHom.comp_apply]
    rw [← hline,← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans hl.le) (natDegree_map_le.trans hm.le)]
    exact det _ _
      (line_order80 446 (pad D.left l) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad l ho.1))
      (line_order80 446 (pad D.right m) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad m ho.2))



theorem good {u del} {M : P1.ModelAt 35619 u del} {Γ:Finset K}
    (F₀ : P1.FamilyAt 178798 M Γ) (finish : ∀ E, Rules E → False)
    (P:PoleData Γ F₀.scalar) (hz : P.z = fun γ => embed (M.label γ))
    (lo:261 ≤ M.overhead) (hi:M.overhead ≤ 446) : Good Γ F₀.scalar := by
  by_contra bad
  apply finish (Reach P)
  constructor
  · rintro x y a hxy hx ⟨F,hne,hcap,ho⟩
    exact hx ⟨F,hne,⟨hcap.1,hcap.2.trans hxy⟩,ho⟩
  · intro x a b T st old
    rintro ⟨F,hne,cap,ord⟩
    have sx := st.sx
    have small : 6820 ≤ 15406-x := by omega
    let cfg : Profile := ⟨15406-x,b,small,st.sy,st.room,(Nat.zero_le _).trans_lt st.top⟩
    have right := spectrum66 F₀ lo hi hz (cfg.hi.trans (by decide)) st.paid cfg.room
    have scr := screen P bad cfg old
    apply bad
    exact contact_pair P cfg (x:=x) (a:=a)
      (by change x+(15406-x)=15406; omega) F hne cap ord right scr st.top st.mix
      (resultant_order st.left st.right st.det (R:=GenericX))
  · intro y a T small big paid rankGap old
    let cfg : Profile := ⟨y,0,small,big,Nat.zero_le _,(Nat.zero_le _).trans_lt rankGap⟩
    have right := spectrum66 F₀ lo hi hz (cfg.hi.trans (by decide)) paid cfg.room
    exact Koala6971.RelayFactors66.terminal cfg P right
      (a:=a) (T:=T) (screen P bad cfg old) rankGap

end
end ContactElimRay80

noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Geom embed extend PoleData)
open ProximityPrize.Benchmark
open scoped Polynomial BigOperators Classical

section Family
variable {u:P1.Words} {del:Finset I} {Γ:Finset K}
variable {C₀ N : ℕ} (M:P1.ModelAt C₀ u del) (F:P1.FamilyAt N M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo:261 ≤ M.overhead) (hi:M.overhead ≤ 446) :
    ∃ P:PoleData Γ F.scalar,P.H.natDegree = M.overhead.toNat ∧
      P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      P.c = extend M.factor ∧ P.q = extend M.Q ∧
      P.a₀ = extend M.A₀ ∧ P.a₁ = extend M.A₁:=by
  have room:M.overhead.toNat ≤ (extend M.E).natDegree:=by
    rw [extend,natDegree_map]
    unfold P1.ModelAt.overhead
    omega
  obtain ⟨H,mon,deg,div⟩:=K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B:Polynomial K} (h:IsCoprime B M.E):IsCoprime (extend B) H:=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ:K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁:=by
    simp only [P1.ModelAt.amplitude,extend,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C]
  have regular (i:I):H.eval (embed (node i)) ≠ 0:=by
    intro hz
    have hn: (extend M.E).eval (embed (node i)) ≠ 0:=by
      rw [extend,Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U,hu⟩:=div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu,eval_mul,hz,zero_mul]
  have inj:Function.Injective (fun γ => embed (M.label γ)):=by
    intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H,mon,⟨by omega,by omega⟩,regular,?_,fun γ => embed (M.label γ),inj,
    extend M.factor,extend M.Q,extend M.A₀,extend M.A₁,
    unit M.coprime_factor.symm,unit M.offset_reduced,unit M.first_amplitude_unit,
    ?_,?_⟩,deg,div,rfl,rfl,rfl,rfl,rfl⟩
  · intro γ hγ
    rw [deg]
    exact scalar_degree M F γ hγ
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd:M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q:=by
      refine ⟨M.decoder (F.mark γ hγ).bad,?_⟩
      rw [← (F.mark γ hγ).identity,sub_add_cancel]
    simpa only [extend,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)


end Family

theorem family_contact1640 {u:P1.Words} {del:Finset I} {Γ:Finset K}
    (M : P1.ModelAt 35619 u del) (F : P1.FamilyAt 178798 M Γ)
    (finish : ∀ E, Rules E → False) (lo:261 ≤ M.overhead) (hi:M.overhead ≤ 446) :
    Good Γ F.scalar:=by
  obtain ⟨P,_,_,hz,_⟩ := pole_of_family M F lo hi
  exact good F finish P hz lo hi

end
end Koala7000.Relay66
#print axioms Koala7000.Relay66.family_contact1640
