import ProximityPrize.SubmissionLower.Jet4_Subcase2b77AncEnvelope
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Subcase2b77AncExtract

noncomputable section

open Finset MvPolynomial
open K1 (K)
open K1_13 (Geom Row shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoJets toGeneric)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 jetColumns24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen height_comap_genToGeo_eq
  orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mem_symPow orderAtPrimeGen_mul)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface)
open scoped BigOperators Classical

open Koala6978.Jet4.Subcase2b77AncBoxCount (boxCount boxCount_eq)
open Koala6978.Jet4.Subcase2b77AncEnvelope (requiredWeight BoxRow term total rowFor valid valid_all total_lt)
open Koala6978.Jet4.Subcase2b77AncSupply (layerSupply77)
open Koala6978.Jet4.Subcase2bPers24Base (jetSubmodule24000 jetBoxSubmodule24 jetSubmodule24000_finite
  jetSubmodule24000_finrank jetBoxSubmodule24_le_jetSubmodule24000 jetBoxSubmodule24_le_box4
  jetBoxSubmodule24_finrank ambCount24000_lb32_le S4_24000)
open Koala6978.Jet4.Subcase2bCore (mem_box4Submodule_iff grassmann_inf_finrank)

private theorem genToGeo_toGen_core (P : Row 4) : genToGeo (toGen P) = toGeneric P :=
  MvPolynomial.map_map _ _ P

private theorem w17_kill_24K22_with_200_77_sound {wr3 w200 R : ℕ}
    (hw200_hi : w200 ≤ 80) (hsum_ge : 601 ≤ wr3 + w200)
    (V : ℕ → Submodule GenericField GenJets)
    (hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp))
    (hV_need : layerSupply77 ≤ ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r))
    (hno_small : ∀ r, 24 ≤ r → ∀ f : GenJets, f ≠ 0 → f ∈ V r →
      requiredWeight wr3 w200 r ≤ linWeight 1 7 0 (shape4 f)) : False := by
  let cols := jetColumns24000
  let sym := symCount24000
  have hcard : cols.card = sym := Koala6978.Jet4.Row4Bank24000.jetColumns24000_card
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv (r : ℕ) : Module.finrank GenericField ↥(V r) ≤ sym := by
    calc Module.finrank GenericField ↥(V r)
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono (hV_le r)
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  let m := w200 / 2
  have hm40 : m ≤ 40 := by omega
  have hw200_le : 2 * m ≤ w200 := by omega
  have hwr3_le : 600 - 2 * m ≤ wr3 := by omega

  have hchk := List.all_eq_true.mp valid_all m (List.mem_range.mpr (by omega))
  unfold valid at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hchk_cut := hchk.1
  set w200' := 2 * m
  set wr3' := 600 - 2 * m
  have hL_mono : ∀ r₁ r₂, r₁ ≤ r₂ → requiredWeight wr3' w200' r₁ ≤ requiredWeight wr3 w200 r₂ := by
    intro r₁ r₂ hr
    unfold requiredWeight
    split_ifs with h1 h2 h3 h4 h5
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · omega
    · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hwr3_le) 1)
    · have hmul := Nat.mul_le_mul (by omega : r₁ - 22 ≤ r₂ - 22) hwr3_le
      exact Nat.div_le_div_right (by omega)
    · omega
    · omega
    · have hmul1 := Nat.mul_le_mul (by omega : r₁ - 22 ≤ r₂ - 22) hwr3_le
      have hmul2 : 2 * (r₁ - 200) * w200' ≤ 2 * (r₂ - 200) * w200 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hw200_le
      exact Nat.div_le_div_right (by omega)
  have hzero_of_L : ∀ r, 24 ≤ r → 129600 < requiredWeight wr3' w200' r →
      Module.finrank GenericField ↥(V r) = 0 := fun r hr24 hLgt => by
    have hbot : V r = ⊥ := by
      rw [eq_bot_iff]; intro f hfV; by_contra hf0
      have hLf := (hL_mono r r le_rfl).trans (hno_small r hr24 f hf0 hfV)
      have hfj := hV_le r hfV
      have hcols_box : ∀ u ∈ cols, u.weight gradeWeight ≤ 32160 ∧ u.weight oldWeight ≤ 13920 := fun u hu => by
        have hx := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp hu
        exact ⟨hx.1, hx.2.1⟩
      have hfb : (shape4 f).b ≤ 32160 := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).1
        have hwg : u.weight gradeWeight = u.sum fun _ e => e := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
        exact hwg ▸ h1
      have hfj' : (shape4 f).j ≤ 13920 := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun u hu => ?_
        have h1 := (hcols_box u (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hu))).2
        have hwo : u.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) u := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]; simp [oldWeight]
        exact hwo ▸ h1
      have hlw : linWeight 1 7 0 (shape4 f) ≤ 129600 := by
        unfold linWeight; simp only [one_mul, zero_mul, add_zero]; omega
      exact absurd (lt_of_lt_of_le hLgt hLf) (not_lt.mpr hlw)
    rw [hbot]; exact finrank_bot _ _
  have hsub1 : Finset.Icc 1 R ⊆ Finset.Icc 1 23 ∪ Finset.Icc 24 510 ∪ Finset.Icc 511 R := by
    intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
  have hsum1 := (Finset.sum_le_sum_of_subset (f := fun r => Module.finrank GenericField ↥(V r)) hsub1).trans
    ((Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _).trans
      (Nat.add_le_add_right (Koala6978.Jet4.Subcase2b.finset_sum_union_le_nat _ _ _) _))
  have hlo : ∑ r ∈ Finset.Icc 1 23, Module.finrank GenericField ↥(V r) ≤ 23 * sym := by
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 23, sym := Finset.sum_le_sum fun r _ => htriv r
      _ = 23 * sym := by simp
  have hhi : ∑ r ∈ Finset.Icc 511 R, Module.finrank GenericField ↥(V r) = 0 :=
    Finset.sum_eq_zero fun r hr => hzero_of_L r (by have := (Finset.mem_Icc.mp hr).1; omega)
      (lt_of_lt_of_le hchk_cut (by
        have hr511 : 511 ≤ r := (Finset.mem_Icc.mp hr).1
        unfold requiredWeight
        have h1 : ¬ (511 ≤ 23) := by decide
        have h2 : ¬ (511 ≤ 200) := by decide
        have h3 : ¬ (r ≤ 23) := by omega
        have h4 : ¬ (r ≤ 200) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        have hm1 : (511 - 22) * wr3' ≤ (r - 22) * wr3' := Nat.mul_le_mul_right _ (by omega)
        have hm2 : 2 * (511 - 200) * w200' ≤ 2 * (r - 200) * w200' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
        exact Nat.div_le_div_right (by omega)))

  let row := rowFor m
  have hjet (r : ℕ) : V r ≤ jetSubmodule24000 GenericField := by
    simpa only [jetSubmodule24000, Koala6978.Jet4.Row4Bank24000.jetColumns24000,
      Set.Finite.coe_toFinset] using hV_le r
  letI : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
  have hterm (k : ℕ) (hk : k ∈ Finset.range 487) :
      Module.finrank GenericField ↥(V (24 + k)) ≤ term row k := by
    have hv := List.all_eq_true.mp hchk.2 k (List.mem_range.mpr (Finset.mem_range.mp hk))
    change (if k < row.size then decide ((row[k]!).1 + 7*(row[k]!).2 <
        requiredWeight wr3' w200' (24+k))
      else decide (129600 < requiredWeight wr3' w200' (24+k))) = true at hv
    unfold term
    by_cases h : k < row.size
    · simp only [h, if_true, decide_eq_true_eq] at hv ⊢
      let b := (row[k]!).1
      let j := (row[k]!).2
      have hj : V (24+k) ⊓ jetBoxSubmodule24 GenericField b j 4320 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro f ⟨hfV, hfB⟩
        by_contra hf0
        have hLf := (hL_mono (24+k) (24+k) le_rfl).trans
          (hno_small (24+k) (by omega) f hf0 hfV)
        have hb := mem_box4Submodule_iff.mp (jetBoxSubmodule24_le_box4 b j 4320 hfB)
        have h1 := hb.1
        have h2 := hb.2.1
        change b + 7*j < _ at hv
        unfold linWeight at hLf
        omega
      have hg := grassmann_inf_finrank (hjet (24+k)) (jetBoxSubmodule24_le_jetSubmodule24000 b j 4320)
      rw [hj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24_finrank] at hg
      change Module.finrank GenericField ↥(V (24+k)) ≤ symCount24000 - boxCount b j 4320
      rw [boxCount_eq]
      have hcount := ambCount24000_lb32_le b j 4320
      change _ ≤ symCount24000 at hg
      omega
    · simp only [h, if_false, decide_eq_true_eq] at hv ⊢
      exact le_of_eq (hzero_of_L (24+k) (by omega) hv)
  have hsum_mid : ∑ r ∈ Finset.Icc 24 510, Module.finrank GenericField ↥(V r) ≤
      ∑ k ∈ Finset.range 487, term row k := by
    rw [show Finset.Icc 24 510 = Finset.Ico 24 511 by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_le_sum hterm
  have hsum_eq (n : ℕ) : total row n = 23 * symCount24000 + ∑ k ∈ Finset.range n, term row k := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total row n + term row n = _
      rw [ih, Finset.sum_range_succ, Nat.add_assoc]
  have hbound := total_lt m
  change total row 487 < layerSupply77 at hbound
  rw [hsum_eq] at hbound
  rw [hhi, add_zero] at hsum1
  have htot := hsum1.trans (Nat.add_le_add hlo hsum_mid)
  exact (not_lt_of_ge hV_need) (htot.trans_lt hbound)

theorem w17_extract_24K22_with_200_77 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K200 : Bank4Data Γ s)
    (h22_cols : B_24K22.cols = jetColumns24000)
    (h22_need : B_24K22.layerNeed = layerSupply77)
    (h22_sh : B_24K22.shift = 22)
    (h200_sh : B_24K200.shift = 200)
    (h_same_U : ∀ r, B_24K22.U r = B_24K200.U r)
    (h_same_max : B_24K22.maxOrder = B_24K200.maxOrder)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22 ZP)
    (K_200 : List (Row 4))
    (hK_irr : ∀ F ∈ K_200, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_200.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_200, IsKeptFactor B_24K200 (toGen F))
    (hK_disj : ∀ F ∈ K_200, ∀ ZP ∈ T, toGeneric F ∉ ZP)
    (hW200_hi : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 80) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 600 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let W_200 := (K_200.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_200.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, ∀ f, (∀ F ∈ K_200, (toGen F) ^ k ∣ f) → (K_gen.map (fun p => p ^ k)).prod ∣ f := by
    intro k f hdvd
    have haux : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) → l.Pairwise (fun A B => ¬ Associated A B) →
        (∀ p ∈ l, p ^ k ∣ f) → (l.map (fun p => p ^ k)).prod ∣ f := by
      intro l; induction l with
      | nil => intro _ _ _; simp
      | cons a tl ih =>
        intro hi hpw hd
        rw [List.pairwise_cons] at hpw
        rw [List.map_cons, List.prod_cons]
        have ha : Irreducible a := hi a List.mem_cons_self
        have hda : a ^ k ∣ f := hd a List.mem_cons_self
        have hdtl : (tl.map (fun p => p ^ k)).prod ∣ f :=
          ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)) hpw.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp))
        have hcop : IsRelPrime (a ^ k) (tl.map (fun p => p ^ k)).prod := by
          have hrel_list : ∀ ls : List GenJets, (∀ q ∈ ls, IsRelPrime a q) → IsRelPrime a ls.prod := by
            intro ls; induction ls with
            | nil => intro _; exact isRelPrime_one_right
            | cons x xs ihx =>
              intro h; rw [List.prod_cons]
              exact (h x List.mem_cons_self).mul_right (ihx fun y hy => h y (List.mem_cons_of_mem _ hy))
          refine IsRelPrime.pow_left (hrel_list _ fun q hq => ?_)
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          exact IsRelPrime.pow_right (ha.isRelPrime_iff_not_dvd.mpr fun hab =>
            hpw.1 b hb (associated_of_dvd_dvd hab (ha.dvd_symm (hi b (List.mem_cons_of_mem _ hb)) hab)))
        exact hcop.mul_dvd hda hdtl
    exact haux K_gen hK_gen_irr hK_gen_pw (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_200 := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero (pow_ne_zero k hF_irr.ne_zero) htl.1, ?_⟩
        have hmul := shape4_mul_eq (pow_ne_zero k hF_irr.ne_zero) htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [hshape4_one]
          | succ m ihm =>
            rw [pow_succ]; have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k; have hshF := shape4_toGen F
        unfold linWeight at htl ⊢; rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]; linarith
    exact haux K_200 (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T, (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
    intro k ZP hZP hmem
    have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simp only [List.map_nil, List.prod_nil]; exact hZp.one_notMem
      | cons F tl ih =>
        intro hnot hm
        rw [List.map_cons, List.map_cons, List.prod_cons] at hm
        rcases hZp.mem_or_mem hm with hF | htl
        · exact hnot F List.mem_cons_self (by simpa [genToGeo_toGen_core] using hZp.mem_of_pow_mem k hF)
        · exact ih (fun G hG => hnot G (List.mem_cons_of_mem _ hG)) htl
    exact haux K_200 (fun F hF => hK_disj F hF ZP hZP) hmem
  let V : ℕ → Submodule GenericField GenJets := fun r =>
    if r ∈ Finset.Icc 1 B_24K22.maxOrder then B_24K22.U r else ⊥
  have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (jetColumns24000 : Set JetExp) := fun r f hf => by
    dsimp only [V] at hf; split_ifs at hf with hr
    · rw [MvPolynomial.mem_restrictSupport_iff, ← h22_cols]; exact B_24K22.hsupp r hr f hf
    · simp only [Submodule.mem_bot] at hf; subst hf; exact Submodule.zero_mem _
  have hV_need : layerSupply77 ≤
      ∑ r ∈ Finset.Icc 1 B_24K22.maxOrder, Module.finrank GenericField ↥(V r) := by
    rw [← h22_need]
    refine B_24K22.hsum.trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    have hVr : V r = B_24K22.U r := ite_eq_left hr
    rw [hVr, B_24K22.hfin r hr]
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + W_200 ≤ 600 := by
    by_contra hno; push Not at hno
    let C_W := 601 - W_200
    have hmin : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 → C_W ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    refine w17_kill_24K22_with_200_77_sound hW200_hi (show 601 ≤ C_W + W_200 by dsimp only [C_W]; omega) V hV_le hV_need ?_
    intro r hr24 f hf0 hfV
    dsimp only [V] at hfV; split_ifs at hfV with hr
    · have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
      let k200 := r - 200
      obtain ⟨q, hq⟩ := hK_prod_dvd k200 f (fun F hF => by
        by_cases hr200 : 201 ≤ r
        · have hr200_mem : r ∈ Finset.Icc (B_24K200.shift + 1) B_24K200.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
          have h := hK_kept F hF r hr200_mem f (h_same_U r ▸ hfV)
          rwa [h200_sh] at h
        · have h0 : k200 = 0 := by omega
          rw [h0, pow_zero]; exact one_dvd f)
      have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
      have hP := hK_prod_w k200
      have hmul := shape4_mul_eq hP.1 hq0
      have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
        (fun ZP => ZP.comap genToGeo)
        (fun ZP hZP => by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo)
        (fun ZP hZP => by rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1])
        (W_b := 1) (W_j := 7) (W_t := 0) (C_W := C_W) (r := r - 22)
        hmin hq0
        (fun ZP hZP => by
          have _ : ZP.IsPrime := (hT ZP hZP).1
          have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
          have hht2 : (ZP.comap genToGeo).height = 2 := by
            rw [height_comap_genToGeo_eq (hT ZP hZP).1, (hT ZP hZP).2.1]
          have hsym_f := (hT ZP hZP).2.2 r hr22 f hfV
          rw [h22_sh] at hsym_f
          have hord_f : r - 22 ≤ Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f :=
            orderAtPrimeGen_ge_of_mem_symPow _ (r - 22) f hf0 (hsym_f inferInstance)
          have hord_mul : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) f =
              Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) (K_gen.map (fun p => p ^ k200)).prod +
              Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) q := by
            rw [hq]; exact orderAtPrimeGen_mul _ hht2 hP.1 hq0
          have hord_P : Koala6978.Jet4.Subcase2b.orderAtPrimeGen (ZP.comap genToGeo) (K_gen.map (fun p => p ^ k200)).prod = 0 :=
            Koala6978.Jet4.Subcase2b.orderAtPrimeGen_zero_of_not_mem _ (hK_prod_notMem k200 ZP hZP)
          exact Ideal.pow_le_pow_right (by omega) (orderAtPrimeGen_mem_symPow (ZP.comap genToGeo) q))
      have hlw_eq : linWeight 1 7 0 (shape4 f) = k200 * W_200 + linWeight 1 7 0 (shape4 q) := by
        rw [hq]; unfold linWeight at hP ⊢; rw [hmul.1, hmul.2.1]; omega
      rw [hlw_eq]
      unfold requiredWeight
      have ha : ¬ (r ≤ 23) := by omega
      simp only [ha, ↓reduceIte]
      split_ifs with h200
      · exact (Nat.div_le_div_right (by omega : (r - 22) * C_W + 1 ≤ (r - 22) * C_W + 1)).trans (by omega)
      · have hrew : 2 * (r - 200) * W_200 = 2 * (k200 * W_200) := by dsimp only [k200]; ring
        rw [hrew]; omega
    · simp only [Submodule.mem_bot] at hfV; exact absurd hfV hf0
  obtain ⟨g, hg0, hg_mem, hgW⟩ := hex_g
  let facsM := UniqueFactorizationMonoid.factors g
  have hfac_irr : ∀ q ∈ facsM, Irreducible q := fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hprod_ass : Associated facsM.prod g := UniqueFactorizationMonoid.factors_prod hg0
  have hclear_list : ∀ l : List GenJets, (∀ q ∈ l, Irreducible q) →
      ∃ fs : List (Row 4), (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum ∧
        ∀ q ∈ l, ∃ F ∈ fs, Associated q (toGen F) := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], by simp, by simp, by simp⟩
    | cons q tl ih =>
      intro hi
      have hq_irr := hi q List.mem_cons_self
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_cov⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      obtain ⟨F, c, hF_irr, hc0, hF_eq, _, hF_sh⟩ :=
        Koala6978.Jet4.Subcase2b.clearDenom_irred_genToRow4 hq_irr
      have hcu : IsUnit (MvPolynomial.C c : GenJets) := (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      have hF_gen : Irreducible (toGen F) := by
        rw [hF_eq, mul_comm]; exact (associated_mul_unit_right q _ hcu).irreducible hq_irr
      refine ⟨F :: fs', fun G hG => by rcases List.mem_cons.mp hG with rfl | hG'; exact ⟨hF_irr, hF_gen⟩; exact hfs'_irr G hG', ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hF_sh, hfs'_sum]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨F, List.mem_cons_self, ?_⟩
          exact ⟨hcu.unit, by change x * MvPolynomial.C c = toGen F; rw [hF_eq, mul_comm]⟩
        · obtain ⟨G, hG, hA⟩ := hfs'_cov x hx'; exact ⟨G, List.mem_cons_of_mem _ hG, hA⟩
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := hclear_list facsM.toList (fun q hq => hfac_irr q (Multiset.mem_toList.mp hq))
  have hsum_w : (facsM.toList.map fun q => linWeight 1 7 0 (shape4 q)).sum = linWeight 1 7 0 (shape4 g) := by
    have hprod_ne : facsM.toList.prod ≠ 0 := by
      have h1 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
      rw [h1]; intro h0; obtain ⟨u, hu⟩ := hprod_ass; rw [h0, zero_mul] at hu; exact hg0 hu.symm
    have hprod_w : ∀ l : List GenJets, (∀ q ∈ l, q ≠ 0) →
        linWeight 1 7 0 (shape4 l.prod) = (l.map fun q => linWeight 1 7 0 (shape4 q)).sum := by
      intro l; induction l with
      | nil => intro _; simp [hshape4_one, linWeight]
      | cons q tl ih =>
        intro hne
        have hq0 := hne q List.mem_cons_self
        have htl0 : tl.prod ≠ 0 := List.prod_ne_zero fun h0 => hne 0 (List.mem_cons_of_mem _ h0) rfl
        rw [List.prod_cons, List.map_cons, List.sum_cons]
        have hm := shape4_mul_eq hq0 htl0
        have hi := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        unfold linWeight at hi ⊢; rw [hm.1, hm.2.1]; omega
    have h1 := hprod_w facsM.toList (fun q hq => (hfac_irr q (Multiset.mem_toList.mp hq)).ne_zero)
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    have hsh_ass : shape4 facsM.prod = shape4 g := Koala6978.Jet4.Subcase2bRoute.shape4_of_associated hprod_ass
    rw [h2, hsh_ass] at h1; exact h1.symm
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hsum_w]; exact hgW, fun ZP hZP => ?_⟩
  have hZp : (ZP.comap genToGeo).IsPrime := by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo
  have hgZ : g ∈ ZP.comap genToGeo := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg_mem ZP) hZP
  obtain ⟨u, hu⟩ := hprod_ass
  have hprodZ : facsM.toList.prod ∈ ZP.comap genToGeo := by
    have h2 : facsM.toList.prod = facsM.prod := by rw [← Multiset.prod_coe, Multiset.coe_toList]
    rw [h2]; have h3 : facsM.prod = g * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h3]; exact (ZP.comap genToGeo).mul_mem_right _ hgZ
  have hex_q : ∃ q ∈ facsM.toList, q ∈ ZP.comap genToGeo := by
    have haux : ∀ l : List GenJets, l.prod ∈ ZP.comap genToGeo → ∃ q ∈ l, q ∈ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro h; exact absurd h hZp.one_notMem
      | cons a tl ih =>
        intro h; rw [List.prod_cons] at h
        rcases hZp.mem_or_mem h with ha | htl
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨q, hq, hqZ⟩ := ih htl; exact ⟨q, List.mem_cons_of_mem _ hq, hqZ⟩
    exact haux facsM.toList hprodZ
  obtain ⟨q, hq_mem, hqZ⟩ := hex_q
  obtain ⟨F, hF_mem, ⟨v, hv⟩⟩ := hfs_cov q hq_mem
  refine ⟨F, hF_mem, ?_⟩
  have hFZ : toGen F ∈ ZP.comap genToGeo := by rw [← hv]; exact (ZP.comap genToGeo).mul_mem_right _ hqZ
  simpa [genToGeo_toGen_core] using hFZ

end
end Koala6978.Jet4.Subcase2b77AncExtract
