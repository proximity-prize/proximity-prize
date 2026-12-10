import ProximityPrize.SubmissionLower.Low6974Below2255Prices
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-!
# Low-Window Gate Dispatch (C7: un-scaled gate tally) for `A = 179,691`, `M.overhead ≤ 2255`

Adapts `Low6969GateCount2.count₂_precise`, `Low6969GateFinal.two_cut_price_tilted_precise`,
`Low2307GateFinalOrd.two_cut_price_ordinary`, `price_T_precise`, `price_O_precise`, and all 93
`ExpandedGate6970.H2307Data000..092` gate packets from `Low6969Prices.Messages` + PR #714
`bank_layers` to `Messages2255` + `Low2255Base.bank_layers_2255`.
-/

namespace Koala6974.Low2255Gate

noncomputable section

open P3 (K)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets toGeneric)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedPrice (coord)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedPersistent (Persistent)
open Low6969SharedShapeRank (ambient contactSpace)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open Low6969GateFreeCard (mx mn mx_eq mn_eq)
open Low6969GateCertCF (cvOf cvOf_le certF certF_bounds certF_class)
open ExpandedGate6970.Numeric
open Height2307GateDispatch (Packet data select packetOK Gated)
open Koala6974.Low2255Base (Messages2255 SmallFactor74 CutInput2255 ProperCut74 scaleDen scaleNum bank_layers_2255)
open Koala6974.Low2255Prices (cover_counts_unscaled_2255)
open scoped Polynomial BigOperators

private theorem count₂_precise_2255 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages2255 w Γ s) (f : Row 4) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (l : ℕ) (hl : 0 < l)
    (hproper : ProperCut74 f Γ s l) (A : ℕ)
    (hmarks : ∀ (Q : Row 4) (input : CutInput2255 Γ s f Q l)
      (data : Data Γ s f Q l {P | Persistent Γ s P}), tally data data.branches ≤ A) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * A := by
  classical
  obtain ⟨Q, hQprop, hbox, hweight, hQ, hcontact⟩ := hproper
  have input : CutInput2255 Γ s f Q l :=
    ⟨hm.distinct, fun γ hγ => hm.degree_le_70 hγ, hf, hon, hl, hQprop, hbox,
      hweight, hcontact⟩
  let data : Data Γ s f Q l {P | Persistent Γ s P} := Low6969SharedTally.build _
  obtain ⟨a, c, d, hCard, ha, hc, hd⟩ := cover_counts_unscaled_2255 hm input data
  have hG := hmarks Q input data
  have hbase := Low6969SharedTallyOld.additive_le hl ha hc hd
  exact hCard.trans (Nat.add_le_add (Nat.mul_le_mul_left scaleNum (by omega))
    (Nat.mul_le_mul_left scaleDen hG))

private theorem two_cut_price_tilted_precise_2255 {w : P3.I → K} {Γ : Finset K}
    {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut74 f Γ s l) (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < Low6969GateFinal.levelCount → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) →
      (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ Low6969GateFinal.GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) <
      Low6969Prices.layerNeed) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * A := by
  classical
  unfold Low6969GateFinal.levelCount at hW hsum
  refine count₂_precise_2255 hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface with hSdef
  have hpers : ∀ P ∈ S, Persistent Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := bank_layers_2255 hm S hpers
  refine @Low6969GateGate.gate₂_of_need K1_13_6.GenericField (↥ambient) ℕ inferInstance inferInstance
    inferInstance inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth))
    (fun i => contactSpace S (i + 1)) (fun i => Low6969GateBox.boxSpace (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      Low6969GateFinal.GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    Low6969Prices.layerNeed ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ :=
      Koala6974.Low2255Shared.GateFinal74.level_dichotomy_74 hf data' input' htilt qs hbs hcs hnd A (i + 1) (B i)
        (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
          (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Low6969SharedShapeRank.ambient_dim, Low6969GateBox.boxSpace_dim]
      _ < _ := hsum

private theorem two_cut_price_ordinary_2255 {w : P3.I → K} {Γ : Finset K}
    {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut74 f Γ s l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < Low6969GateFinal.levelCount → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) →
      (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ Low2307GateFinalOrd.GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) <
      Low6969Prices.layerNeed) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * A := by
  classical
  unfold Low6969GateFinal.levelCount at hW hsum
  refine count₂_precise_2255 hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface with hSdef
  have hpers : ∀ P ∈ S, Persistent Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := bank_layers_2255 hm S hpers
  refine @Low6969GateGate.gate₂_of_need K1_13_6.GenericField (↥ambient) ℕ inferInstance inferInstance
    inferInstance inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range (1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth))
    (fun i => contactSpace S (i + 1)) (fun i => Low6969GateBox.boxSpace (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      Low2307GateFinalOrd.GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    Low6969Prices.layerNeed ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ :=
      Koala6974.Low2255Shared.GateFinalOrd74.level_dichotomy_ord_74 hf data' input' qs hbs hcs hnd A (i + 1) (B i)
        (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
          (Low6969Prices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Low6969SharedShapeRank.ambient_dim, Low6969GateBox.boxSpace_dim]
      _ < _ := hsum

private theorem price_T_precise_2255 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut74 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (htf : 3 * (shape f).t + 3 ≤ (shape f).j ∧ (shape f).j + 1 ≤ (shape f).b)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = false) (hsc : G.sc = 1920)
    (hxt : 3 * G.xt ≤ G.xj) (hbh : G.xj + 1 ≤ G.xb) (hjh : 2 ≤ G.xj)
    (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (k k0 h1 h2 hx1 hx2 : ℕ) (hk : Low6969Prices.taylorLength - 4 = k)
    (hh1 : (Low6969Prices.bentLift k0 ⟨G.xb, G.xj, G.xt⟩).2 = h1)
    (hh2 : (Low6969Prices.bentLift (k0 + 1) ⟨G.xb, G.xj, G.xt⟩).2 = h2)
    (hx1' : (Low6969Prices.bentLift k (shape f)).2 = hx1)
    (hx2' : (Low6969Prices.bentLift (k + 1) (shape f)).2 = hx2)
    (hM : ∀ i k', (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (tpOf (shape f) k hx1 hx2).ray i k' ≤
      num * (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (r0 : ℕ) (ws : List ℕ) (ht : Low6969GateClassTable.tableOK r0 ws = true) (lv : Lv) (n : ℕ)
    (hn : n = lv.length) (hr0 : r0 + ws.length ≤ n + 1) (hL : n ≤ Low6969GateFinal.levelCount)
    (hall : allOK G r0 ws lv 0 n = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) +
        Wof lv i) < Low6969Prices.layerNeed) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * Ax := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have htpos : 0 < f.degreeOf 3 := by
    have : (shape f).t = f.degreeOf 3 := rfl
    omega
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf0 htpos hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (G.xb - 1) (G.xj - 3), G.xj - 3, mn (G.xt - 1) ((G.xj - 3) / 3)) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_false]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1
      simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans (le_max_left _ _))
    · have := sb.2.1
      simp only [hqs, hsep]
      exact this.trans (Nat.sub_le_sub_right hhi.2.1 3)
    · have := sb.2.2
      simp only [hqs, hsep, mn_eq]
      refine this.trans (le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_)
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      have h5 := htf.1; have h6 := hhi.2.1; show ((shape f).t - 1) * 3 ≤ G.xj - 3; omega
  have hcs : Low48BentLattice.Chamber (qs, 0) := by
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · simp only [hqs, hsep, mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, mn_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      omega
  have hxl : G.lb ≤ coord (shape f) 0 ∧ G.lj ≤ coord (shape f) 1 ∧ G.lt ≤ coord (shape f) 2 := hlo
  refine two_cut_price_tilted_precise_2255 hm hf hon hl hproper (by exact ⟨htf.1, htf.2⟩) qs hbs hcs
    hnd Ax (Bof lv) (Wof lv) (certF r0 ws) (fun r a => (certF_bounds r0 ws r a).1)
    (fun r a => (certF_bounds r0 ws r a).2.1) (fun r a => (certF_bounds r0 ws r a).2.2) ?_ hsum
  intro i _ a η hfit hv hng
  by_contra hfree
  push_neg at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free G hG hxt hpos r0 ws lv n hn hr0 hall ρ0 amax hρ0 hru hamax hS0 hS1
    hS2 i (fun k => coord (shape f) k) hxl a η hfit hv hfree
  have hc : (cvOf r0 ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := cvOf_le r0 ws (i + 1) a
  have hr := rhs_le_tilted_exact f G hG hlift hsc hxt hbh hjh hlo hhi htf k k0 h1 h2 hx1 hx2 hk hh1
    hh2 hx1' hx2' hM num den Ax hden hθ hA qs hqs (i + 1) a _ _ (Wof lv i) (Bof lv i) η hlt hc hI
  exact hng ⟨hlt, certF_class ht hlt, hr⟩

private theorem price_O_precise_2255 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut74 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (hcx : 3 * (shape f).t ≤ (shape f).j)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = true) (hsc : G.sc = 32)
    (hxt : 3 * G.xt ≤ G.xj) (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt) (hxj : 3 ≤ G.xj)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (zh wh : Shape) (hM : ∀ i k', (opOf zh wh).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) *
      (opOf (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber)
        (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber)).ray i k' ≤
      num * (opOf zh wh).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (r0 : ℕ) (ws : List ℕ) (ht : Low6969GateClassTable.tableOK r0 ws = true) (lv : Lv) (n : ℕ)
    (hn : n = lv.length) (hr0 : r0 + ws.length ≤ n + 1) (hL : n ≤ Low6969GateFinal.levelCount)
    (hall : allOK G r0 ws lv 0 n = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤
        (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) +
        Wof lv i) < Low6969Prices.layerNeed) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * Ax := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have htpos : 0 < f.degreeOf 3 := by
    have : (shape f).t = f.degreeOf 3 := rfl
    omega
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf0 htpos hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (mx (G.xb - 1) (G.xj - 3)) (mx (G.xj - 3) 3), mx (G.xj - 3) 3,
      mx (mn (G.xt - 1) ((G.xj - 3) / 3)) 1) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_true]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1
      simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · have := sb.2.1
      simp only [hqs, hsep, mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.2.1 3).trans (le_max_left _ _))
    · have := sb.2.2
      simp only [hqs, hsep, mn_eq, mx_eq]
      refine this.trans (le_trans ?_ (le_max_left _ _))
      refine le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      show ((shape f).t - 1) * 3 ≤ G.xj - 3
      omega
  have hcs : K1_13_6_2_3.ChamberBox qs := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hqs, hsep, mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, mn_eq, mx_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      rcases le_total (min (G.xt - 1) ((G.xj - 3) / 3)) 1 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · simp only [hqs, hsep, mx_eq]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hxl : G.lb ≤ coord (shape f) 0 ∧ G.lj ≤ coord (shape f) 1 ∧ G.lt ≤ coord (shape f) 2 := hlo
  refine two_cut_price_ordinary_2255 hm hf hon hl hproper qs hbs hcs hnd Ax (Bof lv) (Wof lv)
    (certF r0 ws) (fun r a => (certF_bounds r0 ws r a).1) (fun r a => (certF_bounds r0 ws r a).2.1)
    (fun r a => (certF_bounds r0 ws r a).2.2) ?_ hsum
  intro i _ a η hfit hv hng
  by_contra hfree
  push_neg at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free G hG hxt hpos r0 ws lv n hn hr0 hall ρ0 amax hρ0 hru hamax hS0 hS1
    hS2 i (fun k => coord (shape f) k) hxl a η hfit hv hfree
  have hc : (cvOf r0 ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := cvOf_le r0 ws (i + 1) a
  have hr := rhs_le_ord_2298 f G hG hlift hsc hxt hlo hhi hcx zh wh hM num den Ax hden hθ hA qs hqs
    (i + 1) a _ _ (Wof lv i) (Bof lv i) η hlt hc hI
  exact hng ⟨hlt, certF_class ht hlt, hr⟩


section P000
open ExpandedGate6970.H2307Data000
private theorem price_000 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P000

section P001
open ExpandedGate6970.H2307Data001
private theorem price_001 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P001

section P002
open ExpandedGate6970.H2307Data002
private theorem price_002 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P002

section P003
open ExpandedGate6970.H2307Data003
private theorem price_003 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P003

section P004
open ExpandedGate6970.H2307Data004
private theorem price_004 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P004

section P005
open ExpandedGate6970.H2307Data005
private theorem price_005 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P005

section P006
open ExpandedGate6970.H2307Data006
private theorem price_006 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P006

section P007
open ExpandedGate6970.H2307Data007
private theorem price_007 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P007

section P008
open ExpandedGate6970.H2307Data008
private theorem price_008 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P008

section P009
open ExpandedGate6970.H2307Data009
private theorem price_009 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P009

section P010
open ExpandedGate6970.H2307Data010
private theorem price_010 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P010

section P011
open ExpandedGate6970.H2307Data011
private theorem price_011 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P011

section P012
open ExpandedGate6970.H2307Data012
private theorem price_012 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P012

section P013
open ExpandedGate6970.H2307Data013
private theorem price_013 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P013

section P014
open ExpandedGate6970.H2307Data014
private theorem price_014 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P014

section P015
open ExpandedGate6970.H2307Data015
private theorem price_015 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P015

section P016
open ExpandedGate6970.H2307Data016
private theorem price_016 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P016

section P017
open ExpandedGate6970.H2307Data017
private theorem price_017 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P017

section P018
open ExpandedGate6970.H2307Data018
private theorem price_018 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P018

section P019
open ExpandedGate6970.H2307Data019
private theorem price_019 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P019

section P020
open ExpandedGate6970.H2307Data020
private theorem price_020 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P020

section P021
open ExpandedGate6970.H2307Data021
private theorem price_021 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P021

section P022
open ExpandedGate6970.H2307Data022
private theorem price_022 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P022

section P023
open ExpandedGate6970.H2307Data023
private theorem price_023 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P023

section P024
open ExpandedGate6970.H2307Data024
private theorem price_024 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P024

section P025
open ExpandedGate6970.H2307Data025
private theorem price_025 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P025

section P026
open ExpandedGate6970.H2307Data026
private theorem price_026 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P026

section P027
open ExpandedGate6970.H2307Data027
private theorem price_027 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P027

section P028
open ExpandedGate6970.H2307Data028
private theorem price_028 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P028

section P029
open ExpandedGate6970.H2307Data029
private theorem price_029 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P029

section P030
open ExpandedGate6970.H2307Data030
private theorem price_030 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P030

section P031
open ExpandedGate6970.H2307Data031
private theorem price_031 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P031

section P032
open ExpandedGate6970.H2307Data032
private theorem price_032 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P032

section P033
open ExpandedGate6970.H2307Data033
private theorem price_033 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P033

section P034
open ExpandedGate6970.H2307Data034
private theorem price_034 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P034

section P035
open ExpandedGate6970.H2307Data035
private theorem price_035 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P035

section P036
open ExpandedGate6970.H2307Data036
private theorem price_036 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P036

section P037
open ExpandedGate6970.H2307Data037
private theorem price_037 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P037

section P038
open ExpandedGate6970.H2307Data038
private theorem price_038 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P038

section P039
open ExpandedGate6970.H2307Data039
private theorem price_039 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P039

section P040
open ExpandedGate6970.H2307Data040
private theorem price_040 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P040

section P041
open ExpandedGate6970.H2307Data041
private theorem price_041 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P041

section P042
open ExpandedGate6970.H2307Data042
private theorem price_042 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P042

section P043
open ExpandedGate6970.H2307Data043
private theorem price_043 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P043

section P044
open ExpandedGate6970.H2307Data044
private theorem price_044 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P044

section P045
open ExpandedGate6970.H2307Data045
private theorem price_045 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P045

section P046
open ExpandedGate6970.H2307Data046
private theorem price_046 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P046

section P047
open ExpandedGate6970.H2307Data047
private theorem price_047 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P047

section P048
open ExpandedGate6970.H2307Data048
private theorem price_048 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P048

section P049
open ExpandedGate6970.H2307Data049
private theorem price_049 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P049

section P050
open ExpandedGate6970.H2307Data050
private theorem price_050 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P050

section P051
open ExpandedGate6970.H2307Data051
private theorem price_051 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P051

section P052
open ExpandedGate6970.H2307Data052
private theorem price_052 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P052

section P053
open ExpandedGate6970.H2307Data053
private theorem price_053 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P053

section P054
open ExpandedGate6970.H2307Data054
private theorem price_054 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P054

section P055
open ExpandedGate6970.H2307Data055
private theorem price_055 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P055

section P056
open ExpandedGate6970.H2307Data056
private theorem price_056 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133371 (hiS G).chamber) (K1_13.chart 133372 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133371 (hiS G).chamber) (K1_13.chart 133372 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P056

section P057
open ExpandedGate6970.H2307Data057
private theorem price_057 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P057

section P058
open ExpandedGate6970.H2307Data058
private theorem price_058 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P058

section P059
open ExpandedGate6970.H2307Data059
private theorem price_059 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P059

section P060
open ExpandedGate6970.H2307Data060
private theorem price_060 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P060

section P061
open ExpandedGate6970.H2307Data061
private theorem price_061 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P061

section P062
open ExpandedGate6970.H2307Data062
private theorem price_062 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P062

section P063
open ExpandedGate6970.H2307Data063
private theorem price_063 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P063

section P064
open ExpandedGate6970.H2307Data064
private theorem price_064 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P064

section P065
open ExpandedGate6970.H2307Data065
private theorem price_065 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P065

section P066
open ExpandedGate6970.H2307Data066
private theorem price_066 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133366 (Low6969Prices.bentLift 133366 (hiS G)).2 (Low6969Prices.bentLift 133367 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133366
    (Low6969Prices.bentLift 133366 (hiS G)).2 (Low6969Prices.bentLift 133367 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P066

section P067
open ExpandedGate6970.H2307Data067
private theorem price_067 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P067

section P068
open ExpandedGate6970.H2307Data068
private theorem price_068 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P068

section P069
open ExpandedGate6970.H2307Data069
private theorem price_069 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P069

section P070
open ExpandedGate6970.H2307Data070
private theorem price_070 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P070

section P071
open ExpandedGate6970.H2307Data071
private theorem price_071 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P071

section P072
open ExpandedGate6970.H2307Data072
private theorem price_072 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P072

section P073
open ExpandedGate6970.H2307Data073
private theorem price_073 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P073

section P074
open ExpandedGate6970.H2307Data074
private theorem price_074 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P074

section P075
open ExpandedGate6970.H2307Data075
private theorem price_075 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P075

section P076
open ExpandedGate6970.H2307Data076
private theorem price_076 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P076

section P077
open ExpandedGate6970.H2307Data077
private theorem price_077 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P077

section P078
open ExpandedGate6970.H2307Data078
private theorem price_078 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P078

section P079
open ExpandedGate6970.H2307Data079
private theorem price_079 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P079

section P080
open ExpandedGate6970.H2307Data080
private theorem price_080 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P080

section P081
open ExpandedGate6970.H2307Data081
private theorem price_081 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P081

section P082
open ExpandedGate6970.H2307Data082
private theorem price_082 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P082

section P083
open ExpandedGate6970.H2307Data083
private theorem price_083 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133375 (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133375
    (Low6969Prices.bentLift 133375 (hiS G)).2 (Low6969Prices.bentLift 133376 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P083

section P084
open ExpandedGate6970.H2307Data084
private theorem price_084 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P084

section P085
open ExpandedGate6970.H2307Data085
private theorem price_085 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P085

section P086
open ExpandedGate6970.H2307Data086
private theorem price_086 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P086

section P087
open ExpandedGate6970.H2307Data087
private theorem price_087 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true) (ht : tfB (shape f) = true)
    (hth : thOK (rayT (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hmatrix : ∀ i k, (tpOf (hiS G) 133446 (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2).ray i k = Gt.mat G i k := by decide +kernel
  simp only [hiS] at hmatrix
  have h := price_T_precise_2255 hm hf hon hl cut chars (tfB_true ht) G ok rfl rfl
    (by decide) (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩ kT 133446
    (Low6969Prices.bentLift 133446 (hiS G)).2 (Low6969Prices.bentLift 133447 (hiS G)).2
    (Low6969Prices.bentLift kT (shape f)).2 (Low6969Prices.bentLift (kT+1) (shape f)).2
    rfl rfl rfl rfl rfl hmatrix
    (numT G (shape f)) DEN (Ax (numT G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayT, numT, hiS] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = false from rfl] using h
end P087

section P088
open ExpandedGate6970.H2307Data088
private theorem price_088 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P088

section P089
open ExpandedGate6970.H2307Data089
private theorem price_089 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P089

section P090
open ExpandedGate6970.H2307Data090
private theorem price_090 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P090

section P091
open ExpandedGate6970.H2307Data091
private theorem price_091 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P091

section P092
open ExpandedGate6970.H2307Data092
private theorem price_092 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s)
    (hf : SmallFactor74 f) (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (hin : inR G (shape f) = true)
    (hth : thOK (rayO (shape f)) (Gt.mat G) = true) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote G (shape f) := by
  obtain ⟨b0,b1,b2,u0,u1,u2⟩ := inR_props hin
  have hθ := thOK_spec hth
  have hcx : 3 * (shape f).t ≤ (shape f).j := (K1_13_7_1.shape_chamber f).2
  have hmatrix : ∀ i k, (opOf (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)).ray i k = Gt.mat G i k := by decide +kernel
  have h := price_O_precise_2255 hm hf hon hl cut chars hcx G ok rfl rfl
    (by decide) (by decide) (by decide) ⟨b0,b1,b2⟩ ⟨u0,u1,u2⟩
    (K1_13.chart 133451 (hiS G).chamber) (K1_13.chart 133452 (hiS G).chamber)
    hmatrix
    (numO G (shape f)) DEN (Ax (numO G (shape f)) G.A)
    (by decide) (by simpa only [hmatrix, rayO, numO] using hθ) (ceil_le _ _ (by decide))
    1 ws certTable lv n length (by decide +kernel) (by decide) finite_check rho amax
    (by decide) (by decide) bounded tail0 tail1 tail2 (hsum_of lv n length (by decide) hsum)
  simpa [quote, show G.lift = true from rfl] using h
end P092


private theorem price_for_2255
    {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (i : Packet) (hp : packetOK (data i) (shape f)) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * quote (data i) (shape f) := by
  fin_cases i
  · change packetOK ExpandedGate6970.H2307Data000.G (shape f) at hp
    exact price_000 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data001.G (shape f) at hp
    exact price_001 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data002.G (shape f) at hp
    exact price_002 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data003.G (shape f) at hp
    exact price_003 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data004.G (shape f) at hp
    exact price_004 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data005.G (shape f) at hp
    exact price_005 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data006.G (shape f) at hp
    exact price_006 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data007.G (shape f) at hp
    exact price_007 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data008.G (shape f) at hp
    exact price_008 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data009.G (shape f) at hp
    exact price_009 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data010.G (shape f) at hp
    exact price_010 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data011.G (shape f) at hp
    exact price_011 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data012.G (shape f) at hp
    exact price_012 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data013.G (shape f) at hp
    exact price_013 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data014.G (shape f) at hp
    exact price_014 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data015.G (shape f) at hp
    exact price_015 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data016.G (shape f) at hp
    exact price_016 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data017.G (shape f) at hp
    exact price_017 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data018.G (shape f) at hp
    exact price_018 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data019.G (shape f) at hp
    exact price_019 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data020.G (shape f) at hp
    exact price_020 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data021.G (shape f) at hp
    exact price_021 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data022.G (shape f) at hp
    exact price_022 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data023.G (shape f) at hp
    exact price_023 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data024.G (shape f) at hp
    exact price_024 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data025.G (shape f) at hp
    exact price_025 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data026.G (shape f) at hp
    exact price_026 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data027.G (shape f) at hp
    exact price_027 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data028.G (shape f) at hp
    exact price_028 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data029.G (shape f) at hp
    exact price_029 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data030.G (shape f) at hp
    exact price_030 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data031.G (shape f) at hp
    exact price_031 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data032.G (shape f) at hp
    exact price_032 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data033.G (shape f) at hp
    exact price_033 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data034.G (shape f) at hp
    exact price_034 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data035.G (shape f) at hp
    exact price_035 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data036.G (shape f) at hp
    exact price_036 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data037.G (shape f) at hp
    exact price_037 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data038.G (shape f) at hp
    exact price_038 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data039.G (shape f) at hp
    exact price_039 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data040.G (shape f) at hp
    exact price_040 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data041.G (shape f) at hp
    exact price_041 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data042.G (shape f) at hp
    exact price_042 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data043.G (shape f) at hp
    exact price_043 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data044.G (shape f) at hp
    exact price_044 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data045.G (shape f) at hp
    exact price_045 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data046.G (shape f) at hp
    exact price_046 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data047.G (shape f) at hp
    exact price_047 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data048.G (shape f) at hp
    exact price_048 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data049.G (shape f) at hp
    exact price_049 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data050.G (shape f) at hp
    exact price_050 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data051.G (shape f) at hp
    exact price_051 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data052.G (shape f) at hp
    exact price_052 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data053.G (shape f) at hp
    exact price_053 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data054.G (shape f) at hp
    exact price_054 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data055.G (shape f) at hp
    exact price_055 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data056.G (shape f) at hp
    exact price_056 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data057.G (shape f) at hp
    exact price_057 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data058.G (shape f) at hp
    exact price_058 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data059.G (shape f) at hp
    exact price_059 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data060.G (shape f) at hp
    exact price_060 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data061.G (shape f) at hp
    exact price_061 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data062.G (shape f) at hp
    exact price_062 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data063.G (shape f) at hp
    exact price_063 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data064.G (shape f) at hp
    exact price_064 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data065.G (shape f) at hp
    exact price_065 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data066.G (shape f) at hp
    exact price_066 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data067.G (shape f) at hp
    exact price_067 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data068.G (shape f) at hp
    exact price_068 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data069.G (shape f) at hp
    exact price_069 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data070.G (shape f) at hp
    exact price_070 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data071.G (shape f) at hp
    exact price_071 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data072.G (shape f) at hp
    exact price_072 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data073.G (shape f) at hp
    exact price_073 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data074.G (shape f) at hp
    exact price_074 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data075.G (shape f) at hp
    exact price_075 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data076.G (shape f) at hp
    exact price_076 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data077.G (shape f) at hp
    exact price_077 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data078.G (shape f) at hp
    exact price_078 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data079.G (shape f) at hp
    exact price_079 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data080.G (shape f) at hp
    exact price_080 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data081.G (shape f) at hp
    exact price_081 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data082.G (shape f) at hp
    exact price_082 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data083.G (shape f) at hp
    exact price_083 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data084.G (shape f) at hp
    exact price_084 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data085.G (shape f) at hp
    exact price_085 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data086.G (shape f) at hp
    exact price_086 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data087.G (shape f) at hp
    exact price_087 hm hf hon hl cut chars hp.1 hp.2.1 hp.2.2
  · change packetOK ExpandedGate6970.H2307Data088.G (shape f) at hp
    exact price_088 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data089.G (shape f) at hp
    exact price_089 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data090.G (shape f) at hp
    exact price_090 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data091.G (shape f) at hp
    exact price_091 hm hf hon hl cut chars hp.1 hp.2
  · change packetOK ExpandedGate6970.H2307Data092.G (shape f) at hp
    exact price_092 hm hf hon hl cut chars hp.1 hp.2

theorem gate_price_2255 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K}
    {f : Row 4} {l : ℕ} (hm : Messages2255 w Γ s) (hf : SmallFactor74 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ)))
    (hl : 0 < l) (cut : ProperCut74 f Γ s l) (chars : f.degreeOf 3 < K1.p)
    (k : ℕ) (h : Gated k (shape f)) :
    scaleDen * Γ.card ≤ scaleNum * (Low6969SharedPrice.additiveBase (shape f) l +
      Low6969SharedThirdCut.preciseFee (shape f) l) + scaleDen * Height2307GateDispatch.G (shape f) := by
  cases key : select (shape f) with
  | none =>
    simp [Gated, key] at h
  | some i =>
    have hp : packetOK (data i) (shape f) := by simpa [Gated, key] using h
    simpa [Height2307GateDispatch.G, key] using price_for_2255 hm hf hon hl cut chars i hp

end

end Koala6974.Low2255Gate
