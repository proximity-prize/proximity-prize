import ProximityPrize.SubmissionLower.CP_LowJoinGateGeometry
import ProximityPrize.SubmissionLower.CP_LowJoinFastFees
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCachedReserve_1f04f2fd1119ae19
import ProximityPrize.SubmissionLower.CP_LowJoinOrdinaryGeometry
set_option Elab.async false

-- merge9 module CP_LowJoinGateProof
section Merged_CP_LowJoinGateProof

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4400000

namespace LowJoinGateBilinear
open K1_13 (Shape)
open LowJoinOrdinaryPrices (ambientMix bentLift bentGraph)
open Low6969GateBilinear

theorem tiltedPair_formula (p q1 q2 : Shape) (hb : p.j + 1 ≤ p.b) (hj : 2 ≤ p.j) (k h1 h2 : ℕ)
    (hk : LowJoinOrdinaryPrices.taylorLength - 4 = k) (hh1 : (bentLift k p).2 = h1) (hh2 : (bentLift (k + 1) p).2 = h2) :
    LowJoinGate.tiltedPair p q1 q2 =
      (Nt ((p.b - 1 : ℕ) : ℤ) ((p.j - 2 : ℕ) : ℤ) p.t k h1 h2 q1.b q1.j q1.t q2.b q2.j q2.t).toNat := by
  obtain ⟨b, j, t⟩ := p
  obtain ⟨x1, x2, x3⟩ := q1
  obtain ⟨y1, y2, y3⟩ := q2
  simp only at hb hj hh1 hh2 ⊢
  obtain ⟨B1, rfl⟩ : ∃ B1, b = B1 + 1 := ⟨b - 1, by omega⟩
  obtain ⟨J2, rfl⟩ : ∃ J2, j = J2 + 2 := ⟨j - 2, by omega⟩
  have hk1 : LowJoinOrdinaryPrices.taylorLength - 3 = k + 1 := by
    have : 4 ≤ LowJoinOrdinaryPrices.taylorLength := by decide
    omega
  unfold LowJoinGate.tiltedPair
  rw [hk, hk1]
  change Low6969Prices.ambientMix _ = _
  rw [Low6969GateBilinear.ambientMix_eq]
  have hg : bentGraph ⟨B1 + 1, J2 + 2, t⟩ = (⟨B1 + 1, J2 + 3, t + 1⟩, 1) := by
    simp [bentGraph]
    omega
  have hl1 : bentLift k ⟨B1 + 1, J2 + 2, t⟩ = (⟨1 + k * B1, 4 + k * J2, 2 + k * t⟩, h1) := by
    rw [← hh1]; simp [bentLift]
  have hl2 : bentLift (k + 1) ⟨B1 + 1, J2 + 2, t⟩ =
      (⟨1 + (k + 1) * B1, 4 + (k + 1) * J2, 2 + (k + 1) * t⟩, h2) := by
    rw [← hh2]; simp [bentLift]
  rw [hg, hl1, hl2, mixZ_tilted]
  simp


theorem tiltedPair_cone (p q1 q2 : Shape) (hb : p.j + 1 ≤ p.b) (hj : 2 ≤ p.j) (k h1 h2 : ℕ)
    (hk : LowJoinOrdinaryPrices.taylorLength - 4 = k) (hh1 : (bentLift k p).2 = h1)
    (hh2 : (bentLift (k + 1) p).2 = h2)
    (h1c : q1.j ≤ q1.b) (h1t : 3 * q1.t ≤ q1.j) (h2c : q2.j ≤ q2.b) (h2t : 3 * q2.t ≤ q2.j) :
    LowJoinGate.tiltedPair p q1 q2 =
      ((tpOf p k h1 h2).cone ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
        ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t).toNat := by
  rw [tiltedPair_formula p q1 q2 hb hj k h1 h2 hk hh1 hh2]
  congr 1
  simp only [TP.cone, TP.eval, tpOf]
  congr 1 <;> push_cast [Nat.cast_sub h1c, Nat.cast_sub h1t, Nat.cast_sub h2c, Nat.cast_sub h2t] <;> ring_nf

































example : ∀ i k : Fin 3, (10000 : ℤ) * (TP.mk 119 48 12 133505 133506 133507).ray i k ≤
    7614 * (TP.mk 136 55 14 133505 133506 133507).ray i k := by
  decide +kernel


end LowJoinGateBilinear

namespace LowJoinGateCell
open K1_13 (Shape)
open Low6969GateCell
open Low6969GateBilinear (TP tpOf)
theorem tilted_le_saved_matrix (G : Gt) (px q1 q2 : Shape) (num den : ℕ) (hd : 0<den)
    (hbx : px.j+1≤px.b) (hjx : 2≤px.j) (k hx1 hx2 : ℕ)
    (hk : LowJoinOrdinaryPrices.taylorLength-4=k)
    (hh1 : (LowJoinOrdinaryPrices.bentLift k px).2=hx1)
    (hh2 : (LowJoinOrdinaryPrices.bentLift (k+1) px).2=hx2)
    (upper : TP) (matrix : ∀ i j,upper.ray i j=Gt.mat G i j)
    (rays : ∀ i j,(den:ℤ)*(tpOf px k hx1 hx2).ray i j≤num*upper.ray i j)
    (c1 : q1.j≤q1.b ∧ 3*q1.t≤q1.j) (c2 : q2.j≤q2.b ∧ 3*q2.t≤q2.j) :
    (LowJoinGate.tiltedPair px q1 q2:ℚ)≤(num:ℚ)/den*(TT G q1.b q1.j q1.t q2.b q2.j q2.t:ℚ) := by
  let a : ℤ := (q1.b-q1.j:ℕ)
  let b : ℤ := (q1.j-3*q1.t:ℕ)
  let d : ℤ := (q2.b-q2.j:ℕ)
  let e : ℤ := (q2.j-3*q2.t:ℕ)
  have price : upper.cone a b q1.t d e q2.t=(TT G q1.b q1.j q1.t q2.b q2.j q2.t:ℤ) := by
    rw [Low6969GateBilinear.cone_expand]
    simp only [matrix,Gt.mat,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    unfold TT a b d e
    push_cast
    ring
  have compare:=Low6969GateBilinear.theta_cone _ upper num den rays a b q1.t d e q2.t
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [price] at compare
  rw [LowJoinGateBilinear.tiltedPair_cone px q1 q2 hbx hjx k hx1 hx2 hk hh1 hh2 c1.1 c1.2 c2.1 c2.2]
  let x:ℤ:=(tpOf px k hx1 hx2).cone a b q1.t d e q2.t
  let y:=TT G q1.b q1.j q1.t q2.b q2.j q2.t
  change (x.toNat:ℚ)≤(num:ℚ)/den*y
  change (den:ℤ)*x≤num*(y:ℤ) at compare
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<den)]
  by_cases hx : 0≤x
  · have xi : (x.toNat:ℤ)=x:=Int.toNat_of_nonneg hx
    have cost : (x.toNat:ℤ)*den≤num*(y:ℤ) := by simpa only [xi,mul_comm x] using compare
    exact_mod_cast cost
  · simpa only [Int.toNat_eq_zero.mpr (by omega : x≤0),Nat.cast_zero,zero_mul] using
      (mul_nonneg (Nat.cast_nonneg num : (0:ℚ)≤num) (Nat.cast_nonneg y))



theorem alg (tp1 tp2 tp3 tp4 tp5 T1 T2 Txe TXe Txq TXq Txs ts N cc ρ v AA AX : ℚ)
    (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) (hN : 0 ≤ N)
    (t1 : tp1 ≤ N * T1) (t2 : tp2 ≤ N * T2) (t3 : tp3 ≤ N * Txe) (t4 : tp4 ≤ N * Txq) (t5 : tp5 ≤ N * Txs)
    (m3 : Txe ≤ TXe) (m4 : Txq ≤ TXq) (m5 : Txs ≤ ts)
    (core : (1 - cc) * T1 + T2 + ρ * TXe + cc * ρ * TXq + v * ρ ^ 2 * ts ≤ 1920 * AA * ρ ^ 2)
    (hA : N * AA ≤ AX) :
    (1 - cc) * (tp1 / 1920) + tp2 / 1920 + ρ * (tp3 / 1920) + cc * ρ * (tp4 / 1920) + v * ρ ^ 2 * (tp5 / 1920) ≤ AX * ρ ^ 2 := by
  have u1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr hc1)
  have u3 := mul_le_mul_of_nonneg_left t3 hρ
  have u4 := mul_le_mul_of_nonneg_left t4 (mul_nonneg hc0 hρ)
  have u5 := mul_le_mul_of_nonneg_left t5 (mul_nonneg hv (sq_nonneg ρ))
  have w3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg hN hρ)
  have w4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg hN (mul_nonneg hc0 hρ))
  have w5 := mul_le_mul_of_nonneg_left m5 (mul_nonneg hN (mul_nonneg hv (sq_nonneg ρ)))
  have hc := mul_le_mul_of_nonneg_left core hN
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg ρ)
  nlinarith [u1, u3, u4, u5, w3, w4, w5, hc, hA', t2]



end LowJoinGateCell

-- merged module Z6970H2307PreciseTilted
section Merged_Z6970H2307PreciseTilted

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

namespace LowJoinGateCount2
noncomputable section

open P3 (K)
open K1_13 (Row shape)
open K1_13_6 (GeoJets)
open LowJoinOrdinaryPrices (Messages SmallFactor ActiveFits ProperCut)
open LowJoinGeometryCut (CutInput)
open LowJoinSharedTally (Data)
open LowJoinSharedTallyNew (tally)
open LowJoinSharedPersistent (Persistent)
open scoped Polynomial BigOperators

theorem count₂_precise {w : P3.I → K} {Γ : Finset K} {s : K → (Polynomial K)}
    (hm : Messages w Γ s) (f : Row 4) (hf : SmallFactor f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (l : ℕ) (hl : 0 < l) (hproper : ProperCut f Γ s l)
    (A : ℕ)
    (hmarks : ∀ (Q : Row 4) (input : CutInput Γ s f Q l)
      (data : Data Γ s f Q l {P | Persistent Γ s P}), tally data data.branches ≤ A) :
    Γ.card ≤ A + LowJoinSharedPrice.additiveBase (shape f) l + LowJoinSharedThirdCut.preciseFee (shape f) l := by
  classical
  obtain ⟨Q, hQprop, hbox, hweight, hQ, hcontact⟩ := hproper
  have input : CutInput Γ s f Q l :=
    ⟨hm.distinct, hm.degree, hf, hon, hl, hQprop, hbox, hweight, hcontact⟩
  let data : Data Γ s f Q l {P | Persistent Γ s P} := LowJoinSharedTally.build _
  obtain ⟨a, c, d, hCard, ha, hc, hd⟩ := LowJoinSharedCount.cover_counts_precise hm input data
  have hG := hmarks Q input data
  have hbase := LowJoinSharedTallyOld.additive_le hl ha hc hd
  omega

end
end LowJoinGateCount2

namespace LowJoinGateFinal
noncomputable section

open P3 (K)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open LowJoinSharedPrice (coord)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinSharedTally (Data)
open LowJoinSharedTallyNew (tally)
open LowJoinSharedPersistent (Persistent)
open LowJoinSharedRational (FractionJet toGeometric)
open LowJoinSharedShapeRank (ambient contactSpace)
open scoped Polynomial BigOperators
variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}

theorem two_cut_price_tilted_precise {w : P3.I → K} (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank) (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : LowJoinOrdinaryPrices.ProperCut f Γ s l) (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < levelCount → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) → (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range levelCount,
      (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) < LowJoinOrdinaryPrices.layerNeed) :
    Γ.card ≤ A + LowJoinSharedPrice.additiveBase (shape f) l + LowJoinSharedThirdCut.preciseFee (shape f) l := by
  classical
  unfold levelCount at hW hsum
  refine LowJoinGateCount2.count₂_precise hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface with hSdef
  have hpers : ∀ P ∈ S, Persistent Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := LowJoinSharedShapeRank.bank_layers hm hceil S hpers
  refine @Low6969GateGate.gate₂_of_need K1_13_6.GenericField (↥ambient) ℕ inferInstance inferInstance inferInstance
    inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range (1 + LowJoinOrdinaryPrices.primaryCutoff / LowJoinOrdinaryPrices.layerWidth))
    (fun i => contactSpace S (i + 1)) (fun i => Low6969GateBox.boxSpace (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    LowJoinOrdinaryPrices.layerNeed ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ := level_dichotomy hf data' input' htilt qs hbs hcs hnd A (i + 1) (B i)
      (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range levelCount,
          (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [LowJoinSharedShapeRank.ambient_dim, Low6969GateBox.boxSpace_dim]
      _ < _ := hsum

end
end LowJoinGateFinal

namespace LowJoinGateCell
open Low6969GateCell
noncomputable section

open Low6969GateFreeCard (mx mn mx_eq mn_eq)
open K1_13 (Row Shape shape InBox)
open Low6969GateBilinear (tpOf TP)
open LowJoinSharedPrice (coord)
open K1_13 (Shape)
open Low6969GateBilinear (TP tpOf)
open P3 (K)
open K1_13 (Row Shape shape InBox)
open Low6969GateBilinear (tpOf)
open Low6969GateFreeCard (mx)
open LowJoinSharedPrice (coord)
open Low6969GateCertCF (cvOf cvOf_le certF certF_bounds certF_class)
open scoped Polynomial BigOperators

theorem rhs_le_tilted_exact (f : Row 4) (G : Gt) (hG : G.Ok) (hlift : G.lift = false) (hsc : G.sc = 1920)
    (hxt : 3 * G.xt ≤ G.xj) (hbh : G.xj + 1 ≤ G.xb) (hjh : 2 ≤ G.xj)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (htf : 3 * (shape f).t + 3 ≤ (shape f).j ∧ (shape f).j + 1 ≤ (shape f).b)
    (k k0 h1 h2 hx1 hx2 : ℕ) (hk : LowJoinOrdinaryPrices.taylorLength - 4 = k)
    (hh1 : (LowJoinOrdinaryPrices.bentLift k0 ⟨G.xb, G.xj, G.xt⟩).2 = h1)
    (hh2 : (LowJoinOrdinaryPrices.bentLift (k0+1) ⟨G.xb, G.xj, G.xt⟩).2 = h2)
    (hx1' : (LowJoinOrdinaryPrices.bentLift k (shape f)).2 = hx1) (hx2' : (LowJoinOrdinaryPrices.bentLift (k + 1) (shape f)).2 = hx2)
    (hM : ∀ i k', (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (tpOf (shape f) k hx1 hx2).ray i k' ≤ num * (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (qs : Shape) (hqs : qs = ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩)
    (r a cn vn W : ℕ) (B η : Fin 3 → ℕ) (hρ : a < r) (hcn : cn ≤ 2 * (r - a))
    (hI : lhsV (mkPr G r a cn vn W (B 0) (B 1) (B 2)) (B 0 - a * G.lb - η 0) (B 1 - a * G.lj - η 1)
      (B 2 - a * G.lt - η 2) (η 0) (η 1) (η 2) ≤ (mkPr G r a cn vn W (B 0) (B 1) (B 2)).rhs) :
    LowJoinGateFinal.rhs f qs r a ((cn : ℚ) / (2 * ((r - a : ℕ) : ℚ))) ((vn : ℚ) / 10000000) B η ≤
      (Ax : ℚ) * ((r - a : ℕ) : ℚ) ^ 2 := by
  have hpx : (shape f).chamber = shape f := by
    have : max (shape f).b (shape f).j = (shape f).b := max_eq_left (by omega)
    cases hsh : shape f with
    | mk b j t => simp only [hsh] at this htf ⊢; simp only [K1_13.Shape.chamber, this]
  set Yb : Fin 3 → ℕ := fun i => B i - (a * coord (shape f) i + η i) with hYb
  have hy0 : Yb 0 ≤ B 0 - a * G.lb - η 0 := by
    show B 0 - (a * (shape f).b + η 0) ≤ _
    have := Nat.mul_le_mul_left a hlo.1; omega
  have hy1 : Yb 1 ≤ B 1 - a * G.lj - η 1 := by
    show B 1 - (a * (shape f).j + η 1) ≤ _
    have := Nat.mul_le_mul_left a hlo.2.1; omega
  have hy2 : Yb 2 ≤ B 2 - a * G.lt - η 2 := by
    show B 2 - (a * (shape f).t + η 2) ≤ _
    have := Nat.mul_le_mul_left a hlo.2.2; omega
  have core := core G hG hxt r a cn vn W (B 0) (B 1) (B 2) hρ hcn hy0 hy1 hy2 hI
  rw [hlift] at core
  simp only [hB, hJ, hT, Bool.cond_false, mx_eq, mn_eq] at core
  unfold LowJoinGateFinal.rhs LowJoinGateFinal.Tt
  simp only [hpx]
  have hq : LowJoinGateFinal.boxOf Yb = ⟨max (Yb 0) (Yb 1), Yb 1, min (Yb 2) (Yb 1 / 3)⟩ := rfl
  have he : LowJoinGateFinal.boxOf η = ⟨max (η 0) (η 1), η 1, min (η 2) (η 1 / 3)⟩ := rfl
  have cq := LowJoinGateFinal.boxOf_chamber Yb
  have ce := LowJoinGateFinal.boxOf_chamber η
  have cqs : qs.j ≤ qs.b ∧ 3 * qs.t ≤ qs.j := by
    subst hqs
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_false, mx_eq, mn_eq]
    refine ⟨le_max_right _ _, ?_⟩
    have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
    omega
  have hρpos : (0 : ℚ) ≤ ((r - a : ℕ) : ℚ) := Nat.cast_nonneg _
  have hcc0 : (0 : ℚ) ≤ (cn : ℚ) / (2 * ((r - a : ℕ) : ℚ)) := by positivity
  have hcc1 : (cn : ℚ) / (2 * ((r - a : ℕ) : ℚ)) ≤ 1 := by
    have hpos : (0 : ℚ) < 2 * ((r - a : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hρ
      linarith
    rw [div_le_one hpos]; exact_mod_cast hcn
  have hv0 : (0 : ℚ) ≤ (vn : ℚ) / 10000000 := by positivity
  have T := fun (q1 q2 : Shape) (c1 : q1.j ≤ q1.b ∧ 3 * q1.t ≤ q1.j) (c2 : q2.j ≤ q2.b ∧ 3 * q2.t ≤ q2.j) =>
    tilted_le_saved_matrix G (shape f) q1 q2 num den hden (by omega) (by omega)
      k hx1 hx2 hk hx1' hx2' (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2) hM hθ c1 c2
  have cx : (shape f).j ≤ (shape f).b ∧ 3 * (shape f).t ≤ (shape f).j := ⟨by omega, by omega⟩
  have cX : Cone (mx G.xb G.xj) G.xj G.xt := ⟨by rw [mx_eq]; exact le_max_right _ _, hxt⟩
  have cxC : Cone (shape f).b (shape f).j (shape f).t := cx
  have mxle : (shape f).b ≤ mx G.xb G.xj := by rw [mx_eq]; exact hhi.1.trans (le_max_left _ _)
  have t1 := T _ _ ⟨cq.1, cq.2.1⟩ ⟨cq.1, cq.2.1⟩
  have t2 := T _ _ ⟨ce.1, ce.2.1⟩ ⟨cq.1, cq.2.1⟩
  have t3 := T _ _ cx ⟨ce.1, ce.2.1⟩
  have t4 := T _ _ cx ⟨cq.1, cq.2.1⟩
  have t5 := T _ _ cx cqs
  have m3 : TT G (shape f).b (shape f).j (shape f).t (LowJoinGateFinal.boxOf η).b (LowJoinGateFinal.boxOf η).j (LowJoinGateFinal.boxOf η).t ≤
      TT G (mx G.xb G.xj) G.xj G.xt (LowJoinGateFinal.boxOf η).b (LowJoinGateFinal.boxOf η).j (LowJoinGateFinal.boxOf η).t :=
    TT_mono_left G hG cxC cX ⟨ce.1, ce.2.1⟩ mxle hhi.2.1 hhi.2.2
  have m4 : TT G (shape f).b (shape f).j (shape f).t (LowJoinGateFinal.boxOf Yb).b (LowJoinGateFinal.boxOf Yb).j (LowJoinGateFinal.boxOf Yb).t ≤
      TT G (mx G.xb G.xj) G.xj G.xt (LowJoinGateFinal.boxOf Yb).b (LowJoinGateFinal.boxOf Yb).j (LowJoinGateFinal.boxOf Yb).t :=
    TT_mono_left G hG cxC cX ⟨cq.1, cq.2.1⟩ mxle hhi.2.1 hhi.2.2
  have m5 : TT G (shape f).b (shape f).j (shape f).t qs.b qs.j qs.t ≤ G.tsep := by
    subst hqs
    exact TT_mono_left G hG cxC cX cqs mxle hhi.2.1 hhi.2.2
  have hN : (0 : ℚ) ≤ (num : ℚ) / den := by positivity
  simp only [LowJoinGateFinal.boxOf] at t1 t2 t3 t4 t5 m3 m4 ⊢
  have hA' : (num : ℚ) / den * G.A ≤ Ax := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast (by linarith [hA] : num * G.A ≤ Ax * den)
  rw [hsc] at core
  push_cast at core
  simp only [hYb] at t1 t2 t4 m4 core
  simp only [mx_eq] at m3 m4
  exact alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc0 hcc1 hρpos hv0 hN t1 t2 t3 t4 t5
    (Nat.cast_le.mpr m3) (Nat.cast_le.mpr m4) (Nat.cast_le.mpr m5) core hA'

theorem price_T_precise {w : P3.I → K} {Γ : Finset K} {s : K → (Polynomial K)} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank) (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : LowJoinOrdinaryPrices.ProperCut f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (htf : 3 * (shape f).t + 3 ≤ (shape f).j ∧ (shape f).j + 1 ≤ (shape f).b)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = false) (hsc : G.sc = 1920)
    (hxt : 3 * G.xt ≤ G.xj) (hbh : G.xj + 1 ≤ G.xb) (hjh : 2 ≤ G.xj)
    (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (k k0 h1 h2 hx1 hx2 : ℕ) (hk : LowJoinOrdinaryPrices.taylorLength - 4 = k)
    (hh1 : (LowJoinOrdinaryPrices.bentLift k0 ⟨G.xb, G.xj, G.xt⟩).2 = h1)
    (hh2 : (LowJoinOrdinaryPrices.bentLift (k0+1) ⟨G.xb, G.xj, G.xt⟩).2 = h2)
    (hx1' : (LowJoinOrdinaryPrices.bentLift k (shape f)).2 = hx1) (hx2' : (LowJoinOrdinaryPrices.bentLift (k + 1) (shape f)).2 = hx2)
    (hM : ∀ i k', (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (tpOf (shape f) k hx1 hx2).ray i k' ≤ num * (tpOf ⟨G.xb, G.xj, G.xt⟩ k0 h1 h2).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (r0 : ℕ) (ws : List ℕ) (ht : Low6969GateClassTable.tableOK r0 ws = true) (lv : Lv) (n : ℕ) (hn : n = lv.length)
    (hr0 : r0 + ws.length ≤ n + 1) (hL : n ≤ LowJoinGateFinal.levelCount)
    (hall : allOK G r0 ws lv 0 n = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤ (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : ∑ i ∈ Finset.range LowJoinGateFinal.levelCount,
      (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) + Wof lv i) <
      LowJoinOrdinaryPrices.layerNeed) :
    Γ.card ≤ Ax + LowJoinSharedPrice.additiveBase (shape f) l + LowJoinSharedThirdCut.preciseFee (shape f) l := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have htpos : 0 < f.degreeOf 3 := by
    have : (shape f).t = f.degreeOf 3 := rfl
    omega
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf0 htpos hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (G.xb - 1) (G.xj - 3), G.xj - 3, Low6969GateFreeCard.mn (G.xt - 1) ((G.xj - 3) / 3)) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_false]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1
      simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans (le_max_left _ _))
    · have := sb.2.1
      simp only [hqs, hsep]
      exact this.trans (Nat.sub_le_sub_right hhi.2.1 3)
    · have := sb.2.2
      simp only [hqs, hsep, Low6969GateFreeCard.mn_eq]
      refine this.trans (le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_)
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      have h5 := htf.1; have h6 := hhi.2.1; show ((shape f).t - 1) * 3 ≤ G.xj - 3; omega
  have hcs : Low48BentLattice.Chamber (qs, 0) := by
    refine ⟨?_, ?_, Nat.zero_le _⟩
    · simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]; exact le_max_right _ _
    · simp only [hqs, hsep, Low6969GateFreeCard.mn_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      omega
  have hxl : G.lb ≤ coord (shape f) 0 ∧ G.lj ≤ coord (shape f) 1 ∧ G.lt ≤ coord (shape f) 2 := hlo
  refine LowJoinGateFinal.two_cut_price_tilted_precise hm hceil hf hon hl hproper (by exact ⟨htf.1, htf.2⟩) qs hbs hcs hnd Ax (Bof lv) (Wof lv)
    (certF r0 ws) (fun r a => (certF_bounds r0 ws r a).1) (fun r a => (certF_bounds r0 ws r a).2.1)
    (fun r a => (certF_bounds r0 ws r a).2.2) ?_ hsum
  intro i _ a η hfit hv hng
  by_contra hfree
  push_neg at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free G hG hxt hpos r0 ws lv n hn hr0 hall ρ0 amax hρ0 hru hamax hS0 hS1 hS2 i
    (fun k => coord (shape f) k) hxl a η hfit hv hfree
  have hc : (cvOf r0 ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := cvOf_le r0 ws (i + 1) a
  have hr := rhs_le_tilted_exact f G hG hlift hsc hxt hbh hjh hlo hhi htf k k0 h1 h2 hx1 hx2 hk hh1 hh2 hx1' hx2' hM num den Ax hden
    hθ hA qs hqs (i + 1) a _ _ (Wof lv i) (Bof lv i) η hlt hc hI
  exact hng ⟨hlt, certF_class ht hlt, hr⟩

end
end LowJoinGateCell


end Merged_Z6970H2307PreciseTilted

-- merged module Z6970H2307PreciseOrdinary
section Merged_Z6970H2307PreciseOrdinary

section Merged_Low2307GateFinalOrd

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace LowJoinGateFinalOrd

open P3 (K)
open K1_13 (Row Shape shape InBox mixed32)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open LowJoinSharedPrice (coord)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinSharedTally (Data)
open LowJoinSharedTallyNew (tally)
open LowJoinSharedPersistent (Persistent)
open LowJoinSharedRational (FractionJet toGeometric)
open LowJoinSharedShapeRank (ambient contactSpace)
open LowJoinGateFinal (levelCount exact_order_fun)
open scoped Polynomial BigOperators

def boxOfL (Yb : Fin 3 → ℕ) : Shape :=
  ⟨max (max (Yb 0) (Yb 1)) (max (Yb 1) 3), max (Yb 1) 3, max (min (Yb 2) (Yb 1 / 3)) 1⟩

theorem boxOfL_chamber (Yb : Fin 3 → ℕ) : K1_13_6_2_3.ChamberBox (boxOfL Yb) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_max_right _ _
  · change 3 * max (min (Yb 2) (Yb 1 / 3)) 1 ≤ max (Yb 1) 3
    have := Nat.min_le_right (Yb 2) (Yb 1 / 3)
    rcases le_total (min (Yb 2) (Yb 1 / 3)) 1 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

theorem inBox_boxOfL {G : Row 4} {Yb : Fin 3 → ℕ} (h : ∀ i, coord (shape G) i ≤ Yb i) :
    InBox (shape G) (boxOfL Yb) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hc := (K1_13_7_1.shape_chamber G).2
  change 3 * (shape G).t ≤ (shape G).j at hc
  refine ⟨?_, ?_, ?_⟩
  · change (shape G).b ≤ max (max (Yb 0) (Yb 1)) (max (Yb 1) 3)
    exact le_trans (by simpa [coord] using h0) (le_trans (le_max_left _ _) (le_max_left _ _))
  · change (shape G).j ≤ max (Yb 1) 3
    exact le_trans (by simpa [coord] using h1) (le_max_left _ _)
  · change (shape G).t ≤ max (min (Yb 2) (Yb 1 / 3)) 1
    refine le_trans ?_ (le_max_left _ _)
    refine le_min (by simpa [coord] using h2) ?_
    have h1' : (shape G).j ≤ Yb 1 := by simpa [coord] using h1
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

noncomputable def Tm (f : Row 4) (q₁ q₂ : Shape) : ℚ :=
  (mixed32 q₁ q₂ (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber)
    (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32

noncomputable def rhs (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : ℚ :=
  let Yb : Fin 3 → ℕ := fun i => B i - (a * coord (shape f) i + η i)
  (1 - cc) * Tm f (boxOfL Yb) (boxOfL Yb) + Tm f (boxOfL η) (boxOfL Yb) +
    ((r - a : ℕ) : ℚ) * Tm f (shape f).chamber (boxOfL η) +
    cc * ((r - a : ℕ) : ℚ) * Tm f (shape f).chamber (boxOfL Yb) +
    v * ((r - a : ℕ) : ℚ) ^ 2 * Tm f (shape f).chamber qs

def GoodAt (A : ℕ) (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : Prop :=
  a < r ∧ LowJoinGateTwoCut.ClassCert r a cc v ∧ rhs f qs r a cc v B η ≤ (A : ℚ) * ((r - a : ℕ) : ℚ) ^ 2

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}

theorem level_dichotomy_ord (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (D : Data Γ s f Q l {P | Persistent Γ s P}) (input : CutInput Γ s f Q l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient)
    (hU : U ≤ contactSpace (D.branches.image Branch.surface) r ⊓ Low6969GateBox.boxSpace (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) := by
  classical
  set S := D.branches.image Branch.surface with hSdef
  have hS : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
    exact b.base.isPrime
  let U' : Submodule K1_13_6.GenericField FractionJet := U.map ambient.subtype
  have hU'ne : U' ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro u hu
    have : ambient.subtype u ∈ U' := ⟨u, hu, rfl⟩
    rw [h] at this
    have h0 : (u : FractionJet) = 0 := by simpa using this
    exact (Submodule.mem_bot _).mpr (Subtype.ext h0)
  have hfirr := hf.1
  have hdeg : 0 < f.totalDegree :=
    Nat.lt_of_lt_of_le hf.2.1 (MvPolynomial.degreeOf_le_totalDegree f 3)
  have hcont : ∀ Q' ∈ U', ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) (toGeometric Q') r := by
    rintro _ ⟨u, hu, rfl⟩ P hP
    haveI := hS P hP
    have hc : u ∈ contactSpace S r := (hU hu).1
    exact K1_13_6_1_2_2.vanishesTo_of_hasse _ P r (fun a ha => hc P hP a ha)
  have hB : ∀ Q' ∈ U', ∀ k, Low6969GateShape.shp k Q' ≤ B k := by
    rintro _ ⟨u, hu, rfl⟩ k
    have := Low6969GateHb.shp_le_of_mem_boxSpace (B 0) (B 1) (B 2) u (hU hu).2 k
    have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
    simpa [hk] using this
  obtain ⟨a, H, K1, K2, hH0, hK10, hfH, hfG, hHG, hGG, hQ1, hQ2, hs1, hs2, hdim, hfit, hval⟩ :=
    Low6969GateRows.rows_from_subspace f hfirr hdeg U' hU'ne r S hS hcont B hB
  refine ⟨a, fun k => coord (shape H) k, ?_, hfit, hval, ?_⟩
  · have hfr : Module.finrank K1_13_6.GenericField U' = Module.finrank K1_13_6.GenericField U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ambient.subtype ambient.injective_subtype U)).symm
    rw [← hfr]
    exact hdim
  · intro hgood
    obtain ⟨hlt, hcertA, hrhs⟩ := hgood
    have hf0 : f ≠ 0 := hfirr.ne_zero
    have hf0' := K1_13_6_3_6.toGeneric_ne_zero hf0
    have hH0' := K1_13_6_3_6.toGeneric_ne_zero hH0
    have hK10' := K1_13_6_3_6.toGeneric_ne_zero hK10
    have hsf0 : K1_13_6.separant f ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    have hsf0' := K1_13_6_3_6.toGeneric_ne_zero hsf0
    have hfs := K1_13_7_1.proper_generic f (K1_13_6.separant f) hfirr hnd
    obtain ⟨e, he⟩ := exact_order_fun S hS hf0'
    obtain ⟨m, hm'⟩ := exact_order_fun S hS hH0'
    have hmemS : ∀ b ∈ D.branches, b.surface ∈ S := fun b hb => Finset.mem_image_of_mem _ hb
    have hcf : K1_13_6_2_3.ChamberBox (shape f).chamber :=
      ⟨(K1_13_7_1.shape_chamber f).1, (K1_13_7_1.shape_chamber f).2, hf.2.1⟩
    have hbox : ∀ G : Row 4, InBox (shape G) (shape G).chamber := fun G =>
      ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hmain := LowJoinGateTwoCut.two_cut_count_ordinary D input D.branches (subset_refl _) H K1 K2
      (K1_13_6.separant f) (shape f).chamber (boxOfL fun k => coord (shape H) k)
      (boxOfL fun k => B k - (a * coord (shape f) k + coord (shape H) k))
      (boxOfL fun k => B k - (a * coord (shape f) k + coord (shape H) k)) qs
      (hbox f) (inBox_boxOfL (fun k => le_rfl)) (inBox_boxOfL hs1) (inBox_boxOfL hs2) hbs
      hcf (boxOfL_chamber _) (boxOfL_chamber _) (boxOfL_chamber _) hcs r a (cert a).1 (cert a).2
      (hc0 a) (hc1 a) (hv0 a) hcertA e m hf0 hH0 hK10 hf0' hH0' hK10' hsf0 hsf0' hfH hfG hHG hGG hfs
      (fun b hb => he b.surface (hmemS b hb)) (fun b hb => hm' b.surface (hmemS b hb)) rfl
      (fun b hb => hQ1 b.surface (hmemS b hb)) (fun b hb => hQ2 b.surface (hmemS b hb)) hlt.le
    have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN := LowJoinGateTwoCut.mark_bound_of_good hρ hmain (by exact hrhs)
    have : ((tally D D.branches : ℕ) : ℚ) ≤ (A : ℚ) := by
      simpa [tally] using hN
    exact_mod_cast this

theorem two_cut_price_ordinary {w : P3.I → K} (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank) (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : LowJoinOrdinaryPrices.ProperCut f Γ s l)
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : K1_13_6_2_3.ChamberBox qs)
    (hnd : ¬ f ∣ K1_13_6.separant f) (A : ℕ) (B : ℕ → Fin 3 → ℕ) (W : ℕ → ℕ)
    (cert : ℕ → ℕ → ℚ × ℚ) (hc0 : ∀ r a, 0 ≤ (cert r a).1) (hc1 : ∀ r a, (cert r a).1 ≤ 1)
    (hv0 : ∀ r a, 0 ≤ (cert r a).2)
    (hW : ∀ i, i < levelCount → ∀ (a : ℕ) (η : Fin 3 → ℕ),
      (∀ k, a * coord (shape f) k + η k ≤ B i k) → (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) →
      ¬ GoodAt A f qs (i + 1) a (cert (i + 1) a).1 (cert (i + 1) a).2 (B i) η →
        Low6969GateShape.free (fun k => B i k - (a * coord (shape f) k + η k)) ≤ W i)
    (hsum : ∑ i ∈ Finset.range levelCount,
      (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) < LowJoinOrdinaryPrices.layerNeed) :
    Γ.card ≤ A + LowJoinSharedPrice.additiveBase (shape f) l + LowJoinSharedThirdCut.preciseFee (shape f) l := by
  classical
  unfold levelCount at hW hsum
  refine LowJoinGateCount2.count₂_precise hm f hf hon l hl hproper A ?_
  intro Q' input' data'
  set S := data'.branches.image Branch.surface with hSdef
  have hpers : ∀ P ∈ S, Persistent Γ s P := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact data'.allowed b hb
  have hneed := LowJoinSharedShapeRank.bank_layers hm hceil S hpers
  refine @Low6969GateGate.gate₂_of_need K1_13_6.GenericField (↥ambient) ℕ inferInstance inferInstance inferInstance
    inferInstance (ℕ × (Fin 3 → ℕ)) (tally data' data'.branches ≤ A)
    (Finset.range (1 + LowJoinOrdinaryPrices.primaryCutoff / LowJoinOrdinaryPrices.layerWidth))
    (fun i => contactSpace S (i + 1)) (fun i => Low6969GateBox.boxSpace (B i 0) (B i 1) (B i 2)) W
    (fun i g => (∀ k, g.1 * coord (shape f) k + g.2 k ≤ B i k) →
      (g.2 2 ≤ g.2 0 ∧ 3 * g.2 2 ≤ g.2 1 ∧ g.2 1 ≤ 2 * g.2 0 + g.2 2) →
      GoodAt A f qs (i + 1) g.1 (cert (i + 1) g.1).1 (cert (i + 1) g.1).2 (B i) g.2)
    (fun i g => Low6969GateShape.free (fun k => B i k - (g.1 * coord (shape f) k + g.2 k)))
    LowJoinOrdinaryPrices.layerNeed ?_ ?_ hneed ?_
  · intro i _ U hU hne
    obtain ⟨a, η, hd, hfit, hval, hg⟩ := level_dichotomy_ord hf data' input' qs hbs hcs hnd A (i + 1) (B i)
      (cert (i + 1)) (hc0 (i + 1)) (hc1 (i + 1)) (hv0 (i + 1)) U hU hne
    exact ⟨(a, η), hd, fun hgood => hg (hgood hfit hval)⟩
  · intro i hi g hg
    by_contra hn
    exact hg (fun h1 h2 => by_contra fun h3 => hn (hW i (Finset.mem_range.mp hi) g.1 g.2 h1 h2 h3))
  · calc _ = ∑ i ∈ Finset.range levelCount,
          (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (B i 0) (B i 1) (B i 2) + W i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [LowJoinSharedShapeRank.ambient_dim, Low6969GateBox.boxSpace_dim]
      _ < _ := hsum

end LowJoinGateFinalOrd

end Merged_Low2307GateFinalOrd

-- merged module Low6969GateGlueO
section Merged_Low6969GateGlueO

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace LowJoinGateCell
open Low6969GateCell
open Low6969GateFreeCard (mx mn mx_eq mn_eq)
open K1_13 (Row Shape shape InBox mixed32)
open Low6969GateBilinear (opOf OP)
open LowJoinSharedPrice (coord)

theorem Tm_le_2298 (G : Gt) (zx wx zh wh q1 q2 : Shape) (num den : ℕ) (hden : 0 < den)
    (hM : ∀ i k', (opOf zh wh).ray i k' = Gt.mat G i k')
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (opOf zx wx).ray i k' ≤ num * (opOf zh wh).ray i k')
    (c1 : q1.j ≤ q1.b ∧ 3 * q1.t ≤ q1.j) (c2 : q2.j ≤ q2.b ∧ 3 * q2.t ≤ q2.j) :
    (mixed32 q1 q2 zx wx : ℚ) ≤ (num : ℚ) / den * (TT G q1.b q1.j q1.t q2.b q2.j q2.t : ℚ) := by
  have h := Low6969GateBilinear.mixed32_theta zx wx zh wh q1 q2 num den hθ c1.1 c1.2 c2.1 c2.2
  have e : mixed32 q1 q2 zh wh = TT G q1.b q1.j q1.t q2.b q2.j q2.t := by
    rw [Low6969GateBilinear.mixed32_cone zh wh q1 q2 c1.1 c1.2 c2.1 c2.2, Low6969GateBilinear.ocone_expand]
    simp only [hM, Gt.mat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    symm
    rw [← Int.toNat_natCast (TT G q1.b q1.j q1.t q2.b q2.j q2.t)]
    congr 1
    unfold TT
    push_cast [Nat.cast_sub c1.1, Nat.cast_sub c2.1]
    ring
  rw [e] at h
  have hq : (den : ℚ) * (mixed32 q1 q2 zx wx : ℚ) ≤ num * (TT G q1.b q1.j q1.t q2.b q2.j q2.t : ℚ) := by
    exact_mod_cast h
  have hd : (0 : ℚ) < den := by exact_mod_cast hden
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

theorem alg32_2298 (tp1 tp2 tp3 tp4 tp5 T1 T2 Txe TXe Txq TXq Txs ts N cc ρ v AA AX : ℚ)
    (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) (hN : 0 ≤ N)
    (t1 : tp1 ≤ N * T1) (t2 : tp2 ≤ N * T2) (t3 : tp3 ≤ N * Txe) (t4 : tp4 ≤ N * Txq) (t5 : tp5 ≤ N * Txs)
    (m3 : Txe ≤ TXe) (m4 : Txq ≤ TXq) (m5 : Txs ≤ ts)
    (core : (1 - cc) * T1 + T2 + ρ * TXe + cc * ρ * TXq + v * ρ ^ 2 * ts ≤ 32 * AA * ρ ^ 2)
    (hA : N * AA ≤ AX) :
    (1 - cc) * (tp1 / 32) + tp2 / 32 + ρ * (tp3 / 32) + cc * ρ * (tp4 / 32) + v * ρ ^ 2 * (tp5 / 32) ≤ AX * ρ ^ 2 := by
  have u1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr hc1)
  have u3 := mul_le_mul_of_nonneg_left t3 hρ
  have u4 := mul_le_mul_of_nonneg_left t4 (mul_nonneg hc0 hρ)
  have u5 := mul_le_mul_of_nonneg_left t5 (mul_nonneg hv (sq_nonneg ρ))
  have w3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg hN hρ)
  have w4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg hN (mul_nonneg hc0 hρ))
  have w5 := mul_le_mul_of_nonneg_left m5 (mul_nonneg hN (mul_nonneg hv (sq_nonneg ρ)))
  have hc := mul_le_mul_of_nonneg_left core hN
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg ρ)
  nlinarith [u1, u3, u4, u5, w3, w4, w5, hc, hA', t2]

theorem rhs_le_ord_2298 (f : Row 4) (G : Gt) (hG : G.Ok) (hlift : G.lift = true) (hsc : G.sc = 32)
    (hxt : 3 * G.xt ≤ G.xj)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (hcx : 3 * (shape f).t ≤ (shape f).j)
    (zh wh : Shape) (hM : ∀ i k', (opOf zh wh).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (opOf (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber)
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber)).ray i k' ≤ num * (opOf zh wh).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (qs : Shape) (hqs : qs = ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩)
    (r a cn vn W : ℕ) (B η : Fin 3 → ℕ) (hρ : a < r) (hcn : cn ≤ 2 * (r - a))
    (hI : lhsV (mkPr G r a cn vn W (B 0) (B 1) (B 2)) (B 0 - a * G.lb - η 0) (B 1 - a * G.lj - η 1)
      (B 2 - a * G.lt - η 2) (η 0) (η 1) (η 2) ≤ (mkPr G r a cn vn W (B 0) (B 1) (B 2)).rhs) :
    LowJoinGateFinalOrd.rhs f qs r a ((cn : ℚ) / (2 * ((r - a : ℕ) : ℚ))) ((vn : ℚ) / 10000000) B η ≤
      (Ax : ℚ) * ((r - a : ℕ) : ℚ) ^ 2 := by
  set Yb : Fin 3 → ℕ := fun i => B i - (a * coord (shape f) i + η i) with hYb
  have hy0 : Yb 0 ≤ B 0 - a * G.lb - η 0 := by
    show B 0 - (a * (shape f).b + η 0) ≤ _
    have := Nat.mul_le_mul_left a hlo.1; omega
  have hy1 : Yb 1 ≤ B 1 - a * G.lj - η 1 := by
    show B 1 - (a * (shape f).j + η 1) ≤ _
    have := Nat.mul_le_mul_left a hlo.2.1; omega
  have hy2 : Yb 2 ≤ B 2 - a * G.lt - η 2 := by
    show B 2 - (a * (shape f).t + η 2) ≤ _
    have := Nat.mul_le_mul_left a hlo.2.2; omega
  have core := core G hG hxt r a cn vn W (B 0) (B 1) (B 2) hρ hcn hy0 hy1 hy2 hI
  rw [hlift] at core
  simp only [hB, hJ, hT, Bool.cond_true, mx_eq, mn_eq] at core
  unfold LowJoinGateFinalOrd.rhs LowJoinGateFinalOrd.Tm
  have cq := LowJoinGateFinalOrd.boxOfL_chamber Yb
  have ce := LowJoinGateFinalOrd.boxOfL_chamber η
  have cqs : qs.j ≤ qs.b ∧ 3 * qs.t ≤ qs.j := by
    subst hqs
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_true, mx_eq, mn_eq]
    refine ⟨le_max_right _ _, ?_⟩
    have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
    omega
  have hρpos : (0 : ℚ) ≤ ((r - a : ℕ) : ℚ) := Nat.cast_nonneg _
  have hcc0 : (0 : ℚ) ≤ (cn : ℚ) / (2 * ((r - a : ℕ) : ℚ)) := by positivity
  have hcc1 : (cn : ℚ) / (2 * ((r - a : ℕ) : ℚ)) ≤ 1 := by
    have hpos : (0 : ℚ) < 2 * ((r - a : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hρ
      linarith
    rw [div_le_one hpos]; exact_mod_cast hcn
  have hv0 : (0 : ℚ) ≤ (vn : ℚ) / 10000000 := by positivity
  have T := fun (q1 q2 : Shape) (c1 : q1.j ≤ q1.b ∧ 3 * q1.t ≤ q1.j) (c2 : q2.j ≤ q2.b ∧ 3 * q2.t ≤ q2.j) =>
    Tm_le_2298 G _ _ zh wh q1 q2 num den hden hM hθ c1 c2
  have cx : ((shape f).chamber).j ≤ ((shape f).chamber).b ∧ 3 * ((shape f).chamber).t ≤ ((shape f).chamber).j :=
    ⟨le_max_right _ _, hcx⟩
  have cX : Cone (mx G.xb G.xj) G.xj G.xt := ⟨by rw [mx_eq]; exact le_max_right _ _, hxt⟩
  have cxC : Cone ((shape f).chamber).b ((shape f).chamber).j ((shape f).chamber).t := cx
  have mxle : ((shape f).chamber).b ≤ mx G.xb G.xj := by
    rw [mx_eq]; exact max_le_max hhi.1 hhi.2.1
  have t1 := T _ _ ⟨cq.1, cq.2.1⟩ ⟨cq.1, cq.2.1⟩
  have t2 := T _ _ ⟨ce.1, ce.2.1⟩ ⟨cq.1, cq.2.1⟩
  have t3 := T _ _ cx ⟨ce.1, ce.2.1⟩
  have t4 := T _ _ cx ⟨cq.1, cq.2.1⟩
  have t5 := T _ _ cx cqs
  have m3 := TT_mono_left G hG cxC cX ⟨ce.1, ce.2.1⟩ mxle hhi.2.1 hhi.2.2
  have m4 := TT_mono_left G hG cxC cX ⟨cq.1, cq.2.1⟩ mxle hhi.2.1 hhi.2.2
  have m5 : TT G ((shape f).chamber).b ((shape f).chamber).j ((shape f).chamber).t qs.b qs.j qs.t ≤ G.tsep := by
    subst hqs
    exact TT_mono_left G hG cxC cX cqs mxle hhi.2.1 hhi.2.2
  have hN : (0 : ℚ) ≤ (num : ℚ) / den := by positivity
  have hA' : (num : ℚ) / den * G.A ≤ Ax := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast (by linarith [hA] : num * G.A ≤ Ax * den)
  rw [hsc] at core
  push_cast at core
  simp only [LowJoinGateFinalOrd.boxOfL] at t1 t2 t3 t4 t5 m3 m4 ⊢
  simp only [hYb] at t1 t2 t4 m4 core
  simp only [mx_eq] at m3 m4
  exact alg32_2298 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc0 hcc1 hρpos hv0 hN t1 t2 t3 t4 t5
    (Nat.cast_le.mpr m3) (Nat.cast_le.mpr m4) (Nat.cast_le.mpr m5) core hA'

end LowJoinGateCell

end Merged_Low6969GateGlueO

-- merged module Low6969GateGateO
section Merged_Low6969GateGateO

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace LowJoinGateCell
open Low6969GateCell
open P3 (K)
open K1_13 (Row Shape shape InBox)
open Low6969GateBilinear (opOf)
open LowJoinSharedPrice (coord)
open Low6969GateFreeCard (mx)
open Low6969GateCertCF (cvOf cvOf_le certF certF_bounds certF_class)
open scoped Polynomial BigOperators

theorem price_O_precise {w : P3.I → K} {Γ : Finset K} {s : K → (Polynomial K)} {f : Row 4} {l : ℕ}
    (hm : LowJoinOrdinaryPrices.Messages w Γ s) (hceil : LowJoinOrder.layerWidth * (LowJoinOrdinaryPrices.layerNeed-1) < LowJoinOrder.sourceRank) (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : LowJoinOrdinaryPrices.ProperCut f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (hcx : 3 * (shape f).t ≤ (shape f).j)
    (G : Gt) (hG : G.Ok) (hlift : G.lift = true) (hsc : G.sc = 32)
    (hxt : 3 * G.xt ≤ G.xj) (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt) (hxj : 3 ≤ G.xj)
    (hlo : G.lb ≤ (shape f).b ∧ G.lj ≤ (shape f).j ∧ G.lt ≤ (shape f).t)
    (hhi : (shape f).b ≤ G.xb ∧ (shape f).j ≤ G.xj ∧ (shape f).t ≤ G.xt)
    (zh wh : Shape) (hM : ∀ i k', (opOf zh wh).ray i k' = Gt.mat G i k')
    (num den Ax : ℕ) (hden : 0 < den)
    (hθ : ∀ i k' : Fin 3, (den : ℤ) * (opOf (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber)
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber)).ray i k' ≤ num * (opOf zh wh).ray i k')
    (hA : num * G.A ≤ den * Ax)
    (r0 : ℕ) (ws : List ℕ) (ht : Low6969GateClassTable.tableOK r0 ws = true) (lv : Lv) (n : ℕ) (hn : n = lv.length)
    (hr0 : r0 + ws.length ≤ n + 1) (hL : n ≤ LowJoinGateFinal.levelCount)
    (hall : allOK G r0 ws lv 0 n = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤ (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (hsum : ∑ i ∈ Finset.range LowJoinGateFinal.levelCount,
      (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) + Wof lv i) <
      LowJoinOrdinaryPrices.layerNeed) :
    Γ.card ≤ Ax + LowJoinSharedPrice.additiveBase (shape f) l + LowJoinSharedThirdCut.preciseFee (shape f) l := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have htpos : 0 < f.degreeOf 3 := by
    have : (shape f).t = f.degreeOf 3 := rfl
    omega
  have hnd : ¬ f ∣ K1_13_6.separant f := KoalaFarBridge.separant_proper hf0 htpos hchar
  have sb := KoalaFarBridge.separant_box f
  set qs : Shape := ⟨G.sep.1, G.sep.2.1, G.sep.2.2⟩ with hqs
  have hsep : G.sep = (mx (mx (G.xb - 1) (G.xj - 3)) (mx (G.xj - 3) 3), mx (G.xj - 3) 3,
      mx (Low6969GateFreeCard.mn (G.xt - 1) ((G.xj - 3) / 3)) 1) := by
    simp only [Gt.sep, hlift, hB, hJ, hT, Bool.cond_true]
  have hbs : InBox (shape (K1_13_6.separant f)) qs := by
    refine ⟨?_, ?_, ?_⟩
    · have := sb.1
      simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.1 1).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · have := sb.2.1
      simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]
      exact this.trans ((Nat.sub_le_sub_right hhi.2.1 3).trans (le_max_left _ _))
    · have := sb.2.2
      simp only [hqs, hsep, Low6969GateFreeCard.mn_eq, Low6969GateFreeCard.mx_eq]
      refine this.trans (le_trans ?_ (le_max_left _ _))
      refine le_min (Nat.sub_le_sub_right hhi.2.2 1) ?_
      refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
      show ((shape f).t - 1) * 3 ≤ G.xj - 3
      omega
  have hcs : K1_13_6_2_3.ChamberBox qs := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]
      exact le_max_right _ _
    · simp only [hqs, hsep, Low6969GateFreeCard.mn_eq, Low6969GateFreeCard.mx_eq]
      have := Nat.min_le_right (G.xt - 1) ((G.xj - 3) / 3)
      rcases le_total (min (G.xt - 1) ((G.xj - 3) / 3)) 1 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · simp only [hqs, hsep, Low6969GateFreeCard.mx_eq]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hxl : G.lb ≤ coord (shape f) 0 ∧ G.lj ≤ coord (shape f) 1 ∧ G.lt ≤ coord (shape f) 2 := hlo
  refine LowJoinGateFinalOrd.two_cut_price_ordinary hm hceil hf hon hl hproper qs hbs hcs hnd Ax (Bof lv) (Wof lv)
    (certF r0 ws) (fun r a => (certF_bounds r0 ws r a).1) (fun r a => (certF_bounds r0 ws r a).2.1)
    (fun r a => (certF_bounds r0 ws r a).2.2) ?_ hsum
  intro i _ a η hfit hv hng
  by_contra hfree
  push_neg at hfree
  obtain ⟨hlt, hI⟩ := hI_of_free G hG hxt hpos r0 ws lv n hn hr0 hall ρ0 amax hρ0 hru hamax hS0 hS1 hS2 i
    (fun k => coord (shape f) k) hxl a η hfit hv hfree
  have hc : (cvOf r0 ws (i + 1) a).1 ≤ 2 * (i + 1 - a) := cvOf_le r0 ws (i + 1) a
  have hr := rhs_le_ord_2298 f G hG hlift hsc hxt hlo hhi hcx zh wh hM num den Ax hden hθ hA qs hqs (i + 1) a _ _
    (Wof lv i) (Bof lv i) η hlt hc hI
  exact hng ⟨hlt, certF_class ht hlt, hr⟩

end LowJoinGateCell

end Merged_Low6969GateGateO


end Merged_Z6970H2307PreciseOrdinary


#print axioms LowJoinGateCell.price_T_precise
#print axioms LowJoinGateCell.price_O_precise

end Merged_CP_LowJoinGateProof

-- merge9 module CP_LowJoinGateQuote
section Merged_CP_LowJoinGateQuote

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000

namespace LowJoinGateQuote
open K1_13 (Shape)
open Low6969GateCell
open Low6969GateBilinear (tpOf opOf)
open ExpandedGate6970.Numeric (thNum thOK inR tfB Ax)

def kT : ℕ := LowJoinOrdinaryPrices.taylorLength-4
def rayT (p : Shape) : Fin 3 → Fin 3 → ℤ :=
  (tpOf p kT (LowJoinOrdinaryPrices.bentLift kT p).2 (LowJoinOrdinaryPrices.bentLift (kT+1) p).2).ray
def rayO (p : Shape) : Fin 3 → Fin 3 → ℤ :=
  (opOf (K1_13.chart (LowJoinOrdinaryPrices.taylorLength+1) p.chamber)
    (K1_13.chart (LowJoinOrdinaryPrices.taylorLength+2) p.chamber)).ray

def numT (G : Gt) (x : Shape) : ℕ := thNum (rayT x) (Gt.mat G)
def numO (G : Gt) (x : Shape) : ℕ := thNum (rayO x) (Gt.mat G)
def quote (G : Gt) (x : Shape) : ℕ := Ax (if G.lift then numO G x else numT G x) G.A

def packetOK (g : Gt) (x : Shape) : Prop :=
  inR g x = true ∧
  if g.lift then thOK (rayO x) (Gt.mat g) = true
  else tfB x = true ∧ thOK (rayT x) (Gt.mat g) = true

instance (g : Gt) (x : Shape) : Decidable (packetOK g x) := by
  unfold packetOK
  infer_instance

abbrev Packet := Height2307GateDispatch.Packet
abbrev data := Height2307GateDispatch.data
abbrev select := Height2307GateDispatch.select

def G (x : Shape) : ℕ :=
  match select x with
  | none => 0
  | some i => quote (data i) x

def Gated (_ : ℕ) (x : Shape) : Prop :=
  match select x with
  | none => False
  | some i => packetOK (data i) x

instance (k : ℕ) (x : Shape) : Decidable (Gated k x) := by
  unfold Gated
  split <;> infer_instance


open Low6969GateCell
open scoped BigOperators

/-- The new profile uses one fewer layer. All per-layer losses are nonnegative. -/
theorem hsum_of (lv : Lv) (n : ℕ) (hn : n=lv.length) (bound : n≤LowJoinGateFinal.levelCount)
    (hs : (∑ i ∈ Finset.range n, lsum lv i) < LowJoinOrdinaryPrices.layerNeed) :
    (∑ i ∈ Finset.range LowJoinGateFinal.levelCount,
      (LowJoinOrdinaryPrices.symbolCount - Low6969GateBox.ambCount
        (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) + Wof lv i)) < LowJoinOrdinaryPrices.layerNeed := by
  have shorten : LowJoinGateFinal.levelCount ≤ Low6969GateFinal.levelCount := by decide
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono shorten)).trans_lt
    (Low6969GateCell.hsum_of lv n hn (bound.trans shorten) hs)

end LowJoinGateQuote

end Merged_CP_LowJoinGateQuote

-- merge9 module CP_LowJoinGateFast
section Merged_CP_LowJoinGateFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace LowJoinGateQuote
open K1_13 (Shape)
open Low6969GateCell ExpandedGate6970.Numeric Low6969GateBilinear

private theorem foldMax_seed (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem foldMax_mem (xs : List Nat) (a x : Nat) (h : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact (le_max_right a x).trans (foldMax_seed ys (max a x))
    · exact ih (max a y) hrest

private theorem cd_below (rx rh : Fin 3 → Fin 3 → Int) (i k : Fin 3) :
    cd (rx i k) (rh i k) ≤ thNum rx rh := by
  apply foldMax_mem
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, List.mem_map.mpr ⟨k, by simp, rfl⟩⟩

private theorem cd_sound {x y : Int} (hy : 0 < y) :
    (DEN : Int)*x ≤ (cd x y : Int)*y := by
  have hz : 0 < y.toNat := by omega
  have h : ((DEN : Int)*x).toNat ≤ y.toNat * cd x y := by
    simpa only [cd, if_neg (not_le.mpr hy)] using ceil_le ((DEN : Int)*x).toNat y.toNat hz
  have ht : (((DEN : Int)*x).toNat : Int) ≤ (y.toNat : Int) * (cd x y : Int) := by
    exact_mod_cast h
  have hleft : (DEN : Int)*x ≤ (((DEN : Int)*x).toNat : Int) := by omega
  rw [Int.toNat_of_nonneg (le_of_lt hy), mul_comm y (cd x y : Int)] at ht
  exact hleft.trans ht

/-- Positive denominator entries are bounded by the maximum by construction. -/
def thSigns (rx rh : Fin 3 → Fin 3 → Int) : Prop :=
  ∀ i k, 0 < rh i k ∨ (DEN : Int)*rx i k ≤ 0

instance (rx rh : Fin 3 → Fin 3 → Int) : Decidable (thSigns rx rh) := by
  unfold thSigns
  infer_instance

theorem thSigns_iff (rx rh : Fin 3 → Fin 3 → Int) (hn : ∀ i k, 0 ≤ rh i k) :
    thSigns rx rh ↔ thOK rx rh = true := by
  simp only [thOK, decide_eq_true_eq]
  constructor
  · intro h i k
    rcases h i k with hp | hzero
    · have hcd : (cd (rx i k) (rh i k) : Int) ≤ (thNum rx rh : Int) := by exact_mod_cast cd_below rx rh i k
      exact (cd_sound hp).trans (mul_le_mul_of_nonneg_right hcd (hn i k))
    · exact hzero.trans (mul_nonneg (by positivity) (hn i k))
  · intro h i k
    by_cases hp : 0 < rh i k
    · exact Or.inl hp
    · have hz : rh i k = 0 := le_antisymm (not_lt.mp hp) (hn i k)
      exact Or.inr (by simpa only [hz, mul_zero] using h i k)

private theorem mat_nonneg (g : Gt) (i k : Fin 3) : 0 ≤ Gt.mat g i k := by
  fin_cases i <;> fin_cases k <;> simp [Gt.mat]

private def packetSigns (g : Gt) (x : Shape) : Prop :=
  inR g x = true ∧
  if g.lift then thSigns (rayO x) (Gt.mat g)
  else tfB x = true ∧ thSigns (rayT x) (Gt.mat g)

private theorem packetSigns_iff (g : Gt) (x : Shape) : packetSigns g x ↔ packetOK g x := by
  unfold packetSigns packetOK
  rw [thSigns_iff _ _ (mat_nonneg g), thSigns_iff _ _ (mat_nonneg g)]

private theorem packet_data_positive (i : Packet) :
    0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 :=
  (show ∀ i : Packet, 0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 by decide +kernel) i

private theorem signs_of_zero_zero (i : Packet) (ray : Fin 3 → Fin 3 → Int) (h : ray 0 0 = 0) :
    thSigns ray (Gt.mat (data i)) := by
  obtain ⟨h01, h02, h11, h12, h22⟩ := packet_data_positive i
  intro a b
  fin_cases a <;> fin_cases b <;> simp [Gt.mat, h, h01, h02, h11, h12, h22]

private theorem rayT_zero_zero (x : Shape) : rayT x 0 0 = 0 := by
  simp [rayT, Low6969GateBilinear.TP.ray, Low6969GateBilinear.TP.cone,
    Low6969GateBilinear.TP.eval, Low6969GateBilinear.Nt]

private theorem rayO_zero_zero (x : Shape) : rayO x 0 0 = 0 := by
  simp [rayO, Low6969GateBilinear.OP.ray, Low6969GateBilinear.OP.cone, Low6969GateBilinear.No]

private def fitsBox (i : Packet) (x : Shape) : Prop :=
  inR (data i) x = true ∧ (if (data i).lift then True else tfB x = true)

private theorem fitsBox_iff (i : Packet) (x : Shape) : fitsBox i x ↔ packetOK (data i) x := by
  rw [← packetSigns_iff]
  have ht := signs_of_zero_zero i (rayT x) (rayT_zero_zero x)
  have ho := signs_of_zero_zero i (rayO x) (rayO_zero_zero x)
  unfold fitsBox packetSigns
  split <;> simp [ht, ho]

def gatedFast (k : ℕ) (x : Shape) : Decidable (Gated k x) := by
  unfold Gated
  split
  · infer_instance
  · rename_i i hi
    letI : Decidable (fitsBox i x) := by unfold fitsBox; infer_instance
    exact decidable_of_iff (fitsBox i x) (fitsBox_iff i x)

def cdN (p m n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.mul 10000000 p) (Nat.mul 10000000 m)) n) 1) n

theorem cd_sub (p m n : ℕ) : cd ((p : ℤ) - (m : ℤ)) (n : ℤ) = cdN p m n := by
  unfold cd cdN
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : ¬ ((n : ℤ) ≤ 0) := by omega
    have h2 : (((DEN : ℤ) * ((p : ℤ) - (m : ℤ))).toNat) = 10000000 * p - 10000000 * m := by
      unfold DEN; omega
    rw [if_neg h1, if_neg hn, h2, Int.toNat_natCast]
    rfl

def tP00 (B J t : ℕ) : ℕ := 0
def tM00 (B J t : ℕ) : ℕ := 0
def tP01 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul 102444804896640 t)) (Nat.mul (Nat.mul 102445317010560 J) t))
def tM01 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul 68296280541120 J) (Nat.mul (Nat.mul 153667975515840 t) t))
def tP02 (B J t : ℕ) : ℕ := (Nat.add 68296536610560 (Nat.mul (Nat.mul 51222658505280 J) J))
def tM02 (B J t : ℕ) : ℕ := (Nat.mul 102444036726720 J)
def tP10 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 3840 (Nat.mul 102444804896640 t)) (Nat.mul (Nat.mul 102445317010560 J) t))
def tM10 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul 68296280541120 J) (Nat.mul (Nat.mul 153667975515840 t) t))
def tP11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul 102444804896640 t) (Nat.mul (Nat.mul 102445317010560 B) t)) (Nat.mul (Nat.mul 51222658505280 J) t))
def tM11 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add 17074134146880 (Nat.mul 68296280541120 B)) (Nat.mul 34148140270560 J)) (Nat.mul (Nat.mul 128056646263200 t) t))
def tP12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul 204889609793280 t) (Nat.mul (Nat.mul 102445317010560 B) J)) (Nat.mul (Nat.mul 204890634021120 J) t))
def tM12 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add 17074134141120 (Nat.mul 102444036726720 B)) (Nat.mul 102444420811680 J)) (Nat.mul (Nat.mul 25611329252640 J) J)) (Nat.mul (Nat.mul 307335951031680 t) t))
def tP20 (B J t : ℕ) : ℕ := (Nat.add 68296536610560 (Nat.mul (Nat.mul 51222658505280 J) J))
def tM20 (B J t : ℕ) : ℕ := (Nat.mul 102444036726720 J)
def tP21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul 204889609793280 t) (Nat.mul (Nat.mul 102445317010560 B) J)) (Nat.mul (Nat.mul 204890634021120 J) t))
def tM21 (B J t : ℕ) : ℕ := (Nat.add (Nat.add (Nat.add (Nat.add 17074134141120 (Nat.mul 102444036726720 B)) (Nat.mul 102444420811680 J)) (Nat.mul (Nat.mul 25611329252640 J) J)) (Nat.mul (Nat.mul 307335951031680 t) t))
def tP22 (B J t : ℕ) : ℕ := (Nat.add (Nat.add 85370670774720 (Nat.mul (Nat.mul 25611329252640 J) J)) (Nat.mul (Nat.mul 307335951031680 B) J))
def tM22 (B J t : ℕ) : ℕ := (Nat.add (Nat.mul 307332110180160 B) (Nat.mul 102443652641760 J))

theorem kT_val : kT = 133362 := by decide

theorem bent1 (p : Shape) (h : 2 ≤ p.t) : (LowJoinOrdinaryPrices.bentLift kT p).2 = 133363 := by
  have hk := kT_val
  unfold LowJoinOrdinaryPrices.bentLift
  simp only [hk]
  omega

theorem bent2 (p : Shape) (h : 2 ≤ p.t) : (LowJoinOrdinaryPrices.bentLift (kT + 1) p).2 = 133364 := by
  have hk := kT_val
  unfold LowJoinOrdinaryPrices.bentLift
  simp only [hk]
  omega

theorem rayT00_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 0 0) = (tP00 B J t : ℤ) - (tM00 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP00, tM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT01_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 0 1) = (tP01 B J t : ℤ) - (tM01 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP01, tM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT02_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 0 2) = (tP02 B J t : ℤ) - (tM02 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP02, tM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT10_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 1 0) = (tP10 B J t : ℤ) - (tM10 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP10, tM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT11_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 1 1) = (tP11 B J t : ℤ) - (tM11 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP11, tM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT12_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 1 2) = (tP12 B J t : ℤ) - (tM12 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP12, tM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT20_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 2 0) = (tP20 B J t : ℤ) - (tM20 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP20, tM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT21_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 2 1) = (tP21 B J t : ℤ) - (tM21 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP21, tM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT22_core (B J t : ℕ) :
    (TP.ray ⟨(B : ℤ), (J : ℤ), (t : ℤ), 133362, 133363, 133364⟩ 2 2) = (tP22 B J t : ℤ) - (tM22 B J t : ℤ) := by
  simp only [TP.ray, TP.cone, TP.eval, Nt, tP22, tM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayT_tp (p : Shape) (h : 2 ≤ p.t) :
    tpOf p kT (LowJoinOrdinaryPrices.bentLift kT p).2 (LowJoinOrdinaryPrices.bentLift (kT + 1) p).2 =
      ⟨((p.b - 1 : ℕ) : ℤ), ((p.j - 2 : ℕ) : ℤ), (p.t : ℤ), 133362, 133363, 133364⟩ := by
  rw [bent1 p h, bent2 p h, kT_val]
  simp [tpOf]

theorem rayT00_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 0 = (tP00 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM00 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT00_core _ _ _

theorem rayT01_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 1 = (tP01 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM01 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT01_core _ _ _

theorem rayT02_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 0 2 = (tP02 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM02 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT02_core _ _ _

theorem rayT10_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 0 = (tP10 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM10 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT10_core _ _ _

theorem rayT11_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 1 = (tP11 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM11 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT11_core _ _ _

theorem rayT12_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 1 2 = (tP12 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM12 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT12_core _ _ _

theorem rayT20_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 0 = (tP20 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM20 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT20_core _ _ _

theorem rayT21_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 1 = (tP21 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM21 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT21_core _ _ _

theorem rayT22_eq (p : Shape) (h : 2 ≤ p.t) :
    rayT p 2 2 = (tP22 (p.b - 1) (p.j - 2) p.t : ℤ) - (tM22 (p.b - 1) (p.j - 2) p.t : ℤ) := by
  unfold rayT
  rw [rayT_tp p h]
  exact rayT22_core _ _ _

def oP00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oM00 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM01 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM02 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w2 16)) (Nat.mul z2 (Nat.mul w3 16)))
def oM10 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 48))
def oP11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.add (Nat.mul w2 8) (Nat.mul w1 16))) (Nat.mul z2 (Nat.mul w3 8))) (Nat.mul z1 (Nat.mul w3 16)))
def oM11 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z3 (Nat.mul w3 40))
def oP12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM12 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.mul z2 (Nat.mul w2 16))
def oM20 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0
def oP21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.add (Nat.mul z3 (Nat.mul w2 32)) (Nat.mul z2 (Nat.add (Nat.mul w3 32) (Nat.mul w1 16)))) (Nat.mul z1 (Nat.mul w2 16)))
def oM21 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z3 (Nat.mul w3 96)) (Nat.mul z2 (Nat.mul w2 8)))
def oP22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := (Nat.add (Nat.mul z2 (Nat.add (Nat.mul w2 8) (Nat.mul w1 48))) (Nat.mul z1 (Nat.mul w2 48)))
def oM22 (z1 z2 z3 w1 w2 w3 : ℕ) : ℕ := 0

theorem rayO00_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 0) =
      (oP00 z1 z2 z3 w1 w2 w3 : ℤ) - (oM00 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP00, oM00, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO01_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 1) =
      (oP01 z1 z2 z3 w1 w2 w3 : ℤ) - (oM01 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP01, oM01, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO02_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 0 2) =
      (oP02 z1 z2 z3 w1 w2 w3 : ℤ) - (oM02 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP02, oM02, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO10_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 0) =
      (oP10 z1 z2 z3 w1 w2 w3 : ℤ) - (oM10 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP10, oM10, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO11_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 1) =
      (oP11 z1 z2 z3 w1 w2 w3 : ℤ) - (oM11 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP11, oM11, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO12_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 1 2) =
      (oP12 z1 z2 z3 w1 w2 w3 : ℤ) - (oM12 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP12, oM12, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO20_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 0) =
      (oP20 z1 z2 z3 w1 w2 w3 : ℤ) - (oM20 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP20, oM20, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO21_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 1) =
      (oP21 z1 z2 z3 w1 w2 w3 : ℤ) - (oM21 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP21, oM21, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)

theorem rayO22_core (z1 z2 z3 w1 w2 w3 : ℕ) :
    (OP.ray ⟨(z1 : ℤ), (z2 : ℤ), (z3 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)⟩ 2 2) =
      (oP22 z1 z2 z3 w1 w2 w3 : ℤ) - (oM22 z1 z2 z3 w1 w2 w3 : ℤ) := by
  simp only [OP.ray, OP.cone, No, oP22, oM22, Nat.add_eq, Nat.mul_eq]
  simp
  all_goals (push_cast; ring)
theorem rayO00_eq (x : Shape) :
    rayO x 0 0 =
      (oP00 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM00 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO00_core _ _ _ _ _ _

theorem rayO01_eq (x : Shape) :
    rayO x 0 1 =
      (oP01 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM01 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO01_core _ _ _ _ _ _

theorem rayO02_eq (x : Shape) :
    rayO x 0 2 =
      (oP02 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM02 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO02_core _ _ _ _ _ _

theorem rayO10_eq (x : Shape) :
    rayO x 1 0 =
      (oP10 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM10 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO10_core _ _ _ _ _ _

theorem rayO11_eq (x : Shape) :
    rayO x 1 1 =
      (oP11 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM11 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO11_core _ _ _ _ _ _

theorem rayO12_eq (x : Shape) :
    rayO x 1 2 =
      (oP12 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM12 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO12_core _ _ _ _ _ _

theorem rayO20_eq (x : Shape) :
    rayO x 2 0 =
      (oP20 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM20 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO20_core _ _ _ _ _ _

theorem rayO21_eq (x : Shape) :
    rayO x 2 1 =
      (oP21 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM21 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO21_core _ _ _ _ _ _

theorem rayO22_eq (x : Shape) :
    rayO x 2 2 =
      (oP22 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) -
      (oM22 (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
        (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t : ℤ) :=
  rayO22_core _ _ _ _ _ _

def numTcore (B J t m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  (max (max (max (max (max (max (max (max (max 0 (cdN (tP00 B J t) (tM00 B J t) m00)) (cdN (tP01 B J t) (tM01 B J t) m01)) (cdN (tP02 B J t) (tM02 B J t) m02)) (cdN (tP10 B J t) (tM10 B J t) m01)) (cdN (tP11 B J t) (tM11 B J t) m11)) (cdN (tP12 B J t) (tM12 B J t) m12)) (cdN (tP20 B J t) (tM20 B J t) m02)) (cdN (tP21 B J t) (tM21 B J t) m12)) (cdN (tP22 B J t) (tM22 B J t) m22))

def numTF (G : Gt) (x : Shape) : ℕ :=
  if 2 ≤ x.t then numTcore (x.b - 1) (x.j - 2) x.t G.m00 G.m01 G.m02 G.m11 G.m12 G.m22 else numT G x

def numOcore (z1 z2 z3 w1 w2 w3 m00 m01 m02 m11 m12 m22 : ℕ) : ℕ :=
  (max (max (max (max (max (max (max (max (max 0 (cdN (oP00 z1 z2 z3 w1 w2 w3) (oM00 z1 z2 z3 w1 w2 w3) m00)) (cdN (oP01 z1 z2 z3 w1 w2 w3) (oM01 z1 z2 z3 w1 w2 w3) m01)) (cdN (oP02 z1 z2 z3 w1 w2 w3) (oM02 z1 z2 z3 w1 w2 w3) m02)) (cdN (oP10 z1 z2 z3 w1 w2 w3) (oM10 z1 z2 z3 w1 w2 w3) m01)) (cdN (oP11 z1 z2 z3 w1 w2 w3) (oM11 z1 z2 z3 w1 w2 w3) m11)) (cdN (oP12 z1 z2 z3 w1 w2 w3) (oM12 z1 z2 z3 w1 w2 w3) m12)) (cdN (oP20 z1 z2 z3 w1 w2 w3) (oM20 z1 z2 z3 w1 w2 w3) m02)) (cdN (oP21 z1 z2 z3 w1 w2 w3) (oM21 z1 z2 z3 w1 w2 w3) m12)) (cdN (oP22 z1 z2 z3 w1 w2 w3) (oM22 z1 z2 z3 w1 w2 w3) m22))

def numOF (G : Gt) (x : Shape) : ℕ :=
  numOcore (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).b (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).j
    (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) x.chamber).t (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).b
    (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).j (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) x.chamber).t
    G.m00 G.m01 G.m02 G.m11 G.m12 G.m22

def quoteF (G : Gt) (x : Shape) : ℕ :=
  Ax (if G.lift then numOF G x else numTF G x) G.A

theorem mat00 (G : Gt) : Gt.mat G 0 0 = (G.m00 : ℤ) := rfl
theorem mat01 (G : Gt) : Gt.mat G 0 1 = (G.m01 : ℤ) := rfl
theorem mat02 (G : Gt) : Gt.mat G 0 2 = (G.m02 : ℤ) := rfl
theorem mat10 (G : Gt) : Gt.mat G 1 0 = (G.m01 : ℤ) := rfl
theorem mat11 (G : Gt) : Gt.mat G 1 1 = (G.m11 : ℤ) := rfl
theorem mat12 (G : Gt) : Gt.mat G 1 2 = (G.m12 : ℤ) := rfl
theorem mat20 (G : Gt) : Gt.mat G 2 0 = (G.m02 : ℤ) := rfl
theorem mat21 (G : Gt) : Gt.mat G 2 1 = (G.m12 : ℤ) := rfl
theorem mat22 (G : Gt) : Gt.mat G 2 2 = (G.m22 : ℤ) := rfl

theorem thNum_unfold (rx rh : Fin 3 → Fin 3 → ℤ) :
    thNum rx rh = List.foldl max 0 [cd (rx 0 0) (rh 0 0), cd (rx 0 1) (rh 0 1), cd (rx 0 2) (rh 0 2),
      cd (rx 1 0) (rh 1 0), cd (rx 1 1) (rh 1 1), cd (rx 1 2) (rh 1 2),
      cd (rx 2 0) (rh 2 0), cd (rx 2 1) (rh 2 1), cd (rx 2 2) (rh 2 2)] := by
  rfl

theorem numTF_eq (G : Gt) (x : Shape) : numTF G x = numT G x := by
  unfold numTF
  split
  · next h =>
    unfold numT
    rw [thNum_unfold]
    simp only [rayT00_eq x h, mat00, rayT01_eq x h, mat01, rayT02_eq x h, mat02, rayT10_eq x h, mat10, rayT11_eq x h, mat11, rayT12_eq x h, mat12, rayT20_eq x h, mat20, rayT21_eq x h, mat21, rayT22_eq x h, mat22, cd_sub]
    rfl
  · rfl

theorem numOF_eq (G : Gt) (x : Shape) : numOF G x = numO G x := by
  unfold numOF numO
  rw [thNum_unfold]
  simp only [rayO00_eq x, mat00, rayO01_eq x, mat01, rayO02_eq x, mat02, rayO10_eq x, mat10, rayO11_eq x, mat11, rayO12_eq x, mat12, rayO20_eq x, mat20, rayO21_eq x, mat21, rayO22_eq x, mat22, cd_sub]
  rfl

theorem quoteF_eq (G : Gt) (x : Shape) : quoteF G x = quote G x := by
  unfold quoteF quote
  rw [numOF_eq, numTF_eq]

def GF (x : Shape) : ℕ :=
  match select x with
  | none => 0
  | some i => quoteF (data i) x

theorem GF_eq : GF = G := by
  funext x
  unfold GF G
  cases h : select x with
  | none => simp only [h]
  | some i => simp only [h, quoteF_eq]


end LowJoinGateQuote

end Merged_CP_LowJoinGateFast

-- merge9 module CP_LowJoinPointCheck
section Merged_CP_LowJoinPointCheck

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace LowJoinPointCheck
open Finset
open K1_13 (Shape ceilDiv InBox)
open K1_13_8 (Valid)
open Height2307Bands (Band Admits pricingWeight pricingDenom)
open Height2307Allocation (residual)
open LowJoinAllocation (budget retainedPrice allowance)
open LowJoinSharedPrice (Surface Rate coord slope expression deficit surfaceScale)
open LowJoinFastFees

private def cap (k : Band) (x : Shape) (rv low : ℕ) : ℕ :=
  let room := budget-low-rv
  let ordinary := room*pricingWeight k x.b x.j x.t/pricingDenom k
  let companion := (LowJoinCompanion.book k (residual k x)).map (fun d => room-d)
  max ordinary (companion.getD 0)

private theorem cap_sound (k : Band) (r x : Shape) (fee : ℕ)
    (h : fee ≤ cap k x (retainedPrice r) (LowJoinLeading.lowerCap (r.t+x.t))) (pos : 0 < fee) :
    fee ≤ allowance k r (r.t+x.t) x.b x.j x.t ∨
      ∃ debt, LowJoinCompanion.book k (residual k x)=some debt ∧
        fee+debt+retainedPrice r+LowJoinLeading.lowerCap (r.t+x.t) ≤ budget := by
  unfold cap at h
  rcases le_max_iff.mp h with first | second
  · exact Or.inl first
  · cases eq : LowJoinCompanion.book k (residual k x) with
    | none => simp only [eq,Option.map_none,Option.getD_none] at second; omega
    | some d =>
      simp only [eq,Option.map_some,Option.getD_some] at second
      exact Or.inr ⟨d,rfl,by omega⟩

private def rateCandidates (x : Shape) : List Rate :=
  [Surface.ordinary,Surface.tilted].flatMap fun kind =>
    (List.finRange 3).flatMap fun pivot =>
      let p := coord slope pivot
      let q := coord x pivot
      (List.range ((q-1)/p)).flatMap fun k =>
        let s := k+1
        let w := weightsN kind x
        let den := 3*surfaceScale kind
        [false,true].map fun topIndex =>
          let first := max (expression w slope false topIndex) (expression w slope true topIndex)
          let diff := deficit q p x
          let second := max (expression w diff false topIndex) (expression w diff true topIndex)
          ⟨kind,pivot,s,topIndex,max (ceilDiv first den) (ceilDiv second (den*(q-s*p)))⟩

def admission (k : Band) (r x : Shape) (l fee : ℕ) : Prop :=
  0<l ∧ l≤LowJoinCompanion.order k x ∧
  LowJoinAllocation.Quote LowJoinGateQuote.G LowJoinGateQuote.Gated k r x l fee ∧
  (fee ≤ allowance k r (r.t+x.t) x.b x.j x.t ∨
    ∃ debt, LowJoinCompanion.book k (residual k x)=some debt ∧
      fee+debt+retainedPrice r+LowJoinLeading.lowerCap (r.t+x.t) ≤ budget)

private def reserve (k : Band) (r : Shape) : ℕ :=
  if Admits k r then LowJoinCachedReserve.get k r.b else Retained.price r

private theorem reserve_eq (k : Band) (r : Shape) : reserve k r = retainedPrice r := by
  rw [← Retained.price_eq]
  unfold reserve
  split
  · exact LowJoinCachedReserve.get_eq ‹Admits k r›
  · rfl

private def tryRoute (k : Band) (r x : Shape) (l : ℕ)
    (valid : 0 < l) (ord : l ≤ LowJoinCompanion.order k x) :
    Option {fee : ℕ // admission k r x l fee} :=
  let rv := reserve k r
  let low := LowJoinLeading.lowerCap (r.t+x.t)
  let top := cap k x rv low
  let direct := max 1 (contractedPriceN x r l 179)
  if h : direct ≤ top then
    some ⟨direct,valid,ord,Or.inl ⟨r,⟨le_rfl,le_rfl,le_rfl⟩,(direct_eq ..).ge.trans (le_max_right ..)⟩,
      cap_sound k r x direct (by simpa only [rv,low,top,reserve_eq] using h)
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))⟩
  else
    let gate := max 1 (additiveBaseN x l+preciseFee x l+LowJoinGateQuote.GF x)
    letI : Decidable (LowJoinGateQuote.Gated k.val x) := LowJoinGateQuote.gatedFast _ _
    if hG : LowJoinGateQuote.Gated k.val x ∧ gate ≤ top then
      some ⟨gate,valid,ord,Or.inr (Or.inr ⟨hG.1,by
        change LowJoinOrdinaryCount.gatePrice _ _ _ ≤ _
        rw [LowJoinOrdinaryCount.gatePrice,←additive_eq,←precise_eq,←LowJoinGateQuote.GF_eq]
        exact le_max_right _ _⟩),
        cap_sound k r x gate (by simpa only [rv,low,top,reserve_eq] using hG.2)
          (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))⟩
    else
      (rateCandidates x).findSome? fun u =>
        let fee := max 1 (priceN x l 179 u)
        if hS : RateFitsN x u ∧ fee ≤ top then
          some (⟨fee,valid,ord,Or.inr (Or.inl ⟨u,(fits_eq ..).mp hS.1,
            (shared_eq ..).ge.trans (le_max_right _ _)⟩),
            cap_sound k r x fee (by simpa only [rv,low,top,reserve_eq] using hS.2)
              (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))⟩ : {fee // admission k r x l fee})
        else none

def route (k : Band) (r x : Shape) : Option {v : ℕ × ℕ // admission k r x v.1 v.2} :=
  let l := LowJoinCompanion.order k x
  if positive : 0<l then
    (tryRoute k r x l positive le_rfl).map fun v => ⟨(l,v.1),v.2⟩
  else none

theorem route_sound {k : Band} {r x : Shape} (h : (route k r x).isSome = true) :
    ∃ l fee, admission k r x l fee := by
  cases hv : route k r x with
  | none => simp [hv] at h
  | some v => exact ⟨v.1.1,v.1.2,v.2⟩


/-- Check a block of moving widths for a fixed retained shape, index and top.
Shapes outside the actual admissible box do not acquire a route obligation. -/
def checkWidths (k : Band) (r : Shape) (j t lo n : ℕ) : Bool :=
  (List.range n).all fun i =>
    let x : Shape := ⟨lo+i,j,t⟩
    if 0<t ∧ 3*t≤j ∧ j≤3*x.b ∧ j≤2*x.b+t ∧ r.b+x.b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16
      then (route k r x).isSome
      else true

theorem checkWidths_sound {k : Band} {r : Shape} {j t lo n b : ℕ}
    (checked : checkWidths k r j t lo n = true) (left : lo≤b) (right : b<lo+n)
    (legal : 0<t ∧ 3*t≤j ∧ j≤3*b ∧ j≤2*b+t ∧ r.b+b≤143 ∧ r.j+j≤60 ∧ r.t+t≤16) :
    ∃ l fee, admission k r ⟨b,j,t⟩ l fee := by
  unfold checkWidths at checked
  have index : b-lo ∈ List.range n := List.mem_range.mpr (by omega)
  have found := List.all_eq_true.mp checked _ index
  change (if 0<t ∧ 3*t≤j ∧ j≤3*(lo+(b-lo)) ∧ j≤2*(lo+(b-lo))+t ∧
    r.b+(lo+(b-lo))≤143 ∧ r.j+j≤60 ∧ r.t+t≤16
      then (route k r ⟨lo+(b-lo),j,t⟩).isSome else true) = true at found
  have eq : lo+(b-lo)=b := by omega
  rw [eq,if_pos legal] at found
  exact route_sound found

/-- Same test as `(route k r x).isSome`, with the (expensive) order supplied by the caller together
with a proof that it equals `LowJoinCompanion.order k x`. -/
def routeL (k : Band) (r x : Shape) (l : ℕ) (e : l = LowJoinCompanion.order k x) : Bool :=
  if positive : 0 < l then (tryRoute k r x l positive e.le).isSome else false

theorem routeL_eq (k : Band) (r x : Shape) (l : ℕ) (e : l = LowJoinCompanion.order k x) :
    routeL k r x l e = (route k r x).isSome := by
  subst e
  unfold routeL route
  by_cases h : 0 < LowJoinCompanion.order k x
  · simp only [dif_pos h, Option.isSome_map]
  · simp only [dif_neg h]
    rfl

end LowJoinPointCheck

end Merged_CP_LowJoinPointCheck
