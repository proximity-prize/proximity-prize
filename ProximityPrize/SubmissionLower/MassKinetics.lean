import ProximityPrize.SubmissionLower.QuinticKinetics

/- Account for movement on a single pool.  For a moving plane that
   carries little of the total weight, use the relative bound. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Iris71
namespace Motion
variable {ι κ : Type*}
def PoolFactor (P : Motion) (cut : ℚ) (I : Finset ι) (weight N order : ι → ℚ) (y : ℚ) : Prop :=
  (0 ≤ y ∧ ∀ i ∈ I, order i ≤ 0) ∨
  (∃ cost, Gap.Bill I weight order cost P.E P.V y P.Y cut ∧
    (y/P.Y < P.gain → y/P.Y < cut → (∑ i ∈ I, weight i*order i) ≤ 2*P.E*P.V*P.Y*y ∨
      (∑ i ∈ I, weight i*order i)*P.gain ≤ (∑ i ∈ I, weight i)*(y/P.Y))) ∨
  (∃ J ⊆ I, ∃ D : ℚ, 0 ≤ D ∧
    (D < P.L → (∑ i ∈ J, N i) ≤ P.A*D^3) ∧
    P.E*D ≤ P.C*y ∧ (∑ i ∈ I, weight i*order i) ≤ P.E * ∑ i ∈ J, weight i)
def PoolLayer (κ : Type*) (P : Motion) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.PoolFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
def PoolScaled (ρ : ℚ) (κ : Type*) (P : Motion) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧ r₁ ≤ ρ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.PoolFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ ρ-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
variable {cut r₁ r₂ : ℚ} {P : Motion} {I : Finset ι} {weight t N order : ι → ℚ} {y W a T : ℚ}
theorem PoolFactor.bound (F : P.PoolFactor cut I weight N order y) (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (∑ i ∈ I, weight i * order i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  rcases F with ⟨hy,ho⟩|⟨cost,hc,hcap⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
  · exact (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
      (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
  · rcases H.moving with old|new
    · exact hc.bound H.heavy P.volume P.degree H.weight hw hm old
    · by_cases hs : y/P.Y < P.gain ∧ y/P.Y < cut
      · rcases hcap hs.1 hs.2 with h|h
        · exact hc.boost H.heavy P.volume P.degree H.weight hw hm new (fun _ _ => h)
        have hy := P.degree.trans_le hc.degree
        have ha := H.coefficient
        have hY := P.degree
        apply le_of_mul_le_mul_right _ ((div_pos hy hY).trans hs.1)
        refine h.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (H.weight.le.trans hm)
        rw [div_le_iff₀ hY]
        have hy' := mul_le_mul_of_nonneg_left new.save hy.le
        linarith only [hy']
      exact hc.boost H.heavy P.volume P.degree H.weight hw hm new
        (fun h₁ h₂ => (hs ⟨h₁,h₂⟩).elim)
  · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only [P.heavy])
      hD H.weight hm hw hJ (fun i hi => hprice i (hJ hi)) hc hd ho
theorem sum_pool_order {K : Finset κ} {mult deg : κ → ℚ} {ord : κ → ι → ℚ}
    {x : ℚ} (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i)
    (hfactor : ∀ j ∈ K, 0 ≤ mult j ∧ P.PoolFactor cut I weight N (ord j) (deg j))
    (hdegree : (∑ j ∈ K, mult j * deg j) ≤ x) :
    (∑ i ∈ I, weight i * ∑ j ∈ K, mult j * ord j i) ≤
      (∑ i ∈ I, weight i) * (a*x) := by
  calc
    _ = ∑ j ∈ K, mult j * ∑ i ∈ I, weight i * ord j i := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ j ∈ K, mult j * ((∑ i ∈ I, weight i) * (a*deg j)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
    _ = (∑ i ∈ I, weight i) * (a * ∑ j ∈ K, mult j * deg j) := by
      rw [mul_sum K, mul_sum K]
      exact sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) (H.weight.le.trans hm)
theorem PoolLayer.moving {R v : ℚ} (F : PoolLayer κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(1-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_pool_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have ht := hp.pos
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)
theorem PoolScaled.moving {ρ : ℚ} {R v : ℚ} (F : PoolScaled ρ κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(ρ-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,_,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(ρ-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_pool_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have ht := hp.pos
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)
end Motion
end Iris71
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
variable {cut : ℚ}
theorem Targets.pool_moving (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    {V₀ : Submodule K A} (q : Stage D (enlarge (liftSystem F π V₀)) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (low : rate E D n (d 0) (π f) / P.Y < cut → ∀ i ∈ U, orders N π J' C f i ≤ 1)
    (cap : rate E D n (d 0) (π f) / P.Y < P.gain → rate E D n (d 0) (π f) / P.Y < cut →
      (∑ i ∈ U, W i * orders N π J' C f i) ≤ 2*P.E*P.V*P.Y*rate E D n (d 0) (π f) ∨
      (∑ i ∈ U, W i * orders N π J' C f i)*P.gain ≤ (∑ i ∈ U, W i)*(rate E D n (d 0) (π f)/P.Y))
    (hl : ∀ i ∈ U, (orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∧
      (rate E D n (d 0) (π f) / P.Y < 2 → orders N π J' C f i ≤ 1)) ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.PoolFactor cut U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_sharp
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ low ?_,cap⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
theorem pool_layer (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.PoolFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.PoolLayer ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
private theorem pool_profile {V₀ : Submodule F B}
    (p : LayerData E lim V₀ (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
set_option maxHeartbeats 5600000 in
theorem pool_section_layer {V : Submodule K A} {ρ₀ : ℚ} (p : LayerData E lim (liftSystem F π V) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hg₀ : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : ∀ i ∈ U, g ∉ (J' i).comap π)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ x ∈ enlarge (liftSystem F π V),
      (wt (jetF E) x:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF E) x:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF E i) x:ℚ) ≤ ρ₀*((lim i:ℚ)+1))
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π V), π f ∣ x) →
      P.PoolFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.PoolScaled ρ₀ ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated_scaled E p.stage p.pos p.sub hi hρ
    (fun f h => (hfit f h).1) (fun f h => (hfit f h).2.1) (fun f h => (hfit f h).2.2)
  have ht₁ : ratio d 1 ≤ ρ₀ := by
    apply (div_le_iff₀ h₀).mpr
    exact (le_add_of_nonneg_left (price_nonneg E hD hd x)).trans hprice
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨pool_profile (P:=P) p hh.size hr,ht₁,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal_scaled (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := section_paid_squares (V:=V) hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he hg₀ hsub hout
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
variable {cut r₁ r₂ : ℚ}
theorem PoolFactor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.PoolFactor cut J.attach (fun i => w i) (fun i => N i) a y) :
    P.PoolFactor cut I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf,hcap⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,⟨hf.degree,?_,?_,?_,?_⟩,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro hc i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.low hc ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact ⟨div_nonneg (P.degree.le.trans hf.degree) P.degree.le,fun _ => zero_le_one⟩
    · rw [sum_lift h hw]
      simp only [liftZero_eq];exact hf.bezout
    · intro hg hc
      rw [sum_lift h hw]
      have he : (∑ i ∈ I, w i) = ∑ i ∈ J.attach, w i := by
        rw [sum_attach]
        exact (sum_subset h hw).symm
      rw [he]
      simp only [liftZero_eq];exact hcap hg hc
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem PoolLayer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.PoolLayer κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.PoolLayer κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,PoolFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
theorem PoolScaled.inclusion {ρ : ℚ} (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.PoolScaled ρ κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.PoolScaled ρ κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,hρ,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,hρ,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,PoolFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def PoolRebates (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (w : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → ¬ Fixed F → SmallFactor F →
    Q.Y ≤ l₀.magnitude F → l₀.magnitude F / Q.Y < Q.gain →
    l₀.magnitude F / Q.Y < l₀.cutoff Q →
    ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i ∧ w i ≠ 0) →
    (∑ i ∈ I, w i) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 ∨
    (∑ i ∈ I, w i)*Q.gain ≤ (∑ i ∈ U₀, w i)*(l₀.magnitude F/Q.Y)

theorem pool_lift {I : Finset κ} (hr : l₀.PoolRebates Q U₀ M w) (hi : I ⊆ U₀)
    (hz : ∀ i ∈ U₀, i ∉ I → w i = 0) :
    l₀.PoolRebates Q I.attach (fun k => M k) (fun k => w k) := by
  intro F hf hm hb hy hs hc S _ hS
  have H : S.image Subtype.val ⊆ U₀ := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hi j.property
  have HH := hr F hf hm hb hy hs hc (S.image Subtype.val) H (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact hS j hj)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at HH
  have he : (∑ i ∈ U₀, w i) = ∑ i ∈ I.attach, w i := by
    rw [sum_attach]
    exact (sum_subset hi hz).symm
  rw [he] at HH
  exact HH

theorem pool_sum (hr : l₀.PoolRebates Q U₀ M w) (hf : Prime F)
    (hm : ¬ Fixed F) (hb : SmallFactor F)
    (hy : Q.Y ≤ l₀.magnitude F) (hs : l₀.magnitude F/Q.Y < Q.gain)
    (hc : l₀.magnitude F/Q.Y < l₀.cutoff Q)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (ho : ∀ i ∈ U₀, Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i ≤ 1) :
    (∑ i ∈ U₀, w i * Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i) ≤
      2*Q.E*Q.V*Q.Y*l₀.magnitude F ∨
    (∑ i ∈ U₀, w i * Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i)*Q.gain ≤
      (∑ i ∈ U₀, w i)*(l₀.magnitude F/Q.Y) := by
  classical
  let I := U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0)
  have hv := hr F hf hm hb hy hs hc I (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have hE := lt_trans zero_lt_one Q.heavy
  have hV := Q.volume
  have hY := Q.degree
  have ho' : (∑ i ∈ U₀, w i * Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i) ≤
      ∑ i ∈ I, w i := by
    rw [show I = U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0) from rfl,Finset.sum_filter]
    apply sum_le_sum
    intro i hi
    split
    · exact mul_le_of_le_one_right (hw i hi) (ho i hi)
    next h =>
      by_cases hz : w i = 0
      · simp [hz]
      have out : F ∉ M i := fun ht => h ⟨ht,hz⟩
      rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
        (mt (van_pos N (hp i).prime hf.ne_zero).mp out),Nat.cast_zero,zero_div,mul_zero]
  rcases hv with hv|hv
  · left
    refine ho'.trans (hv.trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  right
  exact (mul_le_mul_of_nonneg_right ho' ((div_pos (hY.trans_le hy) hY).trans hs).le).trans hv


theorem pool_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.PoolFactor (l₀.cutoff Q) U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem pool_per (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.PoolRebates Q U₀ M w) (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.PoolFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.pool_fixed q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.pool_moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.pool_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem pool_per_scaled {V' : System} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.PoolRebates Q U₀ M w) (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'), l₀.π F ∣ f) :
    Q.PoolFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [p.volume];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    have hV' : V' ≠ ⊥ := by
      intro he
      have h : liftSystem Fν l₀.π V' = ⊥ := by simp [liftSystem,he]
      apply p.pos
      rw [h]
      exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e hV' hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.pool_fixed q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.pool_moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.pool_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem pool_tight (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hr : l₀.PoolRebates Q U₀ M w) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.PoolLayer ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact pool_layer p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.pool_per hthin hY q hs hm p hbox hp hl h.some hr hc)
theorem pool_section {V' : System} {ρ₀ : ℚ} {Z₀ : R} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hg₀ : Z₀ ≠ 0) (hsub : V' ≤ discount (N.V j₀) Z₀)
    (hout : ∀ i ∈ U₀, Z₀ ∉ M i)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'),
      (wt (jetF l₀.u) f:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF l₀.u) f:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF l₀.u i) f:ℚ) ≤ ρ₀*((l₀.lim i:ℚ)+1))
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hr : l₀.PoolRebates Q U₀ M w) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.PoolScaled ρ₀ ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  have hvol : d₀ 0 = l₀.W := p.volume
  rw [←hvol] at h
  exact pool_section_layer p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    hg₀ hsub (by intro i hi; rw [l₀.center (hp i)]; exact hout i hi) hρ hfit
    (fun _ => l₀.pool_per_scaled hthin hY q hs hm p hbox hp hl h.some hr hc)
end Lens
end Iris71.Geo
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height balanced_69200 weight_jet weight_idx weight_seed)
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))

private theorem pool_exposed
    {d : ℕ → ℕ} {U₁ U₂ : System} (o : (ι ⊕ ν) ≃ Fin 2)
    (hlim : l₀.lim = rest o CapA)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
    (hd : 69200 * (l₀.n+1).factorial * finrank Ω U₁ ≤
          69200 * (l₀.n+1).factorial * finrank Ω U₂ +
          103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1)) :
    localMass U₁ ≤ localMass U₂ + ((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) := by
  have hs : 6*d 0*(∏ i, (gone o CapA i + 1)) =
    ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏ i, (CapA i+1))) := by
    rw [p.volume, hlim, prod_split o CapA,
      show (l₀.n+2).factorial = (l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
    ring
  have zz := rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
    (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  change localMass U₁ ≤ localMass U₂ + ((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
  rw [Nat.cast_add, Nat.cast_one]
  simpa only [localMass, ratio, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using zz

theorem pool_section_bound (hco : l₀.Coherent)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 CapA) (hjt : j₀ ≤ N.T)
    (hx : 0 < x) (hrank : x ≤ localMass (N.V j₀))
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) (hr : l₀.PoolRebates Q U₀ M w)
    {W a₀ T : ℚ} {I : Finset κ} (rate : SharpRate Q (l₀.cutoff Q) W a₀ T)
    (hI' : I = U₀) (hw₀ : W ≤ ∑ i ∈ I, w i) :
    SectionAt (l₀.n+2) x (j₀ / unitC C) (mean I w t) a₀ T := by
  have hI : I ⊆ U₀ := hI'.subset
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  obtain ⟨o,hA,hlim⟩ := hco
  have hhlim : ∀ i, CapA i + 1 = 3120000 ∨ CapA i + 1 = 276800 := by
    intro i;fin_cases i <;> decide
  let r : τ → ℕ := fun x => Sum.elim (fun i : Fin 3 => ![88,43,0] i)
    (fun j => if CapA (o (.inl j))+1 = 3120000 then 4643 else 412) (l₀.u.symm x)
  have rx (i : Fin 3) : r (xSlot l₀.u i) = ![88,43,0] i := by simp [r,xSlot]
  have rs (i : ι) : r (seedSlot l₀.u i) =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by simp [r,seedSlot]
  obtain ⟨s,j,c,pair,mults,hg,hout,weights⟩ := choose_sections l₀.e r (J.image M)
    (by intro p h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact (hp' ⟨k,hk⟩).1.prime)
  let g : R := ∏ i ∈ s, Koala29.Sections.factor (l₀.e (.inl (j i))) (c i)
  have gj : wt (jetF slots) g = 131 := by
    unfold g
    rw [weights _ (jetF_add slots), weight_jet hA r, rx, rx, rx];rfl
  have gi : wt (idxF slots) g = 43 := by
    unfold g
    rw [weights _ (idxF_add slots), weight_idx hA r, rx, rx];rfl
  have gs (i : ι) : wt (seedF slots (o (.inl i))) g =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by
    unfold g
    rw [weights _ (seedF_add slots _), weight_seed hA r i]
    exact rs i
  let V := fun k : ℕ => discount (N.V j₀) (g^k)
  let L := fun k : ℕ => if k = 0 then x else localMass (V k)
  refine ⟨L,if_pos rfl,?_,?_⟩
  · have hzero : V 672 = ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
    change localMass (V 672) = 0
    rw [hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
  intro k hk
  by_cases h : L k ≤ L (k+1)
  · exact Or.inl h
  right
  have hL : L k ≤ localMass (V k) := by
    by_cases he : k = 0
    · subst k
      have hz : V 0 = N.V j₀ := by
        ext f
        change g^0*f ∈ N.V j₀ ↔ f ∈ N.V j₀
        simp
      simpa only [L,if_pos rfl,hz] using hrank
    simp [L,he]
  have hN : L (k+1) = localMass (V (k+1)) := by simp [L]
  have hM : 0 < localMass (V k) := by
    apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
    rw [hN]
    unfold localMass
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨hv,_,hfit⟩ := hA.box_scaled hhlim hg gj gi gs hbox hk.le
  letI := (box_good slots Ω 88021 28892 CapA).2
  letI : Module.Finite Ω (V k) := Submodule.finiteDimensional_of_le hv
  let _ : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  obtain ⟨d,hd⟩ := hA.data MonomialOrder.lex l₀.card hv hM le_rfl
  have discountAB (a b : ℕ) (h₁ : a*(88+43+0) ≤ b*88024)
      (h₂ : a*(43+2*0) ≤ b*28896)
      (h₃ : ∀ i, a*(if CapA (o (.inl i))+1 = 3120000 then 4643 else 412) ≤ b*(CapA (o (.inl i))+1)) :
      a*(l₀.n+1).factorial * finrank Ω (V k) ≤
        a*(l₀.n+1).factorial * finrank Ω (discount (V k) g) +
        b*(∏ i, (gone o CapA i + 1)) * d (l₀.n+1) := by
    have hab := Koala29.Sections.balanced l₀.u (rest o CapA) s j
      (fun i => algebraMap Ω Fν (c i)) (a:=a) (b:=b)
      (by rw [mults,mults,mults,rx,rx,rx];exact h₁)
      (by rw [mults,mults,rx,rx];exact h₂)
      (by intro i;rw [mults,rs];exact h₃ i)
    exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
      (V:=V k) (H:=paddedBox l₀.u Fν (rest o CapA)) (d:=d)
      MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
  have dh := discountAB 69200 103 (by decide) (by decide)
    (by intro i;rcases hhlim (o (.inl i)) with hi|hi <;> rw [hi] <;> decide)
  have hnext : discount (V k) g = V (k+1) := by
    ext f
    change g^k*(g*f) ∈ N.V j₀ ↔ g^(k+1)*f ∈ N.V j₀
    rw [pow_succ,mul_assoc]
  change 69200 * (l₀.n+1).factorial * finrank Ω (V k) ≤
    69200 * (l₀.n+1).factorial * finrank Ω (discount (V k) g) +
    103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1) at dh
  rw [hnext] at dh
  have p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (V k))
      (l₀.n+2) (localMass (V k)) d := by rw [hlim]; exact hd
  have step := l₀.pool_exposed o hlim p dh
  have inside : V k ≤ boxSpace slots Ω 88021 28892 limits := by
    intro f hf
    obtain ⟨ha,hb,he⟩ := (box_mem slots).mp (hv hf)
    refine (box_mem slots).mpr ⟨ha,hb,fun n => (he n).trans ?_⟩
    fin_cases n <;> decide
  have hpw (i : J) : g^k ∉ M i := fun z =>
    hout (M i) (mem_image_of_mem M i.property) ((hp' i).1.prime.mem_of_pow_mem k z)
  have scaled : Q.PoolScaled (1-(k:ℚ)/672) ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2)
      I w t count (localMass (V k)) (j₀ / unitC C) := by
    apply Motion.PoolScaled.inclusion hj' (fun i hi hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
    exact l₀.pool_section (M:=fun i : J => M i) (ax:=fun i => ax i)
      thin minY q hs hm p hjt hM inside (pow_ne_zero k hg) le_rfl
      (fun i _ => hpw i)
      (by have hkk : (k:ℚ) < 672 := by exact_mod_cast hk
          linarith only [hkk])
      (by rw [hlim];exact hfit)
      (fun i _ m _ he => Subtype.ext (hn i (hU i.property) (hne i)
        m (hU m.property) (hne m) he))
      (fun i => (hp' i).1) (fun i _ => (hp' i).2.1) (fun i _ => (hp' i).2.2.1)
      (l₀.pool_lift hr hU (fun k hk hk' => by
        by_contra h
        exact hk' (mem_filter.mpr ⟨hI'.symm ▸ hk,h⟩))) (hc.lift hU) (fun i _ => (hp' i).2.2.2)
  have hz := scaled.moving rate (fun i hi => hw i (hI hi)) hw₀ (fun i hi => hprice i (hI hi))
  have hkx := scaled.1.pos
  have hd' := Q.good
  rw [hm.size] at hd'
  unfold GoodDim at hd'
  have hpr := prev_le (n:=l₀.n+2) (q:=ratio d) hd' hkx (p.hodge 1 (by omega))
  refine ⟨ratio d 1, ratio d 2 / ratio d 1, hkx, scaled.2.1,
    div_nonneg scaled.1.nonneg hkx.le, ?_, price_height hkx hz⟩
  rw [hN]
  exact hL.trans (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpr (by positivity))))


structure PoolSource (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : Motion)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I, I = U₀ → 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.PoolLayer ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)

  sectioned : l₀.Coherent →
    (∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 CapA) →
    (∀ i < rows.n, 0 < rows.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = rows.level i ∧
      rows.R i ≤ localMass (N.V j)) →
    ∀ {W a T : ℚ} {I : Finset κ}, SharpRate Q (l₀.cutoff Q) W a T →
      I = U₀ → W ≤ ∑ i ∈ I, w i → ∀ i < rows.n, 0 < rows.R i →
      SectionAt (l₀.n+2) (rows.R i) (rows.level i) (mean I w t) a T

theorem pool_source (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) (hr : l₀.PoolRebates Q U₀ M w) : l₀.PoolSource N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_,?_⟩
  intro I hI' _ i hi hR
  have hI : I ⊆ U₀ := hI'.subset
  intro j d hj he hd
  have hI : I ⊆ U₀ := hI'.subset
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.PoolLayer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.pool_tight (M:=fun k : J => M k) (ax:=fun k => ax k) thin minY q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (l₀.pool_lift hr hU (fun k hk hk' => by
        by_contra h
        exact hk' (mem_filter.mpr ⟨hI'.symm ▸ hk,h⟩))) (hc.lift hU) (fun k _ => (hp' k).2.2.2)
  intro hco hb hl W a T I rate hI hw₀ i hi hR
  obtain ⟨j,hj,he,hj'⟩ := hl i hi hR
  rw [←he]
  exact l₀.pool_section_bound hco thin minY q hs hm (hb j) hj hR hj'
    hw hprice hn hp hc hr rate hI hw₀
end Lens
end Iris71.Geo
end
end
