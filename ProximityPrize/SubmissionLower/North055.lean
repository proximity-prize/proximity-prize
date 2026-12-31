import ProximityPrize.SubmissionLower.North051

set_option linter.all false
set_option Elab.async false

section UnitNorth055
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDuo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r w₁ w₂ : ℕ}
variable {ι : Type} [Fintype ι]
def avoids (P : Pole w₁) (A : ι → Station s r e) : Prop :=
  ∀ i, P.divisor.eval (A i).x ≠ 0
theorem coprime_grid {P : Pole w₁} {A : ι → Station s r e} (hp : avoids P A)
    (j : ι → ℕ) :
    IsCoprime (P.divisor ^ B)
      (∏ i, (Polynomial.X - Polynomial.C (A i).x) ^ (j i)) := by
  refine IsCoprime.prod_right fun i _ => IsCoprime.pow ?_
  apply IsCoprime.symm
  exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hh => hp i (Polynomial.dvd_iff_isRoot.mp hh))
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).contact m v f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).contact m v f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Station.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h₀ : P.divisor ^ B * R.divisor ^ B ∣ read Q f z :=
    hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
  have h₁ := ((coprime_grid (B := B) hp j).mul_left
    (coprime_grid (B := B) hr j)).mul_dvd h₀ hd
  by_contra hn
  have hb : ∏ i, b i ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have h₂ := Polynomial.natDegree_le_of_dvd h₁ hn
  change (P.divisor ^ B * R.divisor ^ B * ∏ i, b i).natDegree ≤ _ at h₂
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
    Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
  exact (hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles (P : Pole w₁) (R : Pole w₂)
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m v a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + residue A*v))
    (hd : (∑ i, (A i).bill B C D h m v) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score A f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := choose_extra A m v M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  rw [contact_total]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Sheet
end Quartz71
end
end

/- QuartzPost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def lift : Polynomial K →+* Polynomial L := Polynomial.mapRingHom (algebraMap K L)
theorem lift_C (z : K) : lift (Polynomial.C z) = Polynomial.C (algebraMap K L z) :=
  Polynomial.map_C ..
theorem lift_inj : Function.Injective lift := Polynomial.map_injective _ (algebraMap K L).injective
theorem lift_degree (U : Polynomial K) : (lift U).natDegree = U.natDegree :=
  Polynomial.natDegree_map _
theorem lift_clean {U : Polynomial K} (hu : NoSites U) (i : I) :
    (lift U).eval (anchor i) ≠ 0 := by
  change (U.map (algebraMap K L)).eval (algebraMap K L (P1.node i)) ≠ 0
  rw [Polynomial.eval_map_apply]
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hu i)
def post (m : ℕ) (φ : Polynomial K →+* Polynomial L) (B V : Polynomial K)
    (F : Decoders) (w : K) (hn : φ B ≠ 0) : Pole m where
  divisor := φ B
  nz := hn
  F := Polynomial.C (φ (F 0)) + Polynomial.C (φ (F 1 - F 0)) * Polynomial.X ^ m
  G := (Polynomial.X ^ m - Polynomial.C (φ (Polynomial.C w))) * Polynomial.C (φ V)
  smallF := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    exact (Polynomial.natDegree_X_pow _).le
  smallG := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_sub_le ..).trans
      (max_le (Polynomial.natDegree_X_pow _).le (by simp))
theorem post_works (h : Input r g t B V F a w) (m : ℕ) (φ : Polynomial K →+* Polynomial L)
    (hn : φ B ≠ 0) {z : K} (hz : z ∈ t)
    (hs : φ (Polynomial.C z) = Polynomial.C ((algebraMap K L z)^m))
    (hf : φ (g z) = liftPoly (g z)) :
    (post m φ B V F w hn).works (liftPoly (g z)) (algebraMap K L z) := by
  let P := post m φ B V F w hn
  have h₀ : coeffMap P.F (algebraMap K L z) = φ (F z) := by
    rw [h.affine z,map_add,map_mul,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    rw [mul_comm]
  have h₁ : coeffMap P.G (algebraMap K L z) = φ (Polynomial.C (z-w) * V) := by
    rw [map_mul,map_sub,map_sub,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
  change IsCoprime (φ B) (coeffMap P.F (algebraMap K L z)) ∧
    φ B ∣ coeffMap P.F (algebraMap K L z) * liftPoly (g z) + coeffMap P.G (algebraMap K L z)
  rw [h₀,h₁,← hf,add_comm,← map_mul,← map_add]
  exact ⟨(h.clean z hz).map φ,map_dvd φ (h.residue z hz)⟩
theorem posts (h : Input r g t B V F a w) :
    ∃ (P : Pole 1) (R : Pole p), P.divisor.natDegree = B.natDegree ∧
      R.divisor.natDegree = B.natDegree ∧ IsCoprime P.divisor R.divisor ∧
      (∀ i, P.divisor.eval (anchor i) ≠ 0) ∧ (∀ i, R.divisor.eval (anchor i) ≠ 0) ∧
      ∀ z ∈ t, P.works (liftPoly (g z)) (algebraMap K L z) ∧
        R.works (liftPoly (g z)) (algebraMap K L z) := by
  have hn : lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hn' : turn B ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
  have hn₂ : (lift.comp turn) B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr hn'
  have ht : NoSites (turn B) := by
    intro i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  refine ⟨post 1 lift B V F w hn,post p (lift.comp turn) B V F w hn₂,lift_degree B,
    (lift_degree _).trans (turn_degree _),h.sep.map lift,lift_clean h.sites,lift_clean ht,?_⟩
  intro z hz
  refine ⟨post_works h _ _ _ hz (by rw [lift_C,pow_one]) rfl,
    post_works h _ _ _ hz ?_ ?_⟩
  · have ht' : turn (Polynomial.C z) = Polynomial.C (σ z) := Polynomial.map_C ..
    rw [RingHom.comp_apply,ht',lift_C]
    change Polynomial.C (algebraMap K L (z^p)) = _
    rw [map_pow]
  · rw [RingHom.comp_apply,h.fixed z hz]
    rfl
end Sheet
end Quartz71
end
end

/- QuartzMargin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
theorem finrank_lower41 (C D h : ℕ) :
    (C+1) * (42*h) ≤ finrank L (Series 41 C D h) + (C+1) * (D*861) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (41+1), (j:ℕ)) = 861 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (41+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size41 (C w n : ℕ) :
    Pole.size 41 C w n = (C+1)*861*n + w*23821*n := by
  have h₁ : (∑ i ∈ range 42, (41-i)) = 861 := by decide
  have h₂ : (∑ i ∈ range 42, (41-i)^2) = 23821 := by decide
  calc
    _ = ∑ i ∈ range 42, ((C+1)*(41-i)*n + w*(41-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
theorem Station.cubic_bill (A : Station 2 2 e) (D h : ℕ) :
    A.bill 41 (27*e) D h 23 6 ≤
      192*(27*e+1) + 252*e + (if A.slope ≠ true then 7569*e+285 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 41 23 6 = 477 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 41 23 6 = 126 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 41 23 6 = 192 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 41 23 6 = 252 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem cubic_slack {e b D f : ℕ} (he : 42614129160 ≤ e) (hb : 953 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(192*(27*e+1)+252*e) + f*(7569*e+285) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) + (27*e+1)*(D*861) <
      (27*e+1)*(42*(41*b+41*b+(178363*23+f*6))) := by
  rw [size41,size41]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-953) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 42614129160 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*42614129160 + 953*e ≤ b*e + 953*42614129160 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 41*b+41*b+(178363*23+f*6)
theorem cubic_budget (A : I → Station 2 2 e) {b D : ℕ} (he : 42614129160 ≤ e)
    (hb : 953 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 41 (27*e) D (budgetHeight b (residue A)) 23 6) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) <
      finrank L (Series 41 (27*e) D (budgetHeight b (residue A))) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    Station.cubic_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((cubic_slack he hb hd hw).trans_le (finrank_lower41 ..))
end Sheet
end Quartz71
end
end

/- QuartzPoleCap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.cubic_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 2 e) (he : 42614129160 ≤ e)
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 9639*e+41 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 953 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P A := fun i => by rw [hx]; exact hu i
  have hr : avoids R A := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := budgetHeight B.natDegree (residue A)
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation_poles P R A hinj hp hr hpr 41 (27*e) D 23 6
    178363 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact cubic_budget A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz71
end
end

/- QuartzPlace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {d : Exp} {E : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def placeIdx (d : Exp) := vector (d 0) (d 1) (d 3) 0
def place (P : Panel) := reindex (embed P) (embed P).support placeIdx
theorem place_ne (hn : P ≠ 0) : place P ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr (embed_ne hn)
  unfold place
  refine reindex_ne (H := embed P) (f := placeIdx) (S := (embed P).support) ?_ hd hd
  intro u hu v hv he
  have h₂ : u 2 = v 2 := (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hu).trans
    (embed_deg₂ P).le)).trans (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hv).trans
      (embed_deg₂ P).le)).symm
  ext i
  fin_cases i
  · exact DFunLike.congr_fun he 0
  · exact DFunLike.congr_fun he 1
  · exact h₂
  · exact DFunLike.congr_fun he 2
theorem place_seed (P : Panel) : seedDegree (place P) ≤ degreeOf 3 P := by
  have h₃ : degreeOf 3 (place P) = 0 := Nat.eq_zero_of_le_zero
    (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
  rw [seedDegree,h₃,mul_zero,add_zero]
  refine reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun d hd => ?_
  exact (le_degreeOf_of_mem_support 3 hd).trans (embed_deg P 3)
theorem place_deg₃ (P : Panel) : degreeOf 3 (place P) = 0 :=
  Nat.eq_zero_of_le_zero (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
theorem place_deg₁ (P : Panel) : degreeOf 1 (place P) ≤ degreeOf 1 P :=
  reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ hd => (le_degreeOf_of_mem_support 1 hd).trans (embed_deg P 1)
theorem place_jdeg (P : Panel) : jetDegree (place P) ≤ jdeg P := by
  refine jetDegree_le fun d hd => ?_
  obtain ⟨e,he,rfl⟩ := reindex_index (H := embed P) (f := placeIdx) hd
  exact (jet_index he).trans (embed_jdeg P)
theorem place_slope (ht : Thin P) : degreeOf 0 (pderiv 1 (place P)) ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,hd'⟩ := reindex_index (H := embed P) (f := placeIdx) (pderiv_index hd)
  obtain ⟨u,hu,rfl⟩ := embed_index he
  have he₀ := DFunLike.congr_fun hd' 0
  have he₁ := DFunLike.congr_fun hd' 1
  simp [placeIdx,reduced] at he₀ he₁
  have := ht u hu
  omega
theorem place_eval (P : Panel) (u v x y : XField) :
    eval ![u,v,x,y] (place P) = eval ![u,v,0,x] (embed P) := by
  rw [place,reindex_eval,eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have hx := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans (embed_deg₂ P).le)
  rw [Fin.prod_univ_four,placeIdx,vector₀,vector₁,vector₂,vector₃,hx,pow_zero,pow_zero,
    mul_one,mul_one]
  rfl
theorem place_count (hf : Solves (raw g) Γ P) : Counts g Γ (place P) := by
  intro z hz
  have he : eval (point g z) (place P) = eval (lifted g z) (embed P) :=
    place_eval P (physical (g z)) (physical (g z).derivative) (seed z) (seed (σ z))
  rw [he,embed_eval]
  exact (congrArg (algebraMap (Polynomial L) XField) (hf z hz)).trans (map_zero _)
end Pressure
end Quartz71
end
end

/- QuartzWeak -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Six
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem slice_low_ne (hm : degreeOf 3 H = 0) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have h₃ : d 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans hm.le)
  have hs : d ∈ sliceSupport H (d 0) (d 1) := mem_filter.mpr ⟨hd,rfl,rfl⟩
  have hc : (slice H (d 0) (d 1)).coeff (tag d) = H.coeff d := by
    rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hs,
      Polynomial.coeff_monomial_same]
    intro u hu hne
    obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
    have hu₃ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans hm.le)
    apply Polynomial.coeff_monomial_of_ne
    intro he
    rw [tag,tag,h₃,hu₃,mul_zero,add_zero,add_zero] at he
    apply hne
    ext i
    fin_cases i
    · exact hu₀
    · exact hu₁
    · exact he.symm
    · exact hu₃.trans h₃.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem entries_low_ne (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ E)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    Six.entries E H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := Six.jetsSmall_exists _ (Six.jetsSmall_index hx hl hv d hd)
  have hh := slice_low_ne hm hd
  let Q := slice H (d 0) (d 1)
  have ht : Q.natDegree < E+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : Six.entries E H (i,⟨Q.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [Six.entries,hi,jetIndex] at hv'
  exact hv'
theorem weak_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 42614129160 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9639*E+41 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Six.Allowed f l (anchor i) (symbol r i) E := by
    exact Six.allowed_of_value6 (f := f) (a := l) (entries_low_ne hn hm he hx hl hv)
      (fun z => Six.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Six.Allowed at ht
  choose A hx hy hw using ht
  exact h.cubic_station hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 3) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 42614129160 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 9639*E+41 :=
  weak_law h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
end Pressure
end Quartz71
end
end

/- QuartzPacketShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {J : Switch} {f : Decoders} {E : ℕ}
structure Transfer (J : Switch) (sf sg : Decoders) (t : Finset K) : Prop extends J.Base where
  degreeB : degreeOf 3 J.B = 0
  degreeF : degreeOf 3 J.F ≤ 1
  degreeG : degreeOf 3 J.G ≤ 1
  fit : ∀ z ∈ t, J.Fit (raw sg z) (raw sf z) (label z)
theorem Transfer.shift (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 3) (hz : degreeOf 3 P + 7 ≤ E)
    (hf : Solves (raw g) Γ P) :
    ∃ Q : Panel, Q ≠ 0 ∧ jdeg Q ≤ 3 ∧ degreeOf 1 Q ≤ 1 ∧ degreeOf 3 Q + 3 ≤ E ∧
      Solves (raw f) Γ Q := by
  let Q := J.rev.map2.lift 4 P
  have hx : jdeg P + degreeOf 1 P ≤ 4 := by omega
  have he := ht.toBase.revBase
  have hs : degreeOf 3 Q ≤ degreeOf 3 P + 4 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
    (he.base_linear.slope _ _).trans hv,by omega,?_⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  exact (he.fit_spec hh).zero hx (hf z hz)
theorem Transfer.back (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hf : Solves (raw f) Γ P) : Solves (raw g) Γ (J.map2.lift (jdeg P + degreeOf 1 P) P) := by
  intro z hz
  exact (ht.toBase.fit_spec (ht.fit z (hΓ hz))).zero le_rfl (hf z hz)
theorem Transfer.valuePrices (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    ValuePrices (raw f) t := by
  intro Δ hs P n e hn hv hu he hlo hhi hf
  have hj : jdeg P ≤ n := by
    refine jdeg_le.mpr fun d hd => ?_
    have h₀ := degreeOf_le_iff.mp hu d hd
    have h₁ := le_degreeOf_of_mem_support 1 hd
    omega
  have hl := ht.toBase.base_linear
  have hc : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ e+n :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (Nat.add_le_add he hj)
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have hv' : degreeOf 1 Q = 0 := Nat.eq_zero_of_le_zero ((hl.slope _ P).trans hv.le)
  have hu' := (degree0 Q).trans ((hl.jet _ P).trans hj)
  refine h.scalar_small hs (embed_ne hq) (Nat.eq_zero_of_le_zero ((embed_deg Q 1).trans hv'.le))
    (embed_deg₂ Q) ((embed_deg Q 0).trans hu') ((embed_deg Q 3).trans hc) hlo hhi ?_
  intro z hz
  have heQ : eval (Curve.scalarPoint g z) (embed Q) = eval (lifted g z) (embed Q) := by
    rw [eval_eq',eval_eq']
    refine sum_congr rfl fun d hd => ?_
    have he' := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
      ((embed_deg Q 1).trans hv'.le))
    rw [Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
    rfl
  rw [heQ,embed_eval]
  exact (congrArg _ (ht.back hs hf z hz)).trans (map_zero _)
theorem Transfer.weakPrices (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 42614129160 ≤ E) : WeakPrices (raw f) t E := by
  intro Δ hs P hn hv hu hl he hf
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak h hs (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hs hf)
end Pressure
end Quartz71
end
end

/- QuartzChord -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K}
def Output (B V : Polynomial K) (F g f : Decoders) (w : K) (t : Finset K) : Prop :=
  ∀ z ∈ t, B * f z = F z * g z + Polynomial.C (z-w) * (V % B)
theorem output_exists (h : Input r g t B V F a w) : ∃ f, Output B V F g f w t := by
  have hex (z : K) : ∃ f, z ∈ t → B * f = F z * g z + Polynomial.C (z-w) * (V % B) := by
    by_cases hz : z ∈ t
    · have hd : B ∣ F z * g z + Polynomial.C (z-w) * (V % B) := by
        have hres := h.residue z hz
        have hm : F z * g z + Polynomial.C (z-w)*(V % B) +
            B * (Polynomial.C (z-w)*(V/B)) =
            Polynomial.C (z-w)*V + F z * g z := by
          calc
            _ = Polynomial.C (z-w)*((V % B)+B*(V/B)) + F z * g z := by ring
            _ = _ := by rw [EuclideanDomain.mod_add_div]
        exact (dvd_add_left (dvd_mul_right _ _)).mp (hm.symm ▸ hres)
      obtain ⟨Q,hQ⟩ := hd
      exact ⟨Q,fun _ => hQ.symm⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose f hf using hex
  exact ⟨f,hf⟩
theorem Output.degree (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : (raw f z).natDegree ≤ d₀ := by
  change (Sheet.lift (f z)).natDegree ≤ d₀
  rw [lift_degree]
  by_cases hn : f z = 0
  · rw [hn,Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hu := h.degree z hz
  have hh := h.lower
  have hw := h.width
  have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
  have hd : (B * f z).natDegree ≤ B.natDegree + d₀ := by
    rw [ho z hz]
    refine (Polynomial.natDegree_add_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans ?_) ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    · rw [h.height z hz]
      unfold d₀
      omega
    · omega
  rw [Polynomial.natDegree_mul h.nonzero hn] at hd
  omega
def frame (r : I → K) (B V : Polynomial K) (F : Decoders) (w : K) (i : I) : Frame :=
  let u := P1.node i
  let m := (V%B).eval u
  ⟨anchor i,label (((F 0).eval u * r i - w*m) / B.eval u),
    label (((F 1 - F 0).eval u * r i + m) / B.eval u)⟩
theorem Output.hit (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) (i : I) (hi : i ∈ marks r (g z)) :
    (frame r B V F w i).hit (raw f z) (label z) := by
  let u := P1.node i
  have hs : B.eval u ≠ 0 := h.sites i
  have hh : (g z).eval u = r i := (mem_filter.mp hi).2
  have he := congrArg (Polynomial.eval u) (ho z hz)
  rw [h.affine z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,hh] at he
  have he' : (f z).eval u = ((F 0).eval u * r i - w*(V%B).eval u)/B.eval u +
      (((F 1 - F 0).eval u * r i + (V%B).eval u) / B.eval u)*z := by
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff hs,mul_comm,he]
    ring
  change ((f z).map label).eval (label u) =
    label (((F 0).eval u * r i - w*(V%B).eval u)/B.eval u) +
      label (((F 1 - F 0).eval u * r i + (V%B).eval u)/B.eval u)*label z
  rw [Polynomial.eval_map_apply,he',map_add,map_mul]
theorem Output.hits (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : target ≤ score (frame r B V F w) (raw f z) (label z) := by
  refine (h.hits z hz).trans (Finset.card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,ho.hit h hz i hi⟩
def bank (B V : Polynomial K) (F : Decoders) (w : K) : Switch :=
  ⟨xp (Sheet.lift B),
    xp (Sheet.lift (F 0)) + zVar*xp (Sheet.lift (F 1-F 0)),
    (zVar-MvPolynomial.C (label w))*xp (Sheet.lift (V%B))⟩
theorem sample_xp (b f : Polynomial L) (z : L) : sample f z (xp b) = b := by
  induction b using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,
      map_pow,sample,insert_C,insert_X]
theorem bank_value (h : Input r g t B V F a w) (f : Polynomial L) (z : K) :
    sample f (label z) (bank B V F w).F = Sheet.lift (F z) := by
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C]
  dsimp only [bank]
  rw [map_add,map_mul,sample_xp,sample_xp,sample,insert_Z]
theorem bank_fit (h : Input r g t B V F a w) (ho : Output B V F g f w t) (hz : z ∈ t) :
    (bank B V F w).Fit (raw g z) (raw f z) (label z) := by
  rw [Switch.Fit,bank_value h]
  change sample (raw g z) (label z) (xp (Sheet.lift B)) * Sheet.lift (f z) =
    Sheet.lift (F z) * Sheet.lift (g z) + sample (raw g z) (label z)
      ((zVar - MvPolynomial.C (label w)) * xp (Sheet.lift (V%B)))
  rw [sample_xp,map_mul,map_sub,sample_xp,sample,insert_Z,insert_C,← map_sub,← map_sub]
  have hh := congrArg Sheet.lift (ho z hz)
  rw [map_mul,map_add,map_mul,map_mul,lift_C] at hh
  exact hh
end Pressure
end Quartz71
end
end

/- QuartzBank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P : Panel} {H : Law} {E : ℕ}
theorem xp_jdeg (b : Polynomial L) : jdeg (xp b) = 0 := xp_wt _ (by decide) _
theorem bank_transfer (h : Input r g t B V F a w) (ho : Output B V F g f w t) :
    Transfer (bank B V F w) f g t := by
  have hz : jdeg zVar = 0 := wt_var _ _
  have h₀ : jdeg (zVar - MvPolynomial.C (label w)) = 0 := by
    refine Nat.eq_zero_of_le_zero ((wt_sub ..).trans ?_)
    rw [weightedTotalDegree_C]
    exact max_le hz.le le_rfl
  have hb : (bank B V F w).B ≠ 0 := by
    intro hh
    have he := congrArg (sample 0 0) hh
    change sample 0 0 (xp (Sheet.lift B)) = sample 0 0 0 at he
    rw [sample_xp,map_zero] at he
    exact (map_ne_zero_iff _ lift_inj).mpr h.nonzero he
  have hf : (bank B V F w).F ≠ 0 := by
    intro hh
    have he := bank_value h 0 w
    rw [hh,map_zero] at he
    have hn : F w ≠ 0 := by
      intro h'
      have hg := h.safe w h.anchor 0
      rw [h',Polynomial.eval_zero] at hg
      exact hg rfl
    exact (map_ne_zero_iff _ lift_inj).mpr hn he.symm
  refine ⟨⟨xp_jdeg _,?_,?_,hb,hf⟩,xp_deg (by decide) _,?_,?_,
    fun z hz => bank_fit h ho hz⟩
  · apply Nat.eq_zero_of_le_zero
    refine (wt_add ..).trans (max_le (xp_jdeg _).le ((weightedTotalDegree_mul_le ..).trans ?_))
    exact Nat.add_le_add hz.le (xp_jdeg _).le
  · apply Nat.eq_zero_of_le_zero
    exact (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h₀.le (xp_jdeg _).le)
  · refine (degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
    · rw [xp_deg (by decide)]; decide
    · rw [xp_deg (by decide),zVar,degreeOf_X_self]
  · refine (degreeOf_mul_le ..).trans ?_
    rw [xp_deg (by decide),add_zero]
    refine (degreeOf_sub_le ..).trans ?_
    rw [degreeOf_C,zVar,degreeOf_X_self]
    decide
theorem cubic_bound (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E := by
  obtain ⟨f,hf⟩ := output_exists h
  have ht := bank_transfer h hf
  obtain ⟨P,hp,hu,hv,hz,hP⟩ := raw_law hn hm hx hv le_rfl hc
  obtain ⟨Q,hq,hj,hl,hd,hQ⟩ := ht.shift hΓ hp hv hu (show degreeOf 3 P+7 ≤ E by omega) hP
  have hg : GridData (frame r B V F w) (raw f) t :=
    ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => hf.degree h hz,
      fun _ hz => hf.hits h hz,ht.valuePrices h⟩
  exact (hg.mono hΓ).full hE (fun hs => ht.weakPrices h hE (hs.trans hΓ)) hq hl hj hd hQ
end Pressure
end Quartz71
end
end

/- QuartzDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.general_cubic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {E : ℕ} (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E :=
  Pressure.cubic_bound h hΓ hE hn hm hx hv he hc
theorem Input.general_cubic20 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 20)
    (hc : Counts g Γ H) : Γ.card ≤ 412*10^12 := by
  refine (h.general_cubic hΓ (E := 42614158667) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
theorem Input.general_cubic30 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 30)
    (hc : Counts g Γ H) : Γ.card ≤ 617*10^12 := by
  refine (h.general_cubic hΓ (E := 63921222997) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
end Quartz71
end
end
end UnitNorth055

section UnitSky055
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSlopeSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Flow
open Quartz71 (Law XField jetDegree Exp4 Counts Input seedDegree)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {G : Law} {F : R} {H : Raw}
variable {P : Ideal R} {c : Dual.Phase} {d h b : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
def QuarticPrice : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K} {F : Decoders}
    {a : ℕ} {w : K} {Γ : Finset K} {H : Law} {b : ℕ},
  Input r g t B V F a w → Γ ⊆ t → Irreducible H → jetDegree H = 4 →
  degreeOf 1 H = 1 → degreeOf 2 H ≤ 450000 → 0 < degreeOf 3 H → degreeOf 3 H ≤ b →
  b ≤ 30 → Counts g Γ H → Γ.card ≤ 342500*(p7000*b+(degreeOf 2 H+100))
theorem cubic (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 3)
    (ha : planeA F ≤ 450000) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 9650*(p7000*max b 20+450010) := by
  rcases first_order r p hh ht q hy (hx.trans (by decide)) ha (hb.trans hu) hf with h|⟨G,l⟩
  · exact h.trans ((show 15000000000000 ≤ 9650*(p7000*20+450010) by decide).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)))
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  refine u.general_cubic ht ((show 42614129160 ≤ p7000*20+450010 by decide).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)) l.irred.ne_zero
    (l.first.trans_lt (ha.trans_lt (by decide))) (l.width.trans_le hx) (l.slope.trans hy).le
    ?_ l.samples
  unfold seedDegree Soft.Twist.p p7000
  rw [l.first,l.second]
  omega
theorem wide_quartic (r : Radial.ValuePrice) (v : QuarticPrice) (p : Packet g s t h)
    (hh : Tuning c h) (ht : Γ ⊆ t) (q : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F = 4) (ha : planeA F ≤ 450000)
    (hl : 1 ≤ planeB F) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 342500*(p7000*b+(planeA F+100)) := by
  rcases first_order r p hh ht q hy (hx.trans_le (by decide)) (ha.trans (by decide))
      (hb.trans hu) hf with h|⟨G,l⟩
  · unfold p7000
    omega
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  rw [←l.first]
  exact v u ht l.irred (l.width.trans hx) (l.slope.trans hy) (l.first.trans_le ha)
    (l.second.symm ▸ hl) (l.second.trans_le hb) hu l.samples
theorem quartic (r : Radial.ValuePrice) (v : QuarticPrice) (p : Packet g s t h)
    (hh : Tuning c h) (ht : Γ ⊆ t) (q : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F = 4) (ha : planeA F ≤ 30000)
    (hl : 1 ≤ planeB F) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 342500*(p7000*b+30100) := by
  have hh := wide_quartic r v p hh ht q hy hx (ha.trans (by decide)) hl hb hu hf
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Iris71.Geo.Slope
end
end

/- IrisSlopeRatio -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem PlaneLaw.linked_ratio (p : PlaneLaw P F d) (hp : Parent P false) :
    (planeA F:ℚ)*degreeI P = planeB F*degreeJ P := by
  obtain ⟨f,i,j,q⟩ := jet_law hp
  let U := boxSpace Atlas71.Physical.threeSlots Ω 1 1 (fun _ => 0)
  have hu : Good U := box_good ..
  have h₁ := q.first _ _ hu hu
  have h₂ := q.second _ _ hu hu
  have hc : jetCarry U = frame 1 1 := carry_box ..
  rw [hc,p.first] at h₁
  rw [hc,p.second] at h₂
  have hd : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
  apply mul_left_cancel₀ hd
  rw [←mul_assoc,←mul_assoc (d:ℚ) (planeB F:ℚ),h₁,h₂,q.degreeI_eq,q.degreeJ_eq]
  ring
theorem Host.low_cap (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) : planeA F ≤ 450000 := by
  have h₁ := (q.scalar_support le_rfl hv p).2.1
  exact_mod_cast (h₁.trans (mul_le_mul_of_nonneg_left q.grades.J (by norm_num))).trans
    (show (300:ℚ)*1500 ≤ 450000 by norm_num)
end Iris71.Geo
end
end

/- IrisSlopeActive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.low_samples (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 4) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (hs : planeB F ≤ 20) (hm : planeX F = 4 → planeB F ≤ 5)
    (hd : z.N*Census.scale + debit z ≤ Γ.card)
    (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    z.N ≤ val 364898893 := by
  by_cases hu : planeX F = 4
  · have hh := Slope.wide_quartic r v q.packet q.tuning q.sample p hy hu (q.low_cap hv p)
      hb (hm hu) (by decide) q.labels
    have hc := hd.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
    have hj := (q.scalar_support le_rfl hv p).2.1
    have hg := q.charged.degree
    have hh' := q.charged.front
    have hj' := q.charged.reverseHalf
    have hq := debit_linear q.charged
    norm_num [Census.scale,p7000] at hc
    norm_num [val,unit,Certificate.rat]
    have ha := Nat.cast_le (α:=ℚ) |>.mpr (q.low_cap hv p)
    have ha' : (planeA F : ℚ) ≤ 450000 := by exact_mod_cast q.low_cap hv p
    linarith only [hc,ha',hg,hh',hj',hq]
  have hh : Γ.card ≤ 3648988930000000 :=
    (Slope.cubic r q.packet q.tuning q.sample p hy (by omega) (q.low_cap hv p)
      hs (by decide) q.labels).trans (by decide)
  have hv' := q.number.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
  norm_num [Census.scale] at hv'
  norm_num [val,unit,Certificate.rat]
  linarith only [hv']
theorem Host.active_affine (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (hn : ParentProbe P F) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    Outcome c A₀ P z := by
  have hc {f : Family} {n k : ℕ} (h₀ : Classified f P) (hk : LowCase f n k) :
      z.N ≤ val n → val k*Dual.A*z.I ≤ Dual.B*z.R → Outcome c A₀ P z :=
    q.direct_low hd hv p hb (hx.trans (by decide)) hy hn h₀ hk
  have hl : z.N ≤ val (251*unit) := by rw [val_whole];exact q.charged.limit
  have hr : val 0*Dual.A*z.I ≤ Dual.B*z.R := by
    rw [val_zero,zero_mul,zero_mul]
    exact mul_nonneg Dual.B_pos.le q.charged.R_nn
  by_cases hu : 5 ≤ planeX F
  · exact hc (p.weak hy.ge hu hb) .medium hl hr
  have h₁ := hy.ge.trans p.xy
  by_cases ht : (1 ≤ planeX F ∧ 18 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 14 ≤ planeB F) ∨
      (3 ≤ planeX F ∧ 10 ≤ planeB F) ∨ (4 ≤ planeX F ∧ 6 ≤ planeB F)
  · exact hc (p.front hy.ge ht) .front hl hr
  have h₂ : planeB F ≤ 20 := by omega
  exact hc (.inl rfl) .cheap (q.low_samples hv p (by omega) hy hb h₂
      (by intro;omega) hd r v) hr
theorem Host.active (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    Outcome c A₀ P z := by
  by_cases hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F
  · exact q.active_high hd hv p hb hw
  by_cases hy : planeY F = 0
  · exact q.scalar_short hd le_rfl hv p hy (by omega) r
  have hv' : planeY F = 1 := by omega
  rcases p.branch q.parent.prime (hv'.trans_lt (by decide)) with hn|⟨H,hn⟩
  · exact q.active_affine hd hv p (by omega) hv' hb hn r v
  exact q.low_graph hd hv p (by omega) hv' hb hn
end Iris71.Geo
end
end

/- IrisStillSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable {H : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
def den (H : Raw) := pderiv 0 H ^ 2
def force (H : Raw) := pderiv 0 H * pderivX H
def loss (H : Raw) := 2*(pderiv 0 H*pderivX (pderiv 0 H) -
  pderivX H * pderiv 0 (pderiv 0 H))
def turn (H F : Raw) := den H * pderivX F - force H * pderiv 0 F
def num (H : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn H (num H i) - (i:Raw)*loss H*num H i)
theorem regular (H : Raw) : turn H (den H) = den H * loss H := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem chain (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (F : Raw) :
    dX (eval x F) = eval x (pderivX F) + eval x (pderiv 0 F)*dX (x 0) := by
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  simp [hx 1 (by decide),hx 2 (by decide),hx 3 (by decide),hx 4 (by decide)]
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x H = 0) (F : Raw) :
    eval x (turn H F) = eval x (den H)*dX (eval x F) := by
  have he := chain hx H
  rw [hz,dX_zero] at he
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination eval x (pderiv 0 H)*eval x (pderiv 0 F)*he
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x H = 0)
    (hy : x 0 = ι y) (hb : eval x (den H) ≠ 0) (hi : i ≤ 136504) :
    eval x (num H i) = eval x (den H) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss H) = dX (eval x (den H)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (Motor.succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Still
end
end

/- IrisStillBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d w i m : ℕ} {a b : Fin 2 → ℕ}
theorem x_bound (h : Bound F d w a) : Bound (pderivX F) d w a :=
  bound_iff.mpr fun _ he => bound_iff.mp h _ (support_pderivX_subset F he)
theorem u_bound (h : Bound F d w a) : Bound (pderiv 0 F) d w a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem pair_bound (h : Bound F d 0 a) (g : Bound H d 0 a) :
    Bound (F*H) (2*d) 0 (fun i => 2*a i) :=
  (h.mul g).mono (by omega) le_rfl (fun i => by omega)
theorem den_bound (h : Bound H d 0 a) :
    Bound (den H) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound (u_bound h) (u_bound h)
theorem loss_bound (h : Bound H d 0 a) :
    Bound (loss H) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound (u_bound h) (x_bound (u_bound h))).sub
    (pair_bound (x_bound h) (u_bound (u_bound h)))).two_mul
theorem num_bound (h : Bound H d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num H n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force H) (2*d) 0 (fun i => 2*a i) :=
      pair_bound (u_bound h) (x_bound h)
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound H d 0 a) :
    includeRaw (den H) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound H d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num H n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h hd n)
end Iris71.Geo.Still
end
end

/- IrisStillPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d a : ℕ} {U B : R} {G : ℕ → R}
def down : R →ₐ[Ω] PairRing := aeval ![v 1,0,0,v 0,0]
def up : PairRing →ₐ[Ω] R := rename Radial.scalarSlots
theorem down_X (i : Fin 5) : down (v i) = ![v 1,0,0,v 0,0] i := aeval_X ..
theorem down_up (p : PairRing) : down (up p) = p := by
  have he : down.comp up = AlgHom.id _ _ := by
    ext i
    rw [AlgHom.comp_apply,up,rename_X,down_X];fin_cases i <;> rfl
  exact DFunLike.congr_fun he p
def panel (d a : ℕ) : Submodule Ω PairRing :=
  carry down (tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2)
theorem panel_good (d a : ℕ) : Good (panel d a) := carry_good _ (box_good ..)
theorem descend_fit (q : Ruling.Fits (tile slots (2*d) 0
    (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2) U B G) :
    Ruling.Fits (panel d a) (down U) (down B) (fun i => down (G i)) := by
  intro f k hf
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : down.comp (aeval (R:=Ω) (inputs U B G)) =
      aeval (R:=Ω) (inputs (down U) (down B) (fun i => down (G i))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases i with _|(_|i) <;> rfl
  change _ ∈ (D.map down.toLinearMap)^k
  rw [←he,AlgHom.comp_apply,←Submodule.map_pow]
  exact ⟨_,q hf,map_pow down _ _⟩
theorem panel_coord (hd : 1 ≤ d) (ha : 1 ≤ a) (i : Fin 2) :
    ∃ U : R, down U = v i ∧ U ∈ tile slots (2*d) 0
      (fun j => 2* (![a,0] : Fin 2 → ℕ) j) 2 := by
  refine ⟨v (Radial.scalarSlots i),?_,?_⟩
  · rw [down_X];fin_cases i <;> rfl
  rw [tile,boxSpace,mem_restrictSupport_iff]
  intro m hm
  rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
  subst m
  change (_:ℕ)+_+_ ≤ _ ∧ _+2*_ ≤ _ ∧ ∀ j : Fin 2, _ ≤ _
  fin_cases i <;> simp [Radial.scalarSlots,xSlot,seedSlot,slots,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (0:Fin 3))=(0:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (1:Fin 3))=(1:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (2:Fin 3))=(2:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (0:Fin 2))=(3:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (1:Fin 2))=(4:Fin 5) from rfl] <;> omega
theorem coord_moves {J : Ideal PairRing} (hd : 0 < dim J) :
    ∃ i : Fin 2, ∀ y : Ω, v i - C y ∉ J := by
  by_contra! h
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem ladder (h : Bound H d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den H)))
      (fun i => down (includeRaw (num H i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h hd i))
end Iris71.Geo.Still
end
end

/- AtlasRadSquare71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
def unitSquare : G (Fin 2) := fun _ => 1
theorem square_ample : Ample (cube Ω unitSquare) := by
  apply ample_coords (cube_good Ω _).1
  intro i
  apply (MvPolynomial.mem_restrictSupport_iff _).mpr
  intro m hm
  simp only [MvPolynomial.support_X,Finset.mem_coe,mem_singleton] at hm
  rw [hm]
  intro j
  simp [Finsupp.single_apply,unitSquare]
  split <;> decide
theorem cube_power (d : G (Fin 2)) (m : ℕ) : (cube Ω d)^m = cube Ω (m • d) := by
  induction m with
  | zero => rw [pow_zero,zero_smul,cube_zero]
  | succ m ih => rw [pow_succ,succ_nsmul,ih,cube_add]
theorem width_cube (d : G (Fin 2)) :
    col ⊥ (cube Ω d) = (d 0 + 1 : ℤ)*(d 1 + 1 : ℤ) := by
  have := (cube_good Ω d).2
  rw [col_bot,cube_rank,Fin.prod_univ_two]
  push_cast
  rfl
theorem mixed_cube (u v : G (Fin 2)) :
    mixed ⊥ [cube Ω u,cube Ω v] = (u 0:ℚ)*v 1+(u 1:ℚ)*v 0 := by
  let A : Fin 3 → S₂ := ![cube Ω unitSquare,cube Ω u,cube Ω v]
  have h (i : Fin 3) : Good (A i) := by fin_cases i <;> exact cube_good Ω _
  have hv : Valid A :=
    ⟨h,square_ample.inc (product_le (V:=A) (fun i => (h i).1) 0)⟩
  have hs : ∀ Z₀ ∈ [cube Ω u,cube Ω v], ∃ i, A i = Z₀ := by
    intro Z₀ hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  obtain ⟨l,hl⟩ := symbol_fixed hv hs (I:=⊥) (by simp [dim_zero_ideal])
  have he : piece A l = cube Ω (l 0 • unitSquare + l 1 • u + l 2 • v) := by
    rw [piece,Fin.prod_univ_three]
    change (cube Ω unitSquare)^(l 0) * (cube Ω u)^(l 1) * (cube Ω v)^(l 2) = _
    simp only [cube_add,cube_power]
  have ha := hl l le_rfl
  dsimp only at ha
  rw [he,moves_cons,moves_cons,moves_cons] at ha
  simp only [moves,← cube_add,width_cube,Pi.add_apply] at ha
  unfold mixed
  rw [← ha]
  push_cast
  ring
end Iris71.Geo.Radial
end
end

/- AtlasRadPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
open Ruling (probe probe_mass probe_order mass_zero)
variable {S : List (Ideal (MvPolynomial (Fin 2) Ω))}
variable {u v : G (Fin 2)} {r s : K → ℕ}
theorem plane_initial (x : Fin 2 → Ω) : (probe x).mass 2 ⊥ = 1 := by
  rw [probe_mass,Ideal.map_bot]
  exact local_bot (σ:=Fin 2) (K:=Ω) (n:=2) (Fintype.card_fin 2)
theorem many_points (hi : Set.InjOn X₀ (Δ:Set K))
    (hh : ∀ J ∈ S, J.IsPrime ∧ dim J = 0) :
    ∑ z ∈ Δ, (S.map ((probe (X₀ z)).mass 0)).sum ≤ (S.map (fun J => mixed J [])).sum := by
  induction S with
  | nil => simp
  | cons J S ih =>
    obtain ⟨hp,hd⟩ := hh J (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (mass_zero hp hd hi) (ih (fun _ hj => hh _ (List.mem_cons_of_mem _ hj)))
theorem box_intersection (hi : Set.InjOn X₀ (Δ:Set K))
    (hf : f ≠ 0) (hq : IsRelPrime f q) (hu : f ∈ cube Ω u) (hv : q ∈ cube Ω v)
    (hr : ∀ z ∈ Δ, f ∈ thick (X₀ z) (r z)) (hs : ∀ z ∈ Δ, q ∈ thick (X₀ z) (s z)) :
    ∑ z ∈ Δ, (r z:ℚ)*s z ≤ (u 0:ℚ)*v 1+(u 1:ℚ)*v 0 := by
  have hn : NZ (Ideal.span {f}) q := by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy ⊢
    exact hq.dvd_of_dvd_mul_left hy
  have hd : dim (⊥ : Ideal W₂) ≤ 1+1 := by simp
  have hd₁ := (NZ.bot hf).cut_dim hd
  rw [bot_sup_eq] at hd₁
  have hd₂ := hn.cut_dim (n:=0) hd₁
  obtain ⟨S,hh⟩ := weighted_cycle _ hd₂
  have hi' := many_points (S:=S) hi (fun J hj => ⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
  rw [← mixed_cube]
  refine le_trans ?_ (hi'.trans ?_)
  · refine sum_le_sum fun z hz => ?_
    have hx := (probe (X₀ z)).cut_mass (probe_order (hr z hz)) hd ((NZ.bot hf).cut_dim hd)
    rw [plane_initial,mul_one,bot_sup_eq] at hx
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
      (((probe (X₀ z)).cut_mass (probe_order (hs z hz)) hd₁ hd₂).trans (hh.germs _))
  have hl : ProperList ([]:List S₂) := by simp [ProperList]
  rw [mixed_list]
  refine (Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
  refine (hn.mixed_cut hl hd₁ (cube_good Ω v) hv).trans ?_
  have hm := (NZ.bot hf).mixed_cut (hl.cons (cube_good Ω v)) hd (cube_good Ω u) hu
  rwa [bot_sup_eq] at hm
end Iris71.Geo.Radial
end
end
end UnitSky055

section UnitSky056
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisStillArea -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d a : ℕ} {f g : PairRing} {Γ : Finset K} {x : K → Fin 2 → Ω}
theorem panel_le (d a : ℕ) : panel d a ≤ cube Ω ![4*a,4*d] := by
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : D ≤ (cube Ω ![4*a,4*d]).comap down.toLinearMap := by
    unfold D tile boxSpace
    rw [restrictSupport_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    have h₀ : m 0+m 1+m 2 ≤ 2*(2*d) := hm.1
    have h₁ : m 1+2*m 2 ≤ 0 := hm.2.1
    have h₃ : m 3 ≤ 2*(2*a) := hm.2.2 0
    have h₄ : m 4 ≤ 2*(2*0) := hm.2.2 1
    change down (monomial m 1) ∈ cube Ω ![4*a,4*d]
    rw [five_term,show m 1 = 0 by omega,show m 2 = 0 by omega,show m 4 = 0 by omega]
    simp only [pow_zero,mul_one,map_mul,map_pow,down_X]
    change (v 1:PairRing)^(m 0)*v 0^(m 3) ∈ _
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      monomial_mul_monomial,one_mul]
    apply (mem_restrictSupport_iff Ω).mpr
    intro n hn i
    rw [Finset.mem_coe,support_monomial,if_neg one_ne_zero,mem_singleton] at hn
    subst n
    fin_cases i <;> simp <;> omega
  exact Submodule.map_le_iff_le_comap.mpr he
theorem plane_box (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d) :
    f ∈ cube Ω ![a,d] := by
  apply (mem_restrictSupport_iff Ω).mpr
  intro m hm i
  fin_cases i
  · exact degreeOf_le_iff.mp ha _ hm
  exact degreeOf_le_iff.mp hd _ hm
theorem panel_area (hf : f ≠ 0) (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d) :
    mixed (Ideal.span {f}) [panel d a] ≤ 8*(a:ℚ)*d := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hu := (NZ.bot hf).mixed_cut (hl.cons (panel_good d a)) hh (cube_good Ω _)
    (plane_box ha hd)
  rw [bot_sup_eq] at hu
  have hv := mixed_mono (hl.cons (cube_good Ω ![a,d])) hh (panel_good d a)
    (cube_good Ω _) (panel_le d a)
  have hs := mixed_perm (I:=(⊥ : Ideal PairRing))
    ((hl.cons (panel_good d a)).cons (cube_good Ω ![a,d])) hh
    (List.Perm.swap (panel d a) (cube Ω ![a,d]) [])
  rw [hs] at hu
  apply (hu.trans hv).trans
  rw [Radial.mixed_cube]
  simp
  linarith
theorem intersection (hi : Set.InjOn x (Γ : Set K)) (hf : Prime f) (hg : ¬ f ∣ g)
    (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d)
    (ha' : degreeOf 0 g ≤ a) (hd' : degreeOf 1 g ≤ d)
    (hz : ∀ z ∈ Γ, aeval (x z) f = 0) (hu : ∀ z ∈ Γ, aeval (x z) g = 0) :
    (Γ.card:ℚ) ≤ 2*(a:ℚ)*d := by
  have h := Radial.box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hg) (plane_box ha hd) (plane_box ha' hd')
    (r:=fun _ => 1) (s:=fun _ => 1) (fun z hm => thick_one.mpr (hz z hm))
    (fun z hm => thick_one.mpr (hu z hm))
  simp at h
  linarith only [h]
end Iris71.Geo.Still
end
end

/- IrisStillPoint -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
def pair (g : Decoders) (s z : K) : Fin 2 → Ω := point g s z ∘ Radial.scalarSlots
def short (g : Decoders) (s z : K) : Fin 5 → BaseField :=
  ![physicalPoint g s z 0,0,0,physicalPoint g s z 3,0]
theorem pair_inj (g : Decoders) (s : K) : Function.Injective (pair g s) := by
  intro x y he
  have hv : point g s x 3 = point g s y 3 := congrFun he 0
  rw [third,third] at hv
  exact label_injective (sub_left_inj.mp hv)
theorem short_zero (g : Decoders) (s z : K) :
    ∀ i : Fin 5, i ≠ 0 → dX (short g s z i) = 0 := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact dX_zero
  · exact dX_zero
  · exact dX_C (algebraMap K L (z-s))
  exact dX_zero
theorem pair_eval (g : Decoders) (s z : K) (f : PairRing) :
    aeval (point g s z) (up f) = aeval (pair g s z) f :=
  aeval_rename _ _ _
theorem down_eval (x : Fin 5 → BaseField) (H : Raw) :
    eval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots) (down (includeRaw H)) =
      algebraMap BaseField Ω (eval ![x 0,0,0,x 3,0] H) := by
  have he : (aeval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots)).comp down =
      aeval (R:=Ω) ((algebraMap BaseField Ω) ∘ ![x 0,0,0,x 3,0]) := by
    ext i : 1
    rw [AlgHom.comp_apply,down_X,aeval_X,Function.comp_apply]
    fin_cases i <;> simp [Radial.scalarSlots]
  rw [← aeval_eq_eval,← AlgHom.comp_apply,he,aeval_eq_eval,includeRaw,eval_map,eval₂_comp]
theorem short_eval (g : Decoders) (s z : K) (H : Raw) :
    eval (pair g s z) (down (includeRaw H)) =
      algebraMap BaseField Ω (eval (short g s z) H) :=
  down_eval (physicalPoint g s z) H
theorem senses (hz : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw H)) = 0)
    (hb : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw (den H))) ≠ 0) :
    Reads (pair g s) g Γ (down (includeRaw (den H))) (fun i => down (includeRaw (num H i))) 136504 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Still
end
end

/- AtlasQuillSeries71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (chain)
def den (M : Raw) := M ^ 2
def force (M N : Raw) := M * N
def loss (M N : Raw) := 2*(M*pderivX M -
  N * pderiv 0 M)
def turn (M N F : Raw) := den M * pderivX F - force M N * pderiv 0 F
def num (M N : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn M N (num M N i) - (i:Raw)*loss M N*num M N i)
theorem regular (M N : Raw) : turn M N (den M) = den M * loss M N := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0) (F : Raw) :
    eval x (turn M N F) = eval x (den M)*dX (eval x F) := by
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0)
    (hy : x 0 = ι y) (hb : eval x (den M) ≠ 0) (hi : i ≤ 136504) :
    eval x (num M N i) = eval x (den M) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss M N) = dX (eval x (den M)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (Motor.succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Quill
end
end

/- AtlasQuillBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (u_bound x_bound pair_bound)
variable {d : ℕ} {a : Fin 2 → ℕ}
theorem den_bound (h : Bound M d 0 a) :
    Bound (den M) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound h h
theorem loss_bound (h : Bound M d 0 a) (k : Bound N d 0 a) :
    Bound (loss M N) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound h (x_bound h)).sub
    (pair_bound k (u_bound h))).two_mul
theorem num_bound (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num M N n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force M N) (2*d) 0 (fun i => 2*a i) :=
      pair_bound h k
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound M d 0 a) :
    includeRaw (den M) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num M N n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h k hd n)
end Iris71.Geo.Quill
end
end

/- AtlasQuillPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good coord_moves panel_coord descend_fit pair short short_zero short_eval)
variable {d a : ℕ}
theorem ladder (h : Bound M d 0 ![a,0]) (k : Bound N d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den M)))
      (fun i => down (includeRaw (num M N i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h k hd i))
theorem senses (hz : ∀ z ∈ Γ, eval (short g s z) N + eval (short g s z) M * dX (short g s z 0) = 0)
    (hb : ∀ z ∈ Γ, eval (Still.pair g s z) (down (includeRaw (den M))) ≠ 0) :
    Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i => down (includeRaw (num M N i))) 136504 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Quill
end
end

/- AtlasQuillCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost :
    mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325] ≤ 52000 := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hp := panel_good 5 325
  have hc := cube_good Ω ![4*325,4*5]
  refine (mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
  rw [mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
    (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
  refine (mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
  rw [Radial.mixed_cube]
  norm_num
theorem cost (pk : Geo.Packet g s Γ h) (hh : h ≤ 5433) (hs : Δ ⊆ Γ)
    (hm : Bound M 5 0 ![325,0]) (hn : Bound N 5 0 ![325,0])
    (hz : ∀ z ∈ Δ, eval (short g 0 z) N + eval (short g 0 z) M * dX (short g 0 z 0) = 0)
    (hb : ∀ z ∈ Δ, eval (short g 0 z) M ≠ 0) :
    Δ.card ≤ 224100000000000 := by
  have hd : ∀ z ∈ Δ, eval (Still.pair g 0 z) (down (includeRaw (den M))) ≠ 0 := by
    intro z he
    rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
    exact pow_ne_zero _ (hb z he)
  have h₁ := (ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
    hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
    (by simp) (fun z _ => by simp)
  change (Δ.card:ℚ) ≤ 65611^2 * mixed ⊥ [panel 5 325,panel 5 325] at h₁
  have hu : (Δ.card:ℚ) ≤ 224100000000000 := by linarith only [h₁,panel_cost]
  exact_mod_cast hu
end Iris71.Geo.Quill
end
end

/- AtlasQuillTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def bring (G : Law) : Raw :=
  rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw (G : Law) : includeRaw (bring G) = Slope.embed G := by
  rw [bring,includeRaw,map_rename,MvPolynomial.map_map]
  rfl
theorem bring_eval (g : Decoders) (z : K) (G : Law) :
    eval (physicalPoint g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz71.point g z) G) := by
  have h : Slope.moveSeeds 0 = 0 := by
    funext i
    fin_cases i <;> simp [Slope.moveSeeds,Quartz71.seed]
  apply (algebraMap BaseField Ω).injective
  rw [←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
    aeval_eq_eval,eval_map,←eval₂_comp]
  rfl
theorem bring_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (bring G) = degreeOf i G := by
  rw [bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free (G : Law) : degreeOf 2 (bring G) = 0 := by
  unfold bring
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem bring_bound (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) :
    Bound (bring G) 5 0 ![325,0] := by
  apply bound_iff.mpr
  intro e he
  have h₀ : e 0 ≤ 5 := (le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
  have h₁ : e 1 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
  have h₂ : e 2 ≤ 0 := (le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
  have h₃ : e 3 ≤ 325 := (le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
  have h₄ : e 4 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem bring_at (x : Fin 5 → BaseField) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval ![x 0,0,0,x 3,0] (bring G) = eval x (bring G) := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have h := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (h ((bring_degree G 1).trans hv)).elim
  · exact (h (bring_free G)).elim
  · rfl
  · exact (h ((bring_degree G 3).trans hb)).elim
theorem bring_short (g : Decoders) (z : K) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval (short g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz71.point g z) G) := by
  rw [←bring_eval]
  exact bring_at (physicalPoint g 0 z) hv hb
end Iris71.Geo.Quill
end
end

/- AtlasQuillSlope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def slopeQ (G : Law) := pderiv 1 G
def biasQ (G : Law) := G - v 1 * slopeQ G
theorem slope_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (slopeQ G) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne (hv : degreeOf 1 G = 1) : slopeQ G ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem slope_cap (j : Fin 4) (G : Law) : degreeOf j (slopeQ G) ≤ degreeOf j G :=
  degreeOf_pderiv_le ..
theorem bias_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (biasQ G) = 0 := by
  have he : degreeOf 1 (biasQ G) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
    rw [slope_low hv,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (biasQ G) = 1 by omega)
  rw [slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slopeQ]
theorem bias_cap (hj : j ≠ 1) (G : Law) : degreeOf j (biasQ G) ≤ degreeOf j G := by
  refine (degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_of_ne hj,zero_add]
  exact degreeOf_pderiv_le ..
theorem speed (g : Decoders) (z : K) :
    dX (short g 0 z 0) = Slope.coeffEquiv (Quartz71.point g z 1) := by
  apply (algebraMap BaseField Ω).injective
  have h₁ := congrFun (Slope.embed_at g 0 z) 1
  change point g 0 z 1 = Slope.coeffIn (Quartz71.point g z 1 - 0) at h₁
  rw [sub_zero] at h₁
  change algebraMap BaseField Ω (dX (ι (liftPoly (g z)))) = Slope.coeffIn (Quartz71.point g z 1)
  rw [dX_algebraMap]
  exact h₁
theorem solve (hv : degreeOf 1 G = 1) (hb : degreeOf 3 G = 0)
    (hz : eval (Quartz71.point g z) G = 0) :
    eval (short g 0 z) (bring (biasQ G)) + eval (short g 0 z) (bring (slopeQ G)) *
      dX (short g 0 z 0) = 0 := by
  rw [bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
      ((bias_cap (show (3:Fin 4) ≠ 1 by decide) G).trans hb.le)),
    bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
    speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
  ring
end Iris71.Geo.Quill
end
end

/- AtlasQuillSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem capture (hv : degreeOf 1 G = 1) :
    ∃ H : Law, H ∣ G ∧ Irreducible H ∧ degreeOf 1 H = 1 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hv
  | h₂ c hc =>
    obtain ⟨q,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hc
    rw [he,degreeOf_C] at hv
    contradiction
  | h₃ f q hf hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hf] at hv
    by_cases he : degreeOf 1 q = 1
    · exact ⟨q,dvd_mul_right ..,hq.irreducible,he⟩
    obtain ⟨H,hd,hi,hv⟩ := ih (by omega)
    exact ⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar (q : Input r g Γ B₁ V₁ J a s) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7) (hc : Counts g Δ G) :
    Δ.card ≤ 550000000000 := by
  have he : Quartz71.seedDegree G ≤ 14914945356 := by
    unfold Quartz71.seedDegree Soft.Twist.p
    omega
  have ht := q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
  omega
theorem active (q : Input r g Γ B₁ V₁ J a s) (pk : Geo.Packet g s Γ h) (hh : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 1)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) (hc : Counts g Δ G) :
    Δ.card ≤ 225000000000000 := by
  let A := Δ.filter (fun z => eval (Quartz71.point g z) (slopeQ G) = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz71.point g z) (slopeQ G) = 0)
  have hm : degreeOf 3 (slopeQ G) = 0 := Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
  have ht : A.card ≤ 550000000000 :=
    scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
      ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz => (mem_filter.mp hz).2)
  have hU : U.card ≤ 224100000000000 := by
    refine cost pk hh ((filter_subset ..).trans hs)
      (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
      (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
        (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
      (fun z hz => solve hv hb (hc z (mem_filter.mp hz).1)) ?_
    intro z hz
    rw [bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
    exact (mem_filter.mp hz).2
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Quill
end
end

/- AtlasFold71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι] (E : (Fin 3 ⊕ ι) ≃ σ)
variable {D w m : ℕ} {A : ι → ℕ}
def foldWord (x y z : ℕ) (a : ι → ℕ) :=
  if z ≤ x then (true,packExp E x y z a) else (false,packExp E z y x a)
def foldMap (e : box E D w A) :
    Bool × ↥(box E (D+1) (2*((D+1)/2)) A) := by
  let a := fun i => e.val (seedSlot E i)
  let x := e.val (xSlot E 0)
  let y := e.val (xSlot E 1)
  let z := e.val (xSlot E 2)
  have hh : x+y+z ≤ D := e.property.1
  have hs : ∀ i, a i ≤ A i := e.property.2.2
  by_cases h : z ≤ x
  · exact ⟨true,packExp E x y z a,by
      simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed]
      change x+y+z ≤ D+1 ∧ y+2*z ≤ _ ∧ ∀ i, a i ≤ A i
      exact ⟨by omega, by omega,hs⟩⟩
  exact ⟨false,packExp E z y x a,by
    simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed]
    change z+y+x ≤ D+1 ∧ y+2*x ≤ _ ∧ ∀ i, a i ≤ A i
    exact ⟨by omega, by omega,hs⟩⟩
def unfoldWord (b : Bool × ↥(box E (D+1) (2*((D+1)/2)) A)) : σ →₀ ℕ :=
  let v := b.2.val
  if b.1 then v else packExp E (v (xSlot E 2)) (v (xSlot E 1)) (v (xSlot E 0))
    (fun i => v (seedSlot E i))
theorem unfold_fold (e : box E D w A) : unfoldWord E (foldMap E e) = e.val := by
  apply exp_ext E
  · intro i
    unfold foldMap
    dsimp only
    split <;> fin_cases i <;> simp [unfoldWord]
  intro i
  unfold foldMap
  dsimp only
  split <;> simp [unfoldWord]
def jetSlots (D w : ℕ) : ℕ :=
  let j := (w+1)/2
  let k := (D+1)/2
  if 2*j ≤ D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)
theorem fold_rank (K : Type) [Field K] (D w : ℕ) (A : ι → ℕ) :
    finrank K (boxSpace E K D w A) ≤ jetSlots D w * ∏ i, (A i+1) := by
  let j := (w+1)/2
  let k := (D+1)/2
  change _ ≤ (if 2*j ≤ D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)) * _
  split
  next h =>
    rw [← box_rank_one (K:=K) E h]
    have := finite_boxSpace E K h A
    apply Submodule.finrank_mono
    apply restrictSupport_mono
    exact fun e he => ⟨he.1,he.2.1.trans (by unfold j;omega),he.2.2⟩
  next =>
    have hk : 2*k ≤ D+1 := by unfold k;omega
    letI := Fintype.ofEquiv _ (boxEquiv E hk A).symm
    have hinj : Function.Injective (foldMap E (D:=D) (w:=w) (A:=A)) := by
      intro a b hab
      have hh := congrArg (unfoldWord E) hab
      rw [unfold_fold,unfold_fold] at hh
      exact Subtype.ext hh
    letI := Fintype.ofInjective _ hinj
    have hh := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod,Fintype.card_bool,box_card E hk] at hh
    unfold boxSpace
    rw [finrank_eq_card_basis (basisRestrictSupport K _)]
    simpa only [mul_assoc] using hh
end Atlas71.Multi
end
end

/- AtlasBin71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
def Heavy (H : R) (u v α β : ℕ) : Prop :=
  u ≤ wt (jetF slots) H ∧ v ≤ wt (idxF slots) H ∧
  α ≤ wt (seedF slots 0) H ∧ β ≤ wt (seedF slots 1) H
def fits (u v α β n : ℕ) :=
  n*u ≤ 88021 ∧ n*v ≤ 28892 ∧ n*α ≤ 3611999 ∧ n*β ≤ 277199
instance (u v α β n : ℕ) : Decidable (fits u v α β n) := by unfold fits;infer_instance
def room (u v α β n : ℕ) : ℕ :=
  jetSlots (88021-n*u) (28892-n*v) * ((3611999-n*α+1)*(277199-n*β+1))
theorem Heavy.lower (hh : Heavy H u v α β) (hn : H ≠ 0) (n : ℕ) :
    n*u ≤ wt (jetF slots) (H^n) ∧ n*v ≤ wt (idxF slots) (H^n) ∧
    ∀ i, n*(![α,β] i) ≤ wt (seedF slots i) (H^n) := by
  rw [wt_pow (jetF_add slots) hn,wt_pow (idxF_add slots) hn]
  refine ⟨Nat.mul_le_mul_left _ hh.1,Nat.mul_le_mul_left _ hh.2.1,?_⟩
  intro i
  rw [wt_pow (seedF_add slots i) hn]
  apply Nat.mul_le_mul_left
  fin_cases i
  · exact hh.2.2.1
  exact hh.2.2.2
theorem Heavy.priced (hh : Heavy H u v α β) (hn : H ≠ 0)
    (hs : V ≤ boxSpace slots Ω 88021 28892 limits)
    (hd : ∀ f ∈ V, H^n ∣ f) (hv : V ≠ ⊥) :
    fits u v α β n ∧ finrank Ω V ≤ room u v α β n := by
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨hx,hy,hz⟩ := (box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
  obtain ⟨hd₁,hd₂,hd₃⟩ := hh.lower hn n
  refine ⟨⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
  let A₀ := fun i => limits i - n * (![α,β] i)
  let W := boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
  have hw : Module.Finite Ω W := (box_good slots Ω _ _ A₀).2
  have le : V ≤ W.map (LinearMap.mulLeft Ω (H^n)) := by
    intro p hp
    obtain ⟨q,rfl⟩ := hd p hp
    have hq := (shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
    exact ⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
      (fun i => Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
  refine (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
  have ht := fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
  rw [Fin.prod_univ_two] at ht
  exact ht
end DivisorBox
end Iris71.Geo
end
end

/- AtlasBinCheck71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open Iris71.Certificate (sumN)
def clipRoom (a x : ℕ) := min (a*denominator) (6144*x)
def ticket (a b w v : ℕ) : Prop :=
  100000000*w*v < 1024*b*3*88024*denominator
instance (a b w v : ℕ) : Decidable (ticket a b w v) := by unfold ticket; infer_instance
def Tariff (a b : ℕ) := (a = 1024 ∧ b = 6283000) ∨ (a = 776 ∧ b = 6171249) ∨ (a = 638 ∧ b = 5782479)
def Cheap (w u v α β : ℕ) : Prop :=
  ∃ m : ℕ, ¬ fits u v α β (m+1) ∧ ∀ a b : ℕ, Tariff a b →
    ticket a b w (sumN m (fun i => clipRoom a (room u v α β (i+1))))
set_option maxRecDepth 90000
set_option maxHeartbeats 32000000
/-- A rectangular bound for all the jet dimensions with first argument
in [d₀,d₁] and second argument in [v₀,v₁].  At a transition of the
folded formula we take the larger of the two endpoint bounds. -/
def jetCeiling (d₀ d₁ v₀ v₁ : ℕ) : ℕ :=
  let j₀ := (v₀+1)/2
  let j₁ := (v₁+1)/2
  let k₀ := (d₀+1)/2
  let k₁ := (d₁+1)/2
  let a := (j₁+1)^2*(d₁-j₀+1)
  let b := 2*(k₁+1)^2*(d₁+1-k₀+1)
  if 2*j₁ ≤ d₀ then a else if d₁ < 2*j₀ then b else max a b

theorem jetSlots_bound {d₀ d₁ v₀ v₁ D V : ℕ}
    (h₀ : d₀ ≤ D) (h₁ : D ≤ d₁) (h₂ : v₀ ≤ V) (h₃ : V ≤ v₁) :
    jetSlots D V ≤ jetCeiling d₀ d₁ v₀ v₁ := by
  simp only [jetSlots,jetCeiling]
  split
  · have ha : ((V+1)/2+1)^2*(D-(V+1)/2+1) ≤ ((v₁+1)/2+1)^2*(d₁-(v₀+1)/2+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    split
    · exact ha
    split
    · omega
    · exact ha.trans (le_max_left _ _)
  · have hb : 2*((D+1)/2+1)^2*(D+1-(D+1)/2+1) ≤
        2*((d₁+1)/2+1)^2*(d₁+1-(d₀+1)/2+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
    split
    · omega
    split
    · exact hb
    · exact hb.trans (le_max_right _ _)

def roomCeiling (u v α β l r : ℕ) :=
  jetCeiling (88021-r*u) (88021-l*u) (28892-r*v) (28892-l*v) *
    ((3611999-l*α+1)*(277199-l*β+1))

theorem room_bound {l r n : ℕ} (hl : l ≤ n) (hr : n ≤ r) :
    room u v α β n ≤ roomCeiling u v α β l r := by
  apply Nat.mul_le_mul
  · exact jetSlots_bound
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
  exact Nat.mul_le_mul
    (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
    (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))

theorem batch_bound (a n k : ℕ) :
    sumN (n*k) (fun i => clipRoom a (room u v α β (i+1))) ≤
    sumN n (fun i => k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k))) := by
  rw [Iris71.Certificate.sumN_eq,Iris71.Certificate.sumN_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ]
    apply Nat.add_le_add ih
    exact (sum_le_sum (g:=fun _ => clipRoom a (roomCeiling u v α β (n*k+1) (n*k+k)))
      (s:=range k) fun i hi => min_le_min le_rfl (Nat.mul_le_mul_left _ (room_bound (by omega)
        (by have := mem_range.mp hi; omega)))).trans (by simp)

def batchRoom (a u v α β n k : ℕ) :=
  sumN n (fun i => k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k)))
theorem Cheap.batch {w : ℕ} (n k : ℕ) (he : ¬ fits u v α β (n*k+1))
    (hs : ticket 1024 6283000 w (batchRoom 1024 u v α β n k) ∧
          ticket 776 6171249 w (batchRoom 776 u v α β n k) ∧
          ticket 638 5782479 w (batchRoom 638 u v α β n k)) : Cheap w u v α β := by
  refine ⟨n*k,he,fun a b hab => ?_⟩
  have h : ticket a b w (batchRoom a u v α β n k) := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs.1
    · exact hs.2.1
    exact hs.2.2
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (batch_bound a n k)) h
theorem price51_0 : Cheap 51 120 0 0 0 := by
  exact Cheap.batch 74 10 (by decide +kernel) (by decide +kernel)
theorem price51_1 : Cheap 51 99 12 0 0 := by
  exact Cheap.batch 99 9 (by decide +kernel) (by decide +kernel)
theorem price51_2 : Cheap 51 88 17 0 0 := by
  exact Cheap.batch 84 12 (by decide +kernel) (by decide +kernel)
theorem price51_3 : Cheap 51 82 19 0 0 := by
  exact Cheap.batch 98 11 (by decide +kernel) (by decide +kernel)
theorem price51_4 : Cheap 51 79 20 0 0 := by
  exact Cheap.batch 93 12 (by decide +kernel) (by decide +kernel)
theorem price51_5 : Cheap 51 76 21 0 0 := by
  exact Cheap.batch 90 13 (by decide +kernel) (by decide +kernel)
theorem price51_6 : Cheap 51 72 22 0 0 := by
  exact Cheap.batch 94 13 (by decide +kernel) (by decide +kernel)
theorem price51_7 : Cheap 51 67 23 0 0 := by
  exact Cheap.batch 105 12 (by decide +kernel) (by decide +kernel)
theorem price51_8 : Cheap 51 62 24 0 0 := by
  exact Cheap.batch 101 12 (by decide +kernel) (by decide +kernel)
theorem price51_9 : Cheap 51 56 25 0 0 := by
  exact Cheap.batch 97 12 (by decide +kernel) (by decide +kernel)
theorem price51_10 : Cheap 51 49 26 0 0 := by
  exact Cheap.batch 101 11 (by decide +kernel) (by decide +kernel)
theorem price51_11 : Cheap 51 34 28 0 0 := by
  exact Cheap.batch 94 11 (by decide +kernel) (by decide +kernel)
theorem price51_12 : Cheap 51 6 31 0 0 := by
  exact Cheap.batch 85 11 (by decide +kernel) (by decide +kernel)
theorem price51_13 : Cheap 51 0 32 0 0 := by
  exact Cheap.batch 51 18 (by decide +kernel) (by decide +kernel)
theorem price3_0 : Cheap 3 6 1 0 0 := by
  exact Cheap.batch 18 832 (by decide +kernel) (by decide +kernel)
theorem price3_1 : Cheap 3 4 1 0 8 := by
  exact Cheap.batch 116 191 (by decide +kernel) (by decide +kernel)
theorem price3_2 : Cheap 3 0 2 0 0 := by
  exact Cheap.batch 18 844 (by decide +kernel) (by decide +kernel)
theorem price3_3 : Cheap 3 7 0 0 0 := by
  exact Cheap.batch 130 97 (by decide +kernel) (by decide +kernel)
theorem price3_4 : Cheap 3 0 0 0 31 := by
  exact Cheap.batch 5 2011 (by decide +kernel) (by decide +kernel)
theorem price3_5 : Cheap 3 0 0 35001 0 := by
  exact Cheap.batch 1 103 (by decide +kernel) (by decide +kernel)
theorem price3_6 : Cheap 3 5 1 0 1 := by
  exact Cheap.batch 140 126 (by decide +kernel) (by decide +kernel)
theorem price3_7 : Cheap 3 4 1 326 0 := by
  exact Cheap.batch 4 3319 (by decide +kernel) (by decide +kernel)
end DivisorBox
end Iris71.Geo
end
end

/- AtlasBinsTotal71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
variable {w h : ℕ}
open Iris71.Certificate (sumN sumN_eq)
theorem icount (rows : Layers μ) (a : ℕ) (m L₀ W : ℕ) (cap : ℕ → ℚ)
    (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i < rows.n, L₀+m*W ≤ i → rows.R i ≤ 0)
    (hb : ∀ j < m, ∀ i < rows.n, L₀+j*W ≤ i → min (a:ℚ) (1024*rows.R i) ≤ cap j) :
    (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) ≤ a*(L₀:ℚ) + (W:ℚ)*∑ j ∈ range m, cap j := by
  let f := fun i => if i < rows.n then min (a:ℚ) (1024*rows.R i) else 0
  have first : ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i) ≤ ∑ i ∈ range (L₀+m*W), f i := by
    rw [show (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) = ∑ i ∈ range rows.n, f i from
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp hi)).symm)]
    rcases le_total rows.n (L₀+m*W) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro i _ hi
      simp [f,mt mem_range.mpr hi]
    have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => -f i) (range_mono h) (by
      intro i hi hi'
      rw [neg_nonneg,show f i = min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using hs
  have aux (k : ℕ) (hk : k ≤ m) :
      ∑ i ∈ range (L₀+k*W), f i ≤ a*(L₀:ℚ)+(W:ℚ)*∑ j ∈ range k, cap j := by
    induction k with
    | zero =>
      simp only [zero_mul,add_zero,sum_range_zero,mul_zero]
      calc
        _ ≤ ∑ _ ∈ range L₀, (a:ℚ) := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact min_le_left _ _
          exact Nat.cast_nonneg _
        _ = _ := by simp [mul_comm]
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,← add_assoc]
      refine add_le_add (ih (by omega)) ?_
      calc
        _ ≤ ∑ _ ∈ range W, cap k := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
          exact hc _
        _ = _ := by simp
  exact first.trans (aux m le_rfl)
def RankPay (x : ℕ) : ℚ := 6*(x:ℚ)/denominator
def Reserve (rows : Layers μ) (z : ℚ) : Prop :=
  z < μ ∧ ∃ a b, Tariff a b ∧
    ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤
    ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)
theorem reserve_full (rows : Layers μ) (hm : z+6283/100000 ≤ μ) : Reserve rows z := by
  refine ⟨by linarith only [hm],1024,6283000,Or.inl ⟨rfl,rfl⟩,?_⟩
  have he (i : ℕ) (hi : i ∈ range rows.n) : min ((1024:ℕ):ℚ) (1024*rows.R i) = 1024*rows.R i :=
    min_eq_right (by push_cast; linarith only [rows.upper i (mem_range.mp hi)])
  rw [sum_congr rfl he,← mul_sum]
  push_cast
  linarith only [rows.total,mul_le_mul_of_nonneg_right hm rows.pos.le]
theorem Cheap.contra (ht : Cheap w u v α β) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hz : 0 ≤ z) (hm : Reserve rows z)
    (hb : ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
      z*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
      fits u v α β (j+1) ∧ rows.R i ≤ RankPay (room u v α β (j+1))) : False := by
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨_,a,b,hab,ht⟩ := hm
  let cost := fun j => clipRoom a (room u v α β (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => hf (step m i hi hr hx).1) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold RankPay at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipRoom
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasForce71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
def Force (N : Net Ω (Fin 5)) (t : ℚ) (D : ℕ) (F : R) : Prop :=
  F ≠ 0 ∧ ∀ i ≤ N.T, ∀ j : ℕ, t+(j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f
variable {D : ℕ} {t : ℚ}
theorem Force.heavy (hf : Force N t D H) (hd : D ≤ b₀*(w*h))
    (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀) (sa : Pattern U₁ h rows)
    (sn : N = sc.net g w₀ Γ)
    (hz : 0 ≤ z) (hm : Reserve rows z) (hx : t ≤ z*unitC (3*h*b₀))
    (ht : Cheap w u v α β) : ¬Heavy H u v α β := by
  intro hh
  subst N
  refine ht.contra (show 0 < h by have := sc.low; omega) sa.weight hz hm ?_
  intro i hi hr j hj
  rw [sa.num] at hi
  have hd₁ : (j:ℚ)*D ≤ j*(b₀*(w*h:ℕ):ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hd₂ : t+(j:ℚ)*D < (↑(b₀*(i+1):ℕ):ℚ) := by
    refine (add_le_add hx hd₁).trans_lt ?_
    rw [sa.weight] at hj
    have hh' := mul_lt_mul_of_pos_left hj (show 0 < (b₀:ℚ) by exact_mod_cast sc.pos)
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have ht₁ : b₀*(i+1) ≤ (sc.net g w₀ Γ).T := Nat.mul_le_mul_left b₀ hi
  have hrank := s₀.rank_at sc hi
  rw [sa.rank,levelRank] at hr ⊢
  have hn : (sc.net g w₀ Γ).V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hrank
    rw [Nat.eq_zero_of_le_zero hrank,Nat.cast_zero,mul_zero,zero_div] at hr
    exact lt_irrefl _ hr
  obtain ⟨he,hb⟩ := hh.priced hf.1 (sc.box _ _ _ _) (hf.2 _ ht₁ j hd₂) hn
  exact ⟨he,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hrank.trans hb)) (by norm_num)) (Nat.cast_nonneg _)⟩
end DivisorBox
end Iris71.Geo
end
end

/- AtlasPowerForced71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
theorem prime_power (hp : P.IsPrime) (hF : Prime F) (he : P = Ideal.span {F})
    (ho : van N P F ≤ D) (hH : H ≠ 0)
    (hn : n*D < van N P H) : F^(n+1) ∣ H := by
  induction n generalizing H with
  | zero =>
    rw [zero_mul] at hn
    rw [pow_one,← Ideal.mem_span_singleton,← he]
    exact (van_pos N hp hH).mp hn
  | succ n ih =>
    have hi := (van_pos N hp hH).mp (Nat.zero_lt_of_lt hn)
    rw [he,Ideal.mem_span_singleton] at hi
    obtain ⟨q,rfl⟩ := hi
    have hq := right_ne_zero_of_mul hH
    rw [Nat.succ_mul,van_mul N P hF.ne_zero hq] at hn
    rw [pow_succ']
    exact mul_dvd_mul_left F (ih hq (by omega))
theorem force_one (hv : N.Valid p7000) (hp : P.IsPrime) (hF : Prime F)
    (he : P = Ideal.span {F}) (hb : (N.top P:ℚ) ≤ t)
    (hd : ∃ i, pderiv i F ≠ 0 ∧ N.w i ≤ D) : Force N t D F := by
  obtain ⟨i,hi,hw⟩ := hd
  have ho : van N P F ≤ D := by
    by_contra! hn
    have hm := (van_pos N hp hi).mp
      ((Nat.sub_pos_of_lt (hw.trans_lt hn)).trans_le (van_partial N hp hF.ne_zero hi))
    rw [he,Ideal.mem_span_singleton] at hm
    exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hm hi)
  refine ⟨hF.ne_zero,?_⟩
  intro j hj n hn f hf
  by_cases h₀ : f = 0
  · rw [h₀];exact dvd_zero _
  apply prime_power hp hF he ho h₀
  have hc : N.top P+n*D < j := by
    exact_mod_cast (add_le_add_left hb _).trans_lt hn
  have hd' : j - N.top P ≤ van N P f := by
    letI := hp
    letI := through_char Ω (FractionRing (R ⧸ P)) p7000
    rw [van_eq N hp,orderAt_iff h₀]
    have hh := N.order (geomPoint P) hv hj hf
    rwa [ker_geomPoint] at hh
  exact Nat.lt_of_lt_of_le (by omega) hd'
structure Roots (A₀ : Finset (Ideal R)) (φ : Ideal R → R) : Prop where
  prime : ∀ P ∈ A₀, Prime (φ P)
  span : ∀ P ∈ A₀, P = Ideal.span {φ P}
theorem Roots.prod_ne (hs : Roots A₀ φ) : (∏ P ∈ A₀, φ P) ≠ 0 :=
  prod_ne_zero_iff.mpr fun P hP => (hs.prime P hP).ne_zero
theorem Roots.force (hs : Roots A₀ φ) (hh : ∀ P ∈ A₀, Force N t D (φ P)) :
    Force N t D (∏ P ∈ A₀, φ P) := by
  refine ⟨hs.prod_ne,?_⟩
  intro i hi j hj f hf
  rw [← prod_pow]
  refine prod_dvd_of_isRelPrime ?_ fun P hP => (hh _ hP).2 _ hi _ hj f hf
  intro P hP Q hQ hn
  apply IsRelPrime.pow
  apply (hs.prime P hP).irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  have ha := ((hs.prime Q hQ).irreducible.dvd_iff.mp hd).resolve_left (hs.prime P hP).not_isUnit
  exact hn ((hs.span P hP).trans ((Ideal.span_singleton_eq_span_singleton.mpr ha.symm).trans
    (hs.span Q hQ).symm))
end DivisorBox
end Iris71.Geo
end
end

/- AtlasTight71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
structure Tight (N : Net Ω (Fin 5)) (t : ℚ) (G C : ℕ) : Prop where
  weights : Weigh N G C
  rich : ∃ i ≤ N.T, t < (i:ℚ) ∧ ∃ f ∈ N.V i, f ≠ 0 ∧ SmallFactor f
  forbid : ∀ {H u v α β}, Force N t C H → Cheap 3 u v α β → ¬ Heavy H u v α β
  reserve : ∀ {H u v α β}, Force N t G H → Cheap 51 u v α β → ¬ Heavy H u v α β
theorem tight (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀) (sa : Pattern U₁ h rows)
    (hz : 0 ≤ z) (hm : Reserve rows z) (hw : 3*a₀ ≤ b₀*51) :
    Tight (sc.net g w₀ Γ) (z*unitC (3*h*b₀)) (3*h*a₀) (3*h*b₀) := by
  let L := sc.net g w₀ Γ
  have hh : 0 < h := by have := sc.low;omega
  refine ⟨sc.weigh _ _ _,?_,?_,?_⟩
  · have hl : rows.Width (strip 1 0) (L.top ⊥/unitC (3*h*b₀)) := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) sc.factor_pos.le,?_⟩
      intro i hi hr
      rw [strip,Nat.cast_zero,zero_div,sa.rank,levelRank] at hr
      rw [← sc.level sa i]
      apply div_le_div_of_nonneg_right _ sc.factor_pos.le
      apply Nat.cast_le.mpr
      by_contra! hsmall
      rw [sa.num] at hi
      have he : L.V (b₀*(i+1)) = ⊥ :=
        bot_unique fun _ hf => by
          have hh := L.vanish (Nat.mul_le_mul_left b₀ hi) hsmall hf
          rw [Submodule.mem_bot];exact hh
      have hb : drop U₁ h i ≤ finrank Ω (L.V (b₀*(i+1))) := s₀.rank_at sc hi
      rw [he,finrank_bot] at hb
      rw [Nat.eq_zero_of_le_zero hb,Nat.cast_zero,mul_zero,zero_div] at hr
      exact lt_irrefl _ hr
    have bound : μ ≤ L.top ⊥/unitC (3*h*b₀) := by
      simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => L.top ⊥/unitC (3*h*b₀))
        (fun i hi => by have : i=0 := by omega
                        subst i;exact hl)
    obtain ⟨f,hf,hn⟩ := L.attain (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
    exact ⟨L.top ⊥,L.top_le _,(lt_div_iff₀ sc.factor_pos).mp (by linarith only [bound,hm.1]),
      f,hf,by simpa using hn,sc.box _ _ _ _ hf⟩
  · intro H u v α β hf hc
    exact hf.heavy (by rw [mul_comm (3*h)]) s₀ sc sa rfl hz hm le_rfl hc
  intro H u v α β hf hc
  exact hf.heavy (by nlinarith only [Nat.mul_le_mul_right h hw]) s₀ sc sa rfl hz hm le_rfl hc
theorem Tight.cheap_static (th : Tight N t G C) (hf : Force N t G F) :
    staticFee slots F < 93/10 := by
  have cut0 := th.reserve hf price51_0
  have cut1 := th.reserve hf price51_1
  have cut2 := th.reserve hf price51_2
  have cut3 := th.reserve hf price51_3
  have cut4 := th.reserve hf price51_4
  have cut5 := th.reserve hf price51_5
  have cut6 := th.reserve hf price51_6
  have cut7 := th.reserve hf price51_7
  have cut8 := th.reserve hf price51_8
  have cut9 := th.reserve hf price51_9
  have cut10 := th.reserve hf price51_10
  have cut11 := th.reserve hf price51_11
  have cut12 := th.reserve hf price51_12
  have cut13 := th.reserve hf price51_13
  rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
  suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 93*88024^2 by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast this
  unfold jetCoef
  unfold Heavy at *
  norm_num
  omega
structure Slim (F : R) : Prop where
  x : wt (jetF slots) F ≤ 8
  y : wt (idxF slots) F ≤ 2
  second : 1 < wt (idxF slots) F → (wt (jetF slots) F ≤ 1 ∧
    wt (seedF slots 0) F + 11 * wt (seedF slots 1) F ≤ 64) ∨
    (wt (jetF slots) F ≤ 2 ∧ wt (seedF slots 0) F ≤ 20 ∧ wt (seedF slots 1) F = 0)
  a : wt (seedF slots 0) F ≤ 35000
  b : wt (seedF slots 1) F ≤ 30
  rate : 0 < wt (idxF slots) F → wt (jetF slots) F ≤ 3 ∨
    (wt (jetF slots) F ≤ 5 ∧ wt (seedF slots 1) F ≤ 7 ∧ wt (seedF slots 0) F ≤ 325 ∧
      (4 < wt (jetF slots) F → wt (seedF slots 1) F = 0))
theorem Tight.moving (th : Tight N t G C) (hf : Force N t C F) : Slim F := by
  have h₀ := th.forbid hf price3_0
  have h₁ := th.forbid hf price3_1
  have h₂ := th.forbid hf price3_2
  have h₃ := th.forbid hf price3_3
  have h₄ := th.forbid hf price3_4
  have h₅ := th.forbid hf price3_5
  have h₆ := th.forbid hf price3_6
  have h₇ := th.forbid hf price3_7
  unfold Heavy at *
  constructor <;> omega
end DivisorBox
end Iris71.Geo
end
end

/- AtlasEarly71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
def Early (N : Net Ω (Fin 5)) (t : ℚ) (P : Ideal R) :=
  P.IsPrime ∧ dim P = 4 ∧ (N.top P:ℚ) ≤ t
theorem Early.obtain (he : Early N t P) : ∃ F : R, Prime F ∧ P = Ideal.span {F} := by
  have hh : P ≠ ⊥ := by
    intro h
    have hd := he.2.1
    rw [h,dim_zero_ideal,Fintype.card_fin] at hd
    contradiction
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  obtain ⟨f,hf,hp,_⟩ := prime_incident he.1 hx' hx
  refine ⟨f,hp,(prime_eq_of_dim (Ideal.isPrime_span_singleton_of_prime hp) he.1.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ?_).symm⟩
  have ht := (NZ.bot hp.ne_zero).cut_dim (n:=4) (by rw [dim_zero_ideal,Fintype.card_fin])
  rw [bot_sup_eq] at ht
  rw [he.2.1]
  exact ht
theorem early_roots (he : ∀ P ∈ A₀, Early N t P) : ∃ φ, Roots A₀ φ := by
  have ht (P : Ideal R) : ∃ F : R, P ∈ A₀ → Prime F ∧ P = Ideal.span {F} := by
    by_cases hp : P ∈ A₀
    · obtain ⟨F,hF,h⟩ := (he P hp).obtain
      exact ⟨F,fun _ => ⟨hF,h⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose φ hp using ht
  exact ⟨φ,fun P hP => (hp P hP).1,fun P hP => (hp P hP).2⟩
theorem Early.small (he : Early N t P) (th : Tight N t G C)
    (h : P = Ideal.span {F}) : SmallFactor F := by
  obtain ⟨i,hi,hb,f,hf,hn,hs⟩ := th.rich
  have hm := N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
  rw [h,Ideal.mem_span_singleton] at hm
  exact factorBox hm hn hs
theorem Roots.sub {A₁ : Finset (Ideal R)} (hs : Roots A₀ φ) (h : A₁ ⊆ A₀) : Roots A₁ φ :=
  ⟨fun P hP => hs.prime P (h hP),fun P hP => hs.span P (h hP)⟩
theorem Roots.stationary (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C) :
    staticFee slots (∏ P ∈ A₀, φ P) < 93/10 := by
  apply th.cheap_static
  apply hs.force
  intro P hP
  have hp := hs.prime P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi⟩ := factor_deriv (hl.small th hx) hp
  exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem Roots.travel (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) : Slim (∏ P ∈ A₀, φ P) := by
  apply th.moving
  apply hs.force
  intro P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi,hw⟩ := moving_deriv th.weights (hl.small th hx) (hm _ hP)
  exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem Roots.total (hs : Roots A₀ φ) :
    staticFee slots (∏ P ∈ A₀, φ P) = ∑ P ∈ A₀, staticFee slots (φ P) := by
  induction A₀ using Finset.induction_on with
  | empty =>
    simp [staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF]
  | @insert a s ha ih =>
    have hr := hs.sub (subset_insert a s)
    have hn := (hs.prime a (mem_insert_self _ _)).ne_zero
    rw [prod_insert ha,sum_insert ha,← ih hr]
    simp only [staticFee,area_formula,wt,
      sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,Nat.cast_add]
    ring
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDirectCost71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
def allowance (x y : ℚ) := 588000000000*x+56000000000*y
theorem allowance_nn {y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ allowance x y := by unfold allowance;positivity
theorem allowance_sum (ha : (∑ i ∈ U₀, w i) ≤ 1496) (hb : (∑ i ∈ U₀, t i) ≤ 1496) :
    (∑ i ∈ U₀, allowance (w i) (t i)) ≤ 964/1000*Census.scale := by
  simp only [allowance,sum_add_distrib,← mul_sum,Census.scale]
  linarith only [ha,hb]
theorem direct_limit (q : Charged c ρ) (hh : ρ.H ≤ 1500) (hj : ρ.J ≤ 1500) :
    debit ρ ≤ allowance ρ.H ρ.J := by
  have hn := q.degree
  have hi : 0 ≤ ρ.I := mul_nonneg (mul_pos (by norm_num) Dual.B_pos).le (sub_nonneg.mpr q.front)
  have hr : 0 ≤ ρ.R := mul_nonneg (mul_pos (by norm_num) Dual.A_pos).le (sub_nonneg.mpr q.reverseHalf)
  have hg : ρ.G ≤ 3000 := by linarith only [hh,q.front]
  have hi' : ρ.I ≤ 4*Dual.B*1500 :=
    mul_le_mul_of_nonneg_left (by linarith only [hh,hn]) (mul_pos (by norm_num) Dual.B_pos).le
  have hr' : ρ.R ≤ 4*Dual.A*1500 :=
    mul_le_mul_of_nonneg_left (by linarith only [hj,hn]) (mul_pos (by norm_num) Dual.A_pos).le
  have hx := mul_le_mul_of_nonneg_right hg hn
  have hy := mul_le_mul_of_nonneg_right hi' hi
  have hz := mul_le_mul_of_nonneg_right hr' hr
  -- The same degree contributes to the quadratic term and decreases I.
  have hI : ρ.I = 4*Dual.B*(ρ.H-ρ.G/2) := rfl
  have hJ : ρ.R ≤ 4*Dual.A*ρ.J :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hn (by norm_num))) (mul_pos (by norm_num) Dual.A_pos).le
  norm_num [debit,allowance,Link.c,Plane.a,θ,Census.p,Dual.A,Dual.B] at hx hy hz hI hJ ⊢
  linarith only [hx,hy,hz,hI,hJ,q.front,q.height,q.reverse,hn]
def ParentPrices (c : Phase) (D₁ : Catalog) (E : ℚ)
    (g : Decoders) (w₀ : K) (Γ : Finset K) (h : ℕ) : Prop :=
  ∀ {P axis ρ Γ'} {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve},
    Host c E P axis ρ g w₀ Γ Γ' h I D sh cv →
    ρ.N*Census.scale + debit ρ ≤ Γ'.card → Outcome c D₁ P ρ
end Iris71.Geo
end
end
end UnitSky056

section UnitSky057
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasConcave71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
omit [Infinite F] in
theorem LayerData.after (p : LayerData e lim D n R d) (he : 0 < v₀)
    (hl : j+1 ≤ n) (h : ratio d (j+1) < v₀ * ratio d j) :
    ∀ k, j ≤ k → k+1 ≤ n → ratio d (k+1) < v₀ * ratio d k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => h
  | succ k hk ih =>
    intro hk'
    have h₁ : 0 < ratio d k := div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
      (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
    have h₂ : 0 < ratio d (k+1) := div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
      (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
    apply lt_of_mul_lt_mul_left _ h₁.le
    exact lt_of_le_of_lt (p.hodge k hk') (by
      linarith only [mul_lt_mul_of_pos_right (ih (by omega)) h₂])
omit [Infinite F] in
theorem LayerData.interpolate (p : LayerData e lim D n R d) (he : 0 ≤ v₀) (hv : v₀^n ≤ R)
    (i : ℕ) (hi : i ≤ n) : v₀^i ≤ ratio d i := by
  induction i with
  | zero => rw [pow_zero,p.unit]
  | succ j ih =>
    by_contra! hc
    have he' : 0 < v₀ := by
      rcases he.eq_or_lt with h|h
      · rw [← h,zero_pow (by omega : j+1 ≠ 0)] at hc
        exact False.elim (hc.not_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      exact h
    have hj := ih (by omega)
    have ht := p.after he' hi (lt_of_lt_of_le hc (by rw [pow_succ'];gcongr))
    have h : ∀ l, j+1 ≤ l → l ≤ n → ratio d l < v₀^l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => hc
      | succ l hl ih =>
        intro hn
        rw [pow_succ']
        exact (ht l (by omega) hn).trans (mul_lt_mul_of_pos_left (ih (by omega)) he')
    exact (h n hi le_rfl).not_ge (hv.trans p.bound)
def dropScale (y : ℚ) (j : ℕ) := y^(4-j)
theorem Factors.drop (hy : 0 ≤ x) : Factors 5 (dropScale x) (dropScale x) :=
  ⟨by simp [dropScale],fun _ _ => pow_nonneg hy _,fun _ _ => pow_nonneg hy _⟩
theorem Balance.drop (ha : x₀ < a) (hb : x₀ ≤ b₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale ((b₀-x₀)/(a-x₀))) (dropScale ((b₀-x₀)/(a-x₀))) := by
  refine ⟨ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub ((min_le_right _ _).trans (hq j hj hl hh)) le_rfl)
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le) _)
end Atlas71.Multi
end
end

/- AtlasLeak71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
def shortSeries (s : ℚ) := 1+s+s^2+s^3+s^4
theorem shortSeries_bound (hx : 0 ≤ x) (hu : x ≤ 1)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) :
    (1-x*v₀)*((1-v₀)*shortSeries (x*v₀)) ≤ 1-v₀ := by
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
  rw [shortSeries,show (1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4) = 1-(x*v₀)^5 by ring]
  exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem LayerData.leak (p : LayerData e lim D 5 R d) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀^5 ≤ R) :
    (1-x*v₀) * stream (dropScale x) 5 (ratio d) ≤ 1-v₀ := by
  have h := p.interpolate hv hr
  have h₀ := sub_nonneg.mpr hu
  apply le_trans _ (shortSeries_bound hx hu hv hw)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_right hx hw).trans hu))
  norm_num [stream,dropScale,shortSeries,p.unit]
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x^2*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ x^3*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ x^4 by positivity)]
theorem leak_layer (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 5 R d)
    (he : (t:ℚ)/Λ = a) (hD : D = paddedBox e F lim)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π D Λ (spaceMass 5 lim) 5 (L i) x₀ (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < 5, k i ≤ j → x₀ ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i 5 ≤ a)
    (hq : ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → low i (j+1) ≤ b₀)
    (ha : x₀ ≤ b₀) (hb : b₀ < a)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀^5 ≤ R) :
    (1-(b₀-x₀)/(a-x₀)*v₀) * (∑ i ∈ U, rise a x₀ (low i) (q i) (k i) 5) ≤ 1-v₀ := by
  subst D
  have hp := sub_pos.mpr (ha.trans_lt hb)
  have hu := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hl : (b₀-x₀)/(a-x₀) ≤ 1 := (div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
  have heq : d 0 = spaceMass 5 lim := p.volume
  have hc := H.sum (z:=fun _ => x₀) (q:=q) (k:=k) (low:=low) ht p.stage he hn
    (by rw [heq];exact hh) hd hy (Factors.drop hu)
    (fun i hi => Balance.drop (ha.trans_lt hb) ha (hq i hi))
  exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl))).trans (p.leak hu hl hv hw hr)
end Atlas71.Multi
end
end

/- AtlasFifth71 -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71 Iris71.Certificate
open scoped Classical
variable {μ z x : ℚ} {rows : Layers μ}
def lowerFifth : ℕ → ℕ := entry 14 0x9c3a70c9c2a7089c1a7049c0a7009bfa6fc9bea6f89bda6f49bca6f09bba6ec9baa6e89b9a6e49b8a6e09b7a6dc9b6a6d89b5a6d49b4a6d09b3a6cc9b2a6c89b1a6c49b0a6c09afa6bc9aea6b89ada6b49aca6b09aba6ac9aaa6a89a9a6a49a8a6a09a7a69c9a6a6979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667699d267299c266e99b266a99a26669992662997e65d996e659995e655994e651993e64d992a648991a644990a64098fa63c98e663798d663398c662f98b662a98a26269892622988261e986e619985e615984e611983a60c982a608981a60498065ff97f65fb97e65f797d25f297c25ee97b25e9979e5e5978e5e1977a5dc976a5d897565d397465cf97365ca97225c697125c196fe5bd96ee5b896da5b496ca5af96b65ab96a65a696925a2968259d966e599965e594964a590963658b96265879612582960257d95ee57995da57495ca56f95b656b95a65669592562957e55d956e558955a554954654f953654a9522545950e54194fa53c94ea53794d653394c252e94ae529949e524948a51f947651b9462516944e511943e50c942a507941650394024fe93ee4f993da4f493ca4ef93b64ea93a24e5938e4e0937a4db93664d793524d2933e4cd932a4c893164c393024be92ee4b992da4b492c64af92b24aa929e4a5928a4a0927649b9262495924e490923a48b9226486921248191fa47c91e647791d247291be46c91aa4679196462918245d916a4589156452914244d912e4489116443910243e90ee43890da43390c242e90ae428909a423908241e906e418905a413904240e902e408901640390023fd8fee3f88fd63f28fc23ed8faa3e88f963e28f7e3dd8f6a3d78f523d28f3e3cc8f263c78f123c18efa3bb8ee63b68ece3b08eb63ab8ea23a58e8a39f8e7239a8e5e3948e4638e8e2e3898e1a3838e0237d8dea3778dd63728dbe36c8da63668d8e3608d7635b8d623558d4a34f8d323498d1a3438d0233d8cea3378cd23318cba32b8ca63268c8e3208c7631a8c5e3148c4630e8c2e3088c163018bfa2fb8be22f58bca2ef8bb22e98b9a2e38b822dd8b6a2d78b522d18b362ca8b1e2c48b062be8aee2b88ad22b18aba2ab8aa22a58a8a29e8a6e2988a562928a3e28b8a222858a0a27f89ee27889d627289ba26b89a2265898625e896e2588952251893a24b891e244890623d88ea23788ce23088b6229889a223887e21c8866215884a20f882e208881220187fa1fa87de1f387c21ed87a61e6878a1df876e1d887521d187361ca871a1c386fe1bc86e21b586c61ae86aa1a7868e1a086721998656191863a18a861e18385fe17c85e217585c616d85aa166858a15f856e15785521508532149851614184f613a84da13284ba12b849e123847e11c8462114844210c842610584060fd83e60f583ca0ee83aa0e6838a0de836a0d6834a0cf832e0c7830e0bf82ee0b782ce0af82ae0a7828e09f826e097824e08f822e087820e07f81ea07681ca06e81aa066818a05e8166055814604d8126045810203c80e203480c202b809e023807e01a805a012803600980160007ff1ff87fcdfef7fadfe67f89fdd7f65fd57f41fcc7f1dfc37ef9fba7ed5fb17eb1fa87e8df9f7e69f967e45f8c7e21f837dfdf7a7dd5f717db1f677d8df5e7d65f557d41f4b7d19f427cf5f387ccdf2f7ca9f257c81f1b7c59f117c35f087c0defe7be5ef47bbdeea7b95ee07b6ded67b45ecc7b1dec27af5eb87acdead7aa1ea37a79e997a51e8e7a25e8479fde7979d1e6f79a5e64797de597951e4f7925e4478f9e3978d1e2e78a5e237879e18784de0d781de0277f1df777c5deb7799de07769dd4773ddc9770ddbd76dddb276b1da67681d9a7651d8e7621d8275f1d7675c1d6a7591d5e7561d527531d4574fdd3974cdd2c7499d207465d137435d067401cf973cdced7399cdf7365cd27331cc572f9cb872c5caa7291c9d7259c8f7221c8271edc7471b5c66717dc587145c4a710dc3b70d1c2d7099c1f705dc107025c016fe9bf26fadbe36f71bd46f35bc56ef5bb66eb9ba66e79b976e3db876dfdb776dbdb676d7db576d39b466cf9b366cb5b256c75b146c31b036bedaf26ba9ae16b61acf6b19abe6ad5aac6a8da9a6a45a8769f9a7569b1a626965a4f6919a3c68cda29687da166831a0267e19ee67919da673d9c566ed9b0669999b664598665ed970659995b654194464e592e648d917643190063d18e963758d163158b962b18a0625188761ed86e6185854611d83a60b581f60498045fdd7e95f6d7cd5ef97b05e897935e117755d997575d1d7385ca17185c216f85b9d6d75b196b55a916925a0566f597564b58e162558495ff57ad5d857115af566958555c155a551152e545d50053a14d052e149f521946c5145436506d3ff4f893c44e993884da13474c993044b812bc4a5d270492121f47d11c7466116844d5100432108e413d00d3f18f7a3c9cecd39a4df935e4ce230a8b37270c000
def rootFifth (j : ℕ) := (lowerFifth j:ℚ)/10000
theorem lower_ok : allN 1024 (fun j => decide
    (lowerFifth j ^ 5 * 1024 ≤ 10000^5*j ∧ lowerFifth j ≤ 10000)) = true := by decide +kernel
theorem lower_sum : 8526957 ≤ sumN 1024 lowerFifth := by decide +kernel
theorem root_lower (j : ℕ) (hj : j < 1024) : (rootFifth j)^5 ≤ strip 1024 j ∧ rootFifth j ≤ 1 := by
  have h := of_decide_eq_true (allN_eq.mp lower_ok _ hj)
  rw [rootFifth,div_pow,strip]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
    exact_mod_cast h.1
  rw [div_le_one (by norm_num)]
  exact_mod_cast h.2
theorem add_divs (f : ℕ → ℚ) (x : ℚ) :
    (∑ j ∈ range 1024, f j / x) = (∑ j ∈ range 1024, f j) / x := by
  simp only [div_eq_mul_inv,sum_mul]
theorem root_total : ∑ j ∈ range 1024, (1-rootFifth j) ≤ 1024*(1673/10000:ℚ) := by
  have hh : (8526957:ℚ) ≤ ∑ j ∈ range 1024, (lowerFifth j:ℚ) := by
    have h := lower_sum
    rw [sumN_eq] at h
    exact_mod_cast h
  simp only [sum_sub_distrib,rootFifth,add_divs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [hh]
theorem fifth_integral {y : ℚ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (rows.level i-z)*x ≤ (1-v)*y) : (μ-z)*x ≤ 1673/10000*y := by
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero];positivity
  let width := fun j => z+(1-rootFifth j)*y/x
  have hh : ∀ j < 1024, rows.Width (strip 1024 j) (width j) := by
    intro j hj
    have hv := root_lower j hj
    have hp := div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hy) hx
    refine ⟨add_nonneg hz hp,?_⟩
    intro i hi hR
    rcases le_or_gt (rows.level i) z with he|he
    · exact he.trans (le_add_of_nonneg_right hp)
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold rootFifth;positivity)
      hv.2 (hv.1.trans_lt hR)))
  have he := rows.integrate (by decide : 0 < 1024) hh
  simp only [width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_divs] at he
  push_cast at he
  have hh' := (le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
  rw [← sum_mul] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_right root_total hy]
end Atlas71.Multi
end
end

/- AtlasFifthTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}
theorem Focus.fifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) x₀ (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → x₀ ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, (a-x₀)*ℓ i ≤ rise a x₀ (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-(b₀-x₀)*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := leak_layer h.clock ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
    (hq _ h₀) ha h₀ hv hw hr.le
  have h₁ := sub_pos.mpr (ha.trans_lt h₀)
  have hq₀ := div_nonneg (sub_nonneg.mpr ha) h₁.le
  have hq₁ := (div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀))
  have h₂ := sub_nonneg.mpr ((mul_le_of_le_one_right hq₀ hw).trans hq₁)
  have hc := (mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-(b₀-x₀)/(rows.level i-x₀)*v)*(rows.level i-x₀) =
      rows.level i-x₀-(b₀-x₀)*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ h₁.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end

/- AtlasLate71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
def house : ℚ := 20*Dual.A*Dual.B*Dual.V
def area5 (P : Ideal R) (d : ℕ) := deg P wideBox/88024^d
def normal5 (b₁ G C d : ℕ) := C^b₁*G^(5-d-b₁)
def fiveCost (b₁ : ℕ) (E : ℚ) (P : Ideal R) (d : ℕ) :=
  area5 P d/(house*E^(5-d-b₁))
theorem house_pos : 0 < house := by norm_num [house,Dual.A,Dual.B,Dual.V]
theorem area5_nn (P : Ideal R) (d : ℕ) : 0 ≤ area5 P d :=
  div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn (he : 0 < E) : 0 ≤ fiveCost b₁ E P d :=
  div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq : (spaceMass 5 limits:ℚ) = house*88024^5 := by
  norm_num [spaceMass,Nat.factorial,Fin.prod_univ_two,house,Dual.A,Dual.B,Dual.V,limits]
theorem five_mass (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5) :
    fiveCost b₁ E P d * (spaceMass 5 limits:ℚ) / (unitC C)^(5-d) * normal5 b₁ G C d =
      deg P wideBox := by
  rw [fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio,mul_pow,mul_pow]
  have hc := hs.pos
  have he := hs.large
  have hm := house_pos
  have he₁ : (C:ℚ)^(5-d) = C^b₁*C^(5-d-b₁) :=
    by rw [←pow_add,show b₁+(5-d-b₁)=5-d by omega]
  have he₂ : (88024:ℚ)^5 = 88024^d * 88024^(5-d) :=
    by rw [← pow_add,show d+(5-d) = 5 by omega]
  rw [he₁,he₂]
  field_simp
def stair (τ a : ℚ) : ℕ → ℚ
| 1 => lastAt
| 2 => start
| 3 => τ
| 4 => minCut
| _ => a
def markAt : ℕ → ℚ
| 0 => 0
| 1 => lastAt
| _ => start
structure Late (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (τ : ℚ) : Prop where
  prime : P.IsPrime
  dimP : dim P = d
  lower : middle ≤ τ
  upper : τ ≤ minCut
  top : age N C P ≤ markAt d
  above : ∀ J : Ideal R, J.IsPrime → J < P → dim J < 5 → stair τ 0 (dim J) ≤ age N C J
theorem Late.site (hl : Late N C P d τ) (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5)
    (hq : Nonempty (Probe N whole P 5 (normal5 b₁ G C d))) (a : ℚ) :
    Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P (markAt d) (fiveCost b₁ E P d) d
      (stair τ a) := by
  refine ⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
  intro J hj hJ hu
  have hv := hl.above J hj hJ hu
  have hd' := dim_strict hj hJ hl.prime.ne_top
  have hv' : 1 ≤ dim J := by omega
  change stair τ a (dim J) ≤ age N C J
  have he : stair τ a (dim J) = stair τ 0 (dim J) := by interval_cases he : dim J <;> rfl
  rw [he];exact hv
theorem Late.raw (hl : Late N C P d τ) (q : Weigh N G C) (hd : d ≤ 5) :
    Nonempty (Probe N whole P 5 (normal5 0 G C d)) := by
  letI := hl.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hl.dimP,normal5]
theorem Late.both (hl : Late N C P d τ) (q : Weigh N G C) (hd : d ≤ 3)
    (ht : TwoLight P) : Nonempty (Probe N whole P 5 (normal5 2 G C d)) := by
  obtain ⟨Q,_⟩ := q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
  change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
  rw [normal5,pow_two,show 5-d-2=3-d by omega,← hl.dimP]
  exact ⟨Q⟩
end Iris71.Geo
end
end

/- AtlasNormalFive71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem scale_prod (q : Weigh N G C) : normalProduct N.w ∅ = G^3*C*C := by
  have h₀ : N.w 0 = G := q.jet 0
  have h₁ : N.w 1 = G := q.jet 1
  have h₂ : N.w 2 = G := q.jet 2
  simp [normalProduct,Fin.prod_univ_succ,h₀,h₁,h₂,q.first,q.second]
  ring
theorem scale_one (q : Weigh N G C) (i : Fin 5) :
    normalProduct N.w {i} ≤ normal5 1 G C 1 := by
  have he := exp_erase N.w (show i ∈ ({i}:Finset (Fin 5)) by simp)
  rw [erase_singleton,scale_prod q] at he
  apply le_of_mul_le_mul_right _ q.pos
  apply (Nat.mul_le_mul_left _ (q.low i)).trans
  rw [← he,normal5,show 5-1-1=3 by decide,pow_one]
  exact le_of_eq (by ring)
theorem Late.threeJets (hl : Late N C P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
end Iris71.Geo
end
end

/- AtlasLadder71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
def width5 (d : ℕ) (τ : ℚ) :=
  match d with
  | 0 => lastAt*start*τ*minCut
  | 1 => (start-lastAt)*(τ-lastAt)*(minCut-lastAt)
  | _ => (τ-start)*(minCut-start)
theorem lastAt_pos : 0 < lastAt := by norm_num [lastAt]
theorem last_lt : lastAt < start := by norm_num [lastAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minCut_pos : 0 < minCut :=
  lastAt_pos.trans (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
theorem width5_pos (ht : middle ≤ τ) (d : ℕ) : 0 < width5 d τ := by
  have h₁ := lastAt_pos
  have h₂ := h₁.trans last_lt
  have h₃ := h₂.trans (start_lt.trans_le ht)
  have h₄ := minCut_pos
  have hv := sub_pos.mpr last_lt
  have hw := sub_pos.mpr (last_lt.trans (start_lt.trans_le ht))
  have hx := sub_pos.mpr (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
  have hy := sub_pos.mpr (start_lt.trans_le ht)
  have hz := sub_pos.mpr (start_lt.trans (middle_lt.trans stop_lt))
  unfold width5;split <;> positivity
theorem mark_le (hd : d ≤ 2) : markAt d ≤ minCut := by
  have h₀ := minCut_pos.le
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;> assumption
theorem reach (hd : d ≤ 2) (ht : middle ≤ τ) (ha : minCut < a)
    (j : ℕ) (hj : j < 5) (hl : d ≤ j) : markAt d ≤ stair τ a (j+1) := by
  have h₀ := lastAt_pos.le
  have h₁ := last_lt.le
  have h₂ := start_lt.le.trans ht
  have h₃ := start_lt.le.trans (middle_lt.le.trans stop_lt.le)
  have h₄ := ha.le
  interval_cases d <;> interval_cases j <;> simp [markAt,stair] <;> linarith
theorem under (ht : τ ≤ minCut) (j : ℕ) (hj : j < 4) : stair τ a (j+1) ≤ minCut := by
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases j <;> first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq (hd : d ≤ 2) (ht : τ ≤ minCut) (ha : minCut < a) (x : ℚ) :
    (a-markAt d)*(x*width5 d τ) = rise a (markAt d) (stair τ a) x d 5 := by
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le.trans ha.le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;>
    simp [width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
      min_eq_right (ht.trans ha.le),min_eq_right ha.le] <;> ring
end Iris71.Geo
end
end

/- AtlasLateSum71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem Survey.late_sum (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5) (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) d (t i))
    (hp : ∀ i ∈ U₀, Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))) :
    (∑ i ∈ U₀, area5 (M i) d*width5 d (t i)) ≤ 2310/1000 * (house*E^(5-d-b₁)) := by
  have hh (i) (hi : i ∈ U₀) := mul_nonneg (fiveCost_nn (b₁:=b₁) (d:=d) (P:=M i) ss.scale.large)
    (width5_pos (hl i hi).lower d).le
  have hk := ss.five.fifth (L:=M) (U:=U₀) (b₀:=minCut) (x₀:=markAt d)
    (q:=fun i => fiveCost b₁ E (M i) d) (k:=fun _ => d) (y₀:=fun i => stair (t i))
    (ℓ:=fun i => fiveCost b₁ E (M i) d * width5 d (t i))
    (by
      intro i hi j hj h
      exact hn hi hj (prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
        (by rw [(hl i hi).dimP,(hl j hj).dimP])))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha i hi => reach hd (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (mark_le hd) minCut_pos.le hh
    (fun _ ha i hi => (stair_eq hd (hl i hi).upper ha _).le)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  have hu' : (∑ i ∈ U₀, fiveCost b₁ E (M i) d * width5 d (t i)) ≤ 2310/1000 := by
    have he : val 12238600 - minCut = 6290140/100000000 := by
      norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat]
    have hx : 5698460/100000000 ≤ minCut-markAt d := by
      interval_cases d <;> norm_num [markAt,minCut,start,lastAt,Dual.val,Dual.unit,Certificate.rat]
    rw [he] at hu
    rcases max_choice (0:ℚ) (1-(minCut-markAt d)*∑ i ∈ U₀, fiveCost b₁ E (M i) d * width5 d (t i)) with h|h <;>
      rw [h] at hu <;> linarith only [hu,mul_le_mul_of_nonneg_right hx (sum_nonneg hh)]
  simp only [fiveCost,div_mul_eq_mul_div,← sum_div] at hu'
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mp hu'
theorem Survey.late_flat (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5) (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) d middle)
    (hp : ∀ i ∈ U₀, Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))) :
    (∑ i ∈ U₀, area5 (M i) d) ≤ 2310/1000 * (house*Dual.E₁^(5-d-b₁)) / width5 d middle := by
  have h := ss.late_sum (t:=fun _ => middle) sd hd hb hn hl hp
  rw [←sum_mul] at h
  apply (le_div_iff₀ (width5_pos le_rfl d)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
    (by norm_num))
end Iris71.Geo
end
end

/- AtlasLabel71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
open Algebra
open MvPolynomial (aeval)
variable {v v' : K}
def stamp (g : Decoders) (w v : K) : Ideal R := RingHom.ker (aeval (R:=Ω) (point g w v))
theorem stamp_prime (g : Decoders) (w v : K) : (stamp g w v).IsPrime := RingHom.ker_isPrime _
theorem stamp_dim (g : Decoders) (w v : K) : dim (stamp g w v) = 0 := by
  let φ := (aeval (R:=Ω) (point g w v) : R →ₐ[Ω] Ω)
  let J := RingHom.ker φ
  let f := Ideal.Quotient.liftₐ J φ (fun _ h => h)
  have hg : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have he := trdeg_le_of_injective f hg
  rw [quotient_dimension (RingHom.ker_isPrime φ), show trdeg Ω Ω = 0 from trdeg_eq_zero] at he
  exact Nat.eq_zero_of_le_zero (show dim J ≤ 0 by exact_mod_cast he)
def shiftCoord (i : Fin 5) (x : Fin 5 → Ω) := MvPolynomial.X i - MvPolynomial.C (x i)
theorem shiftCoord_in (x : Fin 5 → Ω) (i : Fin 5) :
    shiftCoord i x ∈ RingHom.ker (aeval (R:=Ω) x) := by
  simp [RingHom.mem_ker,shiftCoord]
theorem stamp_inj (g : Decoders) (w : K) : Function.Injective (stamp g w) := by
  intro v v' he
  have hv : shiftCoord 3 (point g w v) ∈ stamp g w v' := by rw [←he]; exact shiftCoord_in _ _
  apply seed_injective g w
  simp only [stamp,RingHom.mem_ker,shiftCoord,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Algebra.algebraMap_self_apply,sub_eq_zero] at hv
  exact hv.symm
theorem stamp_light (g : Decoders) (w v : K) : TwoLight (stamp g w v) := by
  refine ⟨_,shiftCoord_in (point g w v) 3,_,shiftCoord_in (point g w v) 4,?_⟩
  norm_num [stamp,shiftCoord,RingHom.mem_ker,MvPolynomial.pderiv_X_of_ne]
theorem wide_ge (hp : P.IsPrime) : 1 ≤ deg P wideBox := by
  have hh : 0 < deg P wideBox := deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω limits)
  unfold deg mixed at hh ⊢
  have hcast : (0:ℤ) < symbol P (List.replicate (dim P) wideBox) := by exact_mod_cast hh
  exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) wideBox) by omega)
theorem Survey.points (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ v ∈ Γ, Late N C (stamp g w₀ v) 0 middle) :
    (Γ.card:ℚ) ≤ 5802/1000*Census.scale := by
  have hh := ss.late_flat (M:=stamp g w₀) (d:=0) (b₁:=2) sd (by decide) (by decide)
    (stamp_inj g w₀).injOn hl (fun v hv => (hl v hv).both ss.weights (by decide) (stamp_light ..))
  calc
    (Γ.card:ℚ) = ∑ _ ∈ Γ, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ Γ, area5 (stamp g w₀ v) 0 := sum_le_sum fun i _ => by simpa [area5] using wide_ge (stamp_prime g w₀ i)
    _ ≤ _ := hh.trans (by norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,
      lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale])
end Iris71.Geo
end
end

/- AtlasCurveFee71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem Late.of_child (hp : Child P k)
    (ht : Later N C P k start (val p.gap) Dual.gap (τ-start))
    (sd : Schedule p c E) (hn : middle ≤ τ) (hm : τ ≤ stopAt) :
    Late N C P (k+1) τ := by
  refine ⟨hp.prime,hp.size,hn,hm.trans stop_lt.le,?_,?_⟩
  · have hh := ht.1
    have hk := hp.small
    interval_cases k
    · have he : baseTime start Dual.gap 0 = markAt 1 := by
        norm_num [baseTime,start,Dual.gap,markAt,lastAt,Dual.val,Dual.unit,Certificate.rat]
      exact hh.trans he.le
    exact hh
  intro J hj hJ hd
  have hd' := dim_strict hj hJ hp.prime.ne_top
  rw [hp.size] at hd'
  have he : 2 ≤ dim J := by omega
  interval_cases hj' : dim J
  · exact ht.2.2.2 _ hj hJ hj'
  · apply le_trans _ (ht.2.2.1 _ hj hJ hj')
    change τ ≤ start+(τ-start); linarith
  exact (add_le_add_right sd.first start).trans (ht.2.1 _ hj hJ hj')
theorem area5_line (hp : dim P = 1) :
    area5 P 1 = lineH P + Dual.A*lineN P + Dual.B*lineR P := by
  have h₀ : ProperList ([] : List System) := by simp [ProperList]
  rw [area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
    mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
    mixed_plus h₀ hp.le jet_good S_good]
  unfold lineH lineN lineR Dual.A Dual.B
  push_cast;ring
theorem curve_debit (hp : dim P = 1) (hn : middle ≤ τ) :
    curveLoss P τ ≤ 600000000/(minCut-lastAt)*(area5 P 1*width5 1 τ) := by
  have h₁ : 0 ≤ lineN P := lineN_nn hp.le
  have h₂ : 0 ≤ lineR P := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.le
  have he := timeL_lo hn
  have hu := mul_le_mul_of_nonneg_right he h₁
  have hv := mul_le_mul_of_nonneg_right he h₂
  unfold curveLoss Census.error
  rw [area5_line hp]
  change _ ≤ _ * (_ * ((start-lastAt)*timeL τ*(minCut-lastAt)))
  norm_num [minCut,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.A,Dual.B] at *
  linarith only [hu,hv,h₁,h₂]
theorem Survey.line_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) 1 (t i))
    (hp : ∀ i ∈ U₀, TwoLight (M i)) :
    (∑ i ∈ U₀, curveLoss (M i) (t i)) ≤ 2048/1000*Census.scale := by
  have h := ss.late_sum (d:=1) (b₁:=2) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).both ss.weights (by decide) (hp i hi))
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
    (by norm_num))
  apply (sum_le_sum (s:=U₀) (fun i hi => curve_debit (hl i hi).dimP (hl i hi).lower)).trans
  rw [←mul_sum]
  have he := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  exact (mul_le_mul_of_nonneg_left hh (div_nonneg (by norm_num) (sub_pos.mpr he).le)).trans
    (by norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,lastAt,start,
      Dual.val,Dual.unit,Certificate.rat,Census.scale])
end Iris71.Geo
end
end

/- AtlasSurfaceFee71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem surface_debit (he : 0 < E) (hl : E ≤ Dual.E₁) (hp : Surface P) (hn : middle ≤ τ) :
    surfaceLoss P ≤ 50000000000 * secondPane.payment E Dual.gap (τ-start) P 1 := by
  change surfaceN P + 800000*surfaceJ P ≤ 50000000000 * ((τ-start)*
    ((surfaceJ P+Dual.A*surfaceN P)/(4*Dual.A*Dual.V*E)))
  rw [← mul_div_assoc,← mul_div_assoc]
  have h₀ := Dual.A_pos
  have h₁ := Dual.V_pos
  have h₂ := surfaceN_nn hp.size.le
  have h₃ := surfaceJ_nn hp.size.le
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*Dual.A*Dual.V by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg h₃ (mul_nonneg h₀.le h₂))) (by norm_num))
  norm_num [Dual.A,Dual.V,Dual.E₁]
  linarith only [h₂,h₃]
theorem Survey.surface_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Surface (M i))
    (hl : ∀ i ∈ U₀, Later N C (M i) 1 start (val p.gap) Dual.gap (t i-start))
    (ho : ∀ i ∈ U₀, middle ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, surfaceLoss (M i)) ≤ 3/1000*Census.scale := by
  have h := secondPane.pressure (d₀:=fun _ => 1) (t:=fun i => t i-start)
    (M:=M) (z:=start) (U₀:=U₀) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le ss.right
    (by
      intro i hi j hj he
      exact hn hi hj (prime_eq_of_dim (hp i hi).prime (hp j hj).prime.ne_top he
        (by rw [(hp i hi).size,(hp j hj).size])))
    (fun i hi => Or.inr ⟨rfl,hp i hi⟩) hl
    (fun i hi => le_trans (by norm_num) (step_size (ho i hi))) (fun i hi => sd.upper (hm i hi))
  apply (sum_le_sum (s:=U₀) (fun i hi => surface_debit ss.scale.large sd.high (hp i hi) (ho i hi))).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (sd.cap h) (by norm_num)).trans (by norm_num [Census.scale])
theorem Survey.late_lines (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hl : ∀ i ∈ U₀, Late N C (M i) 1 middle) :
    (∑ i ∈ U₀, area5 (M i) 1) ≤ 3394194809504 :=
  (ss.late_flat (d:=1) (b₁:=1) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).threeJets ss.weights)).trans (by
      norm_num [width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
        Dual.A,Dual.B,Dual.V,Dual.E₁])
theorem Survey.late_surfaces (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hl : ∀ i ∈ U₀, Late N C (M i) 2 middle) :
    (∑ i ∈ U₀, area5 (M i) 2) ≤ 9800914346 :=
  (ss.late_flat (d:=2) (b₁:=0) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))).trans (by
      norm_num [width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
        Dual.A,Dual.B,Dual.V,Dual.E₁])
end Iris71.Geo
end
end

/- AtlasGrove71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
def rankKid (J : Ideal R) := dim J - 1
def sheetPart (I₀ : Finset (Ideal R)) := I₀.filter fun J => rankKid J = 1
def curvePart (I₀ : Finset (Ideal R)) := I₀.filter fun J => rankKid J ≠ 1
def kidPay (E τ : ℚ) (J : Ideal R) :=
  firstPane.payment E Dual.gap (τ-start) J (rankKid J)
def kidLoss (τ : ℚ) (J : Ideal R) :=
  if rankKid J = 1 then surfaceLoss J else curveLoss J τ
def shOf (f : Ideal R → Finset K) (J : Ideal R) : Sheet :=
  if q : dim J ≤ 2 then surfaceSheet J q (f J).card else ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def cvOf (f : Ideal R → Finset K) (τ : ℚ) (J : Ideal R) : Curve :=
  if q : dim J ≤ 1 then curveSheet J q τ (f J).card else ⟨0,0,le_rfl,le_rfl⟩
structure Terminals (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters)
    (g : Decoders) (w₀ : K) (Γ : Finset K) (I₀ : Finset (Ideal R)) (f : Ideal R → Finset K)
    (t : Ideal R → ℚ) : Prop where
  antichain : ∀ i ∈ I₀, ∀ j ∈ I₀, i ≤ j → i = j
  child : ∀ i ∈ I₀, Child i (rankKid i)
  later : ∀ i ∈ I₀, Later N C i (rankKid i) start (val p.gap) Dual.gap (t i-start)
  high : ∀ i ∈ I₀, t i ≤ stopAt
  low : ∀ i ∈ I₀, middle < t i
  samples : ∀ i ∈ I₀, On g w₀ i (f i)
  sub : ∀ i ∈ I₀, f i ⊆ Γ
variable {t₀ : Ideal R → ℚ}
theorem Terminals.trim (q : Terminals N C p g w₀ Γ I₀ f t₀) (hs : J₀ ⊆ I₀)
    {u : Ideal R → ℚ} (he : ∀ i ∈ J₀, t₀ i = u i) :
    Terminals N C p g w₀ Γ J₀ f u := by
  refine ⟨fun i hi j hj => q.antichain i (hs hi) j (hs hj),fun i hi => q.child i (hs hi),?_,?_,?_,
    fun i hi => q.samples i (hs hi),fun i hi => q.sub i (hs hi)⟩
  · intro i hi;rw [← he i hi];exact q.later i (hs hi)
  · intro i hi;rw [← he i hi];exact q.high i (hs hi)
  intro i hi;rw [← he i hi];exact q.low i (hs hi)
theorem Terminals.top (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ sheetPart I₀) :
    Surface J ∧ Later N C J 1 start (val p.gap) Dual.gap (t₀ J-start) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp h
  have ht := q.later J hi
  have hc := q.child J hi
  rw [hh] at hc ht
  exact ⟨(hc.resolve_left (by omega)).2,ht⟩
theorem Terminals.bottom (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ curvePart I₀) :
    Line J ∧ Later N C J 0 start (val p.gap) Dual.gap (t₀ J-start) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp h
  have ht := q.later J hi
  have hc := q.child J hi
  have he := (hc.resolve_right (fun h => hh h.1))
  rw [he.1] at ht
  exact ⟨he.2,ht⟩
theorem Terminals.pay_nn (q : Terminals N C p g w₀ Γ I₀ f t₀) (he : 0 < E) (h : J ∈ I₀) :
    0 ≤ kidPay E (t₀ J) J :=
  firstPane.pay_nn he Dual.gap_pos.le (sub_nonneg.mpr (start_lt.trans (q.low J h)).le) (q.child J h)
theorem curveLoss_nn (hd : dim J = 1) (hn : middle ≤ τ) : 0 ≤ curveLoss J τ := by
  have h₀ : 0 ≤ timeL τ := le_trans (by norm_num) (timeL_lo hn)
  have h₁ : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
  have h₂ := lineN_nn hd.le
  have h₃ := lineH_nn hd.le
  unfold curveLoss Census.error
  positivity
theorem Terminals.loss_nn (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ I₀) :
    0 ≤ kidLoss (t₀ J) J := by
  unfold kidLoss
  split
  next he => exact surfaceLoss_nn (q.top (h:=mem_filter.mpr ⟨h,he⟩)).1.size.le
  next he => exact curveLoss_nn (q.bottom (h:=mem_filter.mpr ⟨h,he⟩)).1.size (q.low J h).le
theorem Terminals.loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 2051/1000*Census.scale := by
  have hl := ss.line_total (U₀:=curvePart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => Late.of_child (k:=0) (.inl ⟨rfl,(q.bottom hi).1⟩) (q.bottom hi).2 sd
      (q.low i (mem_filter.mp hi).1).le (q.high i (mem_filter.mp hi).1))
    (fun i hi => (q.bottom hi).1.light)
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact (add_le_add hs hl).trans (by norm_num [Census.scale])
theorem Terminals.pressure (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    Pressure tab start (val p.gap) Dual.gap (∑ i ∈ I₀, kidPay E (t₀ i) i) :=
  firstPane.pressure (M:=id) (d₀:=rankKid) (t:=fun i => t₀ i-start) ss.weights ss.scale
    ss.recipe.gap Dual.gap_pos.le ss.left q.antichain q.child q.later
    (fun i hi => sub_nonneg.mpr (start_lt.trans (q.low i hi)).le)
    (fun i hi => sd.upper (q.high i hi))
end Iris71.Geo
end
end

/- AtlasTerminalSum71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
theorem split_terminal (I : Finset (Ideal R)) (F : Ideal R → ℚ) :
    (∑ i ∈ sheetPart I, F i) + (∑ i ∈ curvePart I, F i) = ∑ i ∈ I, F i :=
  sum_filter_add_sum_filter_not I (fun i => rankKid i = 1) F
theorem Terminals.pay (q : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)) (E : ℚ) :
    ((∑ J ∈ sheetPart I₀, (shOf f J).q E τ)+(∑ J ∈ curvePart I₀, (cvOf f τ J).q E τ)) =
    ∑ J ∈ I₀, kidPay E τ J := by
  rw [← split_terminal I₀ (kidPay E τ)]
  congr 1
  · refine sum_congr rfl fun J h => ?_
    rw [shOf,dite_eq_left (q.top h).1.size.le,kidPay,show rankKid J = 1 from (mem_filter.mp h).2]
    change (τ-start)*(surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E) =
      (τ-start)*((surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E))
    rw [←mul_div_assoc]
  refine sum_congr rfl fun J h => ?_
  have hp := (q.bottom h).1.size
  rw [cvOf,dite_eq_left hp.le,kidPay,show rankKid J = 0 by rw [rankKid,hp]]
  change timeL τ * Dual.gap * lineN J / (4*Dual.B*Dual.V*E*E) =
    (τ-start+Dual.gap)*Dual.gap*(lineN J/(4*Dual.B*Dual.V*E^2))
  rw [timeL_eq,←mul_div_assoc,pow_two,mul_assoc (4*Dual.B*Dual.V)]
theorem Terminals.counted (q : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)) :
    (∑ J ∈ I₀, ((f J).card:ℚ)) ≤
      ((∑ J ∈ sheetPart I₀, (shOf f J).N)+(∑ J ∈ curvePart I₀, (cvOf f τ J).N))*Census.scale +
      ∑ J ∈ I₀, kidLoss τ J := by
  rw [←split_terminal I₀ (kidLoss τ),←split_terminal I₀ (fun i => ((f i).card:ℚ)),add_mul,
    add_add_add_comm ( _*Census.scale),sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply add_le_add <;> apply sum_le_sum
  · intro J h
    have hp := (q.top h).1.size.le
    rw [shOf,dite_eq_left hp,kidLoss,ite_eq_left (show rankKid J = 1 from (mem_filter.mp h).2)]
    exact sheet_count ..
  intro J h
  have hp := (q.bottom h).1.size.le
  rw [cvOf,dite_eq_left hp,kidLoss,ite_eq_right (show rankKid J ≠ 1 from (mem_filter.mp h).2)]
  exact curve_count ..
theorem Terminals.alloc (q : Terminals N C p g w₀ Γ I₀ f (fun _ => ρ.t))
    (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hQ : ρ.Q = ∑ J ∈ I₀, kidPay E ρ.t J)
    (hx : middle < ρ.t → ρ.N = 0 ∨
      ρ.N*Census.scale+(∑ J ∈ I₀, kidLoss ρ.t J) ≤ ∑ J ∈ I₀, ((f J).card:ℚ)) :
    Allocation c E ρ (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f ρ.t) := by
  refine ⟨?_,?_,?_,fun _ => ((q.pay E).trans hQ.symm).le⟩
  · intro J h ha
    have hi : J ∈ I₀ := (mem_filter.mp h).1
    obtain ⟨hs,hl⟩ := q.top h
    have hm := q.high J hi
    obtain ⟨hj,hz⟩ := ss.sizes sd hs hl hm ha.le
    rw [shOf,dite_eq_left hs.size.le]
    exact hs.cartesian (ss.reading sd hs hl hm ha) hj hz (q.samples J hi) pk ht (q.sub J hi) sd.price sd.high ha
  · intro J h ha
    have hi : J ∈ I₀ := (mem_filter.mp h).1
    obtain ⟨hs,hl⟩ := q.bottom h
    rw [cvOf,dite_eq_left hs.size.le]
    exact ss.curve sd hs hl (q.high J hi) ha.le (q.samples J hi) pk ht (q.sub J hi)
  intro ha
  rcases hx ha with h₀|hb
  · rw [h₀]
    exact add_nonneg (sum_nonneg fun i _ => (shOf f i).samples)
      (sum_nonneg fun i _ => (cvOf f ρ.t i).samples)
  exact le_of_mul_le_mul_right (le_of_add_le_add_right (hb.trans q.counted)) Census.scale_pos
end Iris71.Geo
end
end

/- AtlasGather71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
def activeTime (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  if P = ⊥ then stopAt else max start (age N C P)
def isAxis (P : Ideal R) : Bool := decide (dim (jetIdeal P) = 3)
def ratedG (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else baseLens.bill E (isAxis P) P
def ratedH (l : Pane) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else l.actual E (isAxis P) P
def directFee (E : ℚ) (P : Ideal R) :=
  allowance (ratedH firstPane E P) (ratedH secondPane E P)
def retained (n loss : ℚ) := max 0 ((n-loss)/Census.scale)
def entryAt (P : Ideal R) (E τ : ℚ) (Γ' : Finset K) (I₀ : Finset (Ideal R)) : Entry :=
  ⟨.base,τ,retained Γ'.card (directFee E P+∑ i ∈ I₀, kidLoss τ i),
    ∑ i ∈ I₀, kidPay E τ i,ratedG E P,ratedH firstPane E P,ratedH secondPane E P⟩
structure Gathering (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (P : Ideal R) (τ : ℚ) (Γ' : Finset K)
    (I₀ : Finset (Ideal R)) (f : Ideal R → Finset K) : Prop where
  regular : P ≠ ⊥ → Parent P (isAxis P)
  early : P ≠ ⊥ → Early N C P start (val p.gap) τ
  age_eq : τ = activeTime N C P
  high : τ ≤ stopAt
  ground : On g w₀ P Γ'
  sub : Γ' ⊆ Γ
  all : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)
  through : ∀ i ∈ I₀, P ≤ i
  covers : middle < τ → (Γ'.card:ℚ) ≤ ∑ i ∈ I₀, ((f i).card:ℚ)
theorem Parent.axis_eq (hp : Parent P axis) : isAxis P = axis := by
  cases axis <;> simp [isAxis,hp.jets]
theorem Parent.not_bottom (hp : Parent P axis) : P ≠ ⊥ := by
  intro h
  have hx := hp.size
  rw [h,dim_zero_ideal,Fintype.card_fin] at hx
  contradiction
theorem Pane.half (l : Pane) (hs : 0 < E) (hp : Parent P axis) :
    baseLens.bill E axis P / 2 ≤ l.actual E axis P := by
  change multiplier axis E*degreeG P / 2 ≤ multiplier axis E * (degreeG P/2+l.I P/(4*l.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos hs _).le
  have hi : 0 ≤ l.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good l.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) l.β_pos).le)
theorem retained_le {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    retained x y * Census.scale ≤ x := by
  apply (le_div_iff₀ Census.scale_pos).mp
  exact max_le (div_nonneg hx Census.scale_pos.le)
    (div_le_div_of_nonneg_right (sub_le_self _ hy) Census.scale_pos.le)
theorem retained_pos {x y : ℚ} (h : retained x y ≠ 0) : retained x y * Census.scale+y ≤ x := by
  have he : 0 < retained x y := lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
  have hp : 0 < (x-y)/Census.scale := (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  rw [retained,max_eq_right hp.le,div_mul_cancel₀ _ Census.scale_pos.ne',sub_add_cancel]
theorem retained_cover (x y : ℚ) : x ≤ retained x y * Census.scale+y :=
  sub_le_iff_le_add.mp ((div_le_iff₀ Census.scale_pos).mp (le_max_right _ _))
end Iris71.Geo
end
end
end UnitSky057

section UnitSky058
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGatherBase71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem low : start ≤ τ := by
  rw [q.age_eq,activeTime];split
  · exact start_lt.le.trans middle_lt.le
  exact le_max_left _ _
theorem reaches (hne : P ≠ ⊥) (ha : middle < τ) : τ ≤ age N C P := by
  have he := q.age_eq
  rw [activeTime,ite_eq_right hne] at he
  rcases max_choice start (age N C P) with hm|hm
  · exact (ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
  exact (he.trans hm).le
theorem side_nn (he : 0 < E) (l : Pane) : 0 ≤ ratedH l E P := by
  unfold ratedH;split
  · exact le_rfl
  next hn => exact l.actual_nn he (q.regular hn)
theorem side_half (he : 0 < E) (l : Pane) : ratedG E P/2 ≤ ratedH l E P := by
  unfold ratedG ratedH;split
  · norm_num
  next hn => exact l.half he (q.regular hn)
theorem fee_nn (he : 0 < E) : 0 ≤ directFee E P :=
  allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn : 0 ≤ ∑ i ∈ I₀, kidLoss τ i :=
  sum_nonneg fun i hi => q.all.loss_nn hi
theorem take_le (he : 0 < E) : (entryAt P E τ Γ' I₀).N*Census.scale ≤ Γ'.card :=
  retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated (he : 0 < E) : Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀) := by
  refine ⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi => q.all.pay_nn he hi),?_,
    q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
    fun hn => (hn rfl).elim,Or.inl rfl⟩
  · change 0 ≤ ratedG E P;unfold ratedG;split
    · exact le_rfl
    next hn => exact baseLens.nn he (q.regular hn)
  · intro hh;simp [entryAt,ratedG,ratedH,hh]
  · intro hh;exact ite_eq_right hh
  · intro hh;exact ite_eq_right hh
  intro hh;exact ite_eq_right hh
theorem active (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) :
    Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
  intro ha
  refine or_iff_not_imp_left.mpr fun h₀ => le_trans ?_ (q.covers ha)
  have hx := retained_pos h₀
  exact (add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherHost71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem inside (ss : Survey N G C E p tab) (sd : Schedule p c E) (hne : P ≠ ⊥) :
    val c.s * (entryAt P E τ Γ' I₀).Q ≤ (entryAt P E τ Γ' I₀).H := by
  have hs := q.stated ss.scale.large
  have hn := hs.basic.charge
  obtain h₀|⟨i,hi⟩ := I₀.eq_empty_or_nonempty
  · rw [show (entryAt P E τ Γ' I₀).Q = 0 by simp [entryAt,h₀],mul_zero]
    exact hs.basic.height
  have ha := q.reaches hne (q.all.low i hi)
  have hu := q.regular hne
  have hh := firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
    ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
    ss.left.clock hu (by linarith only [ha]) q.all.antichain q.all.child q.all.later q.through
  rw [hs.height hne]
  refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (hne : P ≠ ⊥) : Charged c (entryAt P E τ Γ' I₀) := by
  have hs := q.stated ss.scale.large
  refine ⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
  have hh := (q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := pk
  rw [← hc] at hh
  apply le_of_mul_le_mul_right _ Census.scale_pos
  exact hh.trans (by norm_num [Census.scale])
theorem host (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hne : P ≠ ⊥) (hg : Grades P (entryAt P E τ Γ' I₀)) :
    Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
      (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  have hs := q.stated ss.scale.large
  refine ⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
    q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
  intro i h ha
  have hi : i ∈ I₀ := (mem_filter.mp h).1
  obtain ⟨hj,hl⟩ := q.all.top h
  refine ⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
    dite_eq_left hj.size.le,q.through i hi,?_⟩
  intro r hr
  rw [hs.degree hne]
  have he : start+r ≤ age N C P := (by
    have he' : r ≤ τ-start := hr.2.2
    linarith only [he',q.reaches hne ha])
  exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherResult71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem certify (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hd : Designed p) (hc : Invoice p.G P (entryAt P E τ Γ' I₀).N)
    (hp : ParentPrices c D₁ E g w₀ Γ h) :
    ∃ ρ : Entry, Stated N C E (val p.gap) P (isAxis P) ρ ∧ Dual.Local c D₁ ρ ∧
    ρ.N = (entryAt P E τ Γ' I₀).N ∧ ρ.Q = (entryAt P E τ Γ' I₀).Q ∧ ρ.t = τ := by
  let ρ := entryAt P E τ Γ' I₀
  have hs : Stated N C E (val p.gap) P (isAxis P) ρ := q.stated ss.scale.large
  have h₀ : c.Plain ρ := (q.active ss sd pk ht).plain sd.frame
  by_cases he : P = ⊥
  · have hx : ρ.t = stopAt := q.age_eq.trans (ite_eq_left he)
    exact ⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
  by_cases hu : ρ.N ≤ smallFront*ρ.H
  · refine ⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
    intro x _
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
  by_cases hv : ρ.N ≤ smallBack*ρ.J
  · exact ⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
  have hr := And.intro (le_of_not_ge hu) (le_of_not_ge hv)
  have hg := hs.grades ss hd hc he hr
  have hh := q.host ss sd pk ht he hg
  have hn : ρ.N ≠ 0 := fun h => hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
  have ha : ρ.N*Census.scale+(directFee E P + ∑ i ∈ I₀, kidLoss τ i) ≤ Γ'.card := retained_pos hn
  have hy : debit ρ ≤ directFee E P := direct_limit hh.charged hg.H hg.J
  obtain ⟨fam,hfam,hy'⟩ := hp hh (le_trans (add_le_add le_rfl
    (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
  exact ⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end Gathering
end Iris71.Geo
end
end

/- IrisAxis880 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a880c : ℕ → ℕ := entry 3 0x249249249200000000000000022492492240000000
def a880G : ℕ → ℕ := entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H : ℕ → ℕ := entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J : ℕ → ℕ := entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g : ℕ → ℕ := entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h : ℕ → ℕ := entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j : ℕ → ℕ := entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z : ℕ → ℕ := entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R : ℕ → ℕ := entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def catalog880 : Catalog :=
  ⟨56,fun i =>
    let f := match a880c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
theorem catalog880_valid : catalog880.valid = true := by decide +kernel
end Iris71.Dual.Data
end
end UnitSky058
