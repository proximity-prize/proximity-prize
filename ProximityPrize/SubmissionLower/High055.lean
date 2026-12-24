-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High054

set_option autoImplicit false
set_option Elab.async false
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
    A.bill 41 (26*e) D h 23 6 ≤
      192*(26*e+1) + 252*e + (if A.slope ≠ true then 7284*e+285 else 0) := by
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
theorem cubic_slack {e b D f : ℕ} (he : 42614129160 ≤ e) (hb : 880 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(192*(26*e+1)+252*e) + f*(7284*e+285) +
      (Pole.size 41 (26*e) 1 b + Pole.size 41 (26*e) p b) + (26*e+1)*(D*861) <
      (26*e+1)*(42*(41*b+41*b+(178469*23+f*6))) := by
  rw [size41,size41]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-880) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 42614129160 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*42614129160 + 880*e ≤ b*e + 880*42614129160 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 41*b+41*b+(178469*23+f*6)
theorem cubic_budget (A : I → Station 2 2 e) {b D : ℕ} (he : 42614129160 ≤ e)
    (hb : 880 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 41 (26*e) D (budgetHeight b (residue A)) 23 6) +
      (Pole.size 41 (26*e) 1 b + Pole.size 41 (26*e) p b) <
      finrank L (Series 41 (26*e) D (budgetHeight b (residue A))) := by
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
    Γ.card ≤ 9282*e+41 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 880 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P A := fun i => by rw [hx]; exact hu i
  have hr : avoids R A := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := budgetHeight B.natDegree (residue A)
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation_poles P R A hinj hp hr hpr 41 (26*e) D 23 6
    178469 L₀ (by rw [hP,hR]; exact le_rfl)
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
    (hc : Counts g Γ H) : Γ.card ≤ 9282*E+41 := by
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
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 9282*E+41 :=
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
    (hc : Counts g Γ H) : Γ.card ≤ 9300*E := by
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
    (hc : Counts g Γ H) : Γ.card ≤ 9300*E :=
  Pressure.cubic_bound h hΓ hE hn hm hx hv he hc
theorem Input.general_cubic20 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 20)
    (hc : Counts g Γ H) : Γ.card ≤ 397*10^12 := by
  refine (h.general_cubic hΓ (E := 42614158667) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
theorem Input.general_cubic30 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 30)
    (hc : Counts g Γ H) : Γ.card ≤ 595*10^12 := by
  refine (h.general_cubic hΓ (E := 63921222997) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
end Quartz71
end
end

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
  degreeOf 1 H = 1 → degreeOf 2 H ≤ 30000 → 0 < degreeOf 3 H → degreeOf 3 H ≤ b →
  b ≤ 30 → Counts g Γ H → Γ.card ≤ 300000*(p7000*b+30100)
theorem cubic (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 3)
    (ha : planeA F ≤ 400000) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 9300*(p7000*max b 20+400010) := by
  rcases first_order r p hh ht q hy (hx.trans (by decide)) ha (hb.trans hu) hf with h|⟨G,l⟩
  · exact h.trans ((show 15000000000000 ≤ 9300*(p7000*20+400010) by decide).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)))
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  refine u.general_cubic ht ((show 42614129160 ≤ p7000*20+400010 by decide).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)) l.irred.ne_zero
    (l.first.trans_lt (ha.trans_lt (by decide))) (l.width.trans_le hx) (l.slope.trans hy).le
    ?_ l.samples
  unfold seedDegree Soft.Twist.p p7000
  rw [l.first,l.second]
  omega
theorem quartic (r : Radial.ValuePrice) (v : QuarticPrice) (p : Packet g s t h)
    (hh : Tuning c h) (ht : Γ ⊆ t) (q : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F = 4) (ha : planeA F ≤ 30000)
    (hl : 1 ≤ planeB F) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 300000*(p7000*b+30100) := by
  rcases first_order r p hh ht q hy (hx.trans_le (by decide)) (ha.trans (by decide))
      (hb.trans hu) hf with h|⟨G,l⟩
  · exact h.trans ((show 15000000000000 ≤ 300000*(p7000*1+30100) by decide).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hl.trans hb)) _)))
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  exact v u ht l.irred (l.width.trans hx) (l.slope.trans hy) (l.first.trans_le ha)
    (l.second.symm ▸ hl) (l.second.trans_le hb) hu l.samples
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
theorem Host.fixed_ratio (q : Host c E P false z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) (ha : 30000 < planeA F) (hb : 1 ≤ planeB F)
    (hu : planeB F ≤ 20) :
    val (97*unit)*Dual.A*z.I ≤ Dual.B*z.R := by
  have hi : degreeI P = z.I := q.linkedI
  have hj : degreeJ P = z.R := q.linkedJ
  have hr := p.linked_ratio q.parent
  rw [hi,hj] at hr
  have h₁ : (30000:ℚ) < planeA F := by exact_mod_cast ha
  have h₂ : (planeB F:ℚ) ≤ 20 := by exact_mod_cast hu
  have hh : val (97*unit)*Dual.A*planeB F ≤ Dual.B*planeA F := by
    norm_num [val,unit,Certificate.rat,Dual.A,Dual.B]
    linarith only [h₁,h₂]
  have hp : (0:ℚ) < planeB F := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right hh q.charged.I_nn,
    congrArg (Dual.B*·) hr]
theorem Host.low_cap (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) : planeA F ≤ 400000 := by
  have h₁ := (q.scalar_support le_rfl hv p).2.1
  exact_mod_cast (h₁.trans (mul_le_mul_of_nonneg_left q.grades.J (by norm_num))).trans
    (show (235:ℚ)*1700 ≤ 400000 by norm_num)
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
    (ha : planeA F ≤ 30000) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    z.N ≤ val 320000000 := by
  have hh : Γ.card ≤ 3200000000000000 := by
    by_cases hu : planeX F = 4
    · exact (Slope.quartic r v q.packet q.tuning q.sample p hy hu ha hb (hm hu)
        (by decide) q.labels).trans (by decide)
    exact (Slope.cubic r q.packet q.tuning q.sample p hy (by omega) (q.low_cap hv p)
      hs (by decide) q.labels).trans (by decide)
  have hu := q.number.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
  norm_num [Census.scale] at hu
  norm_num [val,unit,Certificate.rat]
  linarith only [hu]
theorem Host.active_affine (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (hn : ParentProbe P F) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    Outcome c A₀ P z := by
  have hc {f : Family} {n k : ℕ} (h₀ : Classified f P) (hk : LowCase f n k) :
      z.N ≤ val n → val k*Dual.A*z.I ≤ Dual.B*z.R → Outcome c A₀ P z :=
    q.direct_low hd hv p hb (hx.trans (by decide)) hy hn h₀ hk
  have hl : z.N ≤ val (187*unit) := by rw [val_whole];exact q.charged.limit
  have hr : val 0*Dual.A*z.I ≤ Dual.B*z.R := by
    rw [val_zero,zero_mul,zero_mul]
    exact mul_nonneg Dual.B_pos.le q.charged.R_nn
  by_cases hu : 5 ≤ planeX F
  · exact hc (p.weak hy.ge hu hb) .medium hl hr
  have h₁ := hy.ge.trans p.xy
  by_cases ht : (1 ≤ planeX F ∧ 14 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 12 ≤ planeB F) ∨
      (3 ≤ planeX F ∧ 9 ≤ planeB F) ∨ (4 ≤ planeX F ∧ 6 ≤ planeB F)
  · exact hc (p.front hy.ge ht) .front hl hr
  have h₂ : planeB F ≤ 20 := by omega
  by_cases ha : planeA F ≤ 30000
  · exact hc (.inl rfl) .cheap (q.low_samples hv p (by omega) hy hb h₂
      (by intro;omega) ha r v) hr
  exact hc (p.back (by omega)) .last hl (q.fixed_ratio p (by omega) hb h₂)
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
    (hy : x 0 = ι y) (hb : eval x (den H) ≠ 0) (hi : i ≤ 136280) :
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
