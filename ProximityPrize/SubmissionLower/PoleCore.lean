import ProximityPrize.SubmissionLower.LegacyPart214
set_option linter.all false

/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- Scale71 -/
section
/- Two-pole bound at 178469 hits adapted from ScaleNum73 and ScaleTight73. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Box71
def fieldSize73 := (2130706433 : ℕ)^6
def listSize73 := 137259514797812246
def limitX (b : ℕ) := 17*178469+50*b
def limitR (b a : ℕ) := 25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c (n H : ℕ) : toll 25 H n 17 0 = 153*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 17, (17-i.val)) = 153 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 25*p ≤ H) : feeFast 25 H b 25 p = 325*b*(H+1)+2925*b*p := by
  exact fast_exact (t:=2600) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    26*E*(H+1) ≤ supply 25 E d H+325*d*(H+1) :=
  supply_floor (M:=25) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 25*2130706433 ≤ H)
    (hc : 153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
       (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)) :
    fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers (b a H : ℕ) :=
    ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 178469
      (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem upper {b a : ℕ} (hl : 12246 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H, Covers b a H := by
  by_cases h12500 : 12500 ≤ b+a
  · refine ⟨400000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h12300 : 12300 ≤ b+a
  · refine ⟨460000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h12266 : 12266 ≤ b+a
  · refine ⟨480000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h12250 : 12250 ≤ b+a
  · refine ⟨485000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h12247 : 12247 ≤ b+a
  · refine ⟨485500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  refine ⟨485700000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
end Box71
end Koala73.Polar
end
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin Koala73.Polar
variable {g : Decoders} {t : Finset K} {a b : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
theorem packets71 (h : Chord r g t B V F a w) (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) {s : Finset K} (hs : s ⊆ t) : ∃ u : Polynomial K,
    Instance arena u g s 178469 (131071+B.natDegree-a) := by
  let u := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨u,h.inj.mono hs,fun z hz => h.degree z (hs hz),?_⟩
  intro z hz
  let T := marks r (g z)
  refine ⟨T.image (P1.node : I → K),image_mono _ (subset_univ T),?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact hm z (hs hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hj).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem profile71 (h : Chord r g t B V F a w) (hmass : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hl : 137259514797812248 ≤ t.card)
    {m s M E H e : ℕ}
    (hc : ScaleProfile 2130706433 Box71.fieldSize73 137259514797812246 262144
      B.natDegree 178469 (131071+B.natDegree-a) m s M E H e) : False := by
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show 137259514797812246 ≤ t.card by omega)
  obtain ⟨U,ht⟩ := h.packets71 hmass hu
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : ScaleProfile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m s M E H e := by
    rw [size_arena,hv,he]
    exact hc
  exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep
    h.primary_fast h.secondary_fast hm hq
theorem upper71 (h : Chord r g t B V F a w) (hl : 137259514797812248 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : B.natDegree + a ≤ 12245 := by
  by_contra! hb
  obtain ⟨H,hc⟩ := Box71.upper hb (h.scale_joint hl)
  exact h.profile71 hm hl hc
end Chord
end Koala73.Slices.Orbit
end
end

/- ScaleBoardDet73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable {m t : ℕ} {R : Type*} [CommRing R] {π : R} {P Q : R[X]}
def cost (m t : ℕ) (j : Fin (m+m)) : ℕ :=
  j.addCases (fun l : Fin m => t-l.val) (fun l : Fin m => t-l.val)
theorem cost_sum (ht : t ≤ m) : ∑ j, cost m t j = t*(t+1) := by
  rw [Fin.sum_univ_add]
  simp only [cost,Fin.addCases_left,Fin.addCases_right,← mul_two]
  exact Tangent.triangle ht
def exponent (m t : ℕ) (σ : Equiv.Perm (Fin (m+m))) (j : Fin (m+m)) : ℕ :=
  2*t-(σ j).val-cost m t j
theorem total (ht : t ≤ m) (σ : Equiv.Perm (Fin (m+m))) :
    t^2 ≤ ∑ j, exponent m t σ j := by
  have he : ∑ j, (2*t-(σ j).val) ≤ ∑ j, (exponent m t σ j + cost m t j) :=
    sum_le_sum fun _ _ => by unfold exponent; omega
  rw [Equiv.sum_comp σ (fun i => 2*t-i.val),sum_add_distrib,cost_sum ht] at he
  have hh := Tangent.triangle (n:=m+m) (u:=2*t) (by omega)
  nlinarith
theorem entry (hp : ∀ i, π^(t-i) ∣ P.coeff i) (hq : ∀ i, π^(t-i) ∣ Q.coeff i)
    (σ : Equiv.Perm (Fin (m+m))) (j : Fin (m+m)) :
    π^(exponent m t σ j) ∣ P.sylvester Q m m (σ j) j := by
  induction j using Fin.addCases with
  | left l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
      exponent,cost]
    split
    · exact (pow_dvd_pow π (by omega)).trans (hq _)
    exact dvd_zero _
  | right l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
      exponent,cost]
    split
    · exact (pow_dvd_pow π (by omega)).trans (hp _)
    exact dvd_zero _
theorem square (ht : t ≤ m)
    (hp : ∀ i, π^(t-i) ∣ P.coeff i) (hq : ∀ i, π^(t-i) ∣ Q.coeff i) :
    π^(t^2) ∣ resultant P Q m m := by
  rw [resultant,Matrix.det_apply]
  apply dvd_sum
  intro σ _
  have hd : ∏ j, π^(exponent m t σ j) ∣ ∏ j, P.sylvester Q m m (σ j) j :=
    prod_dvd_prod_of_dvd _ _ fun j _ => entry hp hq σ j
  rw [prod_pow_eq_pow_sum] at hd
  have hu := (pow_dvd_pow π (total ht σ)).trans hd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh <;> simpa [hh] using hu
end Koala73.Polar.ScaleBoard
end
end

/- ScaleBoardRows73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {π U l : A[X]} {y : A}
    {q : Polynomial (Polynomial A)} {t : ℕ}
theorem translated (q : Polynomial (Polynomial A)) (y : A) :
    taylor (C y) (byCoeff (speed A) q) = byCoeff (speed A) (taylor (C y) q) := by
  let : Differential A[X] := ⟨speed A⟩
  have hc (b : A[X]) : byCoeff (speed A) (C b) = C (speed A b) :=
    Differential.mapCoeffs_C b
  have hx : byCoeff (speed A) Polynomial.X = 0 := Differential.mapCoeffs_X
  have he := rule (e := byCoeff (speed A)) (d := speed A) hc q (Polynomial.X+C (C y))
  rw [map_add,hx,hc,speed_eq,derivative_C,map_zero,add_zero,mul_zero,add_zero] at he
  rw [taylor_apply,taylor_apply]
  simpa only [algebraMap_eq,eval_map,comp] using he.symm
theorem x_contact (hp : ∀ i, π^(t-i) ∣ (taylor (C y) q).coeff i) (j : ℕ) :
    π^(t-j-1) ∣ (taylor (C y) (byCoeff (speed A) q)).coeff j := by
  rw [translated,byCoeff_at,speed_eq]
  exact pow_sub_one_dvd_derivative_of_pow_dvd (hp j)
theorem y_contact (hp : ∀ i, π^(t-i) ∣ (taylor (C y) q).coeff i) (j : ℕ) :
    π^(t-j-1) ∣ (taylor (C y) (derivative q)).coeff j := by
  have he : taylor (C y) (derivative q) = derivative (taylor (C y) q) := by
    rw [taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
      derivative_C,add_zero,one_mul]
  rw [he,coeff_derivative,Nat.sub_sub]
  exact dvd_mul_of_dvd_left (hp (j+1)) _
theorem restore (hl : π ∣ l) (hp : ∀ i, π^(t-i-1) ∣ (taylor (C y) q).coeff i) (j : ℕ) :
    π^(t-j) ∣ (taylor (C y) (C l*q)).coeff j := by
  rw [taylor_mul,taylor_C,coeff_C_mul]
  apply (pow_dvd_pow π (show t-j ≤ t-j-1+1 by omega)).trans
  rw [pow_succ']
  exact mul_dvd_mul hl (hp j)
theorem target (hu : π ∣ C y - U) (hp : ∀ i, π^(t-i-1) ∣ (taylor (C y) q).coeff i)
    (j : ℕ) : π^(t-j) ∣ (taylor (C y) ((Polynomial.X-C U)*q)).coeff j := by
  rw [taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
  apply dvd_add
  · cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul,← Nat.sub_sub]
      exact hp j
  rw [← taylor_C (C y) (C y - U),← taylor_mul]
  exact restore hu hp j
end Koala73.Polar.ScaleBoard
end
end

/- ScaleBoardSeed73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {π U l : A[X]} {y : A}
    {q : Polynomial (Polynomial A)} {t m : ℕ}
theorem lifted {B : Type*} [CommRing B] {p : B[X]} {v b : B} (j : ℕ)
    (hp : b^(t-j) ∣ (taylor v p).coeff j) :
    (C b)^(t-j) ∣ (taylor (C v) (p.map C)).coeff j := by
  rw [← map_taylor,coeff_map,← map_pow]
  exact map_dvd C hp
theorem rows {B : Type*} [CommRing B] {a b c : B[X]} {r v : B}
    (ha : ∀ i, r^(t-i) ∣ (taylor v a).coeff i)
    (hb : ∀ i, r^(t-i) ∣ (taylor v b).coeff i)
    (hc : ∀ i, r^(t-i) ∣ (taylor v c).coeff i) (j : ℕ) :
    (C r)^(t-j) ∣ (taylor (C v) (cubic a b c 0)).coeff j := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
    coeff_add,coeff_mul_C]
  exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
    (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge [IsDomain A] (he : q.natDegree = m) (hm : 0 < m) (ht : t ≤ m)
    (hl : π ∣ l) (hu : π ∣ C y - U) (hp : ∀ i, π^(t-i) ∣ (taylor (C y) q).coeff i) :
    C (π^(t^2)) ∣ seed m l U q := by
  have hd := natDegree_derivative_le q
  rw [he] at hd
  have he' := (natDegree_map_eq_of_injective C_injective q).trans he
  have hc : (cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
      (C l*derivative q) 0).natDegree ≤ m := by
    apply cubic_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X_sub_C]
      omega
    · exact (natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
    · exact (natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
    simp
  rw [seed,probe,output,← Tangent.shift he' hc (C (C y)),map_pow]
  exact square ht (fun j => lifted j (hp j))
    (rows (target hu (y_contact hp)) (restore hl (x_contact hp)) (restore hl (y_contact hp)))
end Koala73.Polar.ScaleBoard
end
end

/- ScaleBoardContent73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {m t : ℕ} {x y : F} {S : Finset F}
    {U : F[X]} {q : Polynomial (Polynomial (Polynomial F))}
theorem at_site (he : q.natDegree = m) (hm : 0 < m) (ht : t ≤ m)
    (hx : x ∈ S) (hy : U.eval x = y)
    (hp : ∀ j, (Polynomial.X-C (C x))^(t-j) ∣ (taylor (C (C y)) q).coeff j) :
    (Polynomial.X-C (C x))^(t^2) ∣ (board m S U q).content := by
  have hl : Polynomial.X-C x ∣ nodes S := dvd_prod_of_mem (fun i => Polynomial.X-C i) hx
  have hu : Polynomial.X-C x ∣ C y - U := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_C,hy,sub_self]
  have hl' := _root_.map_dvd (mapRingHom (C (R:=F))) hl
  have hu' := _root_.map_dvd (mapRingHom (C (R:=F))) hu
  rw [coe_mapRingHom,Polynomial.map_sub,map_X,map_C] at hl' hu'
  rw [Polynomial.map_sub,map_C] at hu'
  exact dvd_content_iff_C_dvd.mpr (local_charge he hm ht hl' hu' hp)
theorem coprime (h : x ≠ y) : IsCoprime (Polynomial.X-C (C x)) (Polynomial.X-C (C y)) := by
  apply isCoprime_X_sub_C_of_isUnit_sub
  rw [← map_sub]
  exact (sub_ne_zero.mpr h).isUnit.map C
variable {ι : Type*} {T : Finset ι} {u v : ι → F} {w : ι → ℕ}
def divisor (T : Finset ι) (u : ι → F) (w : ι → ℕ) :=
  ∏ i ∈ T, (Polynomial.X - C (u i))^(w i^2)
theorem degree (T : Finset ι) (u : ι → F) (w : ι → ℕ) :
    (divisor T u w).natDegree = ∑ i ∈ T, w i^2 := by
  rw [divisor,natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
theorem product (he : q.natDegree = m) (hm : 0 < m)
    (hi : Set.InjOn u ↑T) (hx : ∀ i ∈ T, u i ∈ S) (hy : ∀ i ∈ T, U.eval (u i) = v i)
    (ht : ∀ i ∈ T, w i ≤ m)
    (hp : ∀ i ∈ T, ∀ j, (Polynomial.X-C (C (u i)))^(w i-j) ∣ (taylor (C (C (v i))) q).coeff j) :
    (divisor T u w).map C ∣ (board m S U q).content := by
  rw [divisor,← coe_mapRingHom,map_prod]
  simp only [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
  apply prod_dvd_of_coprime
  · intro i hi₁ j hi₂ h
    exact (coprime (x:=u i) (y:=u j) (fun h' => h (hi hi₁ hi₂ h'))).pow
  exact fun i h => at_site he hm (ht i h) (hx i h) (hy i h) (hp i h)
theorem charge (he : q.natDegree = m) (hm : 0 < m)
    (hn : board m S U q ≠ 0)
    (hi : Set.InjOn u ↑T) (hx : ∀ i ∈ T, u i ∈ S) (hy : ∀ i ∈ T, U.eval (u i) = v i)
    (ht : ∀ i ∈ T, w i ≤ m)
    (hp : ∀ i ∈ T, ∀ j, (Polynomial.X-C (C (u i)))^(w i-j) ∣ (taylor (C (C (v i))) q).coeff j) :
    ∑ i ∈ T, w i ^ 2 ≤ (board m S U q).content.natDegree := by
  have hb := natDegree_le_of_dvd (product he hm hi hx hy ht hp) (mt content_eq_zero_iff.mp hn)
  rwa [natDegree_map_eq_of_injective C_injective,degree] at hb
end Koala73.Polar.ScaleBoard
end
end

/- ScaleBoardBill73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H c M A : ℕ} {s S : Finset F}
    {P q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f : F → F[X]}
theorem split_saving (hp : P ≠ 0) (hx : ∀ i, (P.coeff i).natDegree ≤ e)
    (hs : c ≤ P.content.natDegree) (j : ℕ) : (P.primPart.coeff j).natDegree ≤ e-c := by
  by_cases hj : P.primPart.coeff j = 0
  · simp [hj]
  have h := congrArg (fun R : Polynomial (Polynomial (Polynomial F)) => R.coeff j)
    (eq_C_content_mul_primPart P)
  rw [coeff_C_mul] at h
  have hh := hx j
  rw [h,natDegree_mul (mt content_eq_zero_iff.mp hp) hj] at hh
  omega
variable [Fintype F] [CharP F p]
theorem bill (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n) (hu : U.natDegree ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hi : Top q s f d)
    (hsave : board m S U q ≠ 0 → c ≤ (board m S U q).content.natDegree) :
    s.card*(A-d) ≤ priceTag M (e-c) (A-d)*H := by
  let P := board m S U q
  let v := fun z : F => (cert q m).map (evalRingHom z) = 0
  let a := s.filter v
  let b := s.filter fun z => ¬v z
  have ha : a.card ≤ (4*M+1)*H :=
    ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
  have hp : b.card*(A-d) ≤ 2*(e-c)*(2*M*H) := by
    by_cases hv : b.Nonempty
    · obtain ⟨z,hz'⟩ := hv
      have hz₀ : (cert q m).map (evalRingHom z) ≠ 0 := (mem_filter.mp hz').2
      obtain ⟨hdeg,hsep,_⟩ := spec_deg he hm hz₀
      have hP : P ≠ 0 := by
        have hw : specialize P z ≠ 0 := by
          rw [show P = board m S U q from rfl,read_board,← seed_eq]
          exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
        exact fun h => hw (by rw [h,specialize,Polynomial.map_zero])
      have hPx (i : ℕ) : (P.coeff i).natDegree ≤ e :=
        seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
          (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
          (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
      have hPz (i : ℕ) : narrow (P.coeff i) (2*M*H) :=
        ((Size.deg F).lift.lift.up
          (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
      obtain ⟨hd,_,hz''⟩ := split_bounds hP hPx hPz
      have hx' := split_saving hP hPx (hsave hP)
      have hww : P.primPart.natDegree ≤ 2*M := by
        rw [natDegree_primPart]
        exact (seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
      apply Koala73.Polar.total (isPrimitive_primPart P) hx' hz''
        ((Nat.mul_le_mul (Nat.sub_le e c) hww).trans_lt hc.large)
      intro w hw
      obtain ⟨hw',hc'⟩ := mem_filter.mp hw
      obtain ⟨T,hT,hA,ht'⟩ := ht.rich w hw'
      obtain ⟨h₁,h₂⟩ := due (hM.trans_lt hc.fac) he hm hy
        (hd.trans_lt hc.characteristic) (show P = board m S U q from rfl) (z:=w) hc'
        hT ht' (hr w hw') (hi w hw' (by rwa [he]))
      exact ⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hcard : a.card+b.card = s.card := card_filter_add_card_filter_not ..
  rw [← hcard,add_mul,add_comm,priceTag,add_mul]
  exact Nat.add_le_add (by rwa [mul_assoc (2*(e-c))]) (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar.ScaleBoard
end
end

/- ScaleAssignOrd73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] [IsDomain A] {π y : A} {P Q : Polynomial A} {u m : ℕ}
def ord (π y : A) (u : ℕ) (P : Polynomial A) :=
  multiplicity (C π) ((taylor y P).comp (C (π^u) * Polynomial.X))
theorem ord_nonzero (hp : Prime π) (hP : P ≠ 0) :
    (taylor y P).comp (C (π^u)*Polynomial.X) ≠ 0 := by
  rwa [Ne,comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero u hp.ne_zero)),taylor_eq_zero]
theorem ord_mul [UniqueFactorizationMonoid A] (hp : Prime π) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ord π y u (P*Q) = ord π y u P + ord π y u Q := by
  have h : Prime (C π) := prime_C_iff.mpr hp
  rw [ord,taylor_mul,mul_comp]
  exact multiplicity_mul h (FiniteMultiplicity.of_prime_left h
    (mul_ne_zero (ord_nonzero hp hP) (ord_nonzero hp hQ)))
theorem ord_coeff (hp : Prime π) (j : ℕ) :
    π^(ord π y u P - j*u) ∣ (taylor y P).coeff j := by
  have hh : (C π)^ord π y u P ∣ (taylor y P).comp (C (π^u)*Polynomial.X) :=
    pow_multiplicity_dvd _ _
  rw [← map_pow] at hh
  have ht := (C_dvd_iff_dvd_coeff _ _).mp hh j
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm u j] at ht
  by_cases hj : j*u ≤ ord π y u P
  · apply (mul_dvd_mul_iff_right (pow_ne_zero (j*u) hp.ne_zero)).mp
    rwa [← pow_add,Nat.sub_add_cancel hj]
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _
theorem le_ord [UniqueFactorizationMonoid A] (hp : Prime π) (hP : P ≠ 0)
    (hv : ∀ j, π^(m-j*u) ∣ (taylor y P).coeff j) : m ≤ ord π y u P := by
  have h : Prime (C π) := prime_C_iff.mpr hp
  apply (FiniteMultiplicity.of_prime_left h (ord_nonzero (y:=y) (u:=u) hp hP)).le_multiplicity_of_pow_dvd
  rw [← map_pow,C_dvd_iff_dvd_coeff]
  intro j
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm u j]
  apply dvd_trans (pow_dvd_pow π (show m ≤ m-j*u+j*u by omega))
  rw [pow_add]
  exact mul_dvd_mul (hv j) (dvd_refl _)
theorem ord_lead (hp : Prime π) :
    π^(ord π y u P - P.natDegree*u) ∣ P.leadingCoeff := by
  have h := ord_coeff (P:=P) (y:=y) (u:=u) hp (taylor y P).natDegree
  rwa [coeff_natDegree,natDegree_taylor,leadingCoeff_taylor] at h
theorem ord_le (hp : Prime π) (hP : P.IsPrimitive) :
    ord π y u P ≤ P.natDegree*u := by
  by_contra! ht
  have hh : C π ∣ taylor y P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    by_cases hj : j ≤ P.natDegree
    · have hl := Nat.mul_le_mul_right u hj
      exact dvd_trans (dvd_pow_self π (show ord π y u P - j*u ≠ 0 by omega)) (ord_coeff hp j)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]
    exact dvd_zero _
  obtain ⟨G,hG⟩ := hh
  have hc := congrArg (taylor (-y)) hG
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hc
  exact hp.not_isUnit (hP π ⟨_,hc⟩)
end Koala73.Polar.ScaleProfile
end
end

/- ScaleBoardOrd73 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open ScaleProfile
open Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A : ℕ} {s S : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f : F → F[X]}
variable {ι : Type*} {T : Finset ι} {u v : ι → F}
def contact (q : Polynomial (Polynomial (Polynomial F))) (x y : F) :=
  ord (Polynomial.X-C (C x)) (C (C y)) 1 q
variable [Fintype F] [CharP F p]
end Koala73.Polar.ScaleBoard
end
end

/- FairSum71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
def Fee (A d B L : ℕ) (S : Finset F) (U : F[X]) (q : Aj) : Prop :=
  ∀ {s : Finset F} {f : F → F[X]}, Instance S U f s A d → Rooted q s f → s.card ≤ L →
    s.card*(A-d) ≤ B * highZ q + q.natDegree*(A-d)
theorem fee_const (hm : q.natDegree = 0) (hn : q ≠ 0) (hp : A-d ≤ B) : Fee A d B L S U q := by
  intro s f ht hr _
  apply (Nat.mul_le_mul_right _ (constant_label hn hm hr)).trans
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hp).trans (Nat.le_add_right _ _)
theorem fee_fixed (hm : highZ q = 0) (hn : q ≠ 0) : Fee A d B L S U q := by
  intro s f ht hr _
  exact (Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem fee_mul (hb : Fee A d B L S U b) (hq : Fee A d B L S U q)
    (hn : b*q ≠ 0) : Fee A d B L S U (b*q) := by
  intro s f ht hr hL
  obtain ⟨hb',hq'⟩ := mul_ne_zero_iff.mp hn
  let P₁ := fun z => (specialize b z).eval (f z) = 0
  let a := s.filter P₁
  let v := s.filter fun z => ¬P₁ z
  have ha : a ⊆ s := filter_subset _ _
  have hv : v ⊆ s := filter_subset _ _
  have h₁ : Rooted b a f := fun z hz => (mem_filter.mp hz).2
  have h₂ : Rooted q v f := by
    intro z hz
    have h := hr z (hv hz)
    rw [specialize,Polynomial.map_mul,eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
  have hx := hb (ht.subset ha) h₁ ((card_le_card ha).trans hL)
  have hy := hq (ht.subset hv) h₂ ((card_le_card hv).trans hL)
  have hs : a.card+v.card = s.card := card_filter_add_card_filter_not ..
  rw [← hs,add_mul,highZ_mul hb' hq',mul_add,natDegree_mul hb' hq',add_mul]
  omega
theorem fee_all (hp : A-d ≤ B) (hn : q ≠ 0)
    (h : ∀ b : Aj, b ∣ q → Irreducible b → 0 < b.natDegree → 0 < highZ b →
      Fee A d B L S U b) : Fee A d B L S U q := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hn rfl)
  | unit u hu =>
    obtain ⟨x,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact fee_const (natDegree_C _) hn hp
  | mul a i ha hi ih =>
    have hi' : Fee A d B L S U i := by
      by_cases hy : i.natDegree = 0
      · exact fee_const hy hi.ne_zero hp
      by_cases hz : highZ i = 0
      · exact fee_fixed hz hi.ne_zero
      exact h i (dvd_mul_right _ _) hi (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)
    intro s f ht hr hL
    exact fee_mul hi' (ih ha fun b hb => h b (hb.trans (dvd_mul_left a i))) hn ht hr hL
end Koala73.Polar.ScaleBoard
end
end

/- FairPull71 -/
section
/- Frobenius pullback saves a factor p in the label degree. Adapted from ScalePrice73. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
def tollRate (M B g : ℕ) := 4*B + (4*M+1)*g
theorem price_small (hk : k ≤ M) (hb : k*e ≤ B) :
    priceTag k e h ≤ tollRate M B h := by
  rw [priceTag,tollRate,show 2*e*(2*k) = 4*(k*e) by ring]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hb)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))
theorem flat_rate (h₁ : M*e ≤ p*B) (h₂ : p*k ≤ H) (h₃ : k ≤ H) :
    priceTag M e h * k ≤ tollRate M B h * H := by
  unfold priceTag tollRate
  rw [Nat.add_mul _ _ k,Nat.add_mul _ _ H]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h₃)
  calc
    _ = 4*(M*e)*k := by ring
    _ ≤ 4*(p*B)*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h₁)
    _ = 4*B*(p*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem fee_fleck (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (hs : n+4*M*E+L*E < Fintype.card F) (hq : M*e ≤ p*B)
    (hne : q ≠ 0) (hM : q.natDegree ≤ M) (hw : Fit q E d)
    (hz : 0 < highZ q) (hflat : fleck q = 0) :
    Fee A d (tollRate M B (A-d)) L S U q := by
  intro t g ht hr hL
  have hp : p.Prime := Fact.out
  obtain ⟨b,hb⟩ := pull_back hflat hp.ne_zero
  have hh : highZ b*p ≤ highZ q := by
    apply (Nat.le_div_iff_mul_le hp.pos).mp
    apply highZ_le.mpr
    intro i j
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    have hv := highZ_le.mp (le_refl (highZ q)) i j
    conv at hv => lhs; rw [← hb,coeff_map,coe_mapRingHom,coeff_map]
    exact (natDegree_expand p ((b.coeff i).coeff j)).ge.trans hv
  obtain ⟨hwb,hdb⟩ := pull_fit hb hp.pos hw
  have hnb : b ≠ 0 := by
    intro h
    rw [h,Polynomial.map_zero] at hb
    exact hne hb.symm
  let u := frobenius F p
  have hi : Function.Injective u := frobenius_inj F p
  have htu := ht.relabel u hi
  have hrt : Rooted b (t.image u) (g ∘ Function.invFun u) := by
    intro z hzt
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hzt
    rw [Function.comp_apply,Function.leftInverse_invFun hi]
    change eval (g x) (specialize b (x^p)) = 0
    rw [pull_eval hb]
    exact hr x hx
  have hcard : n+4*M*E+(t.image u).card*E < Fintype.card F := by
    rw [card_image_of_injective _ hi]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right E hL) _).trans_lt hs
  have hu := scale_cost hc hn (le_refl (highZ b)) hnb (hdb.le.trans hM) hwb htu hrt hcard
  rw [card_image_of_injective _ hi,hdb] at hu
  rw [mul_comm] at hh
  exact hu.trans (Nat.add_le_add_right (flat_rate hq hh (pull_cost hb hp.one_lt hz).le) _)
end Koala73.Polar.ScaleBoard
end
end

/- OrbitMove71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
section
variable {A : Type*} [CommRing A]
    {E d : ℕ} {q : Polynomial (Polynomial A)} {c : A}
theorem fit_hasse (hf : Fit q E d) (j : ℕ) :
    Fit (hasseDeriv j q) (E-j*d) d := by
  intro i hi
  rw [hasseDeriv_coeff] at hi ⊢
  have h := hf (i+j) (right_ne_zero_of_mul hi)
  rw [Nat.add_mul] at h
  rw [← C_eq_natCast]
  exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by omega)
theorem shift_hasse (j : ℕ) :
    hasseDeriv j (shift E d c q) = shift (E-j*d) d c (hasseDeriv j q) := by
  ext i : 2
  rw [hasseDeriv_coeff,coeff_shift,coeff_shift,hasseDeriv_coeff,Nat.add_mul,
    Nat.sub_sub,add_comm (i*d),← C_eq_natCast,warp_const]
theorem shift_taylor (hf : Fit q E d) (j : ℕ) {g : A[X]} (hg : g.natDegree ≤ d) :
    (taylor (warp d c g) (shift E d c q)).coeff j =
      warp (E-j*d) c ((taylor g q).coeff j) := by
  rw [taylor_coeff,taylor_coeff,shift_hasse,(fit_hasse hf j).eval_shift hg]
end
section
variable {A : Type*} [CommRing A] [IsDomain A] {π y z : A}
    {P : Polynomial A} {m : ℕ}
theorem change_ord [UniqueFactorizationMonoid A] (hp : Prime π) (hn : P ≠ 0)
    (hz : π ∣ z-y) : ord π y 1 P ≤ ord π z 1 P := by
  obtain ⟨r,hr⟩ := hz
  have he : (taylor z P).comp (C (π^1)*Polynomial.X) =
      taylor r ((taylor y P).comp (C (π^1)*Polynomial.X)) := by
    rw [sub_eq_iff_eq_add.mp hr]
    simp only [taylor_apply,comp_assoc,add_comp,X_comp,C_comp,mul_comp,map_add,map_mul,
      pow_one,mul_add,add_assoc]
  have hb : C π ^ ord π y 1 P ∣ (taylor y P).comp (C (π^1)*Polynomial.X) :=
    pow_multiplicity_dvd _ _
  have h : Prime (C π) := prime_C_iff.mpr hp
  apply (FiniteMultiplicity.of_prime_left h
    (ord_nonzero (y:=z) (u:=1) hp hn)).le_multiplicity_of_pow_dvd
  rw [he]
  obtain ⟨T,hT⟩ := hb
  rw [hT,taylor_mul,taylor_pow,taylor_C]
  exact dvd_mul_right _ _
theorem warp_power_dvd {E : ℕ} {f : A[X]} {x c : A}
    (hf : f.natDegree ≤ E) (hd : (Polynomial.X - C x)^m ∣ f)
    {π' : A[X]} (hw : π' ∣ warp 1 c (Polynomial.X - C x)) :
    π'^m ∣ warp E c f := by
  by_cases hn : f = 0
  · rw [hn,warp_zero]
    exact dvd_zero _
  obtain ⟨g,hg⟩ := hd
  rw [hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (right_ne_zero_of_mul (hg ▸ hn)),natDegree_pow,natDegree_X_sub_C] at hf
  have hh := warp_mul (c:=c) (f:=(Polynomial.X-C x)^m) (E:=m*1)
    (by rw [natDegree_pow,natDegree_X_sub_C]) (show g.natDegree ≤ E-m from by omega)
  rw [mul_one,Nat.add_sub_of_le (show m ≤ E by omega)] at hh
  have h₀ := warp_pow (c:=c) (show (Polynomial.X-C x).natDegree ≤ 1 from (natDegree_X_sub_C _).le) m
  rw [mul_one] at h₀
  rw [hg,hh,h₀]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw m) _
end
section
variable {F : Type*} [Field F] {q : Polynomial (Polynomial (Polynomial F))}
    {E d : ℕ} {x y c : F}
theorem moved_value (hx : x ≠ c) {p : F[X]} (hp : p.natDegree ≤ d) :
    eval (C ((x-c)⁻¹)) (warp d (C c) (p.map C)) = C (p.eval x / (x-c)^d) := by
  have hv : (warp d c p).eval ((x-c)⁻¹) = p.eval x / (x-c)^d :=
    (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr hx))).mpr (warp_at hp hx)
  rw [← warp_map,eval_map_apply,hv]
theorem contact_shift (hx : x ≠ c) (hf : Fit q E d) (hq : q ≠ 0) :
    contact q x y ≤ contact (shift E d (C c) q) ((x-c)⁻¹) (y / (x-c)^d) := by
  have hn : shift E d (C c) q ≠ 0 := by
    intro hz
    apply hq
    apply support_eq_empty.mp
    rw [← shift_support (E:=E) (d:=d) (c:=C c),hz,support_zero]
  have hp := prime_X_sub_C (C ((x-c)⁻¹))
  have hb : Polynomial.X - C (C ((x-c)⁻¹)) ∣
      (C (C (y/(x-c)^d)) - warp d (C c) (C (C y))) := by
    have ha := moved_value hx (show (C y).natDegree ≤ d by simp)
    rw [map_C,eval_C] at ha
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,ha,sub_self]
  have ht : Polynomial.X - C (C ((x-c)⁻¹)) ∣
      warp 1 (C c) (Polynomial.X - C (C x)) := by
    have ha := moved_value hx (show (Polynomial.X - C x).natDegree ≤ 1 from
      (natDegree_X_sub_C _).le)
    rw [Polynomial.map_sub,Polynomial.map_X,map_C,eval_sub,eval_X,eval_C,sub_self,
      zero_div,map_zero] at ha
    rwa [dvd_iff_isRoot,IsRoot.def]
  refine le_trans ?_ (change_ord hp hn hb)
  apply le_ord hp hn
  intro j
  have hg : (C (C y)).natDegree ≤ d := by simp
  rw [shift_taylor hf j hg]
  apply warp_power_dvd _ _ ht
  · rw [taylor_coeff]
    exact (fit_hasse hf j).eval_le hg
  exact ord_coeff (prime_X_sub_C (C x)) j
end
end Koala73.Polar.ScaleBoard
end
end

/- OrbitFlat71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Module ScaleProfile Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F] {m p d n E e H M A : ℕ} {s S : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f : F → F[X]} {c : F}
theorem move_exact (h : Instance S U f s A d) (hc : c ∉ S) :
    ∃ S' : Finset F, ∃ U' : F[X], S'.card = S.card ∧ U'.natDegree ≤ S.card ∧
      (∀ x ∈ S, (x-c)⁻¹ ∈ S') ∧ (∀ x ∈ S, U'.eval ((x-c)⁻¹) = U.eval x / (x-c)^d) ∧
      Instance S' U' (fun z => warp d c (f z)) s A d := by
  let x := fun t : F => (t-c)⁻¹
  have hi : Function.Injective x := by
    intro u v huv
    exact sub_left_inj.mp (inv_injective huv)
  let w := fun t => U.eval t / (t-c)^d
  let u := Lagrange.interpolate S x w
  have hu (t : F) (ht : t ∈ S) : u.eval (x t) = w t :=
    Lagrange.eval_interpolate_at_node w hi.injOn ht
  refine ⟨S.image x,u,card_image_of_injective _ hi,?_,fun _ ht => mem_image_of_mem x ht,
    hu,?_,fun z hz => warp_deg (h.deg z hz),?_⟩
  · by_cases he : u = 0
    · simp [he]
    exact ((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
  · intro z hz y hy he
    exact h.diff hz hy (warp_inj _ _ he)
  intro z hz
  obtain ⟨T,hT,ht,ha⟩ := h.rich z hz
  refine ⟨T.image x,image_mono x hT,by rwa [card_image_of_injective _ hi],?_⟩
  intro a ha'
  obtain ⟨t,h₁,rfl⟩ := mem_image.mp ha'
  have htc : t ≠ c := by intro he; exact hc (he ▸ hT h₁)
  rw [hu _ (hT h₁)]
  apply (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
  exact (warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem charge_move {S' : Finset F} {U' : F[X]}
    (hc : c ∉ S) (he : q.natDegree = m) (hm : 0 < m)
    (hx : Fit q E d) (hprim : q.IsPrimitive)
    (hs : ∀ x ∈ S, (x-c)⁻¹ ∈ S') (hu : ∀ x ∈ S, U'.eval ((x-c)⁻¹) = U.eval x / (x-c)^d)
    (hn : board m S' U' (shift E d (C c) q) ≠ 0) :
    ∑ x ∈ S, contact q x (U.eval x)^2 ≤
      (board m S' U' (shift E d (C c) q)).content.natDegree := by
  have hq : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at he
    exact hm.ne he
  have hi : Function.Injective (fun x : F => (x-c)⁻¹) := by
    intro x y h
    exact sub_left_inj.mp (inv_injective h)
  refine charge (w:=fun x => contact q x (U.eval x)) (shift_deg.trans he) hm hn
    hi.injOn hs hu ?_ ?_
  · intro x _
    simpa only [contact,he,mul_one] using
      ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
  intro x h j
  have hs' := contact_shift (y:=U.eval x) (show x ≠ c by intro hh; exact hc (hh ▸ h)) hx hq
  apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
  simpa only [contact,mul_one] using
    ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x / (x-c)^d)))
      (prime_X_sub_C (C ((x-c)⁻¹))) j
variable [Fintype F] [CharP F p]
theorem contact_flat (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) (hprim : q.IsPrimitive) :
    s.card*(A-d) ≤ priceTag M (e - ∑ x ∈ S, contact q x (U.eval x)^2) (A-d)*H := by
  let t := resultant q (derivative q) m m * resultant q (fleck q) m m
  have ht' : t.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  obtain ⟨c,hcs,hc₁,hc₂⟩ := choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
    ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
  obtain ⟨S',U',hS',hU',hs',hu',htm⟩ := move_exact ht hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := hx.shifting (C c)
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [t] at hc₁
  rw [eval_mul] at hc₁
  refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move hcs he hm hx hprim hs' hu')
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar.ScaleBoard
end
end

/- ScaleAssignMass73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π y : κ → F[X]} {u : κ → ℕ} {P Q : (F[X])[X]}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
structure Separate (S : Finset ι) (x : ι → F) (J : Finset κ) (π : κ → F[X]) : Prop where
  inj : Set.InjOn x S
  prime : ∀ i ∈ J, Prime (π i)
  pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → IsCoprime (π i) (π j)
  cross : ∀ i ∈ S, ∀ j ∈ J, IsCoprime (τ - C (x i)) (π j)
theorem Separate.degree (h : Separate S x J π) {t : ι → ℕ} {p : κ → ℕ}
    (hg : g ≠ 0) (hs : ∀ i ∈ S, (τ-C (x i))^(t i) ∣ g)
    (hp : ∀ j ∈ J, (π j)^(p j) ∣ g) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, (π j).natDegree * p j ≤ g.natDegree := by
  have hc : IsCoprime (∏ i ∈ S, (τ-C (x i))^(t i)) (∏ j ∈ J, (π j)^(p j)) :=
    IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj => (h.cross i hi j hj).pow
  have hx : (∏ i ∈ S, (τ-C (x i))^(t i)) ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ hs
    intro i hi k hk hne
    have hij : x i ≠ x k := fun he => hne (h.inj hi hk he)
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  have hy : (∏ j ∈ J, (π j)^(p j)) ∣ g :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hn => (h.pair i hi j hj hn).pow) hp
  have hu := natDegree_le_of_dvd (hc.mul_dvd hx hy) hg
  have hs' (i) (_ : i ∈ S) := pow_ne_zero (t i) (X_sub_C_ne_zero (x i))
  have hp' (j) (hj : j ∈ J) := pow_ne_zero (p j) (h.prime j hj).ne_zero
  rw [natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
    natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one,mul_comm] using hu
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignBend73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {D α β : A} {P Q : A[X]} {u : ℕ}
def adjust (α : A) (P : A[X]) :=
  ∑ j ∈ P.support, C (P.coeff j * α^(P.natDegree-j))*Polynomial.X^j
theorem adjust_coeff (α : A) (P : A[X]) (j : ℕ) :
    (adjust α P).coeff j = P.coeff j * α^(P.natDegree-j) := by
  rw [adjust,finsetSum_coeff,sum_eq_single j]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
  intro hj
  rw [notMem_support_iff.mp hj,zero_mul,map_zero,zero_mul,coeff_zero]
theorem adjust_degree (α : A) (P : A[X]) : (adjust α P).natDegree = P.natDegree := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [adjust_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
  by_cases hP : P = 0
  · rw [hP,natDegree_zero]
    exact Nat.zero_le _
  apply le_natDegree_of_ne_zero
  rw [adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP
theorem adjust_lead (α : A) (P : A[X]) : (adjust α P).leadingCoeff = P.leadingCoeff := by
  rw [← coeff_natDegree,adjust_degree,adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
theorem adjust_ne (α : A) (hP : P ≠ 0) : adjust α P ≠ 0 :=
  leadingCoeff_ne_zero.mp (by rw [adjust_lead]; exact leadingCoeff_ne_zero.mpr hP)
theorem adjust_comp (α : A) (P : A[X]) :
    (adjust α P).comp (C α * Polynomial.X) = C (α^P.natDegree) * P := by
  ext i
  rw [comp_C_mul_X_coeff,adjust_coeff,coeff_C_mul]
  by_cases hi : i ≤ P.natDegree
  · rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi,mul_comm]
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),zero_mul,zero_mul,mul_zero]
variable [IsDomain A]
theorem adjust_mul (hα : α ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    adjust α (P*Q) = adjust α P * adjust α Q := by
  apply sub_eq_zero.mp
  apply (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hα)).mp
  rw [sub_comp,mul_comp,adjust_comp,adjust_comp,adjust_comp,natDegree_mul hP hQ,pow_add,map_mul]
  ring
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignLift73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def grade (d : ℕ) (P : Tri) := (Bivariate.swap (Polar.scaled d P)).natDegree
theorem grade_fit (d : ℕ) (P : Tri) : Fit P (grade d P) d := weight_iff.mpr le_rfl
theorem grade_mul (hp : P ≠ 0) (hq : Q ≠ 0) :
    grade d (P*Q) = grade d P + grade d Q := by
  rw [grade,Polar.scaled,mul_comp,map_mul]
  exact natDegree_mul
    ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hp))
    ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hq))
theorem lift_prime (hp : Prime g) : Prime (g.map C) := by
  rw [← MulEquiv.prime_iff Bivariate.swap,Bivariate.swap_map_C,prime_C_iff]
  exact hp
theorem lift_column {G : Bi} {p : ℕ} (hd : (g.map C)^p ∣ G) (i : ℕ) :
    g^p ∣ (Bivariate.swap G).coeff i := by
  have hh := _root_.map_dvd Bivariate.swap hd
  rw [map_pow,Bivariate.swap_map_C,← map_pow] at hh
  exact (C_dvd_iff_dvd_coeff _ _).mp hh i
theorem Separate.lift_degree (h : Separate S x J π) {t : ι → ℕ} {p : κ → ℕ} {G : Bi}
    (hg : G ≠ 0) (hs : ∀ i ∈ S, (ξ-C (C (x i)))^(t i) ∣ G)
    (hp : ∀ j ∈ J, ((π j).map C)^(p j) ∣ G) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, (π j).natDegree * p j ≤ G.natDegree := by
  let a := (Bivariate.swap G).natDegree
  have hn : (Bivariate.swap G).coeff a ≠ 0 := by
    rw [show a = _ from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
  have hh : ((Bivariate.swap G).coeff a).natDegree ≤ G.natDegree := by
    apply (axis_bound (q:=Bivariate.swap G)).mp
    exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
  apply le_trans _ hh
  refine h.degree hn ?_ (fun j hj => lift_column (hp j hj) a)
  intro i hi
  apply lift_column
  rw [Polynomial.map_sub,map_X,map_C]
  exact hs i hi
def siteValue (x r : ι → F) (P : Tri) (i : ι) :=
  ord (ξ-C (C (x i))) (C (C (r i))) 1 P
def contactMass (J : Finset κ) (π : κ → F[X]) (α β : κ → Bi) (u : κ → ℕ) (P : Tri) :=
  ∑ i ∈ J, (π i).natDegree * ord ((π i).map C) (β i) (u i) (adjust (α i) P)
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignLead73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
theorem contactMass_mul (hp : ∀ j ∈ J, Prime (π j))
    (ha : ∀ j ∈ J, ¬ (π j).map C ∣ α j) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    contactMass J π α β u (P*Q) = contactMass J π α β u P + contactMass J π α β u Q := by
  rw [contactMass,contactMass,contactMass,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hx : α j ≠ 0 := by
    intro hz
    apply ha j hj
    rw [hz]
    exact dvd_zero _
  rw [adjust_mul hx hP hQ,ord_mul (lift_prime (hp j hj)) (adjust_ne _ hP) (adjust_ne _ hQ),
    Nat.mul_add]
theorem contactMass_ge (hp : ∀ j ∈ J, Prime (π j)) (hn : Q ≠ 0)
    (hc : ∀ j ∈ J, ∀ i, (π j).map C ^ (M*u j-i*u j) ∣
      (taylor (β j) (adjust (α j) Q)).coeff i) :
    (∑ j ∈ J, (π j).natDegree * u j) * M ≤ contactMass J π α β u Q := by
  rw [contactMass,sum_mul]
  apply sum_le_sum
  intro j hj
  rw [mul_assoc,mul_comm (u j)]
  exact Nat.mul_le_mul_left _ (le_ord (lift_prime (hp j hj)) (adjust_ne _ hn) (hc j hj))
theorem Separate.lift_cost (h : Separate S x J π)
    (hπ : (∑ j ∈ J, (π j).natDegree * u j) = 2*b) (hP : P ≠ 0) :
    contactMass J π α β u P + P.natDegree*d + (∑ i ∈ S, (siteValue x r P i-P.natDegree)) ≤
      grade (d+2*b) P := by
  let p := fun j => ord ((π j).map C) (β j) (u j) (adjust (α j) P) - P.natDegree*u j
  have hl : (∑ i ∈ S, (siteValue x r P i-P.natDegree)) +
      (∑ j ∈ J, (π j).natDegree * p j) ≤ P.leadingCoeff.natDegree := by
    apply h.lift_degree (leadingCoeff_ne_zero.mpr hP)
    · intro i _
      simpa only [siteValue,mul_one] using
        ord_lead (π:=ξ-C (C (x i))) (y:=C (C (r i))) (P:=P) (u:=1) (prime_X_sub_C _)
    intro j hj
    simpa only [adjust_lead,adjust_degree,p] using ord_lead (P:=adjust (α j) P)
      (y:=β j) (u:=u j) (lift_prime (h.prime j hj))
  have hp : contactMass J π α β u P ≤ (∑ j ∈ J, (π j).natDegree * p j) + P.natDegree*(2*b) := by
    rw [← hπ,mul_sum,contactMass,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm P.natDegree,← mul_add]
    exact Nat.mul_le_mul_left _ (by unfold p; omega)
  have hw := grade_fit (d+2*b) P P.natDegree
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP)
  rw [coeff_natDegree,mul_add] at hw
  omega
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignRead73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
theorem ord_image {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B) {D y : A} (G : A[X]) {n : ℕ} {c : B}
    (hh : φ D ^ n ∣ c-φ y) : φ D ^ (ord D y n G) ∣ (G.map φ).eval c := by
  obtain ⟨L,hL⟩ := hh
  have ht : C D ^ ord D y n G ∣ (taylor y G).comp (C (D^n)*Polynomial.X) :=
    pow_multiplicity_dvd _ _
  have he := _root_.map_dvd (mapRingHom φ) ht
  simp only [coe_mapRingHom,Polynomial.map_pow,map_C,Polynomial.map_comp,Polynomial.map_mul,
    map_X,map_pow,map_taylor] at he
  have hy := _root_.map_dvd (evalRingHom L) he
  rw [map_pow,coe_evalRingHom,eval_C,eval_comp,eval_mul,eval_pow,eval_C,eval_X,← hL,taylor_eval,
    sub_add_cancel] at hy
  exact hy
theorem adjust_value (P : Tri) (B : Bi) (z : F) (f : F[X]) :
    (specialize (adjust B P) z).eval (B.map (evalRingHom z)*f) =
      B.map (evalRingHom z)^P.natDegree * (specialize P z).eval f := by
  have hh := congrArg (fun G : Tri => (specialize G z).eval f) (adjust_comp B P)
  simpa only [specialize,Polynomial.map_comp,Polynomial.map_mul,map_X,map_C,
    eval_comp,eval_mul,eval_C,eval_X,map_pow,Polynomial.map_pow,eval_pow,coe_mapRingHom] using hh
theorem pin_value {A B : Bi} {e : ℕ}
    (hi : IsCoprime g (A.map (evalRingHom z)))
    (hr : g^e ∣ A.map (evalRingHom z)*f-B.map (evalRingHom z)) :
    g ^ ord (g.map C) B e (adjust A P) ∣ (specialize P z).eval f := by
  apply (show IsCoprime (g^ord (g.map C) B e (adjust A P))
    (A.map (evalRingHom z)^P.natDegree) from hi.pow).dvd_of_dvd_mul_left
  rw [← adjust_value]
  have h := ord_image (mapRingHom (evalRingHom z)) (D:=g.map C) (y:=B) (adjust A P)
    (n:=e) (c:=A.map (evalRingHom z)*f) (by rwa [coe_mapRingHom,fixed_desc])
  rw [coe_mapRingHom,fixed_desc] at h
  exact h
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignTri73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
theorem Separate.clean (h : Separate S x J π)
    (hi : ∀ j ∈ J, IsCoprime (π j) ((α j).map (evalRingHom z))) :
    ∀ j ∈ J, ¬ (π j).map C ∣ α j := by
  intro j hj hd
  have ht := _root_.map_dvd (mapRingHom (evalRingHom z)) hd
  rw [coe_mapRingHom,fixed_desc] at ht
  exact (h.prime j hj).irreducible.coprime_iff_not_dvd.mp (hi j hj) ht
end Koala73.Polar.ScaleProfile
end
end

/- Complement71 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F] {m E d : ℕ} {S : Finset F} {U : F[X]}
variable {q r T : Polynomial (Polynomial (Polynomial F))}
local notation "ξ" => (Polynomial.X : (F[X])[X])
theorem complement (h : T = q*r) (hn : T ≠ 0) (ht : Fit T E d)
    (ho : ∀ x ∈ S, m ≤ contact T x (U.eval x)) :
    ∃ W, Fit q W d ∧ W + r.natDegree*d +
      (∑ x ∈ S, (m - r.natDegree - contact q x (U.eval x))) ≤ E := by
  subst T
  have hq := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  let w (x : F) := m - r.natDegree - contact q x (U.eval x)
  have hd : (∏ x ∈ S, (ξ-C (C x))^(w x)) ∣ r.leadingCoeff := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact (coprime hxy).pow
    intro x hx
    have hh := ho x hx
    unfold contact at hh
    rw [ord_mul (prime_X_sub_C (C x)) hq hr] at hh
    apply dvd_trans _ (ord_lead (P:=r) (y:=C (C (U.eval x))) (u:=1)
      (prime_X_sub_C (C x)))
    apply pow_dvd_pow
    unfold w contact
    rw [mul_one]
    omega
  have hl := natDegree_le_of_dvd hd (leadingCoeff_ne_zero.mpr hr)
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hl
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at hl
  have hw := grade_fit d r r.natDegree (by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hr)
  rw [coeff_natDegree] at hw
  have hb : ScaleProfile.grade d (q*r) ≤ E := weight_iff.mp ht
  rw [grade_mul hq hr] at hb
  refine ⟨ScaleProfile.grade d q,grade_fit d q,?_⟩
  change ScaleProfile.grade d q + r.natDegree*d + (∑ x ∈ S, w x) ≤ E
  omega
end Koala73.Polar.ScaleBoard
end
end

/- FairCost71 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Finset
theorem site_floor {k a v : ℕ} (hv : v ≤ k) :
    (min k a)^2 + 2*k*(a-k) ≤ v^2 + 2*k*(a-v) := by
  by_cases ht : v ≤ min k a
  · have hs : (min k a)^2 ≤ v^2 + 2*k*(min k a-v) := by
      calc
        _ = (v+(min k a-v))^2 := by rw [Nat.add_sub_of_le ht]
        _ = v^2 + (v+(min k a-v)+v)*(min k a-v) := by ring
        _ ≤ _ := by rw [Nat.add_sub_of_le ht]; gcongr; omega
    rw [show a-v = min k a-v+(a-k) by omega, mul_add, ← add_assoc]
    exact Nat.add_le_add_right hs _
  · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ k), mul_zero, add_zero]
    exact (Nat.pow_le_pow_left (by omega : min k a ≤ v) 2).trans (Nat.le_add_right _ _)
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W E d m : ℕ}
    (hl : ∀ x ∈ S, v x ≤ k) (hc : W + j*d + (∑ x ∈ S, (m-j-v x)) ≤ E) :
    k*(S.card+W)+k*W-k*k*d-(∑ x ∈ S, v x ^ 2) ≤
      k*S.card + 2*k*(E-j*d) - k*k*d - S.card*((min k (m-j))^2 + 2*k*((m-j)-k)) := by
  have hv := sum_le_sum (s:=S) (fun x hx => site_floor (a:=m-j) (hl x hx))
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum] at hv
  have hw : W + (∑ x ∈ S, (m-j-v x)) ≤ E-j*d := by omega
  have hh := Nat.mul_le_mul_left (2*k) hw
  rw [Nat.mul_add] at hh
  rw [show k * (S.card + W) + k*W = k*S.card + 2*k*W by ring]
  omega
variable {F : Type*} [Field F] {p M n E e d k W : ℕ}
theorem cap_factor [Fintype F] (hc : ScaleCap F p M n E e d) (hw : W ≤ E)
    (hk : k ≤ M) (hd : k*d ≤ W) :
    ScaleCap F p k n W (k*(n+W)+k*W-k*k*d) d := by
  have h₁ := scale_bridge hc.bound hc.expr hk
  have h₂ : k*(n+W)+k*W ≤ k*(n+E)+k*E := by gcongr
  have he : k*(n+W)+k*W-k*k*d ≤ e := by omega
  refine ⟨hk.trans_lt hc.fac, ?_, ?_, he.trans_lt hc.characteristic, ?_⟩
  · rw [mul_assoc]; omega
  · omega
  · exact (Nat.mul_le_mul he (Nat.mul_le_mul_left 2 hk)).trans_lt hc.large
end Koala73.Polar.ScaleBoard
end
end
/- QuotaTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Quota71
open Finset
def loss (k t : ℕ) : ℕ := (min k t)^2 + 2*k*(t-k)
def Quota (M m n E d q : ℕ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k+j ≤ M →
    k*(k*n + 2*k*(E-j*d) - k*k*d - n*loss k (m-j)) ≤ q
structure Profile (p N L n b A d m s M E H e q : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  quota : Quota M m n E d q
  flat : M*e ≤ p*q
  tight : (4*q+(4*M+1)*(A-d))*H + M*(A-d) < L*(A-d)
def scan (u q : ℕ) : Bool :=
  (List.range 36).all fun k => (List.range (36-k)).all fun j =>
    decide (k*(k*262144 + 2*k*(24*178469+70*u-j*(131071+u))
      - k*k*(131071+u) - 262144*loss k (24-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Quota 35 24 262144 (24*178469+70*u) (131071+u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first : Quota 35 24 262144 (24*178469+70*11498) (131071+11498) 1441875968 :=
  of_scan (by decide +kernel)
theorem middle : Quota 35 24 262144 (24*178469+70*11525) (131071+11525) 1444696064 :=
  of_scan (by decide +kernel)
theorem last : Quota 35 24 262144 (24*178469+70*12245) (131071+12245) 1519898624 :=
  of_scan (by decide +kernel)
theorem below {u q b a : ℕ} (hl : 11498 ≤ b+a) (hu : b+a ≤ u) (hu' : u ≤ 12245)
    (hc : Quota 35 24 262144 (24*178469+70*u) (131071+u) q) :
    Quota 35 24 262144 (24*178469+70*b) (131071+b-a) q := by
  intro k j hk hkj
  have hd : a ≤ 131071+b := by omega
  have hb : j*(131071+b-a) ≤ 24*178469+70*b :=
    (Nat.mul_le_mul_right _ (by omega : j ≤ 35)).trans (by omega)
  have he : j*(131071+u) ≤ 24*178469+70*u :=
    (Nat.mul_le_mul_right _ (by omega : j ≤ 35)).trans (by omega)
  have h₀ := Nat.mul_le_mul_right (u+a-b) (by omega : 2*j+k ≤ 70)
  have h₁ :
      2*(24*178469+70*b-j*(131071+b-a)) + k*(131071+u) ≤
      2*(24*178469+70*u-j*(131071+u)) + k*(131071+b-a) := by
    zify [hd,hb,he,show b ≤ u+a by omega] at h₀ ⊢
    linarith only [h₀, show (b:ℤ)+a ≤ u by omega]
  have h₂ := Nat.mul_le_mul_left k h₁
  rw [mul_add k (2*_),mul_add k (2*_),← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_comm k 2] at h₂
  refine le_trans ?_ (hc k j hk hkj)
  exact Nat.mul_le_mul_left k (Nat.sub_le_sub_right (by omega) _)
end Koala73.Polar.Quota71
end
end

/- FairPrime71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem fee_prime (hc : ScaleCap F p M S.card E e d)
    (hs : S.card+4*M*E+L*E < Fintype.card F) (hb : M*e ≤ p*B)
    (hq : Quota71.Quota M m S.card E d B)
    (hn : q*r ≠ 0) (hm : (q*r).natDegree ≤ M) (hw : Fit (q*r) E d)
    (ho : ∀ x ∈ S, m ≤ contact (q*r) x (U.eval x))
    (hi : Irreducible q) (hy : 0 < q.natDegree) (hz : 0 < highZ q) :
    Fee A d (tollRate M B (A-d)) L S U q := by
  rw [natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
  have hk : q.natDegree ≤ M := by omega
  intro t g ht hr hL
  by_cases hflat : fleck q = 0
  · exact fee_fleck hc le_rfl hs hb hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _)) hz hflat
      ht hr hL
  obtain ⟨W,hfit,hprice⟩ := complement rfl hn hw ho
  have hw' : W ≤ E := by omega
  have hd : q.natDegree*d ≤ W :=
    (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
  have hp := cap_factor hc hw' hk hd
  have hprim := hi.isPrimitive hy.ne'
  let v := fun x => contact q x (U.eval x)
  have hl (x : F) (_ : x ∈ S) : v x ≤ q.natDegree := by
    simpa only [v,contact,mul_one] using
      ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
  have he := (Nat.mul_le_mul_left q.natDegree (effective v hl hprice)).trans
    (hq q.natDegree r.natDegree hy hm)
  have hcard : S.card+4*q.natDegree*W+t.card*W < Fintype.card F := by
    apply lt_of_le_of_lt _ hs
    gcongr
  have hx := contact_flat hp le_rfl ht hr rfl hy le_rfl hfit (highZ_le.mp le_rfl)
    (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
  exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.ScaleBoard
end
end

/- ScaleAssignSource73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {ι κ : Type*} {S T : Finset ι} {J : Finset κ}
variable {x r : ι → F} {π : κ → F[X]} {α β : κ → (F[X])[X]} {u : κ → ℕ}
variable {P Q : Polynomial (Polynomial (Polynomial F))} {z : F}
variable {f g : F[X]} {m b d M : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
variable {E H w : ℕ} {v : Source F M E d H} {A B : Bi}
theorem bend_eq (v : Source F M E d H) (A : Bi) :
    bend v A = C (A^(M-(relation v).natDegree)) * adjust A (relation v) := by
  have hm := (relation_small (v:=v)).1
  ext i : 2
  rw [coeff_C_mul,adjust_coeff]
  have hh : (bend v A).coeff i = (relation v).coeff i * A^(M-i) := by
    by_cases hi : i < M+1
    · rw [bend,relation,ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
    rw [bend,relation,ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),
      ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),zero_mul]
  rw [hh]
  by_cases hi : i ≤ (relation v).natDegree
  · rw [mul_left_comm,← pow_add,show M-(relation v).natDegree+((relation v).natDegree-i) = M-i by omega]
  rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul,zero_mul,mul_zero]
theorem mark_eq (v : Source F M E d H) (A B : Bi) (i : ℕ) :
    mark v A B i = A^(M-(relation v).natDegree) * (taylor B (adjust A (relation v))).coeff i := by
  rw [mark,bend_eq,taylor_mul,taylor_C,coeff_C_mul]
theorem pin_of_marks {p D : F[X]} {t : ℕ} {v : Source F M E d H} {a c : Bi} (hp : Prime p)
    (ha : ¬ p.map (C : F →+* F[X]) ∣ a)
    (hd : p^t ∣ D) (hh : ∀ i : ℕ, i < M → (D^(M-i)).map (C : F →+* F[X]) ∣ mark v a c i) (i : ℕ) :
    (p.map (C : F →+* F[X])) ^ (M*t-i*t) ∣ (taylor c (adjust a (relation v))).coeff i := by
  rw [← Nat.sub_mul]
  by_cases hi : i < M
  · have h := _root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (M-i))
    rw [coe_mapRingHom,← pow_mul,mul_comm t,Polynomial.map_pow] at h
    have h' := h.trans (hh i hi)
    rw [mark_eq] at h'
    exact (lift_prime hp).pow_dvd_of_dvd_mul_left _ (fun hx => ha ((lift_prime hp).dvd_of_dvd_pow hx)) h'
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hi),zero_mul,pow_zero]
  exact one_dvd _
theorem shift_coeff {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {D a c : R} {G : R[X]} (hd : Prime D) (hg : G ≠ 0) (hc : D ∣ c-a)
    (hh : ∀ i, D^(m-i) ∣ (taylor a G).coeff i) (j : ℕ) :
    D^(m-j) ∣ (taylor c G).coeff j := by
  obtain ⟨L,hL⟩ := hc
  have hu : m ≤ ord D a 1 G := le_ord hd hg (by simpa only [mul_one] using hh)
  have h₁ : C D ^ m ∣ (taylor a G).comp (C D * Polynomial.X) := by
    simpa only [pow_one] using dvd_trans (pow_dvd_pow (C D) hu)
      (pow_multiplicity_dvd (C D) ((taylor a G).comp (C (D^1) * Polynomial.X)))
  have h₂ : C D ^ m ∣ (taylor c G).comp (C D * Polynomial.X) := by
    obtain ⟨Q,hQ⟩ := h₁
    refine ⟨taylor L Q,?_⟩
    have hx := congrArg (taylor L) hQ
    rw [taylor_mul,← map_pow,taylor_C] at hx
    rw [← map_pow,← hx]
    simp only [taylor_apply,comp_assoc,add_comp,mul_comp,X_comp,C_comp]
    rw [show c = D * L + a from sub_eq_iff_eq_add.mp hL,map_add,map_mul]
    ring_nf
  rw [← map_pow,C_dvd_iff_dvd_coeff] at h₂
  have he := h₂ j
  rw [comp_C_mul_X_coeff] at he
  by_cases hj : j ≤ m
  · apply (mul_dvd_mul_iff_right (pow_ne_zero j hd.ne_zero)).mp
    rwa [← pow_add,Nat.sub_add_cancel hj]
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _
theorem slots_coeff {S : Finset F} {U : F[X]} (hn : v ≠ 0)
    (hs : slots S U M E d H m v = 0) (x : F) (hx : x ∈ S) (j : ℕ) :
    (ξ-C (C x))^(m-j) ∣ (taylor (C (C (U.eval x))) (relation v)).coeff j := by
  have hc : τ-C x ∣ C (U.eval x) - U := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  have hu := _root_.map_dvd (mapRingHom (C (R:=F))) hc
  rw [coe_mapRingHom,Polynomial.map_sub,map_X,map_C,Polynomial.map_sub,map_C] at hu
  apply shift_coeff (prime_X_sub_C _) (relation_ne hn) hu _ j
  intro i
  by_cases hi : i < m
  · have hd : τ-C x ∣ nodes S := dvd_prod_of_mem (fun i => τ-C i) hx
    have hd' := _root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (m-i))
    rw [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hd'
    have hh := hd'.trans (read_block (nodes_ne S) (show narrow (1 : Bi) 0 from
      (Size.deg F).lift.one) (constant_height U) hs hi)
    have he : bend v 1 = relation v := by
      ext t : 2
      rw [bend_eq,coeff_C_mul,adjust_coeff,one_pow,one_pow,mul_one,one_mul]
    rwa [mark,he] at hh
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hi),pow_zero]
  exact one_dvd _
end Koala73.Polar.ScaleProfile
end
end

/- FairGenerate71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {M n E e p A d H k m h j W B L : ℕ}
variable {S s : Finset F} {U : F[X]} {f : F → F[X]} {q b r : Polynomial (Polynomial (Polynomial F))}
variable {P Q : Post F} {l w w' : ℕ} {t : Finset F} {g : F → F[X]}
theorem generate_contacts (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree l w Q.D.natDegree w')
    (he : E ≤ m*A+(l*P.D.natDegree+l*Q.D.natDegree)) (he' : 0 < E) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ (∀ x ∈ S, m ≤ contact q x (U.eval x)) ∧ Rooted q t g := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hh⟩ := relation_small (v:=v)
  refine ⟨relation v,relation_ne hv,hM,fun i hi =>
    (hf i hi).trans (Nat.sub_le _ _),hh,?_,?_⟩
  · intro x hx
    unfold contact
    apply ScaleProfile.le_ord (prime_X_sub_C _) (relation_ne hv)
    intro j
    rw [mul_one]
    exact ScaleProfile.slots_coeff hv h₁ x hx j
  intro z hz
  obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz
  have hd := forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
  have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
  have hj := hw.eval_le (ht.deg z hz)
  by_contra hn
  have hk := (natDegree_le_of_dvd hd hn).trans hj
  rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
      (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
  have := Nat.mul_le_mul_left m hA
  omega
end Koala73.Polar.ScaleBoard
end
end
