-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky066

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMatrix -/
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
variable {B C D h m v e : ℕ}
namespace Relay
variable (A : Relay e)
abbrev steps (m v : ℕ) := Fin (A.base.orders m v)
abbrev column (B C m v : ℕ) (j : ℕ) :=
  ↥(rect (A.base.width B j - A.charge m v j) (C+1-A.base.power m v j * e))
abbrev filling (B C m v : ℕ) := (j : A.steps m v) → A.column B C m v j
abbrev slots (B C m v : ℕ) := (j : A.steps m v) → ↥(rect (A.base.width B j) (C+1))
def entry (m v j k : ℕ) : Row :=
  (Polynomial.X^k * A.block m v k).coeff j
theorem entry_le (m v : ℕ) {j k : ℕ} (hk : j < k) : A.entry m v j k = 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag (m v j : ℕ) : A.entry m v j j ≠ 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact A.block_ne m v j
theorem entry_room (j k : ℕ) (p : A.column B C m v k) :
    A.entry m v j k * p.val ∈ rect (A.base.width B j) (C+1) := by
  rcases lt_or_ge j k with hh|hh
  · rw [A.entry_le _ _ hh,zero_mul]
    exact Submodule.zero_mem _
  rw [entry, Polynomial.coeff_X_pow_mul',ite_eq_left hh]
  have hw : A.base.width B k ≤ A.base.width B j := by
    unfold Station.width
    split <;> omega
  have hb := A.block_band m v k (j-k)
  exact rect_mul p.property (by omega) (by omega)
def vector (b : A.filling B C m v) (j : A.steps m v) : Row :=
  ∑ k : A.steps m v, A.entry m v j k * (b k).val
theorem vector_room (b : A.filling B C m v) (j : A.steps m v) :
    A.vector b j ∈ rect (A.base.width B j) (C+1) :=
  Submodule.sum_mem _ (fun k _ => A.entry_room j k (b k))
theorem vector_ne (b : A.filling B C m v) (hb : ∀ j, A.vector b j = 0) : b = 0 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply Subtype.ext
    have hz := hb i
    rw [vector, Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _ _)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h₁|h₁
      · have hz' : (b k).val = 0 := congrArg Subtype.val (ih k h₁)
        rw [hz',mul_zero]
      · rw [A.entry_le _ _ h₁,zero_mul]
    · exact fun hh => (hh (mem_univ i)).elim
def operator (B C D h m v : ℕ) : Series B C D h × A.filling B C m v →ₗ[L] A.slots B C m v where
  toFun p j := ⟨row A.base.x A.base.base j p.1 - A.vector p.2 j,
    Submodule.sub_mem _ ((A.base.clause B C D h m v j).shape p.1) (A.vector_room p.2 j)⟩
  map_add' p q := by
    ext j : 1
    apply Subtype.ext
    simp only [vector, Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      map_add,mul_add,sum_add_distrib]
    abel
  map_smul' a p := by
    ext j : 1
    apply Subtype.ext
    simp only [vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      map_smul, RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial (b : A.filling B C m v) : Wall :=
  ∑ k : A.steps m v, Polynomial.X^(k:ℕ) * A.block m v k * Polynomial.C (b k).val
theorem polynomial_coeff (b : A.filling B C m v) (j : A.steps m v) :
    (A.polynomial b).coeff j = A.vector b j := by
  rw [polynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C,vector,entry]
theorem room (B C D h m v : ℕ) :
    finrank L (A.slots B C m v) ≤ A.bill B C D h m v + finrank L (A.filling B C m v) := by
  rw [finrank_pi_fintype,finrank_pi_fintype,bill,← sum_add_distrib]
  simp only [column,rect_finrank,Clause.cost,clause]
  exact sum_le_sum fun i _ => by omega
end Relay
end Sheet
end Quartz71
end
end

/- QuartzCombine -/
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
variable {B C D h m v e : ℕ}
namespace Relay
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable (A : ι → Relay e)
abbrev packing (B C m v : ℕ) := (i : ι) → (A i).filling B C m v
abbrev slice (B C m v : ℕ) := (i : ι) → (A i).slots B C m v
def combine (B C D h m v : ℕ) :
    Series B C D h × packing A B C m v →ₗ[L] slice A B C m v :=
  LinearMap.pi fun i => ((A i).operator B C D h m v).comp
    ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies (S : Relay e) (m v : ℕ) (Q : Series B C D h) :=
  ∃ b : S.filling B C m v, Polynomial.X ^ S.base.orders m v ∣
    site S.base.x S.base.base Q - S.polynomial b
theorem choose (m v : ℕ) (P : Series B C D h →ₗ[L] W)
    (hc : (∑ i, (A i).bill B C D h m v) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let F := P.comp (LinearMap.fst L _ (packing A B C m v))
  let M := (combine A B C D h m v).prod F
  have hd : finrank L (slice A B C m v × W) <
      finrank L (Series B C D h × packing A B C m v) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype]
    conv_rhs => rhs; rw [finrank_pi_fintype]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (A i).bill B C D h m v),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => (A i).room B C D h m v) _
  obtain ⟨⟨Q,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) (j : (A i).steps m v) :
      row (A i).base.x (A i).base.base j Q = (A i).vector (b i) j := by
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
  refine ⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
  · intro hQ
    apply hn
    refine Prod.ext hQ ?_
    funext i
    exact (A i).vector_ne (b i) fun j => by rw [←he, hQ,map_zero]
  · intro i
    refine ⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
    intro j hj
    rw [Polynomial.coeff_sub,sub_eq_zero]
    exact (he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end Relay
end Sheet
end Quartz71
end
end

/- QuartzRecover -/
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
variable {B C D h m v e : ℕ}
namespace Relay
variable {A : Relay e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem recover (hq : A.satisfies m v Q) (u : Polynomial L)
    (hu : pour u z A.base.base = Polynomial.taylor A.base.x f)
    (d : ℕ) (hd : d ≤ A.base.orders m v)
    (hw : ∀ k, Polynomial.X^(d-k) ∣ pour u z (A.block m v k)) :
    (Polynomial.X - Polynomial.C A.base.x)^d ∣ read Q f z := by
  obtain ⟨b,hb⟩ := hq
  have ht := map_dvd (pour u z) hb
  rw [map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
  have ht' : Polynomial.X^d ∣ pour u z (A.polynomial b) := by
    rw [polynomial,map_sum]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_mul,map_mul,map_pow,pour_X]
    apply dvd_mul_of_dvd_left
    have hp := mul_dvd_mul (dvd_refl ((Polynomial.X : Polynomial L)^(k:ℕ))) (hw k)
    rw [←pow_add] at hp
    exact (pow_dvd_pow _ (by omega : d ≤ (k:ℕ) + (d - (k:ℕ)))).trans hp
  exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem slope_hit (hs : A.base.slope = true) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.base.x = A.base.y) :
    (Polynomial.X - Polynomial.C A.base.x)^m ∣ read Q f z := by
  obtain ⟨u,hu,hv⟩ := taylor_slope hh
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    rw [Station.base,ite_eq_left hs,pour_tangent]
    exact hu
  have hc : Polynomial.X ∣ fall u z A.base.G := by
    apply fall_dvd
    rw [hv]
    have he := ht.1
    rw [Station.covers,ite_eq_left hs] at he
    exact he hh
  refine recover hq u hp m (Nat.le_add_right _ _) ?_
  intro k
  rw [block,ite_eq_left hs,pour_C,map_pow]
  exact pow_dvd_pow_of_dvd hc _
theorem value_hit (hs : A.base.slope = false) (hq : A.satisfies m v Q)
    (hh : f.eval A.base.x = A.base.y) (z : L) :
    (Polynomial.X - Polynomial.C A.base.x)^(m+v) ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.base.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.base.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  refine recover hq u hp (m+v) (by simp [Station.orders,Station.extra,hs]) ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _) _
theorem value_miss (hs : A.base.slope = false) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.base.x ≠ A.base.y) :
    (Polynomial.X - Polynomial.C A.base.x)^v ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z A.base.G := by
    apply fall_dvd
    rw [show u.eval 0 = f.eval A.base.x from taylor_0 ..]
    have he := ht.1
    simp only [Station.covers,hs,Bool.false_eq_true,ite_false] at he
    exact he hh
  refine recover hq u hp v (by simp [Station.orders,Station.extra,hs]) ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hc ((v-k)%2))
    (pow_dvd_pow_of_dvd (ht.2 hs hh) ((v-k)/2))
  rw [←pow_mul,←pow_add,Nat.mod_add_div] at hd
  exact hd
theorem vanish (ht : A.covers f z) (hq : A.satisfies m v Q) :
    (Polynomial.X - Polynomial.C A.base.x)^(A.base.contact m v f) ∣ read Q f z := by
  unfold Station.contact Station.extra
  cases hs : A.base.slope <;> by_cases hh : f.eval A.base.x = A.base.y
  · simpa only [hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
  · simpa only [hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
  · simpa only [hh,ite_true,add_zero] using slope_hit hs ht hq hh
  · simp [hh]
end Relay
end Sheet
end Quartz71
end
end

/- QuartzDouble -/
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
variable {B C D h m v e : ℕ}
namespace Relay
variable {w₁ w₂ : ℕ} {ι : Type} [Fintype ι]
abbrev grid (A : ι → Relay e) : ι → Station 2 3 e := fun i => (A i).base
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Relay e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).base.contact m v f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).base.contact m v f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).base.x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Relay.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).base.contact m v f := by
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
    (A : ι → Relay e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m v a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + residue (grid A)*v))
    (hd : (∑ i, (A i).bill B C D h m v) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score (grid A) f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := Relay.choose A m v M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  have hs' := contact_total (grid A) f m v
  unfold grid at hs'
  rw [hs']
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Relay
end Sheet
end Quartz71
end
end

/- QuartzDebit -/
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
variable {B C D h m v e : ℕ}
namespace Relay
open Station (orders extra width power)
variable (A : Relay e)
def fee₀ (B m v : ℕ) :=
  ∑ j ∈ range (A.base.orders m v), (A.base.width B j - (A.base.width B j - A.charge m v j))
def fee₁ (B m v : ℕ) :=
  ∑ j ∈ range (A.base.orders m v), (A.base.width B j - A.charge m v j) * A.base.power m v j
theorem bill_le (B C D h m v : ℕ) :
    A.bill B C D h m v ≤ A.fee₀ B m v * (C+1) + A.fee₁ B m v * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.base.width B j) (C+1)
    (A.charge m v j) (A.base.power m v j) e
theorem finrank_lower96 (C D h : ℕ) :
    (C+1) * (97*h) ≤ finrank L (Series 96 C D h) + (C+1) * (D*4656) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (96+1), (j:ℕ)) = 4656 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (96+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size96 (C w n : ℕ) :
    Pole.size 96 C w n = (C+1)*4656*n + w*299536*n := by
  have h₁ : (∑ i ∈ range 97, (96-i)) = 4656 := by decide
  have h₂ : (∑ i ∈ range 97, (96-i)^2) = 299536 := by decide
  calc
    _ = ∑ i ∈ range 97, ((C+1)*(96-i)*n + w*(96-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
theorem double_bill (A : Relay e) (D h : ℕ) :
    A.bill 96 (150*e) D h 54 12 ≤
      1008*(150*e+1) + 3078*e + (if A.base.slope ≠ true then 208133*e+1401 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.base.slope
  · have h₀ : A.fee₀ 96 54 12 = 2409 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 96 54 12 = 1061 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 96 54 12 = 1008 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 96 54 12 = 3078 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem double_slack {e b D f : ℕ} (he : 10653532165 ≤ e) (hb : 891 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(1008*(150*e+1)+3078*e) + f*(208133*e+1401) +
      (Pole.size 96 (150*e) 1 b + Pole.size 96 (150*e) p b) + (150*e+1)*(D*4656) <
      (150*e+1)*(97*(96*b+96*b+(178460*54+f*12))) := by
  rw [size96,size96]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-891) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 10653532165 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*10653532165 + 891*e ≤ b*e + 891*10653532165 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 96*b+96*b+(178460*54+f*12)
theorem double_budget (A : I → Relay e) {b D : ℕ} (he : 10653532165 ≤ e)
    (hb : 891 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 96 (150*e) D (budgetHeight b (residue (grid A))) 54 12) +
      (Pole.size 96 (150*e) 1 b + Pole.size 96 (150*e) p b) <
      finrank L (Series 96 (150*e) D (budgetHeight b (residue (grid A)))) := by
  have hw : residue (grid A) ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    double_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((double_slack he hb hd hw).trans_le (finrank_lower96 ..))
end Relay
end Sheet
end Quartz71
end
end

/- QuartzAffineFlex -/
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
variable {B C D h m v e : ℕ}
namespace Relay
open Station (orders extra width power)
theorem flex_bill (A : Relay e) (D h : ℕ) :
    A.bill 96 (250*e) D h 54 12 ≤
      1008*(250*e+1) + 3078*e + (if A.base.slope ≠ true then 348233*e+1401 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.base.slope
  · have h₀ : A.fee₀ 96 54 12 = 2409 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 96 54 12 = 1061 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 96 54 12 = 1008 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 96 54 12 = 3078 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem flex_slack {e b D f : ℕ} (he : 2130706434 ≤ e) (hb : 891 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(1008*(250*e+1)+3078*e) + f*(348233*e+1401) +
      (Pole.size 96 (250*e) 1 b + Pole.size 96 (250*e) p b) + (250*e+1)*(D*4656) <
      (250*e+1)*(97*(96*b+96*b+(178460*54+f*12))) := by
  rw [size96,size96]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-891) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 2130706434 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*2130706434 + 891*e ≤ b*e + 891*2130706434 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
theorem flex_budget (A : I → Relay e) {b D : ℕ} (he : 2130706434 ≤ e)
    (hb : 891 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 96 (250*e) D (budgetHeight b (residue (grid A))) 54 12) +
      (Pole.size 96 (250*e) 1 b + Pole.size 96 (250*e) p b) <
      finrank L (Series 96 (250*e) D (budgetHeight b (residue (grid A)))) := by
  have hw : residue (grid A) ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    flex_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hw).trans_le (finrank_lower96 ..))
end Relay
end Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.flex_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Relay e) (he : 2130706434 ≤ e)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 211625*e+96 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 891 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Relay.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Relay.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Relay.budgetHeight B.natDegree (residue (Relay.grid A))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Relay.interpolation_poles P R A hinj hp hr hpr 96 (250*e) D 54 12
    178460 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact Relay.flex_budget A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
open Sheet.Seven
theorem Input.quartic_flex (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {e : ℕ} (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ e) (he₀ : 2130706434 ≤ e)
    (hc : Counts g Γ H) : Γ.card ≤ 211625*e+96 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Seven.Allowed f l (anchor i) (symbol r i) e := by
    exact Seven.allowed_of_value7 (f := f) (a := l) (Seven.entries_ne hn hm he hx hl hv)
      (fun z => Seven.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Seven.Allowed at ht
  choose A hx hy hw using ht
  exact h.flex_station hΓ A he₀ hx hy fun z hz i => hw i ⟨z,hz⟩
end Quartz71
end
end

/- QuartzWeakFour -/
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
open Sheet Sheet.Seven
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem entries_four_ne (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ E)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    Seven.entries E H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := Seven.jetsSmall_exists _ (Seven.jetsSmall_index hx hl hv d hd)
  have hh := slice_low_ne hm hd
  let Q := slice H (d 0) (d 1)
  have ht : Q.natDegree < E+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : Seven.entries E H (i,⟨Q.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [Seven.entries,hi,jetIndex] at hv'
  exact hv'
theorem weak_four (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 2130706434 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 211625*E+96 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Seven.Allowed f l (anchor i) (symbol r i) E := by
    exact Seven.allowed_of_value7 (f := f) (a := l) (entries_four_ne hn hm he hx hl hv)
      (fun z => Seven.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Seven.Allowed at ht
  choose A hx hy hw using ht
  exact h.flex_station hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak_four (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 4) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 211625*E+96 :=
  weak_four h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
variable {J : Switch} {f : Decoders}
theorem Transfer.weak_four (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 2130706434 ≤ E) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 1) (hu : jdeg P ≤ 4)
    (hl : degreeOf 0 (slope P) ≤ 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves (raw f) Γ P) : Γ.card ≤ 211625*E+96 := by
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak_four h hΓ (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hΓ hf)
end Pressure
end Quartz71
end
end

/- QuartzFan -/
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
variable {P Q : Panel} {H : Law} {d : Exp} {n : ℕ}
def Fan (P : Panel) (n : ℕ) := ∀ d ∈ P.support, d 1 = 0 ∨ d 0 + d 1 ≤ n+1
theorem label_fan (hv : degreeOf 1 H ≤ 1) (hl : degreeOf 0 (pderiv 1 H) ≤ n)
    (hhd : d ∈ (pack H).support) : d 1 = 0 ∨ d 0 + d 1 ≤ n+1 := by
  obtain ⟨d,hd,rfl⟩ := reindex_index (H := H) (f := packExp) hhd
  rw [packExp0,packExp1]
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ n := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  omega
theorem clear_fan (hv : degreeOf 1 H ≤ 1) (hl : degreeOf 0 (pderiv 1 H) ≤ n)
    (v : Exp → Polynomial L) : Fan (clearLaw (pack H) v) n := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  have he' (i : Fin 4) (hi : i ≠ 2) : d i ≤ e i := by
    refine (le_degreeOf_of_mem_support i hm).trans ((degreeOf_mul_le ..).trans ?_)
    rw [xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
  rcases label_fan hv hl he with hs|hs
  · exact Or.inl (Nat.eq_zero_of_le_zero ((he' 1 (by decide)).trans hs.le))
  · exact Or.inr ((Nat.add_le_add (he' 0 (by decide)) (he' 1 (by decide))).trans hs)
theorem Fan.slope_degree (hp : Fan P n) : degreeOf 0 (slope P) ≤ n := by
  refine degreeOf_le_iff.mpr fun d hd => ?_
  have ht := hp (d + Finsupp.single 1 1) (derivative_index (i := 1) hd)
  simp at ht
  omega
theorem Fan.divide (hp : Fan (P*Q) n) (hv : degreeOf 1 Q = 0)
    (hq : Q ≠ 0) : degreeOf 0 (slope P) ≤ n := by
  have hh := hp.slope_degree
  have he : slope (P*Q) = slope P * Q := by
    rw [slope,slope,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hv,mul_zero,add_zero]
  rw [he] at hh
  by_cases hz : slope P = 0
  · simp [hz]
  rw [degreeOf_mul_eq hz hq] at hh
  omega
namespace Map2
variable {M : Map2}
theorem Linear.fan (h : M.Linear) (k : ℕ) (hp : Fan P n) : Fan (M.lift k P) n := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rcases hp e he with hh|hh
  · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
      ((h.mono_slope ..).trans hh.le)))
  · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
end Map2
theorem clear_chosen (H : Law) (hc : degreeOf 2 H = 0) :
    ∃ (v : Exp → Polynomial L) (b : XField), b ≠ 0 ∧ embed (clearLaw H v) = MvPolynomial.C b * H := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial L)) H.support (fun d => H.coeff d)
  have hu (d : Exp) : ∃ u : Polynomial L, d ∈ H.support →
      algebraMap (Polynomial L) XField u = algebraMap (Polynomial L) XField b.val * H.coeff d := by
    by_cases hd : d ∈ H.support
    · have hm : ∃ u : Polynomial L, algebraMap (Polynomial L) XField u =
          algebraMap (Polynomial L) XField b.val * H.coeff d := by
        rw [← Algebra.smul_def]
        exact hb d hd
      obtain ⟨u,h⟩ := hm
      exact ⟨u,fun _ => h⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose v hv using hu
  exact ⟨v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
    (nonZeroDivisors.ne_zero b.property),embed_clear hc hv⟩
end Pressure
end Quartz71
end
end

/- QuartzFanShift -/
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
variable {P : Panel} {H : Law} {J : Switch} {f : Decoders} {E n : ℕ}
theorem raw_quartic (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H ≤ 1)
    (hl : degreeOf 0 (pderiv 1 H) ≤ n) (he : seedDegree H ≤ E)
    (hc : Counts g Γ H) :
    ∃ P : Panel, P ≠ 0 ∧ jdeg P ≤ 4 ∧ degreeOf 1 P ≤ 1 ∧ Fan P n ∧
      degreeOf 3 P ≤ E ∧ Solves (raw g) Γ P := by
  obtain ⟨v,b,hb,h₀⟩ := clear_chosen (pack H) (pack_degree2 H)
  let P := clearLaw (pack H) v
  have hp : P ≠ 0 := by
    intro hz
    change embed P = _ at h₀
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
  refine ⟨P,hp,(clear_jdeg _ _).trans ((pack_jdeg H).trans hx),
    (clear_deg (by decide) _ _).trans ((pack_degree1 H).trans hv),clear_fan hv hl _,
    (clear_deg (by decide) _ _).trans ((pack_degree3 H).trans he),?_⟩
  intro z hz
  apply RatFunc.algebraMap_injective L
  change embed P = _ at h₀
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem Transfer.shift₄ (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 4) (hl : Fan P n) (hz : degreeOf 3 P + 9 ≤ E)
    (hf : Solves (raw g) Γ P) :
    ∃ Q : Panel, Q ≠ 0 ∧ jdeg Q ≤ 4 ∧ degreeOf 1 Q ≤ 1 ∧ Fan Q n ∧ degreeOf 3 Q + 4 ≤ E ∧
      Solves (raw f) Γ Q := by
  let Q := J.rev.map2.lift 5 P
  have hx : jdeg P + degreeOf 1 P ≤ 5 := by omega
  have he := ht.toBase.revBase
  have hs : degreeOf 3 Q ≤ degreeOf 3 P + 5 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
    (he.base_linear.slope _ _).trans hv,he.base_linear.fan _ hl,by omega,?_⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  exact (he.fit_spec hh).zero hx (hf z hz)
end Pressure
end Quartz71
end
end

/- QuartzBundle -/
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
variable {B C D h m v e : ℕ}
structure Bundle (e : ℕ) where
  base : Station 2 3 e
  plain : base.slope = false
  cap : ℕ
  block₀ : ℕ → Wall
  span : ℕ → ℕ
  seedCost : ℕ → ℕ
  nz : ∀ k, (block₀ k).coeff 0 ≠ 0
  band : ∀ k, Band 0 (span k) (seedCost k*e) (block₀ k)
namespace Bundle
variable (A : Bundle e)
def covers (f : Polynomial L) (z : L) : Prop :=
  f.eval A.base.x ≠ A.base.y → ∀ k, k ≤ A.cap →
    Polynomial.X^k ∣ pour (Polynomial.taylor A.base.x f) z (A.block₀ k)
def orders (m : ℕ) := m + A.cap
def term (m : ℕ) (f : Polynomial L) := (if f.eval A.base.x = A.base.y then m else 0) + A.cap
def charge (m j : ℕ) := m+A.cap-j + A.span (A.cap-j)
def power (_m j : ℕ) := A.seedCost (A.cap-j)
def block (m j : ℕ) : Wall :=
  Polynomial.C (offset A.base.y) ^ (m+A.cap-j) * A.block₀ (A.cap-j)
theorem block_ne (m j : ℕ) : (A.block m j).coeff 0 ≠ 0 := by
  have hn := A.nz (A.cap-j)
  rw [Polynomial.coeff_zero_eq_eval_zero] at hn
  rw [block,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C]
  exact mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y)) hn
theorem block_band (m j : ℕ) :
    Band 0 (A.charge m j) (A.power m j * e) (A.block m j) := by
  have hb := ((Band.C (s := 0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
      (m+A.cap-j)).mul (A.band (A.cap-j))
  refine hb.mono (by unfold charge; omega) ?_
  rw [zero_mul,zero_add]
  exact le_rfl
def clause (B C D h m j : ℕ) : Clause (Series B C D h) where
  width := A.base.width B j
  height := C+1
  cols := A.base.width B j - A.charge m j
  rows := C+1 - A.power m j*e
  factor := (A.block m j).coeff 0
  ne := A.block_ne m j
  horizontal := by have := (A.block_band m j 0).1; omega
  vertical := by have := (A.block_band m j 0).2; omega
  lhs := row A.base.x A.base.base j
  shape := (A.base.clause B C D h m A.cap j).shape
def bill (B C D h m : ℕ) :=
  ∑ j : Fin (A.orders m), (A.clause B C D h m j).cost
abbrev steps (m : ℕ) := Fin (A.orders m)
abbrev column (B C m : ℕ) (j : ℕ) :=
  ↥(rect (A.base.width B j - A.charge m j) (C+1-A.power m j * e))
abbrev filling (B C m : ℕ) := (j : A.steps m) → A.column B C m j
abbrev slots (B C m : ℕ) := (j : A.steps m) → ↥(rect (A.base.width B j) (C+1))
def entry (m j k : ℕ) : Row :=
  (Polynomial.X^k * A.block m k).coeff j
theorem entry_le (m : ℕ) {j k : ℕ} (hk : j < k) : A.entry m j k = 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag (m j : ℕ) : A.entry m j j ≠ 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact A.block_ne m j
theorem entry_room (j k : ℕ) (p : A.column B C m k) :
    A.entry m j k * p.val ∈ rect (A.base.width B j) (C+1) := by
  rcases lt_or_ge j k with hh|hh
  · rw [A.entry_le _ hh,zero_mul]
    exact Submodule.zero_mem _
  rw [entry, Polynomial.coeff_X_pow_mul',ite_eq_left hh]
  have hw : A.base.width B k ≤ A.base.width B j := by
    unfold Station.width
    split <;> omega
  have hb := A.block_band m k (j-k)
  exact rect_mul p.property (by omega) (by omega)
def vector (b : A.filling B C m) (j : A.steps m) : Row :=
  ∑ k : A.steps m, A.entry m j k * (b k).val
theorem vector_room (b : A.filling B C m) (j : A.steps m) :
    A.vector b j ∈ rect (A.base.width B j) (C+1) :=
  Submodule.sum_mem _ (fun k _ => A.entry_room j k (b k))
theorem vector_ne (b : A.filling B C m) (hb : ∀ j, A.vector b j = 0) : b = 0 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply Subtype.ext
    have hz := hb i
    rw [vector, Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h₁|h₁
      · have hz' : (b k).val = 0 := congrArg Subtype.val (ih k h₁)
        rw [hz',mul_zero]
      · rw [A.entry_le _ h₁,zero_mul]
    · exact fun hh => (hh (mem_univ i)).elim
def operator (B C D h m : ℕ) : Series B C D h × A.filling B C m →ₗ[L] A.slots B C m where
  toFun p j := ⟨row A.base.x A.base.base j p.1 - A.vector p.2 j,
    Submodule.sub_mem _ ((A.base.clause B C D h m A.cap j).shape p.1) (A.vector_room p.2 j)⟩
  map_add' p q := by
    ext j : 1
    apply Subtype.ext
    simp only [vector, Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      map_add,mul_add,sum_add_distrib]
    abel
  map_smul' a p := by
    ext j : 1
    apply Subtype.ext
    simp only [vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      map_smul, RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial (b : A.filling B C m) : Wall :=
  ∑ k : A.steps m, Polynomial.X^(k:ℕ) * A.block m k * Polynomial.C (b k).val
theorem polynomial_coeff (b : A.filling B C m) (j : A.steps m) :
    (A.polynomial b).coeff j = A.vector b j := by
  rw [polynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C,vector,entry]
theorem room (B C D h m : ℕ) :
    finrank L (A.slots B C m) ≤ A.bill B C D h m + finrank L (A.filling B C m) := by
  rw [finrank_pi_fintype,finrank_pi_fintype,bill,← sum_add_distrib]
  simp only [column,rect_finrank,Clause.cost,clause]
  exact sum_le_sum fun i _ => by omega
end Bundle
end Sheet
end Quartz71
end
end

/- QuartzBundleRead -/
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
variable {B C D h m v e : ℕ}
namespace Bundle
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable (A : ι → Bundle e)
abbrev packing (B C m : ℕ) := (i : ι) → (A i).filling B C m
abbrev slice (B C m : ℕ) := (i : ι) → (A i).slots B C m
def combine (B C D h m : ℕ) :
    Series B C D h × packing A B C m →ₗ[L] slice A B C m :=
  LinearMap.pi fun i => ((A i).operator B C D h m).comp
    ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies (S : Bundle e) (m : ℕ) (Q : Series B C D h) :=
  ∃ b : S.filling B C m, Polynomial.X ^ S.orders m ∣
    site S.base.x S.base.base Q - S.polynomial b
theorem choose (m : ℕ) (P : Series B C D h →ₗ[L] W)
    (hc : (∑ i, (A i).bill B C D h m) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m Q := by
  let F := P.comp (LinearMap.fst L _ (packing A B C m))
  let M := (combine A B C D h m).prod F
  have hd : finrank L (slice A B C m × W) <
      finrank L (Series B C D h × packing A B C m) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype]
    conv_rhs => rhs; rw [finrank_pi_fintype]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (A i).bill B C D h m),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => (A i).room B C D h m) _
  obtain ⟨⟨Q,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) (j : (A i).steps m) :
      row (A i).base.x (A i).base.base j Q = (A i).vector (b i) j := by
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
  refine ⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
  · intro hQ
    apply hn
    refine Prod.ext hQ ?_
    funext i
    exact (A i).vector_ne (b i) fun j => by rw [←he, hQ,map_zero]
  · intro i
    refine ⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
    intro j hj
    rw [Polynomial.coeff_sub,sub_eq_zero]
    exact (he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end Bundle
namespace Bundle
variable {A : Bundle e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem recover (hq : A.satisfies m Q) (u : Polynomial L)
    (hu : pour u z A.base.base = Polynomial.taylor A.base.x f)
    (d : ℕ) (hd : d ≤ A.orders m)
    (hw : ∀ k, Polynomial.X^(d-k) ∣ pour u z (A.block m k)) :
    (Polynomial.X - Polynomial.C A.base.x)^d ∣ read Q f z := by
  obtain ⟨b,hb⟩ := hq
  have ht := map_dvd (pour u z) hb
  rw [map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
  have ht' : Polynomial.X^d ∣ pour u z (A.polynomial b) := by
    rw [polynomial,map_sum]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_mul,map_mul,map_pow,pour_X]
    apply dvd_mul_of_dvd_left
    have hp := mul_dvd_mul (dvd_refl ((Polynomial.X : Polynomial L)^(k:ℕ))) (hw k)
    rw [←pow_add] at hp
    exact (pow_dvd_pow _ (by omega : d ≤ (k:ℕ) + (d - (k:ℕ)))).trans hp
  exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem value_hit (hs : A.base.slope = false) (hq : A.satisfies m Q)
    (hh : f.eval A.base.x = A.base.y) (z : L) :
    (Polynomial.X - Polynomial.C A.base.x)^(m+A.cap) ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.base.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.base.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  refine recover hq u hp (m+A.cap) le_rfl ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _
theorem vanish (ht : A.covers f z) (hq : A.satisfies m Q) :
    (Polynomial.X - Polynomial.C A.base.x)^(A.term m f) ∣ read Q f z := by
  unfold term
  split
  · exact value_hit A.plain hq ‹_› z
  · rename_i he
    rw [zero_add]
    have hp : pour (Polynomial.taylor A.base.x f) z A.base.base = Polynomial.taylor A.base.x f := by
      simp only [Station.base,A.plain,Bool.false_eq_true,ite_false,pour_axis]
    refine recover hq _ hp _ (Nat.le_add_left ..) ?_
    intro k
    rw [block,map_mul]
    exact dvd_mul_of_dvd_right (ht he _ (Nat.sub_le ..)) _
end Bundle
end Sheet
end Quartz71
end
end

/- QuartzBundlePost -/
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
variable {B C D h m e : ℕ}
namespace Bundle
variable {w₁ w₂ : ℕ} {ι : Type} [Fintype ι]
abbrev grid (A : ι → Bundle e) : ι → Station 2 3 e := fun i => (A i).base
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Bundle e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).term m f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).term m f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).base.x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Bundle.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).term m f := by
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
    (A : ι → Bundle e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + (∑ i, (A i).cap)))
    (hd : (∑ i, (A i).bill B C D h m) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score (grid A) f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := Bundle.choose A m M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  simp only [term,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Bundle
end Sheet
end Quartz71
end
end

/- QuartzBundleCost -/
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
variable {B C D h m v e : ℕ}
namespace Bundle
variable (A : Bundle e)
def fee₀ (B m : ℕ) :=
  ∑ j ∈ range (A.orders m), (A.base.width B j - (A.base.width B j - A.charge m j))
def fee₁ (B m : ℕ) :=
  ∑ j ∈ range (A.orders m), (A.base.width B j - A.charge m j) * A.power m j
theorem bill_le (B C D h m : ℕ) :
    A.bill B C D h m ≤ A.fee₀ B m * (C+1) + A.fee₁ B m * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.base.width B j) (C+1)
    (A.charge m j) (A.power m j) e
theorem finrank_lower74 (C D h : ℕ) :
    (C+1) * (75*h) ≤ finrank L (Series 74 C D h) + (C+1) * (D*2775) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (74+1), (j:ℕ)) = 2775 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (74+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size74 (C w n : ℕ) :
    Pole.size 74 C w n = (C+1)*2775*n + w*137825*n := by
  have h₁ : (∑ i ∈ range 75, (74-i)) = 2775 := by decide
  have h₂ : (∑ i ∈ range 75, (74-i)^2) = 137825 := by decide
  calc
    _ = ∑ i ∈ range 75, ((C+1)*(74-i)*n + w*(74-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
def bonus (d : ℕ) := if 4 ≤ d then 24 else if 3 ≤ d then 10 else 0
def spanAt (d k : ℕ) :=
  if 4 ≤ d then k/3 + (if k%3 = 0 then 0 else 1) else 2*k
def powerAt (d k : ℕ) :=
  if 4 ≤ d then 6*(k/3) + (if k%3 = 2 then 3 else k%3) else k
structure Fits (d : ℕ) : Prop where
  cap : A.cap = bonus d
  span : A.span = spanAt d
  power : A.seedCost = powerAt d
theorem local_bill (d : ℕ) (hf : A.Fits d) (D h : ℕ) :
    A.bill 74 (330*e) D h 42 ≤
      903*(330*e+1) + (if 3 ≤ d then 585*(330*e+1)+660*e else 0) +
        (if 4 ≤ d then 831*(330*e+1)+5620*e else 0) := by
  refine (A.bill_le ..).trans ?_
  have hf₀ : A.fee₀ 74 42 = if 4 ≤ d then 2319 else if 3 ≤ d then 1488 else 903 := by
    simp only [fee₀,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
      charge,hf.cap,hf.span,bonus,spanAt]
    by_cases h4 : 4 ≤ d
    · simp only [h4,ite_true]; decide
    by_cases h3 : 3 ≤ d <;> simp only [h4,h3,ite_false,ite_true] <;> decide
  have hf₁ : A.fee₁ 74 42 = if 4 ≤ d then 6280 else if 3 ≤ d then 660 else 0 := by
    simp only [fee₁,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
      charge,power,hf.cap,hf.span,hf.power,bonus,spanAt,powerAt]
    by_cases h4 : 4 ≤ d
    · simp only [h4,ite_true]; decide
    by_cases h3 : 3 ≤ d <;> simp only [h4,h3,ite_false,ite_true] <;> decide
  rw [hf₀,hf₁]
  split_ifs <;> omega
end Bundle
end Sheet
end Quartz71
end
end

/- QuartzBundleTest -/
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
variable {B C D h m v e : ℕ}
namespace Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {n d a k b : ℕ}
def Possible (x y : L) (e d : ℕ) (S : Polynomial L → L → Prop) : Prop :=
  ∃ A : Bundle e, A.base.x = x ∧ A.base.y = y ∧ A.Fits d ∧
    ∀ f z, S f z → A.covers f z
structure Test (x y : L) (S : Polynomial L → L → Prop) (n d b : ℕ) where
  w : Wall
  nz : w.coeff 0 ≠ 0
  bd : Band 0 d b w
  check : ∀ f z, S f z → f.eval x ≠ y →
    Polynomial.X^n ∣ pour (Polynomial.taylor x f) z w
namespace Test
def weaken (t : Test x y S n d b) {d' b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    Test x y S n d' b' := ⟨t.w,t.nz,t.bd.mono hd hb,t.check⟩
def unit : Test x y S 0 0 0 where
  w := Polynomial.C 1
  nz := by simp
  bd := Band.C (by simp) (by simp)
  check := by intro f z _ _; rw [pow_zero]; exact one_dvd _
def pow (t : Test x y S n d b) (k : ℕ) : Test x y S (n*k) (d*k) (b*k) where
  w := t.w ^ k
  nz := by
    have hz := t.nz
    rw [Polynomial.coeff_zero_eq_eval_zero] at hz
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow]
    exact pow_ne_zero _ hz
  bd := t.bd.pow k
  check := by
    intro f z h hm
    rw [map_pow,pow_mul]
    exact pow_dvd_pow_of_dvd (t.check f z h hm) _
def mul {m u v : ℕ} (t : Test x y S n d b) (t' : Test x y S m u v) :
    Test x y S (n+m) (d+u) (b+v) where
  w := t.w*t'.w
  nz := by
    have hz := t.nz
    have hz' := t'.nz
    rw [Polynomial.coeff_zero_eq_eval_zero] at hz hz'
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul]
    exact mul_ne_zero hz hz'
  bd := t.bd.mul t'.bd
  check := by
    intro f z h hm
    rw [map_mul,pow_add]
    exact mul_dvd_mul (t.check f z h hm) (t'.check f z h hm)
end Test
theorem possible (T : ∀ k, Nonempty (Test x y S k (spanAt d k) (powerAt d k*e))) :
    Possible x y e d S := by
  let W (k : ℕ) := Classical.choice (T k)
  let base : Station 2 3 e := ⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
  refine ⟨⟨base,rfl,bonus d,fun k => (W k).w,spanAt d,powerAt d,
    fun k => (W k).nz,fun k => (W k).bd⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  intro f z hf hm k hk
  have hc := (W k).check f z hf hm
  exact hc
theorem possible_low (hx : d ≤ 2) : Possible x y e d S := by
  let base : Station 2 3 e := ⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
  refine ⟨⟨base,rfl,bonus d,fun _ => Polynomial.C 1,spanAt d,powerAt d,
    fun k => by simp, fun k => Band.C (by simp) (by simp)⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  intro f z hf hm k hk
  change k ≤ bonus d at hk
  have hb : bonus d = 0 := by unfold bonus; split_ifs <;> omega
  rw [show k = 0 by omega,pow_zero]
  exact one_dvd _
theorem possible_three (t : Test x y S 1 2 e) : Possible x y e 3 S := by
  apply possible
  intro k
  have he := t.pow k
  rw [one_mul,Nat.mul_comm e k] at he
  exact ⟨he⟩
theorem possible_four (t : Test x y S 1 1 e) (u : Test x y S 2 1 (3*e))
    (v : Test x y S 3 1 (6*e)) : Possible x y e 4 S := by
  apply possible
  intro k
  have tr : Nonempty (Test x y S (k%3) (if k%3 = 0 then 0 else 1)
      ((if k%3 = 2 then 3 else k%3)*e)) := by
    rcases show k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 by omega with h|h|h
    · simpa only [h,ite_true,zero_mul,show ¬ (0:ℕ)=2 by decide,ite_false] using
        (⟨Test.unit⟩ : Nonempty (Test x y S 0 0 0))
    · simpa [h] using (⟨t⟩ : Nonempty (Test x y S 1 1 e))
    · simpa [h] using (⟨u⟩ : Nonempty (Test x y S 2 1 (3*e)))
  obtain ⟨w⟩ := tr
  have ht := (v.pow (k/3)).mul w
  rw [Nat.div_add_mod,one_mul,mul_assoc,Nat.mul_comm e (k/3),
      ← mul_assoc,← Nat.add_mul] at ht
  exact ⟨ht⟩
end Bundle
end Sheet
end Quartz71
end
end
