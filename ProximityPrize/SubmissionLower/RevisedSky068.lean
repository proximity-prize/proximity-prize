import ProximityPrize.SubmissionLower.RevisedSky066
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedSky067
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzCombine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzRecover -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzDouble -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzDebit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
theorem finrank_lower98 (C D h : ℕ) :
    (C+1) * (99*h) ≤ finrank L (Series 98 C D h) + (C+1) * (D*4851) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (98+1), (j:ℕ)) = 4851 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (98+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size98 (C w n : ℕ) :
    Pole.size 98 C w n = (C+1)*4851*n + w*318549*n := by
  have h₁ : (∑ i ∈ range 99, (98-i)) = 4851 := by decide
  have h₂ : (∑ i ∈ range 99, (98-i)^2) = 318549 := by decide
  calc
    _ = ∑ i ∈ range 99, ((C+1)*(98-i)*n + w*(98-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
end Relay
end Sheet
end Quartz72
end
end

/- QuartzAffineFlex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    A.bill 98 (257*e) D h 55 12 ≤
      1045*(257*e+1) + 3249*e + (if A.base.slope ≠ true then 365657*e+1431 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.base.slope
  · have h₀ : A.fee₀ 98 55 12 = 2476 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 98 55 12 = 1139 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 98 55 12 = 1045 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 98 55 12 = 3249 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem flex_slack {e b D f : ℕ} (he : 2130706434 ≤ e) (hb : 970 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(1045*(257*e+1)+3249*e) + f*(365657*e+1431) +
      (Pole.size 98 (257*e) 1 b + Pole.size 98 (257*e) p b) + (257*e+1)*(D*4851) <
      (257*e+1)*(99*(98*b+98*b+(178353*55+f*12))) := by
  rw [size98,size98]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-970) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 2130706434 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*2130706434 + 970*e ≤ b*e + 970*2130706434 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 98*b+98*b+(178353*55+f*12)
theorem flex_budget (A : I → Relay e) {b D : ℕ} (he : 2130706434 ≤ e)
    (hb : 970 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 98 (257*e) D (budgetHeight b (residue (grid A))) 55 12) +
      (Pole.size 98 (257*e) 1 b + Pole.size 98 (257*e) p b) <
      finrank L (Series 98 (257*e) D (budgetHeight b (residue (grid A)))) := by
  have hw : residue (grid A) ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    flex_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hw).trans_le (finrank_lower98 ..))
end Relay
end Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.flex_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Relay e) (he : 2130706434 ≤ e)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 222130*e+96 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 970 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Relay.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Relay.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Relay.budgetHeight B.natDegree (residue (Relay.grid A))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Relay.interpolation_poles P R A hinj hp hr hpr 98 (257*e) D 55 12
    178353 L₀ (by rw [hP,hR]; exact le_rfl)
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
    (hc : Counts g Γ H) : Γ.card ≤ 222130*e+96 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Seven.Allowed f l (anchor i) (symbol r i) e := by
    exact Seven.allowed_of_value7 (f := f) (a := l) (Seven.entries_ne hn hm he hx hl hv)
      (fun z => Seven.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Seven.Allowed at ht
  choose A hx hy hw using ht
  exact h.flex_station hΓ A he₀ hx hy fun z hz i => hw i ⟨z,hz⟩
end Quartz72
end
end

/- QuartzWeakFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
    (hc : Counts g Γ H) : Γ.card ≤ 222130*E+96 := by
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
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 222130*E+96 :=
  weak_four h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
variable {J : Switch} {f : Decoders}
theorem Transfer.weak_four (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 2130706434 ≤ E) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 1) (hu : jdeg P ≤ 4)
    (hl : degreeOf 0 (slope P) ≤ 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves (raw f) Γ P) : Γ.card ≤ 222130*E+96 := by
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak_four h hΓ (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hΓ hf)
end Pressure
end Quartz72
end
end

/- QuartzFan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzFanShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzBundleRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzBundlePost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzBundleCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end

/- QuartzBundleTest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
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
end Quartz72
end
end
end AgMerge_RevisedSky067

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzStamp -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
def tint : Polynomial L →+* Row := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
def dye : Polynomial L →+* Wall := Polynomial.C.comp tint
theorem tint_C (a : L) : tint (Polynomial.C a) = MvPolynomial.C a := Polynomial.eval₂_C ..
theorem tint_X : tint Polynomial.X = MvPolynomial.X 1 := Polynomial.eval₂_X ..
theorem tint_ne {P : Polynomial L} (hn : P ≠ 0) : tint P ≠ 0 := by
  let E : Row →+* Polynomial L := MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
  have he : E.comp tint = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_X' ..
  intro hz
  apply hn
  rw [← RingHom.id_apply (α := Polynomial L) P,← he,RingHom.comp_apply,hz,map_zero]
theorem tint_degree (P : Polynomial L) (i : Fin 2) :
    degreeOf i (tint P) ≤ P.natDegree * degreeOf i (MvPolynomial.X 1 : Row) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [map_mul,tint_C,map_pow,tint_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  exact (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hd)))
theorem tint_zero (P : Polynomial L) : degreeOf 0 (tint P) = 0 := by
  have h := tint_degree P 0
  rw [degreeOf_X_of_ne (by decide),mul_zero] at h
  exact Nat.eq_zero_of_le_zero h
theorem dye_band {P : Polynomial L} {n : ℕ} (hd : P.natDegree ≤ n) :
    Band 0 0 n (dye P) := by
  have h := tint_degree P 1
  rw [degreeOf_X_self,mul_one] at h
  exact Band.C (tint_zero P).le (h.trans hd)
theorem dye_coeff (P : Polynomial L) : (dye P).coeff 0 = tint P := Polynomial.coeff_C_zero
theorem dye_read (P u : Polynomial L) (z : L) :
    pour u z (dye P) = Polynomial.C (P.eval z) := by
  rw [dye,RingHom.comp_apply,pour_C]
  have he : (fall u z).comp tint = Polynomial.C.comp (Polynomial.evalRingHom z) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_X]
      exact MvPolynomial.eval₂Hom_X' ..
  exact DFunLike.congr_fun he P
theorem time_band : Band 0 0 0 Polynomial.X := by
  intro j
  rw [Polynomial.coeff_X]
  split <;> simp
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzRigidData -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical Polynomial
namespace Rigid
open Polynomial
structure Data (R : Type) where
  k : R
  l : R
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
namespace Data
variable {R S : Type} [CommRing R] [CommRing S]
def map (φ : R →+* S) (D : Data R) : Data S :=
  ⟨φ D.k,φ D.l,φ D.a,φ D.b,φ D.c,φ D.d,φ D.e,φ D.f,φ D.g,φ D.h⟩
def alpha (D : Data R) := D.a*D.l^2 - D.c*D.k*D.l - D.d*D.k^2
def beta (D : Data R) :=
  5*D.alpha^2 + 2*(-D.a*D.l^2 + (D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2)*D.alpha +
    4*D.k*D.l*(D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3)
def lower (D : Data R) (u : R) := u^3*(D.l*u-D.k)
def first (D : Data R) (u v : R) := -D.a*u^2 + D.c*u^3 + D.d*u^4 + D.k*u^2*v
def next (D : Data R) (u v : R) :=
  D.e*u + D.f*u^2 + D.g*u^3 + D.h*u^4 + (D.a*u+D.b*u^2)*v
def residual (D : Data R) (t u v : R) := D.lower u+t*D.first u v+t^2*D.next u v
def one (D : Data R) (U M : R) := D.l*U-D.k*M
def two (D : Data R) (T U M : R) := 2*D.k*D.l*D.one U M-T*D.alpha*M
def three (D : Data R) (T U M : R) := 6*D.k^2*D.l*D.two T U M+T^2*D.beta*M
theorem map_alpha (φ : R →+* S) (D : Data R) : φ D.alpha = (D.map φ).alpha := by
  simp only [alpha,map,map_sub,map_mul,map_pow]
theorem map_beta (φ : R →+* S) (D : Data R) : φ D.beta = (D.map φ).beta := by
  simp only [beta,map_alpha,map,map_add,map_mul,map_pow,map_neg,map_ofNat]
theorem map_one (φ : R →+* S) (D : Data R) (U M : R) :
    φ (D.one U M) = (D.map φ).one (φ U) (φ M) := by
  simp only [one,map,map_sub,map_mul]
theorem map_two (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.two T U M) = (D.map φ).two (φ T) (φ U) (φ M) := by
  simp only [two,map_alpha,map_one,map,map_sub,map_mul,map_ofNat]
theorem map_three (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.three T U M) = (D.map φ).three (φ T) (φ U) (φ M) := by
  simp only [three,map_beta,map_two,map,map_add,map_mul,map_pow,map_ofNat]
end Data
end Rigid
end Quartz72
end
end

/- QuartzStampBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
open Rigid
variable {P Q : Wall} {u w n : ℕ}
theorem Band.sub (hp : Band 0 u v P) (hq : Band 0 u v Q) : Band 0 u v (P-Q) := by
  intro j
  rw [Polynomial.coeff_sub]
  exact ⟨(degreeOf_sub_le ..).trans (max_le (hp j).1 (hq j).1),
    (degreeOf_sub_le ..).trans (max_le (hp j).2 (hq j).2)⟩
theorem Band.neg (hp : Band 0 u v P) : Band 0 u v (-P) := by
  intro j
  rw [Polynomial.coeff_neg,degreeOf_neg,degreeOf_neg]
  exact hp _
theorem Band.numeral (n : ℕ) : Band 0 0 0 (n : Wall) := by
  rw [← map_natCast Polynomial.C,← map_natCast (MvPolynomial.C : L →+* Row)]
  exact Band.C (by rw [degreeOf_C]) (by rw [degreeOf_C])
namespace Stamp
structure Sized (D : Data Wall) (n : ℕ) : Prop where
  k : Band 0 0 n D.k
  l : Band 0 0 n D.l
  a : Band 0 0 n D.a
  b : Band 0 0 n D.b
  c : Band 0 0 n D.c
  d : Band 0 0 n D.d
  e : Band 0 0 n D.e
  f : Band 0 0 n D.f
  g : Band 0 0 n D.g
  h : Band 0 0 n D.h
variable {D : Data Wall}
theorem Sized.alpha (hd : Sized D n) : Band 0 0 (3*n) D.alpha := by
  refine Band.sub (Band.sub ?_ ?_) ?_
  · exact (hd.a.mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact ((hd.c.mul hd.k).mul hd.l).mono le_rfl (by omega)
  · exact (hd.d.mul (hd.k.pow 2)).mono le_rfl (by omega)
theorem Sized.beta (hd : Sized D n) : Band 0 0 (6*n) D.beta := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  have h₃ : Band 0 0 0 (3 : Wall) := Band.numeral 3
  have h₄ : Band 0 0 0 (4 : Wall) := Band.numeral 4
  have h₅ : Band 0 0 0 (5 : Wall) := Band.numeral 5
  have hs : Band 0 0 (3*n)
      (-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2) := by
    refine Band.add (Band.add ?_ ?_) ?_
    · exact (hd.a.neg.mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact (((hd.b.add ((h₃.mul hd.c).mono le_rfl (by omega))).mul hd.k).mul hd.l).mono
        le_rfl (by omega)
    · exact ((h₄.mul hd.d).mul (hd.k.pow 2)).mono le_rfl (by omega)
  have ht : Band 0 0 (4*n)
      (D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3) := by
    refine Band.add (Band.add (Band.add ?_ ?_) ?_) ?_
    · exact (hd.e.mul (hd.l.pow 3)).mono le_rfl (by omega)
    · exact ((hd.f.mul hd.k).mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact ((hd.g.mul (hd.k.pow 2)).mul hd.l).mono le_rfl (by omega)
    · exact (hd.h.mul (hd.k.pow 3)).mono le_rfl (by omega)
  refine Band.add (Band.add ?_ ?_) ?_
  · exact (h₅.mul (hd.alpha.pow 2)).mono le_rfl (by omega)
  · exact ((h₂.mul hs).mul hd.alpha).mono le_rfl (by omega)
  · exact (((h₄.mul hd.k).mul hd.l).mul ht).mono le_rfl (by omega)
variable {U M : Wall}
theorem Sized.one (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (n+2) (D.one U M) :=
  ((hd.l.mul hy).mono (by decide) (by omega)).sub ((hd.k.mul hm).mono (by decide) (by omega))
theorem Sized.two (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (3*(n+2)) (D.two Polynomial.X U M) := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  exact ((((h₂.mul hd.k).mul hd.l).mul (hd.one hy hm)).mono (by decide) (by omega)).sub
    (((time_band.mul hd.alpha).mul hm).mono (by decide) (by omega))
theorem Sized.three (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (6*(n+2)) (D.three Polynomial.X U M) := by
  have h₆ : Band 0 0 0 (6 : Wall) := Band.numeral 6
  exact ((((h₆.mul (hd.k.pow 2)).mul hd.l).mul (hd.two hy hm)).mono (by decide) (by omega)).add
    ((((time_band.pow 2).mul hd.beta).mul hm).mono (by decide) (by omega))
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzStampForce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid
structure Ground (U M : Wall) : Prop where
  up : Band 0 1 1 U
  down : Band 0 0 0 M
  level : degreeOf 0 (U.eval 0) = 1
  nz : M.eval 0 ≠ 0
variable {U M : Wall}
theorem Ground.top (h : Ground U M) : U.eval 0 ≠ 0 := by
  intro he
  have ht := h.level
  rw [he,degreeOf_zero] at ht
  exact Nat.zero_ne_one ht
theorem Ground.bottom (h : Ground U M) : degreeOf 0 (M.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (h.down 0).1
theorem Ground.one_ne (h : Ground U M) {a b : Polynomial L} (hn : a ≠ 0 ∨ b ≠ 0) :
    tint b*U.eval 0-tint a*M.eval 0 ≠ 0 := by
  intro he
  have ht := sub_eq_zero.mp he
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul] at ht
    exact mul_ne_zero (tint_ne (hn.resolve_right (not_not.mpr hb))) h.nz ht.symm
  have hu := congrArg (degreeOf 0) ht
  rw [degreeOf_mul_eq (tint_ne hb) h.top,tint_zero,h.level] at hu
  have hv := degreeOf_mul_le 0 (tint a) (M.eval 0)
  rw [tint_zero,h.bottom] at hv
  omega
def quad {R : Type} [CommRing R] (a b c U M : R) := c*U^2 + (b*U*M+a*M^2)
theorem Ground.quad_ne (h : Ground U M) {a b c : Polynomial L}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    quad (tint a) (tint b) (tint c) (U.eval 0) (M.eval 0) ≠ 0 := by
  have h₀ : degreeOf 0 (tint a*M.eval 0^2) ≤ 0 := by
    refine (degreeOf_mul_le ..).trans ?_
    rw [tint_zero,degreeOf_pow_eq _ _ _ h.nz,h.bottom]
  unfold quad
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,zero_add]
    by_cases hb : b = 0
    · rw [hb,map_zero,zero_mul,zero_mul,zero_add]
      exact mul_ne_zero (tint_ne (by tauto : a ≠ 0)) (pow_ne_zero _ h.nz)
    have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) = 1 := by
      rw [degreeOf_mul_eq (mul_ne_zero (tint_ne hb) h.top) h.nz,
        degreeOf_mul_eq (tint_ne hb) h.top,h.bottom,h.level,tint_zero]
    intro hz
    have he := degreeOf_add_eq_of_degreeOf_lt (h₀.trans_lt (show 0 < degreeOf 0 (tint b*U.eval 0*M.eval 0) by rw [h₁]; decide))
    rw [hz,degreeOf_zero,h₁] at he
    exact Nat.zero_ne_one he
  have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) ≤ 1 := by
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans ?_)
    rw [tint_zero,h.level,h.bottom]
  have h₂ : degreeOf 0 (tint c*U.eval 0^2) = 2 := by
    rw [degreeOf_mul_eq (tint_ne hc) (pow_ne_zero _ h.top),degreeOf_pow_eq _ _ _ h.top,
      tint_zero,h.level]
  intro hz
  have h₃ : degreeOf 0 (tint b*U.eval 0*M.eval 0+tint a*M.eval 0^2) ≤ 1 :=
    (degreeOf_add_le ..).trans (max_le h₁ (h₀.trans (by decide)))
  have he := degreeOf_add_eq_of_degreeOf_lt (h₃.trans_lt (show 1 < degreeOf 0 (tint c*U.eval 0^2) by rw [h₂]; decide))
  rw [hz,degreeOf_zero,h₂] at he
  exact (by decide : (0 : ℕ) ≠ 2) he
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzRigid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
theorem double_nz : (2 : L) ≠ 0 := by
  change ((2 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem six_nz : (6 : L) ≠ 0 := by
  change ((6 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem deriv₁ (u : Polynomial L) : u.derivative.eval 0 = u.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp
theorem deriv₂ (u : Polynomial L) : u.derivative.derivative.eval 0 = u.coeff 2 * 2 := by
  rw [deriv₁,coeff_derivative]
  norm_num
theorem cut₃ {u v w : Polynomial L} (hn : Polynomial.X^3 ∣ u + Polynomial.X*v + Polynomial.X^2*w) :
    u.eval 0 = 0 ∧ u.derivative.eval 0 + v.eval 0 = 0 ∧
      u.derivative.derivative.eval 0 + 2*v.derivative.eval 0 + 2*w.eval 0 = 0 := by
  have h₀ := X_pow_dvd_iff.mp hn 0 (by decide)
  have h₁ := X_pow_dvd_iff.mp hn 1 (by decide)
  have h₂ := X_pow_dvd_iff.mp hn 2 (by decide)
  rw [pow_two,mul_assoc Polynomial.X] at h₀ h₁ h₂
  simp only [coeff_add,coeff_X_mul,coeff_X_mul_zero,add_zero] at h₀ h₁ h₂
  rw [deriv₂,deriv₁,deriv₁,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero]
  refine ⟨?_,h₁,?_⟩
  · simpa using h₀
  · linear_combination 2*h₂
theorem join₃ {u : Polynomial L} (h₀ : u.eval 0 = 0) (h₁ : u.derivative.eval 0 = 0)
    (h₂ : u.derivative.derivative.eval 0 = 0) : Polynomial.X^3 ∣ u := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
  · rw [deriv₂] at h₂
    exact (mul_eq_zero.mp h₂).resolve_right double_nz
end Rigid
end Quartz72
end
end

/- QuartzRigidJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable (D : Data L) (u : Polynomial L)
structure Step (D : Data L) (y w v : L) : Prop where
  root : D.l*y = D.k
  slope : 2*D.k*w - D.a + D.c*y + D.d*y^2 = 0
  second : 3*D.k*y*v + 10*D.k*w^2 + 2*(-D.a+(D.b+3*D.c)*y+4*D.d*y^2)*w +
    2*(D.e + D.f*y + D.g*y^2 + D.h*y^3) = 0
theorem firstJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.eval 0 + ((D.map C).first u u.derivative).eval 0 = 0) :
    2*D.k*u.derivative.eval 0 - D.a + D.c*u.eval 0 + D.d*(u.eval 0)^2 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  simp only [lower,first,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    map_sub,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,one_mul,
    zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem secondJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.derivative.eval 0 +
       2*((D.map C).first u u.derivative).derivative.eval 0 +
       2*((D.map C).next u u.derivative).eval 0 = 0) :
    3*D.k*u.eval 0*u.derivative.derivative.eval 0 + 10*D.k*(u.derivative.eval 0)^2 +
    2*(-D.a+(D.b+3*D.c)*u.eval 0+4*D.d*(u.eval 0)^2)*u.derivative.eval 0 +
    2*(D.e + D.f*u.eval 0 + D.g*(u.eval 0)^2 + D.h*(u.eval 0)^3) = 0 := by
  apply mul_left_cancel₀ hy
  rw [mul_zero]
  simp only [lower,first,next,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    _root_.map_add,_root_.map_zero,_root_.map_sub,_root_.map_neg,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,
    one_mul,zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem extract (hy : u.eval 0 ≠ 0)
    (h : Polynomial.X^3 ∣ (D.map C).residual Polynomial.X u u.derivative) :
    D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0) := by
  obtain ⟨h₀,h₁,h₂⟩ := cut₃ h
  simp only [lower,map,eval_mul,eval_pow,eval_sub,eval_C] at h₀
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hy))
  exact ⟨hs,D.firstJet u hy hs h₁,D.secondJet u hy hs h₂⟩
variable {D} {y w v : L}
theorem Step.alpha_eq (hs : D.Step y w v) : D.alpha = 2*D.k*D.l^2*w := by
  have h := hs.slope
  rw [alpha,← hs.root]
  rw [← hs.root] at h
  linear_combination - D.l^2*h
theorem Step.beta_eq (hs : D.Step y w v) :
    12*D.k^3*D.l^3*v + 2*D.beta = 0 := by
  have h := hs.second
  rw [beta,hs.alpha_eq,← hs.root]
  rw [← hs.root] at h
  linear_combination 4*(D.l*y)*D.l^4*h
end Data
end Rigid
end Quartz72
end
end

/- QuartzRigidTest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable {D : Data L} {u : Polynomial L}
theorem join₂ {p : Polynomial L} (h₀ : p.eval 0 = 0) (h₁ : p.derivative.eval 0 = 0) :
    Polynomial.X^2 ∣ p := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
def TrueAt (D : Data L) (u : Polynomial L) :=
  D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0)
theorem TrueAt.first (h : D.TrueAt u) : Polynomial.X ∣ (D.map C).one u 1 := by
  rw [ X_dvd_iff,coeff_zero_eq_eval_zero]
  simp only [one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one]
  exact sub_eq_zero.mpr (Step.root h)
theorem TrueAt.second (h : D.TrueAt u) : Polynomial.X^2 ∣ (D.map C).two Polynomial.X u 1 := by
  apply join₂
  · simp only [two,one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one,
      eval_X,Step.root h,sub_self,mul_zero,zero_mul]
  · rw [two,← map_alpha]
    simp only [one,map,map_sub,derivative_mul,derivative_one,derivative_X,derivative_C,
      derivative_ofNat,eval_sub,eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,
      mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero]
    rw [Step.alpha_eq h]
    ring
theorem TrueAt.third (h : D.TrueAt u) : Polynomial.X^3 ∣ (D.map C).three Polynomial.X u 1 := by
  let t := (D.map C).two Polynomial.X u 1
  have h₀ : t.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp h.second 0 (by decide)
  have h₁ : t.derivative.eval 0 = 0 := by
    rw [deriv₁]
    exact X_pow_dvd_iff.mp h.second 1 (by decide)
  have h₂ : t.derivative.derivative.eval 0 = 2*D.k*D.l^2*u.derivative.derivative.eval 0 := by
    unfold t
    rw [two,← map_alpha]
    simp only [one,map,map_sub,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,
      eval_mul,eval_C,eval_ofNat]
    ring
  rw [three,← map_beta]
  change Polynomial.X^3 ∣ 6*C D.k^2*C D.l*t+Polynomial.X^2*C D.beta*1
  apply join₃
  · simp [h₀]
  · simp [derivative_mul,h₀,h₁,pow_two]
  · simp only [pow_two,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
      eval_add,eval_mul,eval_C,eval_one,eval_ofNat,h₂]
    linear_combination Step.beta_eq h
theorem TrueAt.measures (h : D.TrueAt u) (M : Polynomial L) :
    Polynomial.X^1 ∣ (D.map C).one (M*u) M ∧ Polynomial.X^2 ∣ (D.map C).two Polynomial.X (M*u) M ∧
      Polynomial.X^3 ∣ (D.map C).three Polynomial.X (M*u) M := by
  refine ⟨?_,?_,?_⟩
  · rw [pow_one,show (D.map C).one (M*u) M = M*(D.map C).one u 1 by unfold one; ring]
    exact dvd_mul_of_dvd_right h.first _
  · rw [show (D.map C).two Polynomial.X (M*u) M = M*(D.map C).two Polynomial.X u 1 by unfold two one; ring]
    exact dvd_mul_of_dvd_right h.second _
  · rw [show (D.map C).three Polynomial.X (M*u) M = M*(D.map C).three Polynomial.X u 1 by unfold three two one; ring]
    exact dvd_mul_of_dvd_right h.third _
end Data
end Rigid
end Quartz72
end
end

/- QuartzApex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem vector_ext {a b c t i j k r : ℕ} :
    vector a b c t = vector i j k r ↔ a = i ∧ b = j ∧ c = k ∧ t = r := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,
      DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
theorem vector_repr (d : Exp) : d = vector (d 0) (d 1) (d 2) (d 3) := by
  ext i
  fin_cases i <;> rfl
namespace Apex
variable {u x z i j k r : ℕ} {P : Panel} {d : Exp}
theorem scale₀ (a : L) :
    scale (monomial (vector u 0 x z) a) = monomial (vector u 0 (x+u) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_x,scale_z,map_one,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,mul_pow]
  ring
theorem scale₁ (a : L) :
    scale (monomial (vector u 1 x z) a) =
      monomial (vector (u+1) 0 (x+u) z) a + monomial (vector u 1 (x+u+1) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,pow_one,mul_pow]
  ring
theorem cvec (a b c t i j k r : ℕ) (e : L) :
    (monomial (vector a b c t) e).coeff (vector i j k r) =
      if a = i ∧ b = j ∧ c = k ∧ t = r then e else 0 := by
  rw [coeff_monomial]
  split_ifs <;> first | rfl | simp_all only [vector_ext,not_true_eq_false]
theorem leading_one (hd : d 1 ≤ 1) (a : L) (i r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 i r) =
      (monomial d a).coeff (vector i 1 0 r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec]
    rw [ite_eq_right (show ¬(d 0 = i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) by
      rintro ⟨h₀,_,h₂,_⟩; omega), ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=0 ∧ d 3=r) from fun hc => Nat.zero_ne_one hc.2.1)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=0 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=i ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem border_one (hd : d 1 ≤ 1) (a : L) (i k r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 (k+i+1) r) =
      (monomial d a).coeff (vector (i+1) 0 k r) + (monomial d a).coeff (vector i 1 (k+1) r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec,cvec]
    have he : (d 0=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i+1 ∧ 0=0 ∧ d 2=k ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨ha,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=k+1 ∧ d 3=r)
        from fun hc => Nat.zero_ne_one hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=k+1 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=k+i+1 ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero,
      ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2=k ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),zero_add]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem lead (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) (r : ℕ) :
    P.coeff (vector i 1 0 r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 i r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self i) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum]
  exact sum_congr rfl fun d hd => (leading_one (degreeOf_le_iff.mp hv _ hd) _ _ _).symm
theorem border (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) (r : ℕ) :
    P.coeff (vector (i+1) 0 k r) + P.coeff (vector i 1 (k+1) r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 (k+i+1) r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self _) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,← sum_add_distrib]
  exact sum_congr rfl fun d hd => (border_one (degreeOf_le_iff.mp hv _ hd) _ _ _ _).symm
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
def face (P : Panel) (i j k : ℕ) : Polynomial L :=
  ∑ t ∈ range (degreeOf 3 P+1), Polynomial.monomial t (P.coeff (vector i j k t))
theorem face_degree (P : Panel) (i j k : ℕ) : (face P i j k).natDegree ≤ degreeOf 3 P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp ht))
theorem face_coeff (P : Panel) (i j k t : ℕ) :
    (face P i j k).coeff t = P.coeff (vector i j k t) := by
  rw [face,Polynomial.finsetSum_coeff,sum_eq_single t,Polynomial.coeff_monomial_same]
  · intro b _ hb
    exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hb)
  · intro he
    rw [Polynomial.coeff_monomial_same]
    by_contra hn
    have hd : t ≤ degreeOf 3 P := le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hn)
    exact he (mem_range.mpr (Nat.lt_succ_of_le hd))
theorem face_ne (hd : d ∈ P.support) : face P (d 0) (d 1) (d 2) ≠ 0 := by
  intro hh
  have he := face_coeff P (d 0) (d 1) (d 2) (d 3)
  rw [hh,Polynomial.coeff_zero,← vector_repr] at he
  exact mem_support_iff.mp hd he.symm
theorem face_zero (he : ∀ d ∈ P.support, d 0 = i → d 1 = j → d 2 = k → False) :
    face P i j k = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  by_contra hn
  exact he _ (mem_support_iff.mpr hn) rfl rfl rfl
theorem lead_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) :
    face P i 1 0 = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  exact lead hv hq _
theorem border_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) :
    face P (i+1) 0 k = -face P i 1 (k+1) := by
  apply eq_neg_of_add_eq_zero_left
  ext t
  rw [Polynomial.coeff_add,face_coeff,face_coeff,Polynomial.coeff_zero]
  exact border hv hq _
def film (P : Panel) (n : ℕ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
    ∑ t ∈ range (degreeOf 3 P+1), monomial (vector i j k t) (P.coeff (vector i j k t))
theorem film_coeff (P : Panel) (n i j k t : ℕ) :
    (film P n).coeff (vector i j k t) =
      if i < 5 ∧ j < 2 ∧ k < n ∧ t < degreeOf 3 P+1 then P.coeff (vector i j k t) else 0 := by
  simp only [film,coeff_sum,cvec,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_range]
theorem truncate (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (n : ℕ) :
    xVar^n ∣ P-film P n := by
  refine divide_iff.mpr fun d hd => ?_
  by_contra! hk
  have h := mem_support_iff.mp hd
  rw [coeff_sub,vector_repr d,film_coeff] at h
  split at h
  · exact h (sub_self _)
  · rename_i he
    rw [sub_zero,← vector_repr] at h
    have hd' := mem_support_iff.mpr h
    have h₀ := jdeg_le.mp hu d hd'
    have h₁ := degreeOf_le_iff.mp hv d hd'
    have h₂ := le_degreeOf_of_mem_support 3 hd'
    omega
theorem film_insert (P : Panel) (n : ℕ) (u v : Polynomial L) (z : L) :
    insert u v z (film P n) = ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  simp only [film,map_sum,insert_monomial,vector₀,vector₁,vector₂,vector₃,
    face,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_mul,map_pow,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun t _ => ?_
  ring
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
theorem slope_index (hd : d ∈ P.support) (hh : d 1 = 1) :
    d 0 ≤ degreeOf 0 (slope P) := by
  let m := d - Finsupp.single 1 1
  have hm : m + Finsupp.single 1 1 = d := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [m,hh]
    · simp [m,hi]
  have hm' : m ∈ (slope P).support := by
    rw [slope,mem_support_iff,coeff_pderiv,hm]
    simpa [m,hh] using mem_support_iff.mp hd
  simpa [m] using le_degreeOf_of_mem_support 0 hm'
theorem slope_move (A : Frame) (P : Panel) : slope (A.move P) = A.move (slope P) := by
  unfold slope
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,pderiv_C,map_zero]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    have hu : pderiv 1 (A.move (MvPolynomial.X i)) = A.move (pderiv 1 (MvPolynomial.X i)) := by
      fin_cases i <;> simp [Frame.move_X,Frame.center,uVar,vVar,xVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,hu,map_add,map_mul,map_mul]
theorem slope_bound (A : Frame) (hv : degreeOf 1 P ≤ 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    degreeOf 0 (slope (A.move P)) ≤ 2 := by
  rw [slope_move]
  refine (degree0 _).trans ((A.move_jdeg _).trans (jdeg_le.mpr fun d hd => ?_))
  have h₀ := degreeOf_le_iff.mp hb d hd
  have h₁ := degreeOf_le_iff.mp (slope_low hv).le d hd
  omega
theorem apex_order (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    ¬ xVar^5 ∣ A.shift P := by
  intro hq
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hd' := A.boundary_order₄ (n := 4) hu hv hq hd hx
  have h₀ : d 0 = 4 := by omega
  have h₁ : d 1 = 0 := by omega
  have hs := (A.move_slope P).trans hv.le
  have hz : face (A.move P) 3 1 1 = 0 := by
    refine face_zero fun j hj hj₀ hj₁ _ => ?_
    have hn := (slope_index hj hj₁).trans (slope_bound A hv.le hb)
    omega
  rw [A.shift_scale] at hq
  have ht := border_face (k := 0) (i := 3) hs hq
  rw [hz,neg_zero] at ht
  exact face_ne hd (by rw [h₀,h₁,hx]; exact ht)
theorem vanish_high (hv : degreeOf 1 P ≤ 1) (hq : xVar^(r+1) ∣ scale P)
    (hl : i+k < r) : face P i j k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ hd₂ => ?_
  have hs := scale_bottom hv hq hd
  have hh := degreeOf_le_iff.mp hv _ hd
  omega
theorem vanish_slope (hb : degreeOf 0 (slope P) ≤ 2) (hl : 2 < i) :
    face P i 1 k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ _ => ?_
  exact hl.not_ge (hd₀ ▸ (slope_index hd hd₁).trans hb)
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
structure LocalData (P : Panel) (n : ℕ) : Prop where
  jet : jdeg P ≤ 4
  slope : degreeOf 1 P ≤ 1
  low : degreeOf 0 (Pressure.slope P) ≤ 2
  visible : ∃ d ∈ P.support, d 2 = 0
  order : xVar^n ∣ scale P
variable {n : ℕ}
theorem localData (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) (hq : xVar^n ∣ A.shift P) :
    LocalData (A.move P) n := by
  rw [A.shift_scale] at hq
  exact ⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,slope_bound A hv.le hb,
    A.boundary hi hv,hq⟩
theorem three_level (h : LocalData P 3) (hd : d ∈ P.support) (hx : d 2 = 0) :
    d 1 = 0 ∧ 2 ≤ d 0 ∧ d 0 ≤ 4 := by
  have h₀ := jdeg_le.mp h.jet _ hd
  have h₁ := degreeOf_le_iff.mp h.slope _ hd
  have ht := scale_bottom (n := 2) h.slope h.order hd
  have hv : d 1 ≠ 1 := by
    intro hv
    have ha := (slope_index hd hv).trans h.low
    have hb : d 0 = 2 := by omega
    exact face_ne hd (by rw [hb,hv,hx]; exact lead_face (i := 2) h.slope h.order)
  omega
theorem three_ne (h : LocalData P 3) :
    face P 2 0 0 ≠ 0 ∨ face P 3 0 0 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := h.visible
  obtain ⟨hv,h₀,h₁⟩ := three_level h hd hx
  have hn := face_ne hd
  rw [hv,hx] at hn
  rcases show d 0 = 2 ∨ d 0 = 3 ∨ d 0 = 4 by omega with he|he|he
  · exact Or.inl (he ▸ hn)
  · exact Or.inr (Or.inl (he ▸ hn))
  · exact Or.inr (Or.inr (he ▸ hn))
theorem four_ne (h : LocalData P 4) :
    face P 2 1 1 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  have h' : LocalData P 3 := {h with order := (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans h.order}
  have he := border_face (i := 2) (k := 0) h.slope h.order
  have hh := three_ne h'
  rw [vanish_high (r := 3) (i := 2) (k := 0) (j := 0) h.slope h.order (by decide),
    he,neg_ne_zero] at hh
  exact hh.resolve_left (fun hh => hh rfl)
theorem equation {u v : Polynomial L} {z : L} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hs : insert u v z P = 0) (n : ℕ) :
    Polynomial.X^n ∣ ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  have hx := map_dvd (insert u v z) (truncate hu hv n)
  rw [map_pow,insert_X,map_sub,hs,zero_sub,dvd_neg] at hx
  rwa [film_insert] at hx
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
open Rigid
variable {U : Polynomial L} {z : L}
theorem three_read (h : LocalData P 3) (hs : sample U z P = 0) (hy : U.eval 0 ≠ 0) :
    (face P 2 0 0).eval z + (face P 3 0 0).eval z*U.eval 0 +
      (face P 4 0 0).eval z*(U.eval 0)^2 = 0 := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := lead_face (i := 2) h.slope h.order
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have he := equation h.jet h.slope hs 1
  rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at he
  simp only [sum_range_succ,range_zero,sum_empty,h000,h010,h100,h110,h210,h310,h410,Polynomial.eval_zero,
    map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  linear_combination he
def table (P : Panel) : Data (Polynomial L) :=
  ⟨face P 2 1 1, face P 4 0 0, face P 1 1 2, face P 2 1 2,
    face P 3 0 1, face P 4 0 1, face P 1 0 2, face P 2 0 2,
    face P 3 0 2, face P 4 0 2⟩
theorem four_read (h : LocalData P 4) (hs : sample U z P = 0) :
    Polynomial.X^3 ∣ (((table P).map (Polynomial.evalRingHom z)).map Polynomial.C).residual
      Polynomial.X U U.derivative := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h001 : face P 0 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h002 : face P 0 0 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h011 : face P 0 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h012 : face P 0 1 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h101 : face P 1 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h111 : face P 1 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h200 : face P 2 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h311 : face P 3 1 1 = 0 := vanish_slope h.low (by decide)
  have h312 : face P 3 1 2 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have h411 : face P 4 1 1 = 0 := vanish_slope h.low (by decide)
  have h412 : face P 4 1 2 = 0 := vanish_slope h.low (by decide)
  have h300 := border_face (i := 2) (k := 0) h.slope h.order
  have h201 := border_face (i := 1) (k := 1) h.slope h.order
  have he := equation h.jet h.slope hs 3
  simp only [sum_range_succ,range_zero,sum_empty,h000,h001,h002,h010,h011,h012,h100,h101,h110,h111,h200,h210,h310,h311,h312,h410,h411,h412,h300,h201,
    Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,
    Polynomial.eval_neg,map_neg] at he
  refine he.trans (dvd_of_eq ?_)
  simp only [Data.residual,Data.next,Data.first,Data.lower,Data.map,table,
    Polynomial.coe_evalRingHom]
  ring
end Apex
end Pressure
end Quartz72
end
end

/- QuartzStampSolve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
def Samples (P : Panel) (x y : L) (U M : Wall) (S : Polynomial L → L → Prop) : Prop :=
  ∀ f z, S f z → f.eval x ≠ y → ∃ u : Polynomial L, u.eval 0 ≠ 0 ∧ sample u z P = 0 ∧
    pour (Polynomial.taylor x f) z U = pour (Polynomial.taylor x f) z M * u
theorem observe (D : Data (Polynomial L)) (u : Polynomial L) (z : L) :
    (D.map dye).map (pour u z) = (D.map (Polynomial.evalRingHom z)).map Polynomial.C := by
  simp only [Data.map,dye_read,Polynomial.coe_evalRingHom]
theorem hidden {R : Polynomial L} (hn : R ≠ 0) (hd : R.natDegree ≤ n)
    (hs : ∀ f z, S f z → f.eval x ≠ y → R.eval z = 0) :
    Possible x y (n+2) 4 S := by
  let t : Test x y S 1 0 n := ⟨dye R,by rw [dye_coeff]; exact tint_ne hn,
    dye_band hd,by
      intro f z hf hm
      rw [dye_read R,hs f z hf hm,map_zero]
      exact dvd_zero _⟩
  exact possible_four (t.weaken (by decide) (by omega))
    ((t.pow 2).weaken (by decide) (by omega))
    ((t.pow 3).weaken (by decide) (by omega))
theorem local_three (h : LocalData P 3) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 3 S := by
  let a := face P 2 0 0
  let b := face P 3 0 0
  let c := face P 4 0 0
  refine possible_three ⟨quad (dye a) (dye b) (dye c) U M,?_,?_,?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero,quad]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
    simp only [Polynomial.coeff_zero_eq_eval_zero]
    exact hu.quad_ne (three_ne h)
  · have ha := dye_band ((face_degree P 2 0 0).trans he)
    have hb := dye_band ((face_degree P 3 0 0).trans he)
    have hc := dye_band ((face_degree P 4 0 0).trans he)
    refine Band.add ?_ (Band.add ?_ ?_)
    · exact (hc.mul (hu.up.pow 2)).mono (by decide) (by omega)
    · exact ((hb.mul hu.up).mul hu.down).mono (by decide) (by omega)
    · exact (ha.mul (hu.down.pow 2)).mono (by decide) (by omega)
  · intro f z hf hm
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have ht := three_read h hs hy
    rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp only [quad,map_add,map_mul,map_pow,dye_read,hp,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,a,b,c]
    linear_combination ((pour (Polynomial.taylor x f) z M).eval 0)^2*ht
theorem table_size (he : degreeOf 3 P ≤ n) : Sized ((table P).map dye) n := by
  constructor <;> exact dye_band ((face_degree P _ _ _).trans he)
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzStampFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
variable {D : Data (Polynomial L)}
theorem dye_value (R : Polynomial L) : (dye R).eval 0 = tint R := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
theorem Ground.nonempty (hu : Ground U M) (hk : D.k ≠ 0) (hl : D.l ≠ 0) :
    let T := D.map dye
    (T.one U M).coeff 0 ≠ 0 ∧ (T.two Polynomial.X U M).coeff 0 ≠ 0 ∧
      (T.three Polynomial.X U M).coeff 0 ≠ 0 := by
  let T := D.map dye
  have h₂ : (2 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 2]
    exact MvPolynomial.C_ne_zero.mpr double_nz
  have h₆ : (6 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 6]
    exact MvPolynomial.C_ne_zero.mpr six_nz
  have hn : (T.one U M).eval 0 ≠ 0 := by
    rw [Data.one,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
    rw [show T.l.eval 0 = tint D.l from dye_value _,show T.k.eval 0 = tint D.k from dye_value _]
    exact hu.one_ne (a := D.k) (b := D.l) (.inr hl)
  have hk' : T.k.eval 0 ≠ 0 := by rw [show T.k.eval 0 = tint D.k from dye_value _]; exact tint_ne hk
  have hl' : T.l.eval 0 ≠ 0 := by rw [show T.l.eval 0 = tint D.l from dye_value _]; exact tint_ne hl
  have hn' : (T.two Polynomial.X U M).eval 0 ≠ 0 := by
    simp only [Data.two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      zero_mul,sub_zero,Polynomial.eval_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hk') hl') hn
  simp only [Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨hn,hn',?_⟩
  simp only [Data.three,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₆ (pow_ne_zero _ hk')) hl') hn'
theorem local_four (h : LocalData P 4) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 4 S := by
  let D := table P
  have hd : D.k ≠ 0 ∨ D.l ≠ 0 := four_ne h
  by_cases hk : D.k = 0
  · refine hidden (hd.resolve_left (not_not.mpr hk)) ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hk,Polynomial.eval_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hy
  by_cases hl : D.l = 0
  · refine hidden hk ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hl,Polynomial.eval_zero,zero_mul] at hw
    exact hw.symm
  let T := D.map dye
  have ht : Sized T n := table_size he
  obtain ⟨hn₁,hn₂,hn₃⟩ := hu.nonempty hk hl
  have read (f : Polynomial L) (z : L) (hf : S f z) (hm : f.eval x ≠ y) :
      let ρ := pour (Polynomial.taylor x f) z
      Polynomial.X^1 ∣ ρ (T.one U M) ∧
      Polynomial.X^2 ∣ ρ (T.two Polynomial.X U M) ∧
      Polynomial.X^3 ∣ ρ (T.three Polynomial.X U M) := by
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have hw : (D.map (Polynomial.evalRingHom z)).TrueAt u := Data.extract _ u hy (four_read h hs)
    dsimp only
    rw [Data.map_one,Data.map_two,Data.map_three,hp,pour_X]
    unfold T
    rw [observe]
    exact hw.measures _
  exact possible_four
    ⟨T.one U M,hn₁,ht.one hu.up hu.down,fun f z hf hm => (read f z hf hm).1⟩
    ⟨T.two Polynomial.X U M,hn₂,ht.two hu.up hu.down,fun f z hf hm => (read f z hf hm).2.1⟩
    ⟨T.three Polynomial.X U M,hn₃,ht.three hu.up hu.down,fun f z hf hm => (read f z hf hm).2.2⟩
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzGerm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
def post (A : Frame) (P : Polynomial K) : Wall :=
  (Polynomial.taylor A.α (Sheet.lift P)).map MvPolynomial.C
def fixed (c : L) : Wall := Polynomial.C (MvPolynomial.C c)
def prefixF (A : Frame) (F : Decoders) : Wall :=
  post A (F 0) + Sheet.label*post A (F 1-F 0)
def prefixR (A : Frame) (B V : Polynomial K) (w : K) : Wall :=
  (Sheet.label - fixed (label w))*post A (V%B) -
    post A B*(fixed A.c₀ + fixed A.c₁ * Sheet.label)
def head (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :=
  prefixF A F * axis + prefixR A B V w
theorem post_band (A : Frame) (P : Polynomial K) : Band 0 0 0 (post A P) :=
  scalar_band _ _
theorem fixed_band (c : L) : Band 0 0 0 (fixed c) :=
  Band.C (by simp) (by simp)
theorem prefixF_band (A : Frame) (F : Decoders) : Band 0 0 1 (prefixF A F) := by
  exact ((post_band _ _).mono le_rfl (by decide)).add
    (((label_band (s := 0)).mul (post_band _ _)).mono le_rfl le_rfl)
theorem prefixR_band (A : Frame) (B V : Polynomial K) (w : K) :
    Band 0 0 1 (prefixR A B V w) := by
  have hc (c : L) := (fixed_band c).mono le_rfl (by decide : 0 ≤ 1)
  exact ((label_band.sub (hc _)).mul (post_band _ _)).sub
    (((post_band _ _).mul ((hc _).add (((fixed_band _).mul label_band).mono le_rfl
      (by decide)))).mono le_rfl (by decide))
theorem head_band (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :
    Band 0 1 1 (head A B V F w) := by
  exact (((prefixF_band _ _).mul axis_band).mono (by decide) le_rfl).add
    ((prefixR_band _ _ _ _).mono (by decide) le_rfl)
theorem pour_post (A : Frame) (P : Polynomial K) (u : Polynomial L) (z : L) :
    pour u z (post A P) = Polynomial.taylor A.α (Sheet.lift P) := pour_scalar ..
theorem pour_fixed (c : L) (u : Polynomial L) (z : L) :
    pour u z (fixed c) = Polynomial.C c := by
  rw [fixed,pour_C,fall,eval₂Hom_C]
theorem pour_prefixF (A : Frame) (h : Input r g t B V F a w) (u : Polynomial L) (z : K) :
    pour u (label z) (prefixF A F) = Polynomial.taylor A.α (Sheet.lift (F z)) := by
  rw [prefixF,map_add,map_mul,pour_label,pour_post,pour_post]
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_C]
theorem pour_head (A : Frame) (h : Input r g t B V F a w)
    (ho : Output B V F g f w t) (hz : z ∈ t) :
    pour (Polynomial.taylor A.α (raw g z)) (label z) (head A B V F w) =
      pour (Polynomial.taylor A.α (raw g z)) (label z) (post A B) *
        (Polynomial.taylor A.α (raw f z) - Polynomial.C (A.c (label z))) := by
  rw [head,map_add,map_mul,pour_axis,pour_prefixF A h,prefixR]
  simp only [map_sub,map_add,map_mul,pour_label,pour_fixed,pour_post,Frame.c]
  have he := congrArg (fun G => Polynomial.taylor A.α (Sheet.lift G)) (ho z hz)
  rw [map_mul Sheet.lift,map_add Sheet.lift,map_mul Sheet.lift,map_mul Sheet.lift,lift_C,
    Polynomial.taylor_mul,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_C,map_sub,map_sub] at he
  change _ = _ * (Polynomial.taylor A.α (Sheet.lift (f z)) - _)
  rw [mul_sub,he]
  change _ * Polynomial.taylor A.α (Sheet.lift (g z)) + _ = _
  unfold label
  ring
end Germ
end Pressure
end Quartz72
end
end

/- QuartzGermFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem base_eval (T : Wall) (u : Polynomial L) (z : L) :
    (pour u z T).eval 0 = eval ![u.eval 0,z] (T.eval 0) := by
  induction T using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pour_X,pour_C,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,fall_base]
    cases n with
    | zero => simp
    | succ n => simp
theorem post_nz (h : Input r g t B V F a w) (i : I) :
    (post (frame r B V F w i) B).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (post (frame r B V F w i) B) 0 0
  rw [hz,map_zero,pour_post,taylor_0] at he
  exact lift_clean h.sites i he
theorem prefixF_nz (h : Input r g t B V F a w) (i : I) :
    (prefixF (frame r B V F w i) F).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (prefixF (frame r B V F w i) F) 0 (label w)
  rw [hz,map_zero,pour_prefixF _ h,taylor_0] at he
  exact lift_clean (h.safe w h.anchor) i he
theorem first_level {T : Wall} (ht : Band 0 0 1 T) : degreeOf 0 (T.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (ht 0).1
theorem ground (h : Input r g t B V F a w) (i : I) :
    let A := frame r B V F w i
    Stamp.Ground (head A B V F w) (post A B) := by
  let A := frame r B V F w i
  refine ⟨head_band A B V F w,post_band A B,?_,post_nz h i⟩
  have ht : degreeOf 0 ((prefixF A F).eval 0 * MvPolynomial.X 0) = 1 := by
    rw [degreeOf_mul_eq (prefixF_nz h i) (X_ne_zero _),first_level (prefixF_band A F),
      degreeOf_X_self]
  have hb : degreeOf 0 ((prefixR A B V w).eval 0) < degreeOf 0 ((prefixF A F).eval 0 *
      MvPolynomial.X 0) := by rw [ht,first_level (prefixR_band A B V w)]; decide
  rw [head,Polynomial.eval_add,Polynomial.eval_mul,axis,Polynomial.eval_C]
  exact (degreeOf_add_eq_of_degreeOf_lt hb).trans ht
def delta (A : Frame) (u : Polynomial L) (z : L) :=
  Polynomial.taylor A.α u - Polynomial.C (A.c z)
theorem moved (A : Frame) (u : Polynomial L) (z : L) (P : Panel) :
    sample (delta A u z) z (A.move P) = Polynomial.taylor A.α (sample u z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,sample,insert_C,sample,insert_C,Polynomial.taylor_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,Polynomial.taylor_mul,hp]
    congr 1
    fin_cases i
    · change sample _ _ (A.move uVar) = Polynomial.taylor _ (sample _ _ uVar)
      rw [A.move_u,map_add,sample,sample,insert_U,A.insert_center,insert_U,delta,sub_add_cancel]
    · change sample _ _ (A.move vVar) = Polynomial.taylor _ (sample _ _ vVar)
      rw [A.move_v,sample,sample,insert_V,insert_V,delta,map_sub,Polynomial.derivative_C,
        sub_zero,Polynomial.taylor_derivative]
    · change sample _ _ (A.move xVar) = Polynomial.taylor _ (sample _ _ xVar)
      rw [A.move_x,map_add,sample,sample,insert_X,insert_C,insert_X,Polynomial.taylor_X]
    · change sample _ _ (A.move zVar) = Polynomial.taylor _ (sample _ _ zVar)
      rw [A.move_z,sample,sample,insert_Z,insert_Z,Polynomial.taylor_C]
end Germ
end Pressure
end Quartz72
end
end
